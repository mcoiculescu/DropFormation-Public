import DropFormation.Manuscript.AppA.Lemma05HalfSpaceEnergy
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli

/-!
# Flat Half-Space Stokes Schauder Regularity and Energy Uniqueness (`A.5`)

Establishes:
1. Weak derivative of `C¹` fields on `halfSpace`, uniqueness of finite-energy weak
   Stokes solutions (`halfSpace_energy_uniqueness` and `halfSpace_energy_uniqueness_continuous`).
2. Arzelà–Ascoli sequential compactness on compact convex subsets of `closedHalfSpace`
   and `ContDiffOn` / `HolderData` passage in the limit (`subseq_closedHalfSpace_jets`,
   `holderData_of_closedHalfSpace_limit`).
-/

noncomputable section

open scoped Topology ENNReal InnerProductSpace BoundedContinuousFunction
open MeasureTheory Metric Set Filter
open DropFormation.Manuscript.AppA
open Lemma05Statement Lemma05ClosedPatchAlgebra Lemma05Hestenes Lemma05AnnularKernel
open Lemma05LowFrequency Lemma05FlatModes Lemma05HalfSpaceTraction Lemma05FlatVolumeStokes
open Lemma05HalfSpaceEnergy Lemma03LocalMollify DropFormation.Manuscript.AppC.Lemma02Stress

namespace DropFormation.Manuscript.AppA.Lemma05HalfSpaceSchauder

/-! ## Section 1: Weak derivatives of `C¹` fields and energy uniqueness -/

section EnergyUniqueness

private noncomputable def strainCLM : Tensor →L[ℝ] Tensor :=
  LinearMap.mkContinuous
    { toFun := strain
      map_add' := fun A B => by
        ext v i
        simp only [strain, smul_apply, add_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        rw [map_add ContinuousLinearMap.adjoint A B]
        simp only [add_apply, PiLp.add_apply]
        ring
      map_smul' := fun c A => by
        ext v i
        simp only [strain, smul_apply, add_apply, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul,
          RingHom.id_apply]
        rw [map_smul ContinuousLinearMap.adjoint c A]
        simp only [smul_apply, PiLp.smul_apply, smul_eq_mul]
        ring }
    1 fun A => by
      change ‖strain A‖ ≤ 1 * ‖A‖
      rw [one_mul, strain, norm_smul, Real.norm_of_nonneg (by norm_num)]
      calc (1 / 2 : ℝ) * ‖A + ContinuousLinearMap.adjoint A‖
          ≤ (1 / 2 : ℝ) * (‖A‖ + ‖ContinuousLinearMap.adjoint A‖) :=
            mul_le_mul_of_nonneg_left (norm_add_le _ _) (by norm_num)
        _ = ‖A‖ := by rw [(ContinuousLinearMap.adjoint : Tensor ≃ₗᵢ[ℝ] Tensor).norm_map A]; ring

private lemma measurableSet_halfSpace : MeasurableSet halfSpace := isOpen_halfSpace.measurableSet

private lemma halfSpace_subset_closedHalfSpace : halfSpace ⊆ closedHalfSpace :=
  fun _ h => le_of_lt (by simpa [halfSpace] using h)

private lemma isClosed_closedHalfSpace : IsClosed closedHalfSpace :=
  isClosed_le continuous_const (PiLp.continuous_apply 2 (fun _ => ℝ) 2)

private lemma norm_le_norm_splitCoord (k : Fin 3) (t : ℝ) (x' : Plane) :
    |t| ≤ ‖splitCoord k (t, x')‖ := by
  have h := PiLp.norm_apply_le (splitCoord k (t, x')) k
  simpa [splitCoord_apply_same, Real.norm_eq_abs] using h

private lemma hasDerivAt_splitCoord_vec {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (k : Fin 3) {f : Cartesian → F} {t : ℝ} {x' : Plane}
    (hf : DifferentiableAt ℝ f (splitCoord k (t, x'))) :
    HasDerivAt (fun τ : ℝ => f (splitCoord k (τ, x')))
      (lineDeriv ℝ f (splitCoord k (t, x')) (basisVec3 k)) t := by
  have hLine : HasDerivAt (fun τ : ℝ => splitCoord k (t, x') + (τ - t) • basisVec3 k)
      (basisVec3 k) t := by
    simpa only [one_smul] using (((hasDerivAt_id' t).sub_const t).smul_const (basisVec3 k)).const_add _
  have hAt : splitCoord k (t, x') + (t - t) • basisVec3 k = splitCoord k (t, x') := by simp
  have hComp := (hAt ▸ hf.hasFDerivAt).comp_hasDerivAt t hLine
  rw [hAt, ← hf.lineDeriv_eq_fderiv] at hComp
  have hEq : (fun τ : ℝ => f (splitCoord k (τ, x'))) =
      f ∘ fun τ : ℝ => splitCoord k (t, x') + (τ - t) • basisVec3 k := by
    ext τ
    dsimp only [Function.comp_apply]
    rw [← splitCoord_apply_add_smul k t (τ - t) x', add_sub_cancel]
  exact hEq ▸ hComp

private lemma memLp_stress_halfSpace {η : ℝ} {p : Cartesian → ℝ} {G : Cartesian → Tensor}
    (hp2 : MemLp p 2 (volume.restrict halfSpace)) (hG2 : MemLp G 2 (volume.restrict halfSpace)) :
    MemLp (fun x => stress η (p x) (G x)) 2 (volume.restrict halfSpace) := by
  let idCLM : ℝ →L[ℝ] Tensor :=
    ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) (ContinuousLinearMap.id ℝ Cartesian)
  have hEq : (fun x => stress η (p x) (G x)) = fun x => idCLM (-p x) + (2 * η) • strainCLM (G x) := by
    ext x v i
    change ((-p x) • ContinuousLinearMap.id ℝ Cartesian + (2 * η) • strain (G x)) v i = _
    simp [idCLM, strainCLM]
  rw [hEq]
  exact (idCLM.comp_memLp' hp2.neg).add ((strainCLM.comp_memLp' hG2).const_smul (2 * η))

private lemma integrable_frobeniusPairing_halfSpace {S B : Cartesian → Tensor}
    (hS : MemLp S 2 (volume.restrict halfSpace)) (hB : MemLp B 2 (volume.restrict halfSpace)) :
    Integrable (fun x => frobeniusPairing (S x) (B x)) (volume.restrict halfSpace) := by
  change Integrable (fun x => ∑ j : Fin 3, ⟪S x (basisVec3 j), B x (basisVec3 j)⟫_ℝ)
    (volume.restrict halfSpace)
  refine integrable_finsetSum _ fun j _ => ?_
  have hSj : MemLp (fun x => S x (basisVec3 j)) 2 (volume.restrict halfSpace) :=
    (ContinuousLinearMap.apply ℝ Cartesian (basisVec3 j)).comp_memLp' hS
  have hBj : MemLp (fun x => B x (basisVec3 j)) 2 (volume.restrict halfSpace) :=
    (ContinuousLinearMap.apply ℝ Cartesian (basisVec3 j)).comp_memLp' hB
  have hSq : Integrable (fun x => ‖S x (basisVec3 j)‖ ^ 2 + ‖B x (basisVec3 j)‖ ^ 2)
      (volume.restrict halfSpace) := by
    have h1 : Integrable (fun x => ‖S x (basisVec3 j)‖ ^ 2) (volume.restrict halfSpace) := by
      simpa using hSj.norm.integrable_sq
    have h2 : Integrable (fun x => ‖B x (basisVec3 j)‖ ^ 2) (volume.restrict halfSpace) := by
      simpa using hBj.norm.integrable_sq
    exact h1.add h2
  have hMeas : AEStronglyMeasurable (fun x => ⟪S x (basisVec3 j), B x (basisVec3 j)⟫_ℝ)
      (volume.restrict halfSpace) :=
    hSj.aestronglyMeasurable.inner hBj.aestronglyMeasurable
  refine hSq.mono hMeas (Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _))]
  have h1 := abs_real_inner_le_norm (S x (basisVec3 j)) (B x (basisVec3 j))
  nlinarith [sq_nonneg (‖S x (basisVec3 j)‖ - ‖B x (basisVec3 j)‖)]

/-- Any `C¹` vector field on `halfSpace` has `fderiv ℝ u` as its weak derivative on `halfSpace`. -/
lemma weakDerivative_of_contDiffOn_halfSpace {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] {u : Cartesian → F} (hu : ContDiffOn ℝ 1 u halfSpace) :
    WeakDerivative volume halfSpace u (fderiv ℝ u) := by
  intro e ψ hψ_cd hψ_supp hψ_sub
  let w : Cartesian → F := fun x => ψ x • u x
  have hw_cd : ContDiff ℝ 1 w := by
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x ∈ halfSpace
    · have hψ_at : ContDiffAt ℝ 1 ψ x := (hψ_cd.of_le (by norm_num)).contDiffAt
      have hu_at : ContDiffAt ℝ 1 u x := hu.contDiffAt (isOpen_halfSpace.mem_nhds hx)
      exact hψ_at.smul hu_at
    · have hxNot : x ∉ tsupport ψ := fun h => hx (hψ_sub h)
      have hEv : w =ᶠ[𝓝 x] (0 : Cartesian → F) := by
        filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hxNot] with y hy
        simp [w, hy]
      exact contDiffAt_const.congr_of_eventuallyEq hEv
  have hw_supp : HasCompactSupport w := hψ_supp.smul_right
  have hInt_zero (j : Fin 3) : ∫ x : Cartesian, lineDeriv ℝ w x (basisVec3 j) = 0 := by
    obtain ⟨R, hR_pos, _, hZeroW, hZeroFdW⟩ := compactSupport_vanish_ball hw_cd hw_supp
    let e_sc := splitCoord j
    let g : ℝ × Plane → F := fun p => lineDeriv ℝ w (e_sc p) (basisVec3 j)
    have hLd_cont : Continuous (fun x => lineDeriv ℝ w x (basisVec3 j)) :=
      ((ContinuousLinearMap.apply ℝ F (basisVec3 j)).continuous.comp
        (hw_cd.continuous_fderiv (by norm_num))).congr fun x =>
          (hw_cd.differentiable (by norm_num) x).lineDeriv_eq_fderiv.symm
    have hLd_supp : HasCompactSupport (fun x => lineDeriv ℝ w x (basisVec3 j)) := by
      refine (isCompact_closedBall (0 : Cartesian) R).of_isClosed_subset (isClosed_tsupport _) ?_
      refine closure_minimal (fun x hx => ?_) isClosed_closedBall
      rw [mem_closedBall_zero_iff]
      by_contra hlt
      apply hx
      dsimp only
      rw [(hw_cd.differentiable (by norm_num) x).lineDeriv_eq_fderiv, hZeroFdW x (not_le.mp hlt).le]
      simp
    have hInt_all : Integrable (fun x => lineDeriv ℝ w x (basisVec3 j)) volume :=
      hLd_cont.integrable_of_hasCompactSupport hLd_supp
    have hg_int : Integrable g volume :=
      ((measurePreserving_splitCoord j).integrable_comp_emb e_sc.measurableEmbedding).mpr hInt_all
    rw [← (measurePreserving_splitCoord j).integral_comp e_sc.measurableEmbedding _,
      Measure.volume_eq_prod, integral_prod_symm _ hg_int]
    refine integral_eq_zero_of_ae (Eventually.of_forall fun x' => ?_)
    dsimp only
    have hCont_line : Continuous (fun t : ℝ => g (t, x')) :=
      hLd_cont.comp ((continuous_splitCoord j).comp (continuous_id.prodMk continuous_const))
    have hSupp_line : ∀ t : ℝ, R ≤ |t| → g (t, x') = 0 := fun t ht => by
      have hNorm : R ≤ ‖e_sc (t, x')‖ := ht.trans (norm_le_norm_splitCoord j t x')
      dsimp [g]
      rw [(hw_cd.differentiable (by norm_num) _).lineDeriv_eq_fderiv, hZeroFdW _ hNorm]
      simp
    have hEq_Ioc : (∫ t : ℝ, g (t, x')) = ∫ t in Ioc (-R) R, g (t, x') := by
      refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht => ?_).symm
      apply hSupp_line t
      rw [mem_Ioc, not_and_or, not_lt, not_le] at ht
      rcases ht with h1 | h2
      · exact (by linarith : R ≤ -t).trans (neg_le_abs t)
      · exact h2.le.trans (le_abs_self t)
    have hEq_intv : ∫ t in Ioc (-R) R, g (t, x') = ∫ t in (-R)..R, g (t, x') :=
      (intervalIntegral.integral_of_le (by linarith)).symm
    have hDeriv : ∀ t ∈ uIcc (-R) R, HasDerivAt (fun τ : ℝ => w (e_sc (τ, x'))) (g (t, x')) t :=
      fun t _ => hasDerivAt_splitCoord_vec j (hw_cd.differentiable (by norm_num) (e_sc (t, x')))
    rw [hEq_Ioc, hEq_intv, intervalIntegral.integral_eq_sub_of_hasDerivAt hDeriv
      (hCont_line.intervalIntegrable (-R) R),
      hZeroW _ ((by simp [abs_of_pos hR_pos] : R ≤ |R|).trans (norm_le_norm_splitCoord j R x')),
      hZeroW _ ((by simp [abs_neg, abs_of_pos hR_pos] : R ≤ |-R|).trans (norm_le_norm_splitCoord j (-R) x')),
      sub_self]
    rfl
  have hInt_half (j : Fin 3) : ∫ x in halfSpace, lineDeriv ℝ w x (basisVec3 j) = 0 := by
    have hEq_univ : ∫ x in halfSpace, lineDeriv ℝ w x (basisVec3 j) =
        ∫ x : Cartesian, lineDeriv ℝ w x (basisVec3 j) := by
      refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_
      have hxNot : x ∉ tsupport ψ := fun h => hx (hψ_sub h)
      have hEv : w =ᶠ[𝓝 x] (0 : Cartesian → F) := by
        filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hxNot] with y hy
        simp [w, hy]
      rw [(hw_cd.differentiable (by norm_num) x).lineDeriv_eq_fderiv,
        hEv.fderiv_eq.trans (hasFDerivAt_const _ x).fderiv]
      simp
    rw [hEq_univ, hInt_zero j]
  have hInt_e : ∫ x in halfSpace, lineDeriv ℝ w x e = 0 := by
    have hSpan : e = ∑ j : Fin 3, (e.ofLp j) • basisVec3 j := by
      ext i; fin_cases i <;> simp [basisVec3, Fin.sum_univ_three]
    have hPt (x : Cartesian) : lineDeriv ℝ w x e =
        ∑ j : Fin 3, (e.ofLp j) • lineDeriv ℝ w x (basisVec3 j) := by
      rw [(hw_cd.differentiable (by norm_num) x).lineDeriv_eq_fderiv]
      conv_lhs => rw [hSpan]
      simp only [map_sum, map_smul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [(hw_cd.differentiable (by norm_num) x).lineDeriv_eq_fderiv]
    have hInt_j (j : Fin 3) :
        Integrable (fun x => (e.ofLp j) • lineDeriv ℝ w x (basisVec3 j)) (volume.restrict halfSpace) := by
      have hCont : Continuous (fun x => (e.ofLp j) • lineDeriv ℝ w x (basisVec3 j)) :=
        continuous_const.smul (((ContinuousLinearMap.apply ℝ F (basisVec3 j)).continuous.comp
          (hw_cd.continuous_fderiv (by norm_num))).congr fun x =>
            (hw_cd.differentiable (by norm_num) x).lineDeriv_eq_fderiv.symm)
      have hSupp : HasCompactSupport (fun x => (e.ofLp j) • lineDeriv ℝ w x (basisVec3 j)) := by
        obtain ⟨R, _, _, _, hZeroFdW⟩ := compactSupport_vanish_ball hw_cd hw_supp
        refine (isCompact_closedBall (0 : Cartesian) R).of_isClosed_subset (isClosed_tsupport _) ?_
        refine closure_minimal (fun x hx => ?_) isClosed_closedBall
        rw [mem_closedBall_zero_iff]; by_contra hlt; apply hx
        dsimp only
        rw [(hw_cd.differentiable (by norm_num) x).lineDeriv_eq_fderiv, hZeroFdW x (not_le.mp hlt).le]
        simp
      exact (hCont.integrable_of_hasCompactSupport hSupp).restrict
    simp_rw [hPt]
    rw [integral_finsetSum _ fun j _ => hInt_j j]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [integral_smul, hInt_half j, smul_zero]
  have hSplit (x : Cartesian) (hx : x ∈ halfSpace) :
      lineDeriv ℝ w x e = fderiv ℝ ψ x e • u x + ψ x • fderiv ℝ u x e := by
    have hψ_at : HasFDerivAt ψ (fderiv ℝ ψ x) x := (hψ_cd.differentiable (by norm_num) x).hasFDerivAt
    have hu_diff : DifferentiableAt ℝ u x :=
      ((hu.differentiableOn (by norm_num)) x hx).differentiableAt (isOpen_halfSpace.mem_nhds hx)
    have hu_at : HasFDerivAt u (fderiv ℝ u x) x := hu_diff.hasFDerivAt
    have hD : HasFDerivAt w (ψ x • fderiv ℝ u x + (fderiv ℝ ψ x).smulRight (u x)) x :=
      hψ_at.smul hu_at
    rw [(hw_cd.differentiable (by norm_num) x).lineDeriv_eq_fderiv, hD.fderiv]
    simp [ContinuousLinearMap.smulRight_apply, add_comm]
  have hAe_split : (fun x => lineDeriv ℝ w x e) =ᵐ[volume.restrict halfSpace]
      fun x => fderiv ℝ ψ x e • u x + ψ x • fderiv ℝ u x e := by
    filter_upwards [ae_restrict_mem measurableSet_halfSpace] with x hx
    exact hSplit x hx
  have hInt_t1 : Integrable (fun x => fderiv ℝ ψ x e • u x) (volume.restrict halfSpace) := by
    have hContOn : ContinuousOn (fun x => fderiv ℝ ψ x e • u x) (tsupport ψ) :=
      (((ContinuousLinearMap.apply ℝ ℝ e).continuous.comp
        (hψ_cd.continuous_fderiv (by norm_num))).continuousOn).smul (hu.continuousOn.mono hψ_sub)
    have hOn : IntegrableOn (fun x => fderiv ℝ ψ x e • u x) (tsupport ψ) (volume.restrict halfSpace) :=
      hContOn.integrableOn_compact hψ_supp
    exact IntegrableOn.integrable_of_forall_notMem_eq_zero
      (f := fun x => fderiv ℝ ψ x e • u x) hOn fun x hx => by
        rw [fderiv_of_notMem_tsupport ℝ hx]; simp
  have hInt_t2 : Integrable (fun x => ψ x • fderiv ℝ u x e) (volume.restrict halfSpace) := by
    have hFd_cont : ContinuousOn (fderiv ℝ u) halfSpace :=
      (hu.continuousOn_fderivWithin isOpen_halfSpace.uniqueDiffOn le_rfl).congr
        fun x hx => (fderivWithin_of_isOpen isOpen_halfSpace hx).symm
    have hContOn : ContinuousOn (fun x => ψ x • fderiv ℝ u x e) (tsupport ψ) :=
      (hψ_cd.continuous.continuousOn).smul
        ((ContinuousLinearMap.apply ℝ F e).continuous.comp_continuousOn (hFd_cont.mono hψ_sub))
    have hOn : IntegrableOn (fun x => ψ x • fderiv ℝ u x e) (tsupport ψ) (volume.restrict halfSpace) :=
      hContOn.integrableOn_compact hψ_supp
    exact IntegrableOn.integrable_of_forall_notMem_eq_zero
      (f := fun x => ψ x • fderiv ℝ u x e) hOn fun x hx => by
        rw [image_eq_zero_of_notMem_tsupport hx, zero_smul]
  rw [integral_congr_ae hAe_split, integral_add hInt_t1 hInt_t2] at hInt_e
  exact eq_neg_of_add_eq_zero_left hInt_e

/-- If `u = 0` a.e. on `halfSpace` and `G` is its weak derivative in `L²(halfSpace)`,
then `G = 0` a.e. on `halfSpace`. -/
lemma weakDerivative_zero_eq_zero {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] {u : Cartesian → F} {G : Cartesian → Cartesian →L[ℝ] F}
    (hWD : WeakDerivative volume halfSpace u G)
    (hu0 : ∀ᵐ x ∂volume.restrict halfSpace, u x = 0)
    (hG2 : MemLp G 2 (volume.restrict halfSpace)) :
    ∀ᵐ x ∂volume.restrict halfSpace, G x = 0 := by
  let G_ext : Cartesian → (Cartesian →L[ℝ] F) := halfSpace.indicator G
  have hG_mem : MemLp G_ext 2 volume := by
    refine ⟨(aestronglyMeasurable_indicator_iff measurableSet_halfSpace).mpr hG2.aestronglyMeasurable, ?_⟩
    rw [← eLpNorm_norm]
    have hNormEq : (fun x => ‖G_ext x‖) = halfSpace.indicator (fun x => ‖G x‖) := by
      ext x; by_cases hx : x ∈ halfSpace <;> simp [G_ext, hx]
    rw [hNormEq, eLpNorm_indicator_eq_eLpNorm_restrict measurableSet_halfSpace, eLpNorm_norm]
    exact hG2.eLpNorm_lt_top
  let seq_eps : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 4)
  have hEps_pos (n : ℕ) : 0 < seq_eps n := by dsimp [seq_eps]; positivity
  have hMoll_zero (n : ℕ) {x : Cartesian} (hx : seq_eps n < x.ofLp 2) (e : Cartesian) :
      mollify volume (bumpKernel (seq_eps n) (hEps_pos n)) G_ext x e = 0 := by
    let K := bumpKernel (E := Cartesian) (seq_eps n) (hEps_pos n)
    have hK_cd : ContDiff ℝ (⊤ : ℕ∞) K := bumpKernel_contDiff _ _
    have hK_supp : HasCompactSupport K := bumpKernel_hasCompactSupport _ _
    let ψ : Cartesian → ℝ := fun y => K (x - y)
    have hψ_cd : ContDiff ℝ (⊤ : ℕ∞) ψ := hK_cd.comp (contDiff_const.sub contDiff_id)
    have hψ_supp : HasCompactSupport ψ := hK_supp.comp_homeomorph (Homeomorph.subLeft x)
    have hψ_sub : tsupport ψ ⊆ halfSpace := by
      have hSub : tsupport ψ ⊆ closedBall x (seq_eps n) := by
        refine closure_minimal (fun y hy => ?_) isClosed_closedBall
        rw [mem_closedBall, dist_comm, dist_eq_norm]
        by_contra hlt
        exact hy (bumpKernel_eq_zero_of_lt (hEps_pos n) (not_le.mp hlt))
      refine hSub.trans fun y hy => ?_
      rw [mem_closedBall_iff_norm] at hy
      change 0 < y.ofLp 2
      have h2 : |y.ofLp 2 - x.ofLp 2| ≤ ‖y - x‖ := by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (y - x) 2
      linarith [neg_abs_le (y.ofLp 2 - x.ofLp 2)]
    have hIntG : Integrable (fun y => ψ y • G_ext y) volume := by
      have hCont : Continuous ψ := hψ_cd.continuous
      obtain ⟨Cψ, hCψ⟩ := hψ_supp.exists_bound_of_continuous hCont
      have hOn : IntegrableOn (fun y => ψ y • G_ext y) (tsupport ψ) volume :=
        Integrable.bdd_smul ((hG_mem.locallyIntegrable one_le_two).integrableOn_isCompact hψ_supp)
          Cψ (hCont.continuousOn.aestronglyMeasurable (isClosed_tsupport ψ).measurableSet)
          (ae_restrict_of_forall_mem (isClosed_tsupport ψ).measurableSet fun y _ => hCψ y)
      exact IntegrableOn.integrable_of_forall_notMem_eq_zero
        (f := fun y => ψ y • G_ext y) hOn fun y hy => by
          rw [image_eq_zero_of_notMem_tsupport hy, zero_smul]
    have hComm : mollify volume K G_ext x e = ∫ y : Cartesian, ψ y • G_ext y e := by
      change (ContinuousLinearMap.apply ℝ F e) (∫ y : Cartesian, ψ y • G_ext y) = _
      exact ((ContinuousLinearMap.apply ℝ F e).integral_comp_comm hIntG).symm
    have hEq_half : ∫ y : Cartesian, ψ y • G_ext y e = ∫ y in halfSpace, ψ y • G y e := by
      rw [← integral_indicator measurableSet_halfSpace]
      refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      by_cases hyH : y ∈ halfSpace
      · simp [Set.indicator_of_mem hyH, G_ext]
      · have hyNot : y ∉ tsupport ψ := fun h => hyH (hψ_sub h)
        simp [Set.indicator_of_notMem hyH, G_ext, image_eq_zero_of_notMem_tsupport hyNot]
    have hZero_wd : ∫ y in halfSpace, ψ y • G y e = 0 := by
      have hW := hWD e ψ hψ_cd hψ_supp hψ_sub
      have hZero_lhs : ∫ y in halfSpace, fderiv ℝ ψ y e • u y = 0 := by
        refine integral_eq_zero_of_ae ?_
        filter_upwards [hu0] with y hy
        simp [hy]
      rw [hZero_lhs] at hW
      exact neg_eq_zero.mp hW.symm
    rw [hComm, hEq_half, hZero_wd]
  have hAe_zero_seq : ∀ᵐ x ∂volume.restrict halfSpace, ∀ᶠ n : ℕ in atTop,
      mollify volume (bumpKernel (seq_eps n) (hEps_pos n)) G_ext x = 0 := by
    filter_upwards [ae_restrict_mem measurableSet_halfSpace] with x hx
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt (show (0 : ℝ) < x.ofLp 2 from hx)
    filter_upwards [eventually_ge_atTop N] with n hn
    have hLt : seq_eps n < x.ofLp 2 := by
      have hLe : seq_eps n ≤ 1 / ((N : ℝ) + 1) := by
        dsimp [seq_eps]
        exact one_div_le_one_div_of_le (by positivity) (by
          have : (N : ℝ) ≤ n := Nat.cast_le.mpr hn; linarith)
      exact hLe.trans_lt hN
    ext e
    exact hMoll_zero n hLt e
  have hTend_L2 : Tendsto (fun n : ℕ =>
      eLpNorm (fun x => mollify volume (bumpKernel (seq_eps n) (hEps_pos n)) G_ext x - G_ext x) 2 volume)
      atTop (𝓝 0) := by
    have hT := (tendsto_mollify_bump_L2 hG_mem).comp (tendsto_add_atTop_nat 3)
    refine hT.congr fun n => ?_
    have hK : bumpKernel (E := Cartesian) (1 / (((n + 3 : ℕ) : ℝ) + 1)) (by positivity) =
        bumpKernel (E := Cartesian) (seq_eps n) (hEps_pos n) := by
      congr 1; dsimp [seq_eps]; push_cast; ring
    simp only [Function.comp_apply]
    rw [hK]
  have hMeas : TendstoInMeasure (volume.restrict halfSpace)
      (fun n => mollify volume (bumpKernel (seq_eps n) (hEps_pos n)) G_ext) atTop G := by
    rw [tendstoInMeasure_iff_norm]
    intro ε hε
    have hE_half : Tendsto (fun n : ℕ =>
        eLpNorm (fun x => mollify volume (bumpKernel (seq_eps n) (hEps_pos n)) G_ext x - G x)
          2 (volume.restrict halfSpace)) atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hTend_L2 (fun _ => by positivity) ?_
      intro n
      have hAe : (fun x => mollify volume (bumpKernel (seq_eps n) (hEps_pos n)) G_ext x - G x) =ᵐ[volume.restrict halfSpace]
          fun x => mollify volume (bumpKernel (seq_eps n) (hEps_pos n)) G_ext x - G_ext x := by
        filter_upwards [ae_restrict_mem measurableSet_halfSpace] with x hx
        simp [G_ext, hx]
      dsimp only
      rw [eLpNorm_congr_ae hAe]
      exact eLpNorm_mono_measure _ Measure.restrict_le_self
    have hMarkov (n : ℕ) : (volume.restrict halfSpace) {x | ε ≤ ‖mollify volume (bumpKernel (seq_eps n) (hEps_pos n)) G_ext x - G x‖} ≤
        (eLpNorm (fun x => mollify volume (bumpKernel (seq_eps n) (hEps_pos n)) G_ext x - G x) 2 (volume.restrict halfSpace) /
          ENNReal.ofReal ε) ^ (2 : ℝ) := by
      have hm := mul_meas_ge_le_pow_eLpNorm (volume.restrict halfSpace) (p := (2 : ℝ≥0∞)) (by norm_num) (by norm_num)
        (((contDiff_mollify volume (bumpKernel_contDiff (seq_eps n) (hEps_pos n))
          (bumpKernel_hasCompactSupport (seq_eps n) (hEps_pos n))
          (hG_mem.locallyIntegrable one_le_two)).continuous.aestronglyMeasurable.restrict).sub
          hG2.aestronglyMeasurable) (ENNReal.ofReal (ε ^ 2))
      have hSet : {x | ENNReal.ofReal (ε ^ 2) ≤ ‖(mollify volume (bumpKernel (seq_eps n) (hEps_pos n)) G_ext - G) x‖ₑ ^ (2 : ℝ)} =
          {x | ε ≤ ‖mollify volume (bumpKernel (seq_eps n) (hEps_pos n)) G_ext x - G x‖} := by
        ext x
        change ENNReal.ofReal (ε ^ 2) ≤ ‖mollify volume (bumpKernel (seq_eps n) (hEps_pos n)) G_ext x - G x‖ₑ ^ (2 : ℝ) ↔
          ε ≤ ‖mollify volume (bumpKernel (seq_eps n) (hEps_pos n)) G_ext x - G x‖
        have hN : ‖mollify volume (bumpKernel (seq_eps n) (hEps_pos n)) G_ext x - G x‖ₑ =
            ENNReal.ofReal ‖mollify volume (bumpKernel (seq_eps n) (hEps_pos n)) G_ext x - G x‖ :=
          (ofReal_norm _).symm
        rw [hN, ENNReal.rpow_two,
          ← ENNReal.ofReal_pow (norm_nonneg (mollify volume (bumpKernel (seq_eps n) (hEps_pos n)) G_ext x - G x)),
          ENNReal.ofReal_le_ofReal_iff (sq_nonneg _)]
        exact sq_le_sq₀ hε.le
          (norm_nonneg (mollify volume (bumpKernel (seq_eps n) (hEps_pos n)) G_ext x - G x))
      rw [ENNReal.toReal_ofNat, hSet, ENNReal.rpow_two] at hm
      have hEps_neTop : ENNReal.ofReal ε ≠ ⊤ := ENNReal.ofReal_ne_top
      have hPow_pos : 0 < ENNReal.ofReal ε ^ (2 : ℕ) := by positivity
      have hSqEq : ENNReal.ofReal (ε ^ 2) = ENNReal.ofReal ε ^ (2 : ℕ) :=
        ENNReal.ofReal_pow hε.le 2
      rw [hSqEq] at hm
      change ENNReal.ofReal ε ^ (2 : ℕ) *
          (volume.restrict halfSpace) {x | ε ≤ ‖mollify volume (bumpKernel (seq_eps n) (hEps_pos n)) G_ext x - G x‖} ≤
        eLpNorm (fun x => mollify volume (bumpKernel (seq_eps n) (hEps_pos n)) G_ext x - G x)
          2 (volume.restrict halfSpace) ^ (2 : ℕ) at hm
      calc (volume.restrict halfSpace) {x | ε ≤ ‖mollify volume (bumpKernel (seq_eps n) (hEps_pos n)) G_ext x - G x‖}
          ≤ eLpNorm (fun x => mollify volume (bumpKernel (seq_eps n) (hEps_pos n)) G_ext x - G x) 2 (volume.restrict halfSpace) ^ (2 : ℕ) /
              ENNReal.ofReal ε ^ (2 : ℕ) :=
            (ENNReal.le_div_iff_mul_le (Or.inl hPow_pos.ne') (Or.inl (ENNReal.pow_ne_top hEps_neTop))).mpr
              (by simpa only [mul_comm] using hm)
        _ = (eLpNorm (fun x => mollify volume (bumpKernel (seq_eps n) (hEps_pos n)) G_ext x - G x) 2 (volume.restrict halfSpace) /
              ENNReal.ofReal ε) ^ (2 : ℝ) := by
            rw [← ENNReal.rpow_natCast _ 2, ← ENNReal.rpow_natCast _ 2,
              ← ENNReal.div_rpow_of_nonneg _ _ (by norm_num)]
            rfl
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ (fun _ => by positivity) hMarkov
    have hDiv : Tendsto (fun n : ℕ =>
        eLpNorm (fun x => mollify volume (bumpKernel (seq_eps n) (hEps_pos n)) G_ext x - G x)
          2 (volume.restrict halfSpace) / ENNReal.ofReal ε) atTop (𝓝 0) := by
      have hMul : Tendsto (fun n : ℕ => (ENNReal.ofReal ε)⁻¹ *
          eLpNorm (fun x => mollify volume (bumpKernel (seq_eps n) (hEps_pos n)) G_ext x - G x)
            2 (volume.restrict halfSpace)) atTop (𝓝 ((ENNReal.ofReal ε)⁻¹ * 0)) :=
        ENNReal.Tendsto.const_mul hE_half (Or.inr (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr hε).ne'))
      simpa only [mul_zero, div_eq_mul_inv, mul_comm] using hMul
    have hPow : Tendsto (fun n : ℕ =>
        (eLpNorm (fun x => mollify volume (bumpKernel (seq_eps n) (hEps_pos n)) G_ext x - G x)
          2 (volume.restrict halfSpace) / ENNReal.ofReal ε) ^ (2 : ℝ)) atTop (𝓝 ((0 : ℝ≥0∞) ^ (2 : ℝ))) :=
      (ENNReal.continuous_rpow_const.continuousAt.tendsto).comp hDiv
    simpa [ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 2)] using hPow
  obtain ⟨φ, hφ_mono, hφ_ae⟩ := hMeas.exists_seq_tendsto_ae
  filter_upwards [hAe_zero_seq, hφ_ae] with x hx0 hxLim
  have hConst : ∀ᶠ k : ℕ in atTop, mollify volume (bumpKernel (seq_eps (φ k)) (hEps_pos (φ k))) G_ext x = 0 :=
    hφ_mono.tendsto_atTop.eventually hx0
  exact tendsto_nhds_unique hxLim (tendsto_const_nhds.congr' (hConst.mono fun _ hk => hk.symm))

/-- Energy uniqueness for finite-energy weak Stokes solutions on `halfSpace`. -/
theorem halfSpace_energy_uniqueness {η : ℝ} (hη : 0 < η)
    {u₁ u₂ : Cartesian → Cartesian} {G₁ G₂ : Cartesian → Tensor} {p₁ p₂ : Cartesian → ℝ}
    (hWD₁ : WeakDerivative volume halfSpace u₁ G₁)
    (hWD₂ : WeakDerivative volume halfSpace u₂ G₂)
    (hDiv : ∀ᵐ x ∂volume.restrict halfSpace, divergenceOf (G₁ x) = divergenceOf (G₂ x))
    (hMom : ∀ ψ : Cartesian → Cartesian, ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ →
      ∫ x in halfSpace, frobeniusPairing (stress η (p₁ x) (G₁ x)) (fderiv ℝ ψ x) =
        ∫ x in halfSpace, frobeniusPairing (stress η (p₂ x) (G₂ x)) (fderiv ℝ ψ x))
    (hG₁ : MemLp G₁ 2 (volume.restrict halfSpace)) (hG₂ : MemLp G₂ 2 (volume.restrict halfSpace))
    (hp₁ : MemLp p₁ 2 (volume.restrict halfSpace)) (hp₂ : MemLp p₂ 2 (volume.restrict halfSpace))
    (hLoc₁ : ∀ R : ℝ, 0 < R → MemLp u₁ 2 (volume.restrict (halfSpace ∩ ball (0 : Cartesian) R)))
    (hLoc₂ : ∀ R : ℝ, 0 < R → MemLp u₂ 2 (volume.restrict (halfSpace ∩ ball (0 : Cartesian) R)))
    (hFar₁ : ∃ r₁ : ℝ, 0 < r₁ ∧ MemLp u₁ 6 (volume.restrict (halfSpace \ ball (0 : Cartesian) r₁)))
    (hFar₂ : ∃ r₂ : ℝ, 0 < r₂ ∧ MemLp u₂ 6 (volume.restrict (halfSpace \ ball (0 : Cartesian) r₂))) :
    (∀ᵐ x ∂volume.restrict halfSpace, u₁ x = u₂ x) ∧
    (∀ᵐ x ∂volume.restrict halfSpace, G₁ x = G₂ x) ∧
    (∀ᵐ x ∂volume.restrict halfSpace, p₁ x = p₂ x) := by
  let u : Cartesian → Cartesian := fun x => u₁ x - u₂ x
  let G : Cartesian → Tensor := fun x => G₁ x - G₂ x
  let p : Cartesian → ℝ := fun x => p₁ x - p₂ x
  have hWD : WeakDerivative volume halfSpace u G := by
    intro e ψ hψ_cd hψ_supp hψ_sub
    have h1 := hWD₁ e ψ hψ_cd hψ_supp hψ_sub
    have h2 := hWD₂ e ψ hψ_cd hψ_supp hψ_sub
    have hIntU (i : Fin 2) : Integrable (fun y => fderiv ℝ ψ y e • (if i = 0 then u₁ y else u₂ y))
        (volume.restrict halfSpace) := by
      have hCont : Continuous (fun y => fderiv ℝ ψ y e) :=
        (ContinuousLinearMap.apply ℝ ℝ e).continuous.comp (hψ_cd.continuous_fderiv (by norm_num))
      obtain ⟨R, hR, _, _, hZeroFd⟩ := compactSupport_vanish_ball (hψ_cd.of_le (by norm_num)) hψ_supp
      obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : Cartesian) R).exists_bound_of_continuousOn hCont.continuousOn
      have hU_mem : MemLp (fun y => if i = 0 then u₁ y else u₂ y) 2
          (volume.restrict (halfSpace ∩ ball (0 : Cartesian) R)) := by
        fin_cases i <;> [exact hLoc₁ R hR; exact hLoc₂ R hR]
      have hOn : IntegrableOn (fun y => fderiv ℝ ψ y e • (if i = 0 then u₁ y else u₂ y))
          (ball 0 R) (volume.restrict halfSpace) := by
        have hU_on : IntegrableOn (fun y => if i = 0 then u₁ y else u₂ y) (ball 0 R)
            (volume.restrict halfSpace) := by
          rw [IntegrableOn, Measure.restrict_restrict measurableSet_ball, inter_comm]
          have : IsFiniteMeasure (volume.restrict (halfSpace ∩ ball (0 : Cartesian) R)) :=
            ⟨by rw [Measure.restrict_apply_univ]; exact (measure_mono inter_subset_right).trans_lt measure_ball_lt_top⟩
          exact hU_mem.integrable one_le_two
        exact Integrable.bdd_smul hU_on C (hCont.continuousOn.aestronglyMeasurable measurableSet_ball)
          (ae_restrict_of_forall_mem measurableSet_ball fun y hy => hC y (ball_subset_closedBall hy))
      exact IntegrableOn.integrable_of_forall_notMem_eq_zero
        (f := fun y => fderiv ℝ ψ y e • (if i = 0 then u₁ y else u₂ y)) hOn fun y hy => by
          rw [hZeroFd y (by simpa [mem_ball_zero_iff, not_lt] using hy)]; simp
    have hIntG (i : Fin 2) : Integrable (fun y => ψ y • (if i = 0 then G₁ y e else G₂ y e))
        (volume.restrict halfSpace) := by
      have hGm : MemLp (fun y => if i = 0 then G₁ y e else G₂ y e) 2 (volume.restrict halfSpace) := by
        fin_cases i
        · exact (ContinuousLinearMap.apply ℝ Cartesian e).comp_memLp' hG₁
        · exact (ContinuousLinearMap.apply ℝ Cartesian e).comp_memLp' hG₂
      exact memLp_one_iff_integrable.mp
        (hGm.smul ((hψ_cd.continuous.memLp_of_hasCompactSupport (p := 2) hψ_supp).restrict halfSpace))
    have hEqL : (fun y => fderiv ℝ ψ y e • u y) =
        fun y => fderiv ℝ ψ y e • u₁ y - fderiv ℝ ψ y e • u₂ y := by
      ext y; simp [u, smul_sub]
    have hEqR : (fun y => ψ y • G y e) =
        fun y => ψ y • G₁ y e - ψ y • G₂ y e := by
      ext y; simp [G, smul_sub]
    rw [hEqL, integral_sub (by simpa using hIntU 0) (by simpa using hIntU 1), h1, h2, hEqR,
      integral_sub (by simpa using hIntG 0) (by simpa using hIntG 1)]
    abel
  have hDiv0 : ∀ᵐ x ∂volume.restrict halfSpace, divergenceOf (G x) = 0 := by
    filter_upwards [hDiv] with x hx
    simpa [G, divergenceOf, sub_eq_zero] using hx
  have hG2 : MemLp G 2 (volume.restrict halfSpace) := hG₁.sub hG₂
  have hp2 : MemLp p 2 (volume.restrict halfSpace) := hp₁.sub hp₂
  have hLoc2 (R : ℝ) (hR : 0 < R) : MemLp u 2 (volume.restrict (halfSpace ∩ ball (0 : Cartesian) R)) :=
    (hLoc₁ R hR).sub (hLoc₂ R hR)
  have hFar6 : ∃ r₀ : ℝ, 0 < r₀ ∧ MemLp u 6 (volume.restrict (halfSpace \ ball (0 : Cartesian) r₀)) := by
    obtain ⟨r₁, hr₁, hu₁⟩ := hFar₁
    obtain ⟨r₂, hr₂, hu₂⟩ := hFar₂
    refine ⟨max r₁ r₂, lt_max_iff.mpr (Or.inl hr₁), ?_⟩
    have hSub₁ : halfSpace \ ball (0 : Cartesian) (max r₁ r₂) ⊆ halfSpace \ ball (0 : Cartesian) r₁ :=
      fun x hx => ⟨hx.1, fun hb => hx.2 (ball_subset_ball (le_max_left r₁ r₂) hb)⟩
    have hSub₂ : halfSpace \ ball (0 : Cartesian) (max r₁ r₂) ⊆ halfSpace \ ball (0 : Cartesian) r₂ :=
      fun x hx => ⟨hx.1, fun hb => hx.2 (ball_subset_ball (le_max_right r₁ r₂) hb)⟩
    exact (hu₁.mono_measure (Measure.restrict_mono hSub₁ le_rfl)).sub
      (hu₂.mono_measure (Measure.restrict_mono hSub₂ le_rfl))
  have hMom0 : ∀ ψ : Cartesian → Cartesian, ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ →
      ∫ x in halfSpace, frobeniusPairing (stress η (p x) (G x)) (fderiv ℝ ψ x) = 0 := by
    intro ψ hψ_cd hψ_supp
    have hB2 : MemLp (fderiv ℝ ψ) 2 (volume.restrict halfSpace) :=
      ((hψ_cd.continuous_fderiv (by norm_num)).memLp_of_hasCompactSupport (hψ_supp.fderiv ℝ)).restrict halfSpace
    have hI1 := integrable_frobeniusPairing_halfSpace (memLp_stress_halfSpace (η := η) hp₁ hG₁) hB2
    have hI2 := integrable_frobeniusPairing_halfSpace (memLp_stress_halfSpace (η := η) hp₂ hG₂) hB2
    have hLin : (fun x => frobeniusPairing (stress η (p x) (G x)) (fderiv ℝ ψ x)) =
        fun x => frobeniusPairing (stress η (p₁ x) (G₁ x)) (fderiv ℝ ψ x) -
          frobeniusPairing (stress η (p₂ x) (G₂ x)) (fderiv ℝ ψ x) := by
      ext x
      have hSt : stress η (p x) (G x) = stress η (p₁ x) (G₁ x) - stress η (p₂ x) (G₂ x) := by
        ext v i
        simp only [p, G, stress, strain, add_apply, sub_apply, smul_apply, map_sub,
          ContinuousLinearMap.id_apply, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
        ring
      rw [hSt]
      simp only [frobeniusPairing, sub_apply, inner_sub_left, Finset.sum_sub_distrib]
    rw [hLin, integral_sub hI1 hI2, hMom ψ hψ_cd hψ_supp, sub_self]
  have hStrain : ∀ᵐ x ∂volume.restrict halfSpace, strain (G x) = 0 :=
    halfSpace_strain_zero_of_homog hη hWD hDiv0 hMom0 hG2 hp2 hLoc2 hFar6
  have hu0 : ∀ᵐ x ∂volume.restrict halfSpace, u x = 0 :=
    rigid_of_weakDerivative_strain_zero hWD hStrain hG2 hLoc2 hFar6
  have hG0 : ∀ᵐ x ∂volume.restrict halfSpace, G x = 0 :=
    weakDerivative_zero_eq_zero hWD hu0 hG2
  have hMom_p : ∀ ψ : Cartesian → Cartesian, ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ →
      ∫ x in halfSpace, frobeniusPairing (stress η (p x) 0) (fderiv ℝ ψ x) = 0 := by
    intro ψ hψ_cd hψ_supp
    have hEq : (fun x => frobeniusPairing (stress η (p x) 0) (fderiv ℝ ψ x)) =ᵐ[volume.restrict halfSpace]
        fun x => frobeniusPairing (stress η (p x) (G x)) (fderiv ℝ ψ x) := by
      filter_upwards [hG0] with x hx
      rw [hx]
    rw [integral_congr_ae hEq]
    exact hMom0 ψ hψ_cd hψ_supp
  have hp0 : ∀ᵐ x ∂volume.restrict halfSpace, p x = 0 :=
    pressure_eq_zero_of_weak hη hMom_p hp2
  exact ⟨hu0.mono fun _ h => sub_eq_zero.mp h, hG0.mono fun _ h => sub_eq_zero.mp h,
    hp0.mono fun _ h => sub_eq_zero.mp h⟩

/-- Pointwise agreement on `halfSpace` for continuous functions agreeing a.e. on `halfSpace`. -/
lemma eqOn_halfSpace_of_ae_eq_continuousOn {F : Type*} [TopologicalSpace F] [T2Space F]
    {f g : Cartesian → F} (hf : ContinuousOn f halfSpace) (hg : ContinuousOn g halfSpace)
    (hae : ∀ᵐ x ∂volume.restrict halfSpace, f x = g x) :
    ∀ x ∈ halfSpace, f x = g x := by
  intro x hx
  by_contra hne
  let U : Set Cartesian := halfSpace ∩ {y | f y ≠ g y}
  have hOpenU : IsOpen U := (hf.prodMk hg).isOpen_inter_preimage isOpen_halfSpace isClosed_diagonal.isOpen_compl
  have hPos : 0 < (volume.restrict halfSpace) U := by
    rw [Measure.restrict_apply hOpenU.measurableSet, inter_eq_self_of_subset_left inter_subset_left]
    exact hOpenU.measure_pos volume ⟨x, hx, hne⟩
  have hZero : (volume.restrict halfSpace) U = 0 :=
    measure_mono_null (fun _ hy => hy.2) (ae_iff.mp hae)
  exact hPos.ne' hZero

/-- Pointwise uniqueness on `halfSpace` for continuous finite-energy solutions. -/
theorem halfSpace_energy_uniqueness_continuous {η : ℝ} (hη : 0 < η)
    {u₁ u₂ : Cartesian → Cartesian} {p₁ p₂ : Cartesian → ℝ}
    (hu₁_cont : ContinuousOn u₁ halfSpace) (hu₂_cont : ContinuousOn u₂ halfSpace)
    (hp₁_cont : ContinuousOn p₁ halfSpace) (hp₂_cont : ContinuousOn p₂ halfSpace)
    {G₁ G₂ : Cartesian → Tensor}
    (hWD₁ : WeakDerivative volume halfSpace u₁ G₁)
    (hWD₂ : WeakDerivative volume halfSpace u₂ G₂)
    (hDiv : ∀ᵐ x ∂volume.restrict halfSpace, divergenceOf (G₁ x) = divergenceOf (G₂ x))
    (hMom : ∀ ψ : Cartesian → Cartesian, ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ →
      ∫ x in halfSpace, frobeniusPairing (stress η (p₁ x) (G₁ x)) (fderiv ℝ ψ x) =
        ∫ x in halfSpace, frobeniusPairing (stress η (p₂ x) (G₂ x)) (fderiv ℝ ψ x))
    (hG₁ : MemLp G₁ 2 (volume.restrict halfSpace)) (hG₂ : MemLp G₂ 2 (volume.restrict halfSpace))
    (hp₁ : MemLp p₁ 2 (volume.restrict halfSpace)) (hp₂ : MemLp p₂ 2 (volume.restrict halfSpace))
    (hLoc₁ : ∀ R : ℝ, 0 < R → MemLp u₁ 2 (volume.restrict (halfSpace ∩ ball (0 : Cartesian) R)))
    (hLoc₂ : ∀ R : ℝ, 0 < R → MemLp u₂ 2 (volume.restrict (halfSpace ∩ ball (0 : Cartesian) R)))
    (hFar₁ : ∃ r₁ : ℝ, 0 < r₁ ∧ MemLp u₁ 6 (volume.restrict (halfSpace \ ball (0 : Cartesian) r₁)))
    (hFar₂ : ∃ r₂ : ℝ, 0 < r₂ ∧ MemLp u₂ 6 (volume.restrict (halfSpace \ ball (0 : Cartesian) r₂))) :
    (∀ x ∈ halfSpace, u₁ x = u₂ x) ∧ (∀ x ∈ halfSpace, p₁ x = p₂ x) := by
  obtain ⟨hu_ae, _, hp_ae⟩ :=
    halfSpace_energy_uniqueness hη hWD₁ hWD₂ hDiv hMom hG₁ hG₂ hp₁ hp₂ hLoc₁ hLoc₂ hFar₁ hFar₂
  exact ⟨eqOn_halfSpace_of_ae_eq_continuousOn hu₁_cont hu₂_cont hu_ae,
    eqOn_halfSpace_of_ae_eq_continuousOn hp₁_cont hp₂_cont hp_ae⟩

end EnergyUniqueness

/-! ## Section 2: Arzelà–Ascoli compactness on `closedHalfSpace` -/

section ArzelaAscoliClosedHalfSpace

/-- Arzelà–Ascoli subsequence extraction on a compact set `K ⊆ Cartesian`. -/
lemma subseq_uniform_on_compact {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [FiniteDimensional ℝ G] {K : Set Cartesian} (hK : IsCompact K)
    {f : ℕ → Cartesian → G} (hCont : ∀ n, ContinuousOn (f n) K)
    {M H α : ℝ} (_hM : 0 ≤ M) (hH : 0 ≤ H) (hα : 0 < α)
    (hBd : ∀ n, ∀ x ∈ K, ‖f n x‖ ≤ M)
    (hEqui : ∀ n, ∀ x ∈ K, ∀ y ∈ K, ‖f n x - f n y‖ ≤ H * dist x y ^ α) :
    ∃ (g : Cartesian → G) (φ : ℕ → ℕ),
      StrictMono φ ∧ ContinuousOn g K ∧
      Tendsto (fun r => ⨆ x : K, ‖f (φ r) x.1 - g x.1‖) atTop (𝓝 0) := by
  by_cases hEmpty : K = ∅
  · subst hEmpty
    refine ⟨0, id, strictMono_id, continuousOn_empty _, ?_⟩
    simp only [Real.iSup_of_isEmpty, tendsto_const_nhds]
  · have hK_ne : K.Nonempty := Set.nonempty_iff_ne_empty.mpr hEmpty
    have : CompactSpace K := isCompact_iff_compactSpace.mp hK
    have : Nonempty K := hK_ne.to_subtype
    let F_n (n : ℕ) : K →ᵇ G :=
      BoundedContinuousFunction.mkOfCompact ⟨fun x => f n x.1, (hCont n).domRestrict⟩
    have hA_bd : ∀ g : K →ᵇ G, ∀ x : K, g ∈ Set.range F_n → g x ∈ closedBall (0 : G) M := by
      rintro g x ⟨n, hn⟩
      rw [← hn, mem_closedBall_zero_iff]
      exact hBd n x.1 x.2
    have hA_equi : Equicontinuous (fun g : Set.range F_n => (g.1 : K → G)) := by
      refine UniformEquicontinuous.equicontinuous (Metric.uniformEquicontinuous_iff.mpr ?_)
      intro ε hε
      let δ : ℝ := (ε / (H + 1)) ^ (1 / α)
      have hδ : 0 < δ := Real.rpow_pos_of_pos (div_pos hε (by linarith)) _
      refine ⟨δ, hδ, fun x y hxy ⟨g, hg⟩ => ?_⟩
      obtain ⟨n, rfl⟩ := hg
      change dist (f n x.1) (f n y.1) < ε
      rw [dist_eq_norm]
      have hDist_lt : dist x.1 y.1 < δ := hxy
      have hPow : dist x.1 y.1 ^ α ≤ δ ^ α :=
        Real.rpow_le_rpow dist_nonneg hDist_lt.le hα.le
      have hδPow : δ ^ α = ε / (H + 1) := by
        dsimp [δ]
        rw [← Real.rpow_mul (div_pos hε (by linarith)).le, one_div_mul_cancel hα.ne', Real.rpow_one]
      calc ‖f n x.1 - f n y.1‖ ≤ H * dist x.1 y.1 ^ α := hEqui n x.1 x.2 y.1 y.2
        _ ≤ H * δ ^ α := mul_le_mul_of_nonneg_left hPow hH
        _ = H * (ε / (H + 1)) := by rw [hδPow]
        _ < (H + 1) * (ε / (H + 1)) := mul_lt_mul_of_pos_right (by linarith) (div_pos hε (by linarith))
        _ = ε := mul_div_cancel₀ ε (by linarith)
    have hComp : IsCompact (closure (Set.range F_n)) :=
      BoundedContinuousFunction.arzela_ascoli (closedBall (0 : G) M) (isCompact_closedBall 0 M)
        (Set.range F_n) hA_bd hA_equi
    obtain ⟨g_bc, _, φ, hφ_mono, hφ_lim⟩ :=
      hComp.tendsto_subseq (fun n => subset_closure ⟨n, rfl⟩)
    classical
    let g : Cartesian → G := fun x => if hx : x ∈ K then g_bc ⟨x, hx⟩ else 0
    have hg_cont : ContinuousOn g K := by
      rw [continuousOn_iff_continuous_domRestrict]
      exact g_bc.continuous.congr fun x => by simp [g, x.2]
    refine ⟨g, φ, hφ_mono, hg_cont, ?_⟩
    have hDist_lim : Tendsto (fun r => dist (F_n (φ r)) g_bc) atTop (𝓝 0) :=
      tendsto_iff_dist_tendsto_zero.mp hφ_lim
    refine squeeze_zero (fun r => Real.iSup_nonneg fun _ => norm_nonneg _) (fun r => ?_) hDist_lim
    refine ciSup_le fun x => ?_
    have hEq1 : f (φ r) x.1 - g x.1 = F_n (φ r) x - g_bc x := by
      dsimp only [F_n, g]
      split_ifs with hxK
      · rfl
      · exact absurd x.2 hxK
    rw [hEq1, ← dist_eq_norm]
    exact BoundedContinuousFunction.dist_coe_le_dist x

private lemma finiteDimensional_multilinear {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] (j : ℕ) :
    FiniteDimensional ℝ (Cartesian [×j]→L[ℝ] F) := by
  induction j with
  | zero => exact (continuousMultilinearCurryFin0 ℝ Cartesian F).symm.toLinearEquiv.finiteDimensional
  | succ j ih =>
    have : FiniteDimensional ℝ (Cartesian [×j]→L[ℝ] F) := ih
    exact (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j + 1) => Cartesian) F).symm.toLinearEquiv.finiteDimensional

/-- Simultaneous Arzelà–Ascoli extraction for all derivative orders `j ≤ t` on a compact set `K`. -/
private lemma subseq_uniform_fin_jets {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] (m : ℕ) {K : Set Cartesian} (hK : IsCompact K)
    (f : (j : ℕ) → ℕ → Cartesian → ContinuousMultilinearMap ℝ (fun _ : Fin j => Cartesian) F)
    (hCont : ∀ j ≤ m, ∀ n, ContinuousOn (f j n) K)
    {M H α : ℝ} (hM : 0 ≤ M) (hH : 0 ≤ H) (hα : 0 < α)
    (hBd : ∀ j ≤ m, ∀ n, ∀ x ∈ K, ‖f j n x‖ ≤ M)
    (hEqui : ∀ j ≤ m, ∀ n, ∀ x ∈ K, ∀ y ∈ K, ‖f j n x - f j n y‖ ≤ H * dist x y ^ α) :
    ∀ t ≤ m, ∃ (φ : ℕ → ℕ)
      (J : (j : ℕ) → Cartesian → ContinuousMultilinearMap ℝ (fun _ : Fin j => Cartesian) F),
      StrictMono φ ∧
      (∀ j ≤ t, ContinuousOn (J j) K) ∧
      (∀ j ≤ t, Tendsto (fun r => ⨆ x : K, ‖f j (φ r) x.1 - J j x.1‖) atTop (𝓝 0)) := by
  intro t
  induction t with
  | zero =>
    intro hm
    have := finiteDimensional_multilinear (F := F) 0
    obtain ⟨g, φ, hφ_mono, hg_cont, hg_lim⟩ :=
      subseq_uniform_on_compact hK (hCont 0 hm) hM hH hα (hBd 0 hm) (hEqui 0 hm)
    let J : (j : ℕ) → Cartesian → ContinuousMultilinearMap ℝ (fun _ : Fin j => Cartesian) F :=
      fun j => if hj : j = 0 then hj ▸ g else 0
    refine ⟨φ, J, hφ_mono, fun j hj => ?_, fun j hj => ?_⟩
    · obtain rfl : j = 0 := Nat.le_zero.mp hj
      simpa [J] using hg_cont
    · obtain rfl : j = 0 := Nat.le_zero.mp hj
      simpa [J] using hg_lim
  | succ t ih =>
    intro htm
    have ht_le : t ≤ m := Nat.le_of_succ_le htm
    obtain ⟨φ₁, J₁, hφ₁_mono, hJ₁_cont, hJ₁_lim⟩ := ih ht_le
    have := finiteDimensional_multilinear (F := F) (t + 1)
    obtain ⟨g, ψ, hψ_mono, hg_cont, hg_lim⟩ :=
      subseq_uniform_on_compact hK (fun r => hCont (t + 1) htm (φ₁ r)) hM hH hα
        (fun r => hBd (t + 1) htm (φ₁ r)) (fun r => hEqui (t + 1) htm (φ₁ r))
    let J : (j : ℕ) → Cartesian → ContinuousMultilinearMap ℝ (fun _ : Fin j => Cartesian) F :=
      fun j => if hj : j = t + 1 then hj ▸ g else J₁ j
    refine ⟨φ₁ ∘ ψ, J, hφ₁_mono.comp hψ_mono, fun j hj => ?_, fun j hj => ?_⟩
    · by_cases heq : j = t + 1
      · subst heq; simpa [J] using hg_cont
      · have hj_t : j ≤ t := Nat.lt_succ_iff.mp (lt_of_le_of_ne hj heq)
        simpa [J, heq] using hJ₁_cont j hj_t
    · by_cases heq : j = t + 1
      · subst heq; simpa [J] using hg_lim
      · have hj_t : j ≤ t := Nat.lt_succ_iff.mp (lt_of_le_of_ne hj heq)
        have hT := (hJ₁_lim j hj_t).comp hψ_mono.tendsto_atTop
        dsimp only [J]
        split_ifs
        exact hT

/-- Diagonal subsequence extraction for tail-stable properties `P N φ`. -/
private lemma exists_diag_subseq {P : ℕ → (ℕ → ℕ) → Prop}
    (hStep : ∀ N (φ₀ : ℕ → ℕ), StrictMono φ₀ → ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ P N (φ₀ ∘ ψ))
    (hShift : ∀ N (φ ψ : ℕ → ℕ) (shift : ℕ) (τ : ℕ → ℕ),
      P N ψ → (∀ r, r ≤ τ r) → StrictMono τ → (∀ r, φ (shift + r) = ψ (τ r)) → P N φ) :
    ∃ diag : ℕ → ℕ, StrictMono diag ∧ ∀ N, P N diag := by
  let stepFn : ∀ N (s : { φ : ℕ → ℕ // StrictMono φ }), { ψ : ℕ → ℕ // StrictMono ψ ∧ P N (s.1 ∘ ψ) } :=
    fun N s =>
      let h := hStep N s.1 s.2
      ⟨h.choose, h.choose_spec.1, h.choose_spec.2⟩
  let seq : ℕ → { φ : ℕ → ℕ // StrictMono φ } :=
    Nat.rec ⟨id, strictMono_id⟩ fun N prev =>
      let s := stepFn N prev
      ⟨prev.1 ∘ s.1, prev.2.comp s.2.1⟩
  have hP_seq (N : ℕ) : P N (seq (N + 1)).1 := (stepFn N (seq N)).2.2
  let diag : ℕ → ℕ := fun n => (seq n).1 n
  have hMono_diag : StrictMono diag := by
    refine strictMono_nat_of_lt_succ fun n => ?_
    change (seq n).1 n < (seq (n + 1)).1 (n + 1)
    let ψ_n := (stepFn n (seq n)).1
    have hψ_mono : StrictMono ψ_n := (stepFn n (seq n)).2.1
    have hψ_ge : n + 1 ≤ ψ_n (n + 1) := hψ_mono.id_le (n + 1)
    have hLt : n < ψ_n (n + 1) := lt_of_lt_of_le (Nat.lt_succ_self n) hψ_ge
    change (seq n).1 n < ((seq n).1 ∘ ψ_n) (n + 1)
    exact (seq n).2 hLt
  have hSub (a b : ℕ) (hab : a ≤ b) :
      ∃ τ : ℕ → ℕ, StrictMono τ ∧ (seq b).1 = (seq a).1 ∘ τ := by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
    induction d with
    | zero => exact ⟨id, strictMono_id, rfl⟩
    | succ d ih =>
      obtain ⟨τ, hτ_mono, hτ_eq⟩ := ih (Nat.le_add_right a d)
      let ψ_d := (stepFn (a + d) (seq (a + d))).1
      have hψ_mono := (stepFn (a + d) (seq (a + d))).2.1
      refine ⟨τ ∘ ψ_d, hτ_mono.comp hψ_mono, ?_⟩
      change (seq (a + d)).1 ∘ ψ_d = (seq a).1 ∘ (τ ∘ ψ_d)
      rw [hτ_eq]
      rfl
  refine ⟨diag, hMono_diag, fun N => ?_⟩
  let τ : ℕ → ℕ := fun r =>
    Classical.choose (hSub (N + 1) (N + 1 + r) (Nat.le_add_right _ _)) (N + 1 + r)
  have hτ_eq (r : ℕ) : diag (N + 1 + r) = (seq (N + 1)).1 (τ r) :=
    congrFun (Classical.choose_spec (hSub (N + 1) (N + 1 + r) (Nat.le_add_right _ _))).2 (N + 1 + r)
  have hτ_ge (r : ℕ) : r ≤ τ r := by
    have hMono := (Classical.choose_spec (hSub (N + 1) (N + 1 + r) (Nat.le_add_right _ _))).1
    exact le_trans (Nat.le_add_left r (N + 1)) (hMono.id_le (N + 1 + r))
  have hτ_mono : StrictMono τ := by
    refine strictMono_nat_of_lt_succ fun r => ?_
    have hLt : diag (N + 1 + r) < diag (N + 1 + (r + 1)) := hMono_diag (Nat.lt_succ_self _)
    rw [hτ_eq r, hτ_eq (r + 1)] at hLt
    exact (seq (N + 1)).2.lt_iff_lt.mp hLt
  exact hShift N diag (seq (N + 1)).1 (N + 1) τ (hP_seq N) hτ_ge hτ_mono hτ_eq

/-- Pass `HasFDerivAt` through uniform limits on a closed ball inside an open set. -/
private lemma hasFDerivAt_of_uniform_limit_ball {G₁ : Type*}
    [NormedAddCommGroup G₁] [NormedSpace ℝ G₁] [CompleteSpace G₁]
    {x : Cartesian} {r : ℝ} (hr : 0 < r)
    {f_n : ℕ → Cartesian → G₁} {f : Cartesian → G₁}
    {df_n : ℕ → Cartesian → (Cartesian →L[ℝ] G₁)} {df : Cartesian → (Cartesian →L[ℝ] G₁)}
    (hDiff : ∀ n, ∀ y ∈ closedBall x r, HasFDerivAt (f_n n) (df_n n y) y)
    (hCont_df_n : ∀ n, ContinuousOn (df_n n) (closedBall x r))
    (hCont_df : ContinuousOn df (closedBall x r))
    (hf_pt : ∀ y ∈ closedBall x r, Tendsto (fun n => f_n n y) atTop (𝓝 (f y)))
    (hdf_unif : Tendsto (fun n => ⨆ y : closedBall x r, ‖df_n n y.1 - df y.1‖) atTop (𝓝 0)) :
    HasFDerivAt f (df x) x := by
  have hFTC (h : Cartesian) (hh : h ∈ closedBall (0 : Cartesian) r) :
      f (x + h) - f x = ∫ t in (0 : ℝ)..1, (df (x + t • h)) h := by
    have hLine (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : x + t • h ∈ closedBall x r := by
      rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.1]
      exact (mul_le_of_le_one_left (norm_nonneg h) ht.2).trans (mem_closedBall_zero_iff.mp hh)
    have hEq_n (n : ℕ) : f_n n (x + h) - f_n n x = ∫ t in (0 : ℝ)..1, (df_n n (x + t • h)) h := by
      have hDeriv : ∀ t ∈ uIcc (0 : ℝ) 1,
          HasDerivAt (fun τ : ℝ => f_n n (x + τ • h)) ((df_n n (x + t • h)) h) t := by
        intro t ht
        rw [uIcc_of_le zero_le_one] at ht
        have h1 : HasDerivAt (fun τ : ℝ => x + τ • h) h t := by
          simpa using ((hasDerivAt_id t).smul_const h).const_add x
        exact (hDiff n _ (hLine t ht)).comp_hasDerivAt t h1
      have hCont_t : ContinuousOn (fun τ : ℝ => (df_n n (x + τ • h)) h) (uIcc 0 1) := by
        rw [uIcc_of_le zero_le_one]
        exact (ContinuousLinearMap.apply ℝ G₁ h).continuous.comp_continuousOn
          ((hCont_df_n n).comp ((continuous_const.add (continuous_id.smul continuous_const)).continuousOn)
            (fun t ht => hLine t ht))
      have hI := (intervalIntegral.integral_eq_sub_of_hasDerivAt hDeriv hCont_t.intervalIntegrable).symm
      simp only [one_smul, zero_smul, add_zero] at hI
      exact hI
    have hLhs_lim : Tendsto (fun n => f_n n (x + h) - f_n n x) atTop (𝓝 (f (x + h) - f x)) :=
      (hf_pt (x + h) (by simpa using hLine 1 ⟨zero_le_one, le_rfl⟩)).sub
        (hf_pt x (mem_closedBall_self hr.le))
    have hCont_lim : ContinuousOn (fun τ : ℝ => (df (x + τ • h)) h) (uIcc 0 1) := by
      rw [uIcc_of_le zero_le_one]
      exact (ContinuousLinearMap.apply ℝ G₁ h).continuous.comp_continuousOn
        (hCont_df.comp ((continuous_const.add (continuous_id.smul continuous_const)).continuousOn)
          (fun t ht => hLine t ht))
    have hRhs_lim : Tendsto (fun n => ∫ t in (0 : ℝ)..1, (df_n n (x + t • h)) h) atTop
        (𝓝 (∫ t in (0 : ℝ)..1, (df (x + t • h)) h)) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      have hBd (n : ℕ) : ‖(∫ t in (0 : ℝ)..1, (df_n n (x + t • h)) h) -
          ∫ t in (0 : ℝ)..1, (df (x + t • h)) h‖ ≤
          (⨆ y : closedBall x r, ‖df_n n y.1 - df y.1‖) * ‖h‖ := by
        have hInt_n : IntervalIntegrable (fun t => (df_n n (x + t • h)) h) volume 0 1 := by
          have hCn : ContinuousOn (fun τ : ℝ => (df_n n (x + τ • h)) h) (uIcc 0 1) := by
            rw [uIcc_of_le zero_le_one]
            exact (ContinuousLinearMap.apply ℝ G₁ h).continuous.comp_continuousOn
              ((hCont_df_n n).comp ((continuous_const.add (continuous_id.smul continuous_const)).continuousOn)
                (fun t ht => hLine t ht))
          exact hCn.intervalIntegrable
        have hInt_l : IntervalIntegrable (fun t => (df (x + t • h)) h) volume 0 1 :=
          hCont_lim.intervalIntegrable
        rw [← intervalIntegral.integral_sub hInt_n hInt_l]
        calc ‖∫ t in (0 : ℝ)..1, (df_n n (x + t • h)) h - (df (x + t • h)) h‖
            ≤ ((⨆ y : closedBall x r, ‖df_n n y.1 - df y.1‖) * ‖h‖) * |(1 : ℝ) - 0| := by
              refine intervalIntegral.norm_integral_le_of_norm_le_const (fun t ht => ?_)
              rw [uIoc_of_le zero_le_one] at ht
              have hMem := hLine t ⟨ht.1.le, ht.2⟩
              have hLe : ‖df_n n (x + t • h) - df (x + t • h)‖ ≤
                  ⨆ y : closedBall x r, ‖df_n n y.1 - df y.1‖ := by
                refine le_ciSup (f := fun y : closedBall x r => ‖df_n n y.1 - df y.1‖) ?_ ⟨_, hMem⟩
                have hComp : IsCompact (closedBall x r) := isCompact_closedBall x r
                have : CompactSpace (closedBall x r) := isCompact_iff_compactSpace.mp hComp
                have hC_sub : Continuous (fun y : closedBall x r => ‖df_n n y.1 - df y.1‖) :=
                  continuous_norm.comp ((hCont_df_n n).sub hCont_df).domRestrict
                exact (isCompact_range hC_sub).bddAbove
              change ‖(df_n n (x + t • h) - df (x + t • h)) h‖ ≤ _
              exact ((df_n n (x + t • h) - df (x + t • h)).le_opNorm h).trans
                (mul_le_mul_of_nonneg_right hLe (norm_nonneg h))
          _ = (⨆ y : closedBall x r, ‖df_n n y.1 - df y.1‖) * ‖h‖ := by norm_num
      refine squeeze_zero (fun _ => norm_nonneg _) hBd ?_
      simpa using hdf_unif.mul_const ‖h‖
    refine tendsto_nhds_unique hLhs_lim (hRhs_lim.congr' (Eventually.of_forall fun n => (hEq_n n).symm))
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  rw [Asymptotics.isLittleO_iff]
  intro ε hε
  have hContAt_df : ContinuousWithinAt df (closedBall x r) x := hCont_df x (mem_closedBall_self hr.le)
  have hCont_pt : ContinuousAt df x :=
    hContAt_df.continuousAt (closedBall_mem_nhds x hr)
  obtain ⟨δ₀, hδ₀, hδ_ball⟩ := Metric.continuousAt_iff.mp hCont_pt ε hε
  filter_upwards [Metric.ball_mem_nhds (0 : Cartesian) (lt_min hr hδ₀)] with h hh
  rw [mem_ball_zero_iff] at hh
  have hh_r : h ∈ closedBall (0 : Cartesian) r := mem_closedBall_zero_iff.mpr (hh.le.trans (min_le_left _ _))
  rw [hFTC h hh_r]
  have hId_int : ∫ _t in (0 : ℝ)..1, (df x) h = (df x) h := by
    simp [intervalIntegral.integral_const]
  have hCont_lim : ContinuousOn (fun τ : ℝ => (df (x + τ • h)) h) (uIcc 0 1) := by
    rw [uIcc_of_le zero_le_one]
    exact (ContinuousLinearMap.apply ℝ G₁ h).continuous.comp_continuousOn
      (hCont_df.comp ((continuous_const.add (continuous_id.smul continuous_const)).continuousOn)
        (fun t ht => by
          rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.1]
          exact (mul_le_of_le_one_left (norm_nonneg h) ht.2).trans (mem_closedBall_zero_iff.mp hh_r)))
  rw [← hId_int, ← intervalIntegral.integral_sub hCont_lim.intervalIntegrable
    intervalIntegrable_const]
  calc ‖∫ t in (0 : ℝ)..1, (df (x + t • h)) h - (df x) h‖
      ≤ (ε * ‖h‖) * |(1 : ℝ) - 0| := by
        refine intervalIntegral.norm_integral_le_of_norm_le_const fun t ht => ?_
        rw [uIoc_of_le zero_le_one] at ht
        have hDist : dist (x + t • h) x < δ₀ := by
          rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.1.le]
          calc t * ‖h‖ ≤ 1 * ‖h‖ := mul_le_mul_of_nonneg_right ht.2 (norm_nonneg h)
            _ = ‖h‖ := one_mul _
            _ < δ₀ := lt_of_lt_of_le hh (min_le_right _ _)
        have hDf_le : ‖df (x + t • h) - df x‖ ≤ ε := by
          rw [← dist_eq_norm]
          exact (hδ_ball hDist).le
        change ‖(df (x + t • h) - df x) h‖ ≤ ε * ‖h‖
        exact ((df (x + t • h) - df x).le_opNorm h).trans (mul_le_mul_of_nonneg_right hDf_le (norm_nonneg h))
    _ = ε * ‖h‖ := by norm_num

/-- Extract a diagonal subsequence for `ContDiffOn ℝ m (f n) closedHalfSpace` with uniform
bounds on every compact `closedHalfSpace ∩ closedBall 0 R`, yielding a `ContDiffOn ℝ m` limit
on `halfSpace` and continuous limit jets on `closedHalfSpace`. -/
lemma subseq_closedHalfSpace_jets {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] (m : ℕ) {β : ℝ} (hβ₀ : 0 < β) (hβ₁ : β ≤ 1)
    (f : ℕ → Cartesian → F) (hf_cd : ∀ n, ContDiffOn ℝ m (f n) closedHalfSpace)
    (hBounds : ∀ R : ℝ, 0 < R → ∃ M H : ℝ, 0 ≤ M ∧ 0 ≤ H ∧
      (∀ n, ∀ j ≤ m, ∀ x ∈ closedHalfSpace ∩ closedBall (0 : Cartesian) R,
        ‖iteratedFDerivWithin ℝ j (f n) closedHalfSpace x‖ ≤ M) ∧
      (∀ n, ∀ x ∈ closedHalfSpace ∩ closedBall (0 : Cartesian) R,
        ∀ y ∈ closedHalfSpace ∩ closedBall (0 : Cartesian) R,
        ‖iteratedFDerivWithin ℝ m (f n) closedHalfSpace x -
            iteratedFDerivWithin ℝ m (f n) closedHalfSpace y‖ ≤ H * dist x y ^ β)) :
    ∃ (φ : ℕ → ℕ) (g : Cartesian → F)
      (J : (j : ℕ) → Cartesian → ContinuousMultilinearMap ℝ (fun _ : Fin j => Cartesian) F),
      StrictMono φ ∧
      ContDiffOn ℝ m g halfSpace ∧
      (∀ j ≤ m, ContinuousOn (J j) closedHalfSpace) ∧
      (∀ j ≤ m, ∀ x ∈ halfSpace, J j x = iteratedFDerivWithin ℝ j g halfSpace x) ∧
      (∀ x ∈ closedHalfSpace, J 0 x Fin.elim0 = g x) ∧
      (∀ R : ℝ, 0 < R → ∀ j ≤ m,
        Tendsto (fun r => ⨆ x : ↥(closedHalfSpace ∩ closedBall (0 : Cartesian) R),
          ‖iteratedFDerivWithin ℝ j (f (φ r)) closedHalfSpace x.1 - J j x.1‖) atTop (𝓝 0)) := by
  let K_nat (N : ℕ) : Set Cartesian := closedHalfSpace ∩ closedBall (0 : Cartesian) ((N : ℝ) + 1)
  have hK_comp (N : ℕ) : IsCompact (K_nat N) :=
    (isCompact_closedBall (0 : Cartesian) ((N : ℝ) + 1)).inter_left isClosed_closedHalfSpace
  have hK_conv (N : ℕ) : Convex ℝ (K_nat N) :=
    convex_closedHalfSpace.inter (convex_closedBall (0 : Cartesian) ((N : ℝ) + 1))
  let jets (j n : ℕ) (x : Cartesian) := iteratedFDerivWithin ℝ j (f n) closedHalfSpace x
  have hCont_jets (N : ℕ) (j : ℕ) (hj : j ≤ m) (n : ℕ) : ContinuousOn (jets j n) (K_nat N) :=
    ((hf_cd n).continuousOn_iteratedFDerivWithin (by exact_mod_cast hj) uniqueDiffOn_closedHalfSpace).mono
      inter_subset_left
  have hBall_step (N : ℕ) (φ₀ : ℕ → ℕ) (_hφ₀ : StrictMono φ₀) :
      ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
        ∃ J_N : (j : ℕ) → Cartesian → ContinuousMultilinearMap ℝ (fun _ : Fin j => Cartesian) F,
          (∀ j ≤ m, ContinuousOn (J_N j) (K_nat N)) ∧
          (∀ j ≤ m, Tendsto (fun r => ⨆ x : K_nat N,
            ‖jets j (φ₀ (ψ r)) x.1 - J_N j x.1‖) atTop (𝓝 0)) := by
    obtain ⟨M₀, H₀, hM₀, hH₀, hBd₀, hHold₀⟩ := hBounds ((N : ℝ) + 1) (by positivity)
    let H_all := max H₀ (M₀ * (2 * ((N : ℝ) + 1)) ^ (1 - β))
    have hH_nn : 0 ≤ H_all := le_trans hH₀ (le_max_left _ _)
    have hEqui_all (j : ℕ) (hj : j ≤ m) (r : ℕ) (x : Cartesian) (hx : x ∈ K_nat N)
        (y : Cartesian) (hy : y ∈ K_nat N) :
        ‖jets j (φ₀ r) x - jets j (φ₀ r) y‖ ≤ H_all * dist x y ^ β := by
      by_cases hjm : j = m
      · subst hjm
        exact (hHold₀ (φ₀ r) x hx y hy).trans
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg dist_nonneg _))
      · have hj1 : j + 1 ≤ m := lt_of_le_of_ne hj hjm
        have hDiff_j : ∀ z ∈ K_nat N, HasFDerivWithinAt (jets j (φ₀ r))
            ((continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j + 1) => Cartesian) F)
              (jets (j + 1) (φ₀ r) z)) (K_nat N) z := by
          intro z hz
          have hj_lt : (j : WithTop ℕ∞) < m := by exact_mod_cast lt_of_le_of_ne hj hjm
          have hDiff_hs := (hf_cd (φ₀ r)).differentiableOn_iteratedFDerivWithin hj_lt
            uniqueDiffOn_closedHalfSpace
          have hHas_hs := (hDiff_hs z hz.1).hasFDerivWithinAt
          have hEq_f : fderivWithin ℝ (jets j (φ₀ r)) closedHalfSpace z =
              (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j + 1) => Cartesian) F)
                (jets (j + 1) (φ₀ r) z) := by
            have hS := congrFun (iteratedFDerivWithin_succ_eq_comp_left
              (𝕜 := ℝ) (f := f (φ₀ r)) (s := closedHalfSpace) (n := j)) z
            dsimp only [Function.comp_apply] at hS
            have hA := congrArg (continuousMultilinearCurryLeftEquiv ℝ
              (fun _ : Fin (j + 1) => Cartesian) F) hS
            rw [(continuousMultilinearCurryLeftEquiv ℝ
              (fun _ : Fin (j + 1) => Cartesian) F).apply_symm_apply] at hA
            exact hA.symm
          rw [hEq_f] at hHas_hs
          exact hHas_hs.mono inter_subset_left
        have hFderiv_bd : ∀ z ∈ K_nat N,
            ‖(continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j + 1) => Cartesian) F)
              (jets (j + 1) (φ₀ r) z)‖ ≤ M₀ := by
          intro z hz
          rw [LinearIsometryEquiv.norm_map]
          exact hBd₀ (φ₀ r) (j + 1) hj1 z hz
        have hLip : ‖jets j (φ₀ r) x - jets j (φ₀ r) y‖ ≤ M₀ * dist x y := by
          rw [← norm_sub_rev]
          have hN := (hK_conv N).norm_image_sub_le_of_norm_hasFDerivWithin_le
            hDiff_j hFderiv_bd hy hx
          simpa [dist_eq_norm, norm_sub_rev] using hN
        by_cases hxy : dist x y = 0
        · rw [hxy, mul_zero] at hLip
          have hZero : ‖jets j (φ₀ r) x - jets j (φ₀ r) y‖ = 0 :=
            le_antisymm hLip (norm_nonneg _)
          rw [hZero]
          exact mul_nonneg hH_nn (Real.rpow_nonneg dist_nonneg _)
        · have hDist_pos : 0 < dist x y := lt_of_le_of_ne dist_nonneg (Ne.symm hxy)
          have hDist_bd : dist x y ≤ 2 * ((N : ℝ) + 1) := by
            calc dist x y ≤ dist x 0 + dist 0 y := dist_triangle x 0 y
              _ = ‖x‖ + ‖y‖ := by simp [dist_zero_right, dist_zero_left]
              _ ≤ ((N : ℝ) + 1) + ((N : ℝ) + 1) :=
                add_le_add (mem_closedBall_zero_iff.mp hx.2) (mem_closedBall_zero_iff.mp hy.2)
              _ = 2 * ((N : ℝ) + 1) := by ring
          have hRpow : dist x y ≤ (2 * ((N : ℝ) + 1)) ^ (1 - β) * dist x y ^ β := by
            calc dist x y = dist x y ^ (1 - β) * dist x y ^ β := by
                    rw [← Real.rpow_add hDist_pos, sub_add_cancel, Real.rpow_one]
              _ ≤ (2 * ((N : ℝ) + 1)) ^ (1 - β) * dist x y ^ β :=
                    mul_le_mul_of_nonneg_right
                      (Real.rpow_le_rpow dist_nonneg hDist_bd (sub_nonneg.mpr hβ₁))
                      (Real.rpow_nonneg dist_nonneg _)
          calc ‖jets j (φ₀ r) x - jets j (φ₀ r) y‖
              ≤ M₀ * dist x y := hLip
            _ ≤ M₀ * ((2 * ((N : ℝ) + 1)) ^ (1 - β) * dist x y ^ β) :=
                mul_le_mul_of_nonneg_left hRpow hM₀
            _ = (M₀ * (2 * ((N : ℝ) + 1)) ^ (1 - β)) * dist x y ^ β := by ring
            _ ≤ H_all * dist x y ^ β :=
                mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg dist_nonneg _)
    obtain ⟨ψ, J_N, hψ_mono, hCont_N, hLim_N⟩ := subseq_uniform_fin_jets m (hK_comp N) (fun j r => jets j (φ₀ r))
      (fun j hj r => hCont_jets N j hj (φ₀ r)) hM₀ hH_nn hβ₀
      (fun j hj r x hx => hBd₀ (φ₀ r) j hj x hx) hEqui_all m le_rfl
    exact ⟨ψ, hψ_mono, J_N, hCont_N, hLim_N⟩
  let P (N : ℕ) (φ : ℕ → ℕ) : Prop :=
    ∃ J_N : (j : ℕ) → Cartesian → ContinuousMultilinearMap ℝ (fun _ : Fin j => Cartesian) F,
      (∀ j ≤ m, ContinuousOn (J_N j) (K_nat N)) ∧
      (∀ j ≤ m, Tendsto (fun r => ⨆ x : K_nat N, ‖jets j (φ r) x.1 - J_N j x.1‖) atTop (𝓝 0))
  have hStep : ∀ N (φ₀ : ℕ → ℕ), StrictMono φ₀ → ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ P N (φ₀ ∘ ψ) :=
    fun N φ₀ hφ₀ => hBall_step N φ₀ hφ₀
  have hShift : ∀ N (φ ψ : ℕ → ℕ) (shift : ℕ) (τ : ℕ → ℕ),
      P N ψ → (∀ r, r ≤ τ r) → StrictMono τ → (∀ r, φ (shift + r) = ψ (τ r)) → P N φ := by
    intro N φ ψ shift τ ⟨J_N, hCont_J, hLim_J⟩ _hτ_ge hτ_mono hτ_eq
    refine ⟨J_N, hCont_J, fun j hj => ?_⟩
    rw [← tendsto_add_atTop_iff_nat shift]
    have hComp : Tendsto (fun r => ⨆ x : K_nat N, ‖jets j (ψ (τ r)) x.1 - J_N j x.1‖) atTop (𝓝 0) :=
      (hLim_J j hj).comp hτ_mono.tendsto_atTop
    simpa only [add_comm _ shift, hτ_eq] using hComp
  obtain ⟨diag, hDiag_mono, hP_diag⟩ := exists_diag_subseq hStep hShift
  let J_of (N : ℕ) := Classical.choose (hP_diag N)
  have hJ_cont (N : ℕ) : ∀ j ≤ m, ContinuousOn (J_of N j) (K_nat N) :=
    (Classical.choose_spec (hP_diag N)).1
  have hJ_lim (N : ℕ) : ∀ j ≤ m,
      Tendsto (fun r => ⨆ x : K_nat N, ‖jets j (diag r) x.1 - J_of N j x.1‖) atTop (𝓝 0) :=
    (Classical.choose_spec (hP_diag N)).2
  have hJ_agree (N₁ N₂ : ℕ) (j : ℕ) (hj : j ≤ m) (x : Cartesian)
      (hx₁ : x ∈ K_nat N₁) (hx₂ : x ∈ K_nat N₂) : J_of N₁ j x = J_of N₂ j x := by
    have hPt (N : ℕ) (hx : x ∈ K_nat N) :
        Tendsto (fun r => jets j (diag r) x) atTop (𝓝 (J_of N j x)) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero (fun _ => norm_nonneg _) (fun r => ?_) (hJ_lim N j hj)
      refine le_ciSup (f := fun y : K_nat N => ‖jets j (diag r) y.1 - J_of N j y.1‖) ?_ ⟨x, hx⟩
      have : CompactSpace (K_nat N) := isCompact_iff_compactSpace.mp (hK_comp N)
      have hC_sub : Continuous (fun y : K_nat N => ‖jets j (diag r) y.1 - J_of N j y.1‖) :=
        continuous_norm.comp ((hCont_jets N j hj (diag r)).sub (hJ_cont N j hj)).domRestrict
      exact (isCompact_range hC_sub).bddAbove
    exact tendsto_nhds_unique (hPt N₁ hx₁) (hPt N₂ hx₂)
  let J (j : ℕ) (x : Cartesian) := J_of (Nat.ceil ‖x‖) j x
  let g (x : Cartesian) : F := J 0 x Fin.elim0
  have hJ_eq_of_mem (N : ℕ) (j : ℕ) (hj : j ≤ m) (x : Cartesian) (hx : x ∈ K_nat N) :
      J j x = J_of N j x := by
    have hx_ceil : x ∈ K_nat (Nat.ceil ‖x‖) := by
      refine ⟨hx.1, mem_closedBall_zero_iff.mpr ?_⟩
      exact (Nat.le_ceil ‖x‖).trans (le_add_of_nonneg_right zero_le_one)
    exact hJ_agree (Nat.ceil ‖x‖) N j hj x hx_ceil hx
  have hJ_cont_hs (j : ℕ) (hj : j ≤ m) : ContinuousOn (J j) closedHalfSpace := by
    intro x hx
    let N := Nat.ceil ‖x‖ + 1
    have hx_ball : x ∈ closedHalfSpace ∩ ball (0 : Cartesian) ((N : ℝ) + 1) := by
      refine ⟨hx, mem_ball_zero_iff.mpr ?_⟩
      have h1 : ‖x‖ ≤ (Nat.ceil ‖x‖ : ℝ) := Nat.le_ceil ‖x‖
      push_cast [N]
      linarith
    have hSub : closedHalfSpace ∩ ball (0 : Cartesian) ((N : ℝ) + 1) ⊆ K_nat N :=
      fun _ hy => ⟨hy.1, ball_subset_closedBall hy.2⟩
    have hEq : Set.EqOn (J j) (J_of N j) (closedHalfSpace ∩ ball (0 : Cartesian) ((N : ℝ) + 1)) :=
      fun _ hy => hJ_eq_of_mem N j hj _ (hSub hy)
    have hNhds : closedHalfSpace ∩ ball (0 : Cartesian) ((N : ℝ) + 1) ∈ 𝓝[closedHalfSpace] x :=
      inter_mem_nhdsWithin _ (isOpen_ball.mem_nhds hx_ball.2)
    have hC_N : ContinuousWithinAt (J_of N j) closedHalfSpace x := by
      have hC_K : ContinuousWithinAt (J_of N j) (K_nat N) x := hJ_cont N j hj x (hSub hx_ball)
      exact hC_K.mono_of_mem_nhdsWithin (Filter.mem_of_superset hNhds hSub)
    exact hC_N.congr_of_eventuallyEq (Filter.eventuallyEq_of_mem hNhds hEq)
      (hJ_eq_of_mem N j hj x (hSub hx_ball))
  have hUnif_lim (R : ℝ) (hR : 0 < R) (j : ℕ) (hj : j ≤ m) :
      Tendsto (fun r => ⨆ x : ↥(closedHalfSpace ∩ closedBall (0 : Cartesian) R),
        ‖jets j (diag r) x.1 - J j x.1‖) atTop (𝓝 0) := by
    let N := Nat.ceil R
    have hSub_N : closedHalfSpace ∩ closedBall (0 : Cartesian) R ⊆ K_nat N := by
      intro x hx
      refine ⟨hx.1, mem_closedBall_zero_iff.mpr ?_⟩
      exact (mem_closedBall_zero_iff.mp hx.2).trans
        ((Nat.le_ceil R).trans (le_add_of_nonneg_right zero_le_one))
    have hLe_sup (r : ℕ) :
        (⨆ x : ↥(closedHalfSpace ∩ closedBall (0 : Cartesian) R), ‖jets j (diag r) x.1 - J j x.1‖) ≤
          ⨆ x : K_nat N, ‖jets j (diag r) x.1 - J_of N j x.1‖ := by
      by_cases hNe : Nonempty ↥(closedHalfSpace ∩ closedBall (0 : Cartesian) R)
      · refine ciSup_le fun x => ?_
        have hx_N : x.1 ∈ K_nat N := hSub_N x.2
        rw [hJ_eq_of_mem N j hj x.1 hx_N]
        refine le_ciSup (f := fun y : K_nat N => ‖jets j (diag r) y.1 - J_of N j y.1‖) ?_ ⟨x.1, hx_N⟩
        have : CompactSpace (K_nat N) := isCompact_iff_compactSpace.mp (hK_comp N)
        have hC_sub : Continuous (fun y : K_nat N => ‖jets j (diag r) y.1 - J_of N j y.1‖) :=
          continuous_norm.comp ((hCont_jets N j hj (diag r)).sub (hJ_cont N j hj)).domRestrict
        exact (isCompact_range hC_sub).bddAbove
      · rw [not_nonempty_iff] at hNe
        rw [Real.iSup_of_isEmpty]
        exact Real.iSup_nonneg fun _ => norm_nonneg _
    exact squeeze_zero (fun _ => Real.iSup_nonneg fun _ => norm_nonneg _) hLe_sup (hJ_lim N j hj)
  have hHasFDeriv (j : ℕ) (hj : j < m) (x : Cartesian) (hx : x ∈ halfSpace) :
      HasFDerivAt (J j)
        ((continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j + 1) => Cartesian) F)
          (J (j + 1) x)) x := by
    obtain ⟨r, hr, hBall⟩ := Metric.isOpen_iff.mp isOpen_halfSpace x hx
    have hr2 : 0 < r / 2 := half_pos hr
    have hClosedBall : closedBall x (r / 2) ⊆ halfSpace :=
      (closedBall_subset_ball (half_lt_self hr)).trans hBall
    have hClosedBall_hs : closedBall x (r / 2) ⊆ closedHalfSpace :=
      hClosedBall.trans halfSpace_subset_closedHalfSpace
    let R := ‖x‖ + r / 2 + 1
    have hR : 0 < R := by positivity
    have hBall_R : closedBall x (r / 2) ⊆ closedHalfSpace ∩ closedBall (0 : Cartesian) R := by
      intro y hy
      refine ⟨hClosedBall_hs hy, mem_closedBall_zero_iff.mpr ?_⟩
      have hy_dist : ‖y - x‖ ≤ r / 2 := mem_closedBall_iff_norm.mp hy
      have hNorm_y : ‖y‖ ≤ ‖x‖ + r / 2 := by
        calc ‖y‖ = ‖x + (y - x)‖ := by abel_nf
          _ ≤ ‖x‖ + ‖y - x‖ := norm_add_le _ _
          _ ≤ ‖x‖ + r / 2 := add_le_add_right hy_dist ‖x‖
      dsimp [R]; linarith
    let curry := continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j + 1) => Cartesian) F
    have hDiff_n (n : ℕ) (y : Cartesian) (hy : y ∈ closedBall x (r / 2)) :
        HasFDerivAt (jets j (diag n)) (curry (jets (j + 1) (diag n) y)) y := by
      have hj_lt : (j : WithTop ℕ∞) < m := by exact_mod_cast hj
      have hDiff_hs := (hf_cd (diag n)).differentiableOn_iteratedFDerivWithin hj_lt
        uniqueDiffOn_closedHalfSpace
      have hHas := (hDiff_hs y (hClosedBall_hs hy)).hasFDerivWithinAt
      have hEq_f : fderivWithin ℝ (jets j (diag n)) closedHalfSpace y =
          curry (jets (j + 1) (diag n) y) := by
        have hS := congrFun (iteratedFDerivWithin_succ_eq_comp_left
          (𝕜 := ℝ) (f := f (diag n)) (s := closedHalfSpace) (n := j)) y
        dsimp only [Function.comp_apply] at hS
        have hA := congrArg curry hS
        rw [curry.apply_symm_apply] at hA
        exact hA.symm
      rw [hEq_f] at hHas
      exact hHas.hasFDerivAt (Filter.mem_of_superset (isOpen_halfSpace.mem_nhds (hClosedBall hy))
        halfSpace_subset_closedHalfSpace)
    have hCont_df_n (n : ℕ) :
        ContinuousOn (fun y => curry (jets (j + 1) (diag n) y)) (closedBall x (r / 2)) :=
      curry.continuous.comp_continuousOn
        (((hf_cd (diag n)).continuousOn_iteratedFDerivWithin
          (by exact_mod_cast hj) uniqueDiffOn_closedHalfSpace).mono hClosedBall_hs)
    have hCont_df : ContinuousOn (fun y => curry (J (j + 1) y)) (closedBall x (r / 2)) :=
      curry.continuous.comp_continuousOn ((hJ_cont_hs (j + 1) hj).mono hClosedBall_hs)
    have hf_pt (y : Cartesian) (hy : y ∈ closedBall x (r / 2)) :
        Tendsto (fun n => jets j (diag n) y) atTop (𝓝 (J j y)) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) (hUnif_lim R hR j hj.le)
      refine le_ciSup (f := fun z : ↥(closedHalfSpace ∩ closedBall (0 : Cartesian) R) =>
        ‖jets j (diag n) z.1 - J j z.1‖) ?_ ⟨y, hBall_R hy⟩
      have hComp : IsCompact (closedHalfSpace ∩ closedBall (0 : Cartesian) R) :=
        (isCompact_closedBall (0 : Cartesian) R).inter_left isClosed_closedHalfSpace
      have : CompactSpace ↥(closedHalfSpace ∩ closedBall (0 : Cartesian) R) :=
        isCompact_iff_compactSpace.mp hComp
      have hC_sub : Continuous (fun z : ↥(closedHalfSpace ∩ closedBall (0 : Cartesian) R) =>
          ‖jets j (diag n) z.1 - J j z.1‖) :=
        continuous_norm.comp ((((hf_cd (diag n)).continuousOn_iteratedFDerivWithin
          (by exact_mod_cast hj.le) uniqueDiffOn_closedHalfSpace).mono inter_subset_left).sub
          ((hJ_cont_hs j hj.le).mono inter_subset_left)).domRestrict
      exact (isCompact_range hC_sub).bddAbove
    have hdf_unif : Tendsto (fun n => ⨆ y : closedBall x (r / 2),
        ‖curry (jets (j + 1) (diag n) y.1) - curry (J (j + 1) y.1)‖) atTop (𝓝 0) := by
      have : Nonempty (closedBall x (r / 2)) := ⟨⟨x, mem_closedBall_self hr2.le⟩⟩
      refine squeeze_zero (fun n => Real.iSup_nonneg fun y =>
          norm_nonneg (curry (jets (j + 1) (diag n) y.1) - curry (J (j + 1) y.1)))
        (fun n => ?_) (hUnif_lim R hR (j + 1) hj)
      refine ciSup_le fun y => ?_
      rw [← curry.map_sub, LinearIsometryEquiv.norm_map]
      refine le_ciSup (f := fun z : ↥(closedHalfSpace ∩ closedBall (0 : Cartesian) R) =>
        ‖jets (j + 1) (diag n) z.1 - J (j + 1) z.1‖) ?_ ⟨y.1, hBall_R y.2⟩
      have hComp : IsCompact (closedHalfSpace ∩ closedBall (0 : Cartesian) R) :=
        (isCompact_closedBall (0 : Cartesian) R).inter_left isClosed_closedHalfSpace
      have : CompactSpace ↥(closedHalfSpace ∩ closedBall (0 : Cartesian) R) :=
        isCompact_iff_compactSpace.mp hComp
      have hC_sub : Continuous (fun z : ↥(closedHalfSpace ∩ closedBall (0 : Cartesian) R) =>
          ‖jets (j + 1) (diag n) z.1 - J (j + 1) z.1‖) :=
        continuous_norm.comp ((((hf_cd (diag n)).continuousOn_iteratedFDerivWithin
          (by exact_mod_cast hj) uniqueDiffOn_closedHalfSpace).mono inter_subset_left).sub
          ((hJ_cont_hs (j + 1) hj).mono inter_subset_left)).domRestrict
      exact (isCompact_range hC_sub).bddAbove
    have := finiteDimensional_multilinear (F := F) j
    exact hasFDerivAt_of_uniform_limit_ball hr2 hDiff_n hCont_df_n hCont_df hf_pt hdf_unif
  have hIter_eq (j : ℕ) (hj : j ≤ m) :
      ∀ x ∈ halfSpace, J j x = iteratedFDerivWithin ℝ j g halfSpace x := by
    induction j with
    | zero =>
      intro x _
      ext v
      have hv : v = Fin.elim0 := Subsingleton.elim v Fin.elim0
      subst hv
      simp [g, iteratedFDerivWithin_zero_apply]
    | succ j ih =>
      intro x hx
      have hj_lt : j < m := hj
      have hj_le : j ≤ m := hj_lt.le
      have hEq_hs : Set.EqOn (J j) (iteratedFDerivWithin ℝ j g halfSpace) halfSpace :=
        fun y hy => ih hj_le y hy
      have hFderiv_eq : fderivWithin ℝ (iteratedFDerivWithin ℝ j g halfSpace) halfSpace x =
          fderivWithin ℝ (J j) halfSpace x :=
        (fderivWithin_congr' hEq_hs hx).symm
      have hFderiv_J : fderivWithin ℝ (J j) halfSpace x =
          (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j + 1) => Cartesian) F)
            (J (j + 1) x) := by
        rw [fderivWithin_of_isOpen isOpen_halfSpace hx]
        exact (hHasFDeriv j hj_lt x hx).fderiv
      have hS := congrFun (iteratedFDerivWithin_succ_eq_comp_left
        (𝕜 := ℝ) (f := g) (s := halfSpace) (n := j)) x
      dsimp only [Function.comp_apply] at hS
      rw [hFderiv_eq, hFderiv_J] at hS
      have hA := congrArg (continuousMultilinearCurryLeftEquiv ℝ
        (fun _ : Fin (j + 1) => Cartesian) F) hS
      rw [(continuousMultilinearCurryLeftEquiv ℝ
        (fun _ : Fin (j + 1) => Cartesian) F).apply_symm_apply] at hA
      exact ((continuousMultilinearCurryLeftEquiv ℝ
        (fun _ : Fin (j + 1) => Cartesian) F).injective hA.symm)
  have hJ_cd : ∀ d ≤ m, ∀ j, j + d ≤ m → ∀ x ∈ halfSpace, ContDiffAt ℝ d (J j) x := by
    intro d
    induction d with
    | zero =>
      intro _ j hj x hx
      rw [Nat.add_zero] at hj
      rw [Nat.cast_zero, contDiffAt_zero]
      exact ⟨halfSpace, isOpen_halfSpace.mem_nhds hx, (hJ_cont_hs j hj).mono halfSpace_subset_closedHalfSpace⟩
    | succ d ih =>
      intro hd_le j hjd x hx
      change ContDiffAt ℝ ((d : WithTop ℕ∞) + 1) (J j) x
      rw [contDiffAt_succ_iff_hasFDerivAt]
      let curry := continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j + 1) => Cartesian) F
      refine ⟨fun y => curry (J (j + 1) y), ?_, ?_⟩
      · exact ⟨halfSpace, isOpen_halfSpace.mem_nhds hx, fun y hy => hHasFDeriv j (by omega) y hy⟩
      · have hCD_next : ContDiffAt ℝ d (J (j + 1)) x := ih (Nat.le_of_succ_le hd_le) (j + 1) (by omega) x hx
        have hB_curry : IsBoundedLinearMap ℝ (fun u : Cartesian [×j + 1]→L[ℝ] F => curry u) :=
          { map_add := curry.map_add
            map_smul := curry.map_smul
            bound := ⟨1, zero_lt_one, fun u => by rw [one_mul, LinearIsometryEquiv.norm_map]⟩ }
        exact hB_curry.contDiff.contDiffAt.comp x hCD_next
  have hg_cd : ContDiffOn ℝ m g halfSpace := by
    rw [isOpen_halfSpace.contDiffOn_iff]
    intro x hx
    have hCD0 : ContDiffAt ℝ m (J 0) x := hJ_cd m le_rfl 0 (by omega) x hx
    let e0 := continuousMultilinearCurryFin0 ℝ Cartesian F
    have hg_eq : g = fun y => e0 (J 0 y) := by
      ext y
      exact congrArg (J 0 y) (Subsingleton.elim Fin.elim0 0)
    rw [hg_eq]
    have hB_e0 : IsBoundedLinearMap ℝ (fun u : Cartesian [×0]→L[ℝ] F => e0 u) :=
      { map_add := e0.map_add
        map_smul := e0.map_smul
        bound := ⟨1, zero_lt_one, fun u => by rw [one_mul, LinearIsometryEquiv.norm_map]⟩ }
    exact hB_e0.contDiff.contDiffAt.comp x hCD0
  exact ⟨diag, g, J, hDiag_mono, hg_cd, hJ_cont_hs, hIter_eq, fun _ _ => rfl, hUnif_lim⟩

end ArzelaAscoliClosedHalfSpace

/-! ## Section 3: Compactly supported data, Hestenes/mollified approximants, and half-space pairs -/

section ApproxPairs

private lemma holderData_of_contDiff_global {E F : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {k : ℕ} {β B : ℝ} (_hβ₀ : 0 ≤ β) (hB : 0 ≤ B)
    {f : E → F} (hf_cd : ContDiff ℝ k f)
    (hM : ∀ j ≤ k, ∀ x : E, ‖iteratedFDeriv ℝ j f x‖ ≤ B)
    (hH : ∀ x y : E, ‖iteratedFDeriv ℝ k f x - iteratedFDeriv ℝ k f y‖ ≤ B * dist x y ^ β)
    {U : Set E} (hU : IsOpen U) :
    HolderData U f k β (((k : ℝ) + 2) * B) := by
  let J : ClosedPatchJets U f k :=
    { isOpen := hU
      contDiffOn := hf_cd.contDiffOn
      jet := fun j => iteratedFDeriv ℝ j f
      agree := fun j _ _ hx => (iteratedFDerivWithin_of_isOpen j hU hx).symm
      continuous := fun j hj => (hf_cd.continuous_iteratedFDeriv (by exact_mod_cast hj)).continuousOn }
  refine ⟨J, fun _ => B, B, ?_, ?_⟩
  · refine ⟨fun _ _ => hB, hB, fun j hj x _ => hM j hj x, fun x _ y _ _ => hH x y⟩
  · rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
    linarith

private lemma holderData_fderiv_of_open {E F : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U : Set E} {f : E → F} {k : ℕ} {β B : ℝ} (h : HolderData U f (k + 1) β B) :
    HolderData U (fderiv ℝ f) k β B := by
  rcases h with ⟨J, M, H, hB, hSum⟩
  let J' : ClosedPatchJets U (fderiv ℝ f) k :=
    J.derivative.transfer fun _ hx => fderivWithin_of_isOpen J.isOpen hx
  have hBd' := hB.derivative
  refine ⟨J', fun j => M (j + 1), H,
    ⟨hBd'.M_nonneg, hBd'.H_nonneg, hBd'.jet_le, hBd'.increment_le⟩, ?_⟩
  · have hSum_le : (∑ j ∈ Finset.range (k + 1), M (j + 1)) + H ≤
        (∑ j ∈ Finset.range (k + 2), M j) + H := by
      rw [Finset.sum_range_succ' M (k + 1)]
      linarith [hB.M_nonneg 0 (Nat.zero_le _)]
    exact hSum_le.trans hSum

private lemma holderData_sub_of_open {E F : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U : Set E} {f g : E → F} {k : ℕ} {β Bf Bg : ℝ}
    (hf : HolderData U f k β Bf) (hg : HolderData U g k β Bg) :
    HolderData U (fun x => f x - g x) k β (Bf + Bg) := by
  rcases hf with ⟨Jf, Mf, Hf, hBf, hSf⟩
  rcases hg with ⟨Jg, Mg, Hg, hBg, hSg⟩
  let negId : F →L[ℝ] F := -ContinuousLinearMap.id ℝ F
  have hNegId_norm : ‖negId‖ ≤ 1 := by
    rw [norm_neg]
    exact ContinuousLinearMap.norm_id_le
  have hBg' : HolderBudget (closedPatchJetsCompCLM negId Jg) β Bg := by
    refine holderBudget_mono (holderBudget_closedPatchJetsCompCLM negId ⟨Mg, Hg, hBg, hSg⟩) ?_
    calc ‖negId‖ * Bg ≤ 1 * Bg := mul_le_mul_of_nonneg_right hNegId_norm (holderBudget_nonneg ⟨Mg, Hg, hBg, hSg⟩)
      _ = Bg := one_mul Bg
  obtain ⟨M_add, H_add, hB_add, hS_add⟩ := holderBudget_closedPatchJetsAdd ⟨Mf, Hf, hBf, hSf⟩ hBg'
  have hEq : Set.EqOn (fun x => f x + negId (g x)) (fun x => f x - g x) U := fun x _ => by
    simp [negId, sub_eq_add_neg]
  exact ⟨(closedPatchJetsAdd Jf (closedPatchJetsCompCLM negId Jg)).transfer hEq, M_add, H_add,
    ⟨hB_add.M_nonneg, hB_add.H_nonneg, hB_add.jet_le, hB_add.increment_le⟩, hS_add⟩

private noncomputable def stressStrainCLM (η : ℝ) : Tensor →L[ℝ] Tensor :=
  LinearMap.mkContinuous
    { toFun := fun A => (2 * η) • strain A
      map_add' := fun A B => by
        ext v i
        simp [strain, map_add, smul_add]
        ring
      map_smul' := fun r A => by
        ext v i
        change ((2 * η) • strain (r • A)) v i = (r • ((2 * η) • strain A)) v i
        have hAdj : ContinuousLinearMap.adjoint (r • A) = r • ContinuousLinearMap.adjoint A :=
          map_smul _ r A
        simp [strain, hAdj, smul_add, smul_smul]
        ring }
    |2 * η|
    fun A => by
      change ‖(2 * η) • strain A‖ ≤ |2 * η| * ‖A‖
      rw [norm_smul, Real.norm_eq_abs]
      have hSt : ‖strain A‖ ≤ ‖A‖ := by
        rw [strain, norm_smul, Real.norm_of_nonneg (by norm_num)]
        calc (1 / 2 : ℝ) * ‖A + ContinuousLinearMap.adjoint A‖
            ≤ (1 / 2 : ℝ) * (‖A‖ + ‖ContinuousLinearMap.adjoint A‖) :=
              mul_le_mul_of_nonneg_left (norm_add_le _ _) (by norm_num)
          _ = ‖A‖ := by rw [(ContinuousLinearMap.adjoint : Tensor ≃ₗᵢ[ℝ] Tensor).norm_map A]; ring
      exact mul_le_mul_of_nonneg_left hSt (abs_nonneg _)

private lemma stressStrainCLM_norm_le {η : ℝ} (hη : 0 < η) : ‖stressStrainCLM η‖ ≤ 2 * η := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun A => ?_
  have hApp : (stressStrainCLM η) A = (2 * η) • strain A := by
    simp [stressStrainCLM]
  rw [hApp, norm_smul, Real.norm_of_nonneg (by positivity)]
  have hSt : ‖strain A‖ ≤ ‖A‖ := by
    rw [strain, norm_smul, Real.norm_of_nonneg (by norm_num)]
    calc (1 / 2 : ℝ) * ‖A + ContinuousLinearMap.adjoint A‖
        ≤ (1 / 2 : ℝ) * (‖A‖ + ‖ContinuousLinearMap.adjoint A‖) :=
          mul_le_mul_of_nonneg_left (norm_add_le _ _) (by norm_num)
      _ = ‖A‖ := by rw [(ContinuousLinearMap.adjoint : Tensor ≃ₗᵢ[ℝ] Tensor).norm_map A]; ring
  exact mul_le_mul_of_nonneg_left hSt (by positivity)

private lemma holderData_stress_of_open {U : Set Cartesian} {η : ℝ} (hη : 0 < η)
    {p : Cartesian → ℝ} {G : Cartesian → Tensor} {k : ℕ} {β Bp BG : ℝ}
    (hp : HolderData U p k β Bp) (hG : HolderData U G k β BG) :
    HolderData U (fun x => stress η (p x) (G x)) k β (Bp + 2 * η * BG) := by
  rcases hp with ⟨Jp, Mp, Hp, hBp, hSp⟩
  rcases hG with ⟨JG, MG, HG, hBG, hSG⟩
  let idCLM : ℝ →L[ℝ] Tensor :=
    ContinuousLinearMap.smulRight (-ContinuousLinearMap.id ℝ ℝ) (ContinuousLinearMap.id ℝ Cartesian)
  have hId_norm : ‖idCLM‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun c => ?_
    rw [one_mul, show idCLM c = (-c) • ContinuousLinearMap.id ℝ Cartesian by rfl,
      norm_smul, norm_neg, Real.norm_eq_abs]
    calc |c| * ‖ContinuousLinearMap.id ℝ Cartesian‖ ≤ |c| * 1 :=
          mul_le_mul_of_nonneg_left ContinuousLinearMap.norm_id_le (abs_nonneg _)
      _ = ‖c‖ := by rw [mul_one, Real.norm_eq_abs]
  have hP_bud : HolderBudget (closedPatchJetsCompCLM idCLM Jp) β Bp :=
    holderBudget_mono (holderBudget_closedPatchJetsCompCLM idCLM ⟨Mp, Hp, hBp, hSp⟩)
      (by simpa using mul_le_mul_of_nonneg_right hId_norm (holderBudget_nonneg ⟨Mp, Hp, hBp, hSp⟩))
  have hG_bud : HolderBudget (closedPatchJetsCompCLM (stressStrainCLM η) JG) β (2 * η * BG) :=
    holderBudget_mono (holderBudget_closedPatchJetsCompCLM (stressStrainCLM η) ⟨MG, HG, hBG, hSG⟩)
      (mul_le_mul_of_nonneg_right (stressStrainCLM_norm_le hη) (holderBudget_nonneg ⟨MG, HG, hBG, hSG⟩))
  obtain ⟨M_add, H_add, hB_add, hS_add⟩ := holderBudget_closedPatchJetsAdd hP_bud hG_bud
  have hEq : Set.EqOn (fun x => idCLM (p x) + (stressStrainCLM η) (G x))
      (fun x => stress η (p x) (G x)) U := fun x _ => by
    ext v i
    change ((-p x) • ContinuousLinearMap.id ℝ Cartesian + (2 * η) • strain (G x)) v i = _
    rfl
  exact ⟨(closedPatchJetsAdd _ _).transfer hEq, M_add, H_add,
    ⟨hB_add.M_nonneg, hB_add.H_nonneg, hB_add.jet_le, hB_add.increment_le⟩, hS_add⟩

private lemma norm_toHalfSpace_zero (z' : Plane) : ‖toHalfSpace z' 0‖ = ‖z'‖ := by
  have h : ‖toHalfSpace z' 0‖ ^ 2 = ‖z'‖ ^ 2 := by
    simp only [toHalfSpace, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three,
      Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
    change z'.ofLp 0 ^ 2 + z'.ofLp 1 ^ 2 + (0 : ℝ) ^ 2 = z'.ofLp 0 ^ 2 + z'.ofLp 1 ^ 2
    ring
  simpa [Real.sqrt_sq (norm_nonneg _)] using congrArg Real.sqrt h

private lemma holderData_comp_contraction {E₁ E₂ F : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {k : ℕ} {β M H : ℝ} (hβ₀ : 0 ≤ β) (_hβ₁ : β ≤ 1) (hM : 0 ≤ M) (hH : 0 ≤ H)
    (L : E₁ →L[ℝ] E₂) (hL : ‖L‖ ≤ 1)
    {g : E₂ → F} (hg_cd : ContDiff ℝ k g)
    (hg_bd : ∀ j ≤ k, ∀ y : E₂, ‖iteratedFDeriv ℝ j g y‖ ≤ M)
    (hg_hold : ∀ y₁ y₂ : E₂, ‖iteratedFDeriv ℝ k g y₁ - iteratedFDeriv ℝ k g y₂‖ ≤ H * dist y₁ y₂ ^ β) :
    (∀ j ≤ k, ∀ x : E₁, ‖iteratedFDeriv ℝ j (g ∘ L) x‖ ≤ M) ∧
    (∀ x₁ x₂ : E₁, ‖iteratedFDeriv ℝ k (g ∘ L) x₁ - iteratedFDeriv ℝ k (g ∘ L) x₂‖ ≤ H * dist x₁ x₂ ^ β) := by
  have hProd : ∀ j : ℕ, ∏ _ : Fin j, ‖L‖ ≤ (1 : ℝ) := fun j => by
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact pow_le_one₀ (norm_nonneg L) hL
  refine ⟨fun j hj x => ?_, fun x₁ x₂ => ?_⟩
  · rw [L.iteratedFDeriv_comp_right hg_cd x (by exact_mod_cast hj)]
    calc ‖(iteratedFDeriv ℝ j g (L x)).compContinuousLinearMap fun _ => L‖
        ≤ ‖iteratedFDeriv ℝ j g (L x)‖ * ∏ _ : Fin j, ‖L‖ :=
          ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _
      _ ≤ M * 1 := mul_le_mul (hg_bd j hj (L x)) (hProd j) (Finset.prod_nonneg fun _ _ => norm_nonneg _) hM
      _ = M := mul_one M
  · rw [L.iteratedFDeriv_comp_right hg_cd x₁ le_rfl, L.iteratedFDeriv_comp_right hg_cd x₂ le_rfl]
    have hSub : (iteratedFDeriv ℝ k g (L x₁)).compContinuousLinearMap (fun _ => L) -
          (iteratedFDeriv ℝ k g (L x₂)).compContinuousLinearMap (fun _ => L) =
        (iteratedFDeriv ℝ k g (L x₁) - iteratedFDeriv ℝ k g (L x₂)).compContinuousLinearMap fun _ => L := by
      ext v; simp
    rw [hSub]
    have hDist_le : dist (L x₁) (L x₂) ≤ dist x₁ x₂ := by
      rw [dist_eq_norm, dist_eq_norm, ← map_sub]
      exact (L.le_opNorm (x₁ - x₂)).trans (mul_le_of_le_one_left (norm_nonneg _) hL)
    calc ‖(iteratedFDeriv ℝ k g (L x₁) - iteratedFDeriv ℝ k g (L x₂)).compContinuousLinearMap fun _ => L‖
        ≤ ‖iteratedFDeriv ℝ k g (L x₁) - iteratedFDeriv ℝ k g (L x₂)‖ * ∏ _ : Fin k, ‖L‖ :=
          ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _
      _ ≤ (H * dist (L x₁) (L x₂) ^ β) * 1 :=
          mul_le_mul (hg_hold (L x₁) (L x₂)) (hProd k) (Finset.prod_nonneg fun _ _ => norm_nonneg _)
            (mul_nonneg hH (Real.rpow_nonneg dist_nonneg _))
      _ = H * dist (L x₁) (L x₂) ^ β := mul_one _
      _ ≤ H * dist x₁ x₂ ^ β :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow dist_nonneg hDist_le hβ₀) hH

private lemma holderData_comp_clm_left {E F G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {k : ℕ} {β M H : ℝ} (_hM : 0 ≤ M) (_hH : 0 ≤ H)
    (L : F →L[ℝ] G) (hL : ‖L‖ ≤ 1)
    {g : E → F} (hg_cd : ContDiff ℝ k g)
    (hg_bd : ∀ j ≤ k, ∀ x : E, ‖iteratedFDeriv ℝ j g x‖ ≤ M)
    (hg_hold : ∀ x₁ x₂ : E, ‖iteratedFDeriv ℝ k g x₁ - iteratedFDeriv ℝ k g x₂‖ ≤ H * dist x₁ x₂ ^ β) :
    (∀ j ≤ k, ∀ x : E, ‖iteratedFDeriv ℝ j (L ∘ g) x‖ ≤ M) ∧
    (∀ x₁ x₂ : E, ‖iteratedFDeriv ℝ k (L ∘ g) x₁ - iteratedFDeriv ℝ k (L ∘ g) x₂‖ ≤ H * dist x₁ x₂ ^ β) := by
  refine ⟨fun j hj x => ?_, fun x₁ x₂ => ?_⟩
  · rw [L.iteratedFDeriv_comp_left (hg_cd.contDiffAt) (by exact_mod_cast hj)]
    calc ‖L.compContinuousMultilinearMap (iteratedFDeriv ℝ j g x)‖
        ≤ ‖L‖ * ‖iteratedFDeriv ℝ j g x‖ := L.norm_compContinuousMultilinearMap_le _
      _ ≤ 1 * M := mul_le_mul hL (hg_bd j hj x) (norm_nonneg _) zero_le_one
      _ = M := one_mul M
  · rw [L.iteratedFDeriv_comp_left (hg_cd.contDiffAt) le_rfl,
      L.iteratedFDeriv_comp_left (hg_cd.contDiffAt) le_rfl]
    have hSub : L.compContinuousMultilinearMap (iteratedFDeriv ℝ k g x₁) -
          L.compContinuousMultilinearMap (iteratedFDeriv ℝ k g x₂) =
        L.compContinuousMultilinearMap (iteratedFDeriv ℝ k g x₁ - iteratedFDeriv ℝ k g x₂) := by
      ext v; simp [map_sub]
    rw [hSub]
    calc ‖L.compContinuousMultilinearMap (iteratedFDeriv ℝ k g x₁ - iteratedFDeriv ℝ k g x₂)‖
        ≤ ‖L‖ * ‖iteratedFDeriv ℝ k g x₁ - iteratedFDeriv ℝ k g x₂‖ :=
          L.norm_compContinuousMultilinearMap_le _
      _ ≤ 1 * (H * dist x₁ x₂ ^ β) := mul_le_mul hL (hg_hold x₁ x₂) (norm_nonneg _) zero_le_one
      _ = H * dist x₁ x₂ ^ β := one_mul _

private lemma iteratedFDerivWithin_add_closedHalfSpace {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {k : ℕ} {f g : Cartesian → F}
    (hf : ContDiffOn ℝ k f closedHalfSpace) (hg : ContDiffOn ℝ k g closedHalfSpace) :
    ∀ j ≤ k, ∀ x ∈ closedHalfSpace,
      iteratedFDerivWithin ℝ j (fun y => f y + g y) closedHalfSpace x =
        iteratedFDerivWithin ℝ j f closedHalfSpace x +
          iteratedFDerivWithin ℝ j g closedHalfSpace x := by
  intro j
  induction j with
  | zero =>
    intro _ _ _
    ext v
    simp [iteratedFDerivWithin_zero_apply]
  | succ m ih =>
    intro hm x hx
    have hEq : Set.EqOn (iteratedFDerivWithin ℝ m (fun y => f y + g y) closedHalfSpace)
        (fun y => iteratedFDerivWithin ℝ m f closedHalfSpace y +
          iteratedFDerivWithin ℝ m g closedHalfSpace y) closedHalfSpace :=
      fun y hy => ih (Nat.le_of_succ_le hm) y hy
    rw [iteratedFDerivWithin_succ_eq_comp_left, iteratedFDerivWithin_succ_eq_comp_left,
      iteratedFDerivWithin_succ_eq_comp_left]
    dsimp only [Function.comp_apply]
    rw [fderivWithin_congr hEq (hEq hx)]
    have hf_diff : DifferentiableWithinAt ℝ (iteratedFDerivWithin ℝ m f closedHalfSpace) closedHalfSpace x :=
      (hf.differentiableOn_iteratedFDerivWithin (by exact_mod_cast Nat.lt_of_succ_le hm)
        uniqueDiffOn_closedHalfSpace) x hx
    have hg_diff : DifferentiableWithinAt ℝ (iteratedFDerivWithin ℝ m g closedHalfSpace) closedHalfSpace x :=
      (hg.differentiableOn_iteratedFDerivWithin (by exact_mod_cast Nat.lt_of_succ_le hm)
        uniqueDiffOn_closedHalfSpace) x hx
    rw [show (fun y => iteratedFDerivWithin ℝ m f closedHalfSpace y +
        iteratedFDerivWithin ℝ m g closedHalfSpace y) =
      iteratedFDerivWithin ℝ m f closedHalfSpace + iteratedFDerivWithin ℝ m g closedHalfSpace from rfl,
      fderivWithin_add (uniqueDiffOn_closedHalfSpace x hx) hf_diff hg_diff, map_add]

private noncomputable def bumpPlane : ContDiffBump (0 : Plane) :=
  ⟨1, 2, zero_lt_one, by norm_num⟩

private noncomputable def bumpScale (n : ℕ) (z' : Plane) : ℝ :=
  bumpPlane (((n : ℝ) + 1)⁻¹ • z')

private lemma bumpScale_contDiff (n : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (bumpScale n) :=
  (bumpPlane.contDiff (n := ⊤)).comp ((contDiff_const (c := ((n : ℝ) + 1)⁻¹)).smul contDiff_id)

private lemma bumpScale_hasCompactSupport (n : ℕ) : HasCompactSupport (bumpScale n) := by
  refine (isCompact_closedBall (0 : Plane) (2 * ((n : ℝ) + 1))).of_isClosed_subset
    (isClosed_tsupport _) ?_
  refine closure_minimal (fun z' hz => ?_) isClosed_closedBall
  rw [Function.mem_support] at hz
  have hMem : ((n : ℝ) + 1)⁻¹ • z' ∈ Function.support (bumpPlane : Plane → ℝ) := hz
  rw [bumpPlane.support_eq, mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg (by positivity)] at hMem
  rw [mem_closedBall_zero_iff]
  have hc : 0 < (n : ℝ) + 1 := by positivity
  calc ‖z'‖ = ((n : ℝ) + 1) * (((n : ℝ) + 1)⁻¹ * ‖z'‖) := by field_simp
    _ ≤ ((n : ℝ) + 1) * 2 := mul_le_mul_of_nonneg_left hMem.le hc.le
    _ = 2 * ((n : ℝ) + 1) := by ring

private lemma bumpScale_nonneg (n : ℕ) (z' : Plane) : 0 ≤ bumpScale n z' :=
  bumpPlane.nonneg

private lemma bumpScale_le_one (n : ℕ) (z' : Plane) : bumpScale n z' ≤ 1 :=
  bumpPlane.le_one

private lemma bumpScale_eq_one_of_norm_le (n : ℕ) {z' : Plane} (hz : ‖z'‖ ≤ (n : ℝ) + 1) :
    bumpScale n z' = 1 := by
  refine bumpPlane.one_of_mem_closedBall ?_
  rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (by positivity)]
  have hc : 0 < (n : ℝ) + 1 := by positivity
  calc ((n : ℝ) + 1)⁻¹ * ‖z'‖ ≤ ((n : ℝ) + 1)⁻¹ * ((n : ℝ) + 1) :=
        mul_le_mul_of_nonneg_left hz (by positivity)
    _ = 1 := inv_mul_cancel₀ hc.ne'

private lemma bumpScale_global_bounds (k : ℕ) {β : ℝ} (hβ₀ : 0 < β) (hβ₁ : β < 1) :
    ∃ B_bm ≥ 0, ∀ n : ℕ,
      (∀ j ≤ k, ∀ z' : Plane, ‖iteratedFDeriv ℝ j (bumpScale n) z'‖ ≤ B_bm) ∧
      (∀ a b : Plane, ‖iteratedFDeriv ℝ k (bumpScale n) a - iteratedFDeriv ℝ k (bumpScale n) b‖ ≤
        B_bm * dist a b ^ β) := by
  have hSupp_sub : tsupport (bumpPlane : Plane → ℝ) ⊆ closedBall (0 : Plane) 2 := by
    refine closure_minimal (fun z' hz => ?_) isClosed_closedBall
    rw [Function.mem_support] at hz
    have hMem : z' ∈ Function.support (bumpPlane : Plane → ℝ) := hz
    rw [bumpPlane.support_eq] at hMem
    exact ball_subset_closedBall hMem
  have hCD : ContDiff ℝ k (bumpPlane : Plane → ℝ) := bumpPlane.contDiff (n := k)
  have hComp : IsCompact (closedBall (0 : Plane) 3) := isCompact_closedBall _ _
  let M_j (j : ℕ) : ℝ := sSup ((fun z' : Plane => ‖iteratedFDeriv ℝ j (bumpPlane : Plane → ℝ) z'‖) ''
    closedBall (0 : Plane) 3)
  have hM_nn (j : ℕ) : 0 ≤ M_j j :=
    Real.sSup_nonneg fun _ ⟨_, _, hz_eq⟩ => hz_eq ▸ norm_nonneg _
  have hJet_cont (j : ℕ) (hj : j ≤ k) : Continuous (fun z' : Plane => ‖iteratedFDeriv ℝ j (bumpPlane : Plane → ℝ) z'‖) :=
    continuous_norm.comp (hCD.continuous_iteratedFDeriv (by exact_mod_cast hj))
  have hJet_bd (j : ℕ) (hj : j ≤ k) (z' : Plane) (hz : z' ∈ closedBall (0 : Plane) 3) :
      ‖iteratedFDeriv ℝ j (bumpPlane : Plane → ℝ) z'‖ ≤ M_j j :=
    le_csSup (hComp.image (hJet_cont j hj)).bddAbove ⟨z', hz, rfl⟩
  let M_all := ∑ j ∈ Finset.range (k + 1), M_j j
  have hAll_bd (j : ℕ) (hj : j ≤ k) (z' : Plane) :
      ‖iteratedFDeriv ℝ j (bumpPlane : Plane → ℝ) z'‖ ≤ M_all := by
    by_cases hz : z' ∈ closedBall (0 : Plane) 3
    · refine (hJet_bd j hj z' hz).trans ?_
      exact Finset.single_le_sum (fun i _ => hM_nn i) (Finset.mem_range.mpr (Nat.lt_succ_iff.mpr hj))
    · have hz_gt : 2 < ‖z'‖ := by
        rw [mem_closedBall_zero_iff, not_le] at hz; linarith
      have hEv : (bumpPlane : Plane → ℝ) =ᶠ[𝓝 z'] 0 := by
        filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hz_gt] with w hw
        by_contra hne
        have hMem : w ∈ closedBall (0 : Plane) 2 := hSupp_sub (subset_closure hne)
        linarith [mem_closedBall_zero_iff.mp hMem]
      rw [(hEv.iteratedFDeriv ℝ j).eq_of_nhds]
      simp only [Pi.zero_def, iteratedFDeriv_fun_zero, Pi.zero_apply, norm_zero]
      exact Finset.sum_nonneg fun i _ => hM_nn i
  have hM_all_nn : 0 ≤ M_all := Finset.sum_nonneg fun i _ => hM_nn i
  have hCD1 : ContDiff ℝ (k + 1) (bumpPlane : Plane → ℝ) := bumpPlane.contDiff (n := k + 1)
  let M_top : ℝ := sSup ((fun z' : Plane => ‖iteratedFDeriv ℝ (k + 1) (bumpPlane : Plane → ℝ) z'‖) ''
    closedBall (0 : Plane) 3)
  have hTop_nn : 0 ≤ M_top :=
    Real.sSup_nonneg fun _ ⟨_, _, hz_eq⟩ => hz_eq ▸ norm_nonneg _
  have hTop_bd (z' : Plane) : ‖iteratedFDeriv ℝ (k + 1) (bumpPlane : Plane → ℝ) z'‖ ≤ M_top := by
    by_cases hz : z' ∈ closedBall (0 : Plane) 3
    · exact le_csSup (hComp.image (continuous_norm.comp
        (hCD1.continuous_iteratedFDeriv (by exact_mod_cast le_rfl)))).bddAbove ⟨z', hz, rfl⟩
    · have hz_gt : 2 < ‖z'‖ := by rw [mem_closedBall_zero_iff, not_le] at hz; linarith
      have hEv : (bumpPlane : Plane → ℝ) =ᶠ[𝓝 z'] 0 := by
        filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hz_gt] with w hw
        by_contra hne
        exact (not_le_of_gt hw) (mem_closedBall_zero_iff.mp (hSupp_sub (subset_closure hne)))
      rw [(hEv.iteratedFDeriv ℝ (k + 1)).eq_of_nhds]
      simp only [Pi.zero_def, iteratedFDeriv_fun_zero, Pi.zero_apply, norm_zero]
      exact hTop_nn
  have hLip : ∀ a b : Plane, ‖iteratedFDeriv ℝ k (bumpPlane : Plane → ℝ) a -
      iteratedFDeriv ℝ k (bumpPlane : Plane → ℝ) b‖ ≤ M_top * dist a b := by
    intro a b
    have hDiff : ∀ z : Plane, HasFDerivAt (iteratedFDeriv ℝ k (bumpPlane : Plane → ℝ))
        ((continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k + 1) => Plane) ℝ)
          (iteratedFDeriv ℝ (k + 1) (bumpPlane : Plane → ℝ) z)) z := by
      intro z
      have hD := (hCD1.differentiable_iteratedFDeriv (by exact_mod_cast Nat.lt_succ_self k) z).hasFDerivAt
      have hS := congrFun (iteratedFDeriv_succ_eq_comp_left (𝕜 := ℝ)
        (f := (bumpPlane : Plane → ℝ)) (n := k)) z
      dsimp only [Function.comp_apply] at hS
      have hA := congrArg (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k + 1) => Plane) ℝ) hS
      rw [(continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k + 1) => Plane) ℝ).apply_symm_apply] at hA
      rw [← hA] at hD
      exact hD
    have hFbd : ∀ z ∈ (univ : Set Plane),
        ‖(continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k + 1) => Plane) ℝ)
          (iteratedFDeriv ℝ (k + 1) (bumpPlane : Plane → ℝ) z)‖ ≤ M_top := fun z _ => by
      rw [LinearIsometryEquiv.norm_map]; exact hTop_bd z
    rw [← norm_sub_rev]
    simpa [dist_eq_norm, norm_sub_rev] using
      convex_univ.norm_image_sub_le_of_norm_hasFDerivWithin_le (fun z _ => (hDiff z).hasFDerivWithinAt)
        hFbd (mem_univ b) (mem_univ a)
  let B_bm : ℝ := max M_all (2 * M_all + M_top)
  refine ⟨B_bm, le_trans hM_all_nn (le_max_left _ _), fun n => ?_⟩
  let L_n : Plane →L[ℝ] Plane := ((n : ℝ) + 1)⁻¹ • ContinuousLinearMap.id ℝ Plane
  have hLn_norm : ‖L_n‖ ≤ 1 := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    calc ((n : ℝ) + 1)⁻¹ * ‖ContinuousLinearMap.id ℝ Plane‖ ≤ ((n : ℝ) + 1)⁻¹ * 1 :=
          mul_le_mul_of_nonneg_left ContinuousLinearMap.norm_id_le (by positivity)
      _ = ((n : ℝ) + 1)⁻¹ := mul_one _
      _ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have hBump_hold : ∀ a b : Plane,
      ‖iteratedFDeriv ℝ k (bumpPlane : Plane → ℝ) a - iteratedFDeriv ℝ k (bumpPlane : Plane → ℝ) b‖ ≤
        B_bm * dist a b ^ β := by
    intro a b
    by_cases h1 : dist a b ≤ 1
    · have hPow : dist a b ≤ dist a b ^ β := by
        by_cases h0 : dist a b = 0
        · rw [h0]; simp [Real.zero_rpow hβ₀.ne']
        · have hPos : 0 < dist a b := lt_of_le_of_ne dist_nonneg (Ne.symm h0)
          calc dist a b = dist a b ^ (1 - β) * dist a b ^ β := by
                rw [← Real.rpow_add hPos, sub_add_cancel, Real.rpow_one]
            _ ≤ 1 ^ (1 - β) * dist a b ^ β :=
                mul_le_mul_of_nonneg_right
                  ((Real.rpow_le_one dist_nonneg h1 (sub_nonneg.mpr hβ₁.le)).trans_eq (Real.one_rpow _).symm)
                  (Real.rpow_nonneg dist_nonneg _)
            _ = dist a b ^ β := by rw [Real.one_rpow, one_mul]
      calc ‖iteratedFDeriv ℝ k (bumpPlane : Plane → ℝ) a - iteratedFDeriv ℝ k (bumpPlane : Plane → ℝ) b‖
          ≤ M_top * dist a b := hLip a b
        _ ≤ M_top * dist a b ^ β := mul_le_mul_of_nonneg_left hPow hTop_nn
        _ ≤ B_bm * dist a b ^ β := mul_le_mul_of_nonneg_right (by dsimp [B_bm]; exact le_trans (by linarith) (le_max_right _ _))
            (Real.rpow_nonneg dist_nonneg _)
    · rw [not_le] at h1
      have hPow : 1 ≤ dist a b ^ β := Real.one_le_rpow h1.le hβ₀.le
      calc ‖iteratedFDeriv ℝ k (bumpPlane : Plane → ℝ) a - iteratedFDeriv ℝ k (bumpPlane : Plane → ℝ) b‖
          ≤ ‖iteratedFDeriv ℝ k (bumpPlane : Plane → ℝ) a‖ +
              ‖iteratedFDeriv ℝ k (bumpPlane : Plane → ℝ) b‖ := norm_sub_le _ _
        _ ≤ M_all + M_all := add_le_add (hAll_bd k le_rfl a) (hAll_bd k le_rfl b)
        _ = (2 * M_all) * 1 := by ring
        _ ≤ (2 * M_all) * dist a b ^ β := mul_le_mul_of_nonneg_left hPow (by linarith)
        _ ≤ B_bm * dist a b ^ β := mul_le_mul_of_nonneg_right (by dsimp [B_bm]; exact le_trans (by linarith) (le_max_right _ _))
            (Real.rpow_nonneg dist_nonneg _)
  have hB_bm_nn : 0 ≤ B_bm := le_trans hM_all_nn (le_max_left M_all (2 * M_all + M_top))
  have hRes := holderData_comp_contraction hβ₀.le hβ₁.le hB_bm_nn hB_bm_nn L_n hLn_norm hCD
    (fun j hj z' => (hAll_bd j hj z').trans (le_max_left M_all (2 * M_all + M_top))) hBump_hold
  have hEq_bs : (↑bumpPlane ∘ (L_n : Plane → Plane)) = bumpScale n := by
    ext z'
    simp [bumpScale, L_n]
  rwa [hEq_bs] at hRes

private lemma wholeSpace_smooth_of_mollified {η : ℝ} (hη : 0 < η)
    {R₀ : ℝ} (hR₀ : 0 < R₀)
    {f : Cartesian → Cartesian} {Φ : Cartesian → Tensor} {d : Cartesian → ℝ}
    (hf_supp : HasCompactSupport f) (hf_cd : ContDiff ℝ (⊤ : ℕ∞) f)
    (hΦ_supp : HasCompactSupport Φ) (hΦ_cd : ContDiff ℝ (⊤ : ℕ∞) Φ)
    (hd_supp : HasCompactSupport d) (hd_cd : ContDiff ℝ (⊤ : ℕ∞) d)
    (hf_sub : tsupport f ⊆ ball (0 : Cartesian) R₀)
    (hΦ_sub : tsupport Φ ⊆ ball (0 : Cartesian) R₀)
    (hd_sub : tsupport d ⊆ ball (0 : Cartesian) R₀) :
    ContDiff ℝ (⊤ : ℕ∞) (wholeSpaceVelocity η f Φ d hf_supp hf_cd hΦ_supp hΦ_cd hd_supp hd_cd) ∧
    ContDiff ℝ (⊤ : ℕ∞) (wholeSpacePressure η f Φ d hf_supp hf_cd hΦ_supp hΦ_cd hd_supp hd_cd) := by
  have hBeta₀ : (0 : ℝ) < 1 / 2 := by norm_num
  have hBeta₁ : (1 / 2 : ℝ) < 1 := by norm_num
  rw [contDiff_infty, contDiff_infty]
  have hNat (m : ℕ) :
      ContDiff ℝ m (wholeSpaceVelocity η f Φ d hf_supp hf_cd hΦ_supp hΦ_cd hd_supp hd_cd) ∧
      ContDiff ℝ m (wholeSpacePressure η f Φ d hf_supp hf_cd hΦ_supp hΦ_cd hd_supp hd_cd) := by
    obtain ⟨C, _, hC⟩ := wholeSpace_holder_force_succ (η := η) hη m hBeta₀ hBeta₁
    have hComp : IsCompact (closedBall (0 : Cartesian) R₀) := isCompact_closedBall _ _
    have makeHolder {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
        (k : ℕ) (_hk : k ≤ m + 1) (g : Cartesian → G) (hg_cd : ContDiff ℝ (⊤ : ℕ∞) g)
        (_hg_sub : tsupport g ⊆ ball (0 : Cartesian) R₀) :
        ∃ B ≥ 0, HolderData (ball (0 : Cartesian) R₀) g k (1 / 2) B := by
      have hg_k : ContDiff ℝ k g := hg_cd.of_le (by simp)
      have hg_k1 : ContDiff ℝ (k + 1) g := hg_cd.of_le (by simp)
      let M_j (j : ℕ) : ℝ := sSup ((fun x : Cartesian => ‖iteratedFDeriv ℝ j g x‖) '' closedBall (0 : Cartesian) R₀)
      have hM_nn (j : ℕ) : 0 ≤ M_j j :=
        Real.sSup_nonneg fun _ ⟨_, _, hx_eq⟩ => hx_eq ▸ norm_nonneg _
      have hM_bd (j : ℕ) (hj : j ≤ k + 1) (x : Cartesian) (hx : x ∈ closedBall (0 : Cartesian) R₀) :
          ‖iteratedFDeriv ℝ j g x‖ ≤ M_j j :=
        le_csSup (hComp.image (continuous_norm.comp
          (hg_k1.continuous_iteratedFDeriv (by exact_mod_cast hj)))).bddAbove ⟨x, hx, rfl⟩
      have hM_all_bd (j : ℕ) (hj : j ≤ k) (x : Cartesian) (hx : x ∈ closedBall (0 : Cartesian) R₀) :
          ‖iteratedFDeriv ℝ j g x‖ ≤ M_j j := hM_bd j (hj.trans (Nat.le_succ k)) x hx
      let M_lip := M_j (k + 1)
      let H := max (2 * M_j k) (M_lip * (2 * R₀ + 1))
      have hLip (x y : Cartesian) (hx : x ∈ closedBall (0 : Cartesian) R₀) (hy : y ∈ closedBall (0 : Cartesian) R₀) :
          ‖iteratedFDeriv ℝ k g x - iteratedFDeriv ℝ k g y‖ ≤ H * dist x y ^ (1 / 2 : ℝ) := by
        by_cases h1 : dist x y ≤ 1
        · have hDiff : ∀ z : Cartesian, HasFDerivAt (iteratedFDeriv ℝ k g)
              ((continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k + 1) => Cartesian) G)
                (iteratedFDeriv ℝ (k + 1) g z)) z := fun z => by
            have hD := (hg_k1.differentiable_iteratedFDeriv (by exact_mod_cast Nat.lt_succ_self k) z).hasFDerivAt
            have hS := congrFun (iteratedFDeriv_succ_eq_comp_left (𝕜 := ℝ) (f := g) (n := k)) z
            dsimp only [Function.comp_apply] at hS
            have hA := congrArg (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k + 1) => Cartesian) G) hS
            rw [(continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k + 1) => Cartesian) G).apply_symm_apply] at hA
            rw [← hA] at hD; exact hD
          have hFbd : ∀ z ∈ closedBall (0 : Cartesian) R₀,
              ‖(continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k + 1) => Cartesian) G)
                (iteratedFDeriv ℝ (k + 1) g z)‖ ≤ M_lip := fun z hz => by
            rw [LinearIsometryEquiv.norm_map]; exact hM_bd (k + 1) le_rfl z hz
          have hL : ‖iteratedFDeriv ℝ k g x - iteratedFDeriv ℝ k g y‖ ≤ M_lip * dist x y := by
            rw [← norm_sub_rev]
            simpa [dist_eq_norm, norm_sub_rev] using
              (convex_closedBall (0 : Cartesian) R₀).norm_image_sub_le_of_norm_hasFDerivWithin_le
                (fun z _ => (hDiff z).hasFDerivWithinAt) hFbd hy hx
          have hPow : dist x y ≤ (2 * R₀ + 1) * dist x y ^ (1 / 2 : ℝ) := by
            by_cases h0 : dist x y = 0
            · rw [h0]; simp
            · have hPos : 0 < dist x y := lt_of_le_of_ne dist_nonneg (Ne.symm h0)
              calc dist x y = dist x y ^ (1 / 2 : ℝ) * dist x y ^ (1 / 2 : ℝ) := by
                    rw [← Real.rpow_add hPos]; norm_num
                _ ≤ (1 : ℝ) * dist x y ^ (1 / 2 : ℝ) :=
                    mul_le_mul_of_nonneg_right (Real.rpow_le_one dist_nonneg h1 (by norm_num))
                      (Real.rpow_nonneg dist_nonneg _)
                _ ≤ (2 * R₀ + 1) * dist x y ^ (1 / 2 : ℝ) :=
                    mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg dist_nonneg _)
          have hLeH : M_lip * (2 * R₀ + 1) ≤ H := le_max_right _ _
          calc ‖iteratedFDeriv ℝ k g x - iteratedFDeriv ℝ k g y‖ ≤ M_lip * dist x y := hL
            _ ≤ M_lip * ((2 * R₀ + 1) * dist x y ^ (1 / 2 : ℝ)) :=
                mul_le_mul_of_nonneg_left hPow (hM_nn _)
            _ = (M_lip * (2 * R₀ + 1)) * dist x y ^ (1 / 2 : ℝ) := by ring
            _ ≤ H * dist x y ^ (1 / 2 : ℝ) :=
                mul_le_mul_of_nonneg_right hLeH (Real.rpow_nonneg dist_nonneg _)
        · rw [not_le] at h1
          have hPow : 1 ≤ dist x y ^ (1 / 2 : ℝ) := Real.one_le_rpow h1.le (by norm_num)
          calc ‖iteratedFDeriv ℝ k g x - iteratedFDeriv ℝ k g y‖
              ≤ ‖iteratedFDeriv ℝ k g x‖ + ‖iteratedFDeriv ℝ k g y‖ := norm_sub_le _ _
            _ ≤ M_j k + M_j k := add_le_add (hM_all_bd k le_rfl x hx) (hM_all_bd k le_rfl y hy)
            _ = (2 * M_j k) * 1 := by ring
            _ ≤ (2 * M_j k) * dist x y ^ (1 / 2 : ℝ) := mul_le_mul_of_nonneg_left hPow (by linarith [hM_nn k])
            _ ≤ H * dist x y ^ (1 / 2 : ℝ) := mul_le_mul_of_nonneg_right (le_max_left _ _)
                (Real.rpow_nonneg dist_nonneg _)
      let J : ClosedPatchJets (ball (0 : Cartesian) R₀) g k :=
        { isOpen := isOpen_ball
          contDiffOn := hg_k.contDiffOn
          jet := fun j => iteratedFDeriv ℝ j g
          agree := fun j _ _ hx => (iteratedFDerivWithin_of_isOpen j isOpen_ball hx).symm
          continuous := fun j hj => (hg_k.continuous_iteratedFDeriv (by exact_mod_cast hj)).continuousOn }
      have hH_nn : 0 ≤ H := le_trans (by linarith [hM_nn k]) (le_max_left _ _)
      refine ⟨(∑ j ∈ Finset.range (k + 1), M_j j) + H,
        add_nonneg (Finset.sum_nonneg fun j _ => hM_nn j) hH_nn, J, M_j, H, ?_, le_rfl⟩
      refine ⟨fun j _ => hM_nn j, le_trans (by linarith [hM_nn k]) (le_max_left _ _), ?_, ?_⟩
      · intro j hj x hx
        rw [closure_ball (0 : Cartesian) hR₀.ne'] at hx
        exact hM_all_bd j hj x hx
      · intro x hx y hy _
        rw [closure_ball (0 : Cartesian) hR₀.ne'] at hx hy
        exact hLip x y hx hy
    obtain ⟨Bf, hBf, hF_hold⟩ := makeHolder m (Nat.le_succ m) f hf_cd hf_sub
    obtain ⟨BΦ, hBΦ, hΦ_hold⟩ := makeHolder (m + 1) le_rfl Φ hΦ_cd hΦ_sub
    obtain ⟨Bd, hBd, hd_hold⟩ := makeHolder (m + 1) le_rfl d hd_cd hd_sub
    refine ⟨?_, ?_⟩ <;> rw [contDiff_iff_contDiffAt] <;> intro x
    · have hR₁ : 0 < ‖x‖ + 1 := by positivity
      have hRes := (hC hR₀ hR₁ hBf hBΦ hBd f Φ d hf_supp hf_cd hΦ_supp hΦ_cd hd_supp hd_cd
        hf_sub hΦ_sub hd_sub hF_hold hΦ_hold hd_hold).1
      exact (hRes.choose.contDiffOn.of_le (by exact_mod_cast (by omega : m ≤ m + 2))).contDiffAt
        (isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr (by linarith)))
    · have hR₁ : 0 < ‖x‖ + 1 := by positivity
      have hRes := (hC hR₀ hR₁ hBf hBΦ hBd f Φ d hf_supp hf_cd hΦ_supp hΦ_cd hd_supp hd_cd
        hf_sub hΦ_sub hd_sub hF_hold hΦ_hold hd_hold).2
      exact (hRes.choose.contDiffOn.of_le (by exact_mod_cast (Nat.le_succ m))).contDiffAt
        (isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr (by linarith)))
  exact ⟨fun m => (hNat m).1, fun m => (hNat m).2⟩

private lemma stress_apply_basis_norm_le {η : ℝ} (hη : 0 < η) (p : ℝ) (A : Tensor) :
    ‖stress η p A (basisVec3 2)‖ ≤ |p| + 2 * η * ‖A‖ := by
  change ‖((-p) • ContinuousLinearMap.id ℝ Cartesian + (2 * η) • strain A) (basisVec3 2)‖ ≤ _
  rw [add_apply, smul_apply, smul_apply, ContinuousLinearMap.id_apply]
  have hB : ‖basisVec3 2‖ = 1 := by simp [basisVec3]
  calc ‖(-p) • basisVec3 2 + (2 * η) • strain A (basisVec3 2)‖
      ≤ ‖(-p) • basisVec3 2‖ + ‖(2 * η) • strain A (basisVec3 2)‖ := norm_add_le _ _
    _ = |p| * ‖basisVec3 2‖ + (2 * η) * ‖strain A (basisVec3 2)‖ := by
        rw [norm_smul, norm_smul, norm_neg, Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)]
    _ ≤ |p| * 1 + (2 * η) * (‖strain A‖ * ‖basisVec3 2‖) := by
        refine add_le_add ?_ (mul_le_mul_of_nonneg_left ((strain A).le_opNorm (basisVec3 2)) (by positivity))
        rw [hB]
    _ ≤ |p| + 2 * η * ‖A‖ := by
        rw [hB, mul_one, mul_one]
        have hSt : ‖strain A‖ ≤ ‖A‖ := by
          rw [strain, norm_smul, Real.norm_of_nonneg (by norm_num)]
          calc (1 / 2 : ℝ) * ‖A + ContinuousLinearMap.adjoint A‖
              ≤ (1 / 2 : ℝ) * (‖A‖ + ‖ContinuousLinearMap.adjoint A‖) :=
                mul_le_mul_of_nonneg_left (norm_add_le _ _) (by norm_num)
            _ = ‖A‖ := by rw [(ContinuousLinearMap.adjoint : Tensor ≃ₗᵢ[ℝ] Tensor).norm_map A]; ring
        linarith [mul_le_mul_of_nonneg_left hSt (by positivity : 0 ≤ 2 * η)]

private def ForceBallBound (R₀ β : ℝ) (f : Cartesian → Cartesian) (Bf : ℝ) : ℕ → Prop
  | 0 => ∀ x : Cartesian, ‖f x‖ ≤ Bf
  | m + 1 => HolderData (ball (0 : Cartesian) R₀) f m β Bf

private structure ApproxHalfSpacePair (η β : ℝ) (k : ℕ) (R₀ B_tot : ℝ)
    (f : Cartesian → Cartesian) (Φ : Cartesian → Tensor) (d : Cartesian → ℝ)
    (b : Plane → Cartesian) (n : ℕ) where
  u : Cartesian → Cartesian
  p : Cartesian → ℝ
  C_h : ℝ
  C_e : ℝ
  hCh_nn : 0 ≤ C_h
  hCe_nn : 0 ≤ C_e
  hu_cd : ContDiffOn ℝ (k + 1) u closedHalfSpace
  hp_cd : ContDiffOn ℝ k p closedHalfSpace
  hu_bd : ∀ j ≤ k + 1, ∀ x ∈ closedHalfSpace, ‖iteratedFDerivWithin ℝ j u closedHalfSpace x‖ ≤ C_h * B_tot
  hu_hold : ∀ x ∈ closedHalfSpace, ∀ y ∈ closedHalfSpace,
    ‖iteratedFDerivWithin ℝ (k + 1) u closedHalfSpace x -
        iteratedFDerivWithin ℝ (k + 1) u closedHalfSpace y‖ ≤ C_h * B_tot * dist x y ^ β
  hp_bd : ∀ j ≤ k, ∀ x ∈ closedHalfSpace, ‖iteratedFDerivWithin ℝ j p closedHalfSpace x‖ ≤ C_h * B_tot
  hp_hold : ∀ x ∈ closedHalfSpace, ∀ y ∈ closedHalfSpace,
    ‖iteratedFDerivWithin ℝ k p closedHalfSpace x -
        iteratedFDerivWithin ℝ k p closedHalfSpace y‖ ≤ C_h * B_tot * dist x y ^ β
  hu_vel6 : eLpNorm u 6 (volume.restrict halfSpace) ≤ ENNReal.ofReal (C_e * B_tot)
  hu_grad2 : eLpNorm (fderiv ℝ u) 2 (volume.restrict halfSpace) ≤ ENNReal.ofReal (C_e * B_tot)
  hp_2 : eLpNorm p 2 (volume.restrict halfSpace) ≤ ENNReal.ofReal (C_e * B_tot)
  hDiv : ∀ x ∈ halfSpace, divergenceOf (fderiv ℝ u x) = d x
  hWeak : ∀ ψ : Cartesian → Cartesian, ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ →
    tsupport ψ ⊆ closedBall (0 : Cartesian) ((n : ℝ) + 1) →
    ∫ x in halfSpace, frobeniusPairing (stress η (p x) (fderiv ℝ u x) + Φ x) (fderiv ℝ ψ x) =
      (∫ x in halfSpace, ⟪f x, ψ x⟫_ℝ) + ∫ z' : Plane, ⟪b z', ψ (toHalfSpace z' 0)⟫_ℝ

private lemma compact_tsupport_global_bounds {E F : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {k : ℕ} {R₀ β B : ℝ} (hR₀ : 0 < R₀) (hβ₀ : 0 ≤ β) (hB : 0 ≤ B)
    {f : E → F} (hf_cd : ContDiff ℝ k f)
    (hTsupp : tsupport f ⊆ ball (0 : E) R₀)
    (hBall : HolderData (ball (0 : E) R₀) f k β B) :
    (∀ j ≤ k, ∀ x : E, ‖iteratedFDeriv ℝ j f x‖ ≤ B) ∧
    (∀ x y : E, ‖iteratedFDeriv ℝ k f x - iteratedFDeriv ℝ k f y‖ ≤ B * dist x y ^ β) := by
  have hVanish (j : ℕ) (x : E) (hx : x ∉ ball (0 : E) R₀) : iteratedFDeriv ℝ j f x = 0 := by
    have hxNot : x ∉ tsupport f := fun h => hx (hTsupp h)
    have hEv : f =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp hxNot
    rw [(hEv.iteratedFDeriv ℝ j).eq_of_nhds]
    simp
  rcases hBall with ⟨J, M, H, hBd, hSum⟩
  have hM_le (j : ℕ) (hj : j ≤ k) : M j ≤ B := by
    calc M j ≤ ∑ i ∈ Finset.range (k + 1), M i :=
          Finset.single_le_sum (fun i hi => hBd.M_nonneg i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)))
            (Finset.mem_range.mpr (Nat.lt_succ_iff.mpr hj))
      _ ≤ (∑ i ∈ Finset.range (k + 1), M i) + H := le_add_of_nonneg_right hBd.H_nonneg
      _ ≤ B := hSum
  have hH_le : H ≤ B := by
    have hS_nn : 0 ≤ ∑ i ∈ Finset.range (k + 1), M i :=
      Finset.sum_nonneg fun i hi => hBd.M_nonneg i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
    linarith [hSum]
  have hJet_eq (j : ℕ) (hj : j ≤ k) (x : E) (hx : x ∈ ball (0 : E) R₀) :
      iteratedFDeriv ℝ j f x = J.jet j x := by
    rw [← iteratedFDerivWithin_of_isOpen j isOpen_ball hx]
    exact (J.agree j hj hx).symm
  have hJet_bd : ∀ j ≤ k, ∀ x : E, ‖iteratedFDeriv ℝ j f x‖ ≤ B := fun j hj x => by
    by_cases hx : x ∈ ball (0 : E) R₀
    · rw [hJet_eq j hj x hx]
      exact (hBd.jet_le j hj x (subset_closure hx)).trans (hM_le j hj)
    · rw [hVanish j x hx, norm_zero]
      exact hB
  have hJet_bdy (z : E) (hz : ‖z‖ = R₀) : J.jet k z = 0 := by
    have hz_cl : z ∈ closure (ball (0 : E) R₀) := by
      rw [closure_ball (0 : E) hR₀.ne', mem_closedBall_zero_iff]
      exact hz.le
    have hz_not : z ∉ ball (0 : E) R₀ := by rw [mem_ball_zero_iff]; linarith
    have hLim_J : Tendsto (fun t : ℝ => J.jet k (t • z)) (𝓝[<] (1 : ℝ)) (𝓝 (J.jet k z)) := by
      have hContAt : ContinuousWithinAt (J.jet k) (closure (ball (0 : E) R₀)) z :=
        J.continuous k le_rfl z hz_cl
      have hT_line : Tendsto (fun t : ℝ => t • z) (𝓝[<] (1 : ℝ)) (𝓝[closure (ball (0 : E) R₀)] z) := by
        have hTZ : Continuous (fun t : ℝ => t • z) := continuous_id.smul continuous_const
        have hLim_t : Tendsto (fun t : ℝ => t • z) (𝓝[<] (1 : ℝ)) (𝓝 ((1 : ℝ) • z)) :=
          hTZ.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
        rw [one_smul] at hLim_t
        refine tendsto_nhdsWithin_iff.mpr ⟨hLim_t, ?_⟩
        filter_upwards [Ioo_mem_nhdsLT (zero_lt_one)] with t ht
        apply subset_closure
        rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg ht.1.le, hz]
        exact mul_lt_of_lt_one_left hR₀ ht.2
      exact hContAt.tendsto.comp hT_line
    have hLim_f : Tendsto (fun t : ℝ => iteratedFDeriv ℝ k f (t • z)) (𝓝[<] (1 : ℝ)) (𝓝 (iteratedFDeriv ℝ k f z)) := by
      have hC := (hf_cd.continuous_iteratedFDeriv (by exact_mod_cast le_rfl)).continuousAt (x := z)
      have hTZ : Continuous (fun t : ℝ => t • z) := continuous_id.smul continuous_const
      have hLim_t : Tendsto (fun t : ℝ => t • z) (𝓝[<] (1 : ℝ)) (𝓝 ((1 : ℝ) • z)) :=
        hTZ.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      rw [one_smul] at hLim_t
      exact hC.tendsto.comp hLim_t
    have hEq_ev : (fun t : ℝ => J.jet k (t • z)) =ᶠ[𝓝[<] (1 : ℝ)] fun t : ℝ => iteratedFDeriv ℝ k f (t • z) := by
      filter_upwards [Ioo_mem_nhdsLT (zero_lt_one)] with t ht
      have ht_ball : t • z ∈ ball (0 : E) R₀ := by
        rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg ht.1.le, hz]
        exact mul_lt_of_lt_one_left hR₀ ht.2
      exact (hJet_eq k le_rfl (t • z) ht_ball).symm
    rw [tendsto_nhds_unique (hLim_J.congr' hEq_ev) hLim_f, hVanish k z hz_not]
  refine ⟨hJet_bd, fun x y => ?_⟩
  by_cases hxy : x = y
  · subst hxy
    simp only [sub_self, norm_zero, dist_self]
    exact mul_nonneg hB (Real.rpow_nonneg le_rfl _)
  · by_cases hx : x ∈ ball (0 : E) R₀ <;> by_cases hy : y ∈ ball (0 : E) R₀
    · rw [hJet_eq k le_rfl x hx, hJet_eq k le_rfl y hy]
      exact (hBd.increment_le x (subset_closure hx) y (subset_closure hy) hxy).trans
        (mul_le_mul_of_nonneg_right hH_le (Real.rpow_nonneg dist_nonneg _))
    · rw [hVanish k y hy, sub_zero]
      have hx_lt : ‖x‖ < R₀ := mem_ball_zero_iff.mp hx
      have hy_ge : R₀ ≤ ‖y‖ := not_lt.mp (mem_ball_zero_iff.not.mp hy)
      let φ : ℝ → ℝ := fun t => ‖(1 - t) • x + t • y‖
      have hφ_cont : ContinuousOn φ (Icc 0 1) :=
        (((continuous_const.sub continuous_id).smul continuous_const).add
          (continuous_id.smul continuous_const)).norm.continuousOn
      have hφ0 : φ 0 ≤ R₀ := by simpa [φ] using hx_lt.le
      have hφ1 : R₀ ≤ φ 1 := by simpa [φ] using hy_ge
      obtain ⟨t, ht, hNorm_z⟩ := intermediate_value_Icc zero_le_one hφ_cont ⟨hφ0, hφ1⟩
      let z := (1 - t) • x + t • y
      change ‖z‖ = R₀ at hNorm_z
      have hz_cl : z ∈ closure (ball (0 : E) R₀) := by
        rw [closure_ball (0 : E) hR₀.ne', mem_closedBall_zero_iff]; exact hNorm_z.le
      have hz_dist : dist x z ≤ dist x y := by
        have hSub : x - z = t • (x - y) := by
          dsimp [z]; rw [sub_smul, one_smul, smul_sub]; abel
        rw [dist_eq_norm, dist_eq_norm, hSub, norm_smul, Real.norm_of_nonneg ht.1]
        exact mul_le_of_le_one_left (norm_nonneg _) ht.2
      by_cases hxz : x = z
      · exfalso; rw [← hxz] at hNorm_z; linarith
      · rw [hJet_eq k le_rfl x hx]
        calc ‖J.jet k x‖ = ‖J.jet k x - J.jet k z‖ := by rw [hJet_bdy z hNorm_z, sub_zero]
          _ ≤ H * dist x z ^ β := hBd.increment_le x (subset_closure hx) z hz_cl hxz
          _ ≤ B * dist x y ^ β := mul_le_mul hH_le
              (Real.rpow_le_rpow dist_nonneg hz_dist hβ₀) (Real.rpow_nonneg dist_nonneg _) hB
    · rw [hVanish k x hx, zero_sub, norm_neg]
      have hy_lt : ‖y‖ < R₀ := mem_ball_zero_iff.mp hy
      have hx_ge : R₀ ≤ ‖x‖ := not_lt.mp (mem_ball_zero_iff.not.mp hx)
      let φ : ℝ → ℝ := fun t => ‖(1 - t) • y + t • x‖
      have hφ_cont : ContinuousOn φ (Icc 0 1) :=
        (((continuous_const.sub continuous_id).smul continuous_const).add
          (continuous_id.smul continuous_const)).norm.continuousOn
      have hφ0 : φ 0 ≤ R₀ := by simpa [φ] using hy_lt.le
      have hφ1 : R₀ ≤ φ 1 := by simpa [φ] using hx_ge
      obtain ⟨t, ht, hNorm_z⟩ := intermediate_value_Icc zero_le_one hφ_cont ⟨hφ0, hφ1⟩
      let z := (1 - t) • y + t • x
      change ‖z‖ = R₀ at hNorm_z
      have hz_cl : z ∈ closure (ball (0 : E) R₀) := by
        rw [closure_ball (0 : E) hR₀.ne', mem_closedBall_zero_iff]; exact hNorm_z.le
      have hz_dist : dist y z ≤ dist x y := by
        have hSub : y - z = t • (y - x) := by
          dsimp [z]; rw [sub_smul, one_smul, smul_sub]; abel
        rw [dist_eq_norm, dist_comm x y, dist_eq_norm, hSub, norm_smul, Real.norm_of_nonneg ht.1]
        exact mul_le_of_le_one_left (norm_nonneg _) ht.2
      by_cases hyz : y = z
      · exfalso; rw [← hyz] at hNorm_z; linarith
      · rw [hJet_eq k le_rfl y hy]
        calc ‖J.jet k y‖ = ‖J.jet k y - J.jet k z‖ := by rw [hJet_bdy z hNorm_z, sub_zero]
          _ ≤ H * dist y z ^ β := hBd.increment_le y (subset_closure hy) z hz_cl hyz
          _ ≤ B * dist x y ^ β := mul_le_mul hH_le
              (Real.rpow_le_rpow dist_nonneg hz_dist hβ₀) (Real.rpow_nonneg dist_nonneg _) hB
    · rw [hVanish k x hx, hVanish k y hy, sub_self, norm_zero]
      exact mul_nonneg hB (Real.rpow_nonneg dist_nonneg _)

private lemma holder_global_of_all_balls {E F : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {k : ℕ} {β B : ℝ} (hB : 0 ≤ B)
    {f : E → F} (_hf_cd : ContDiff ℝ k f)
    (hBalls : ∀ R₁ : ℝ, 0 < R₁ → HolderData (ball (0 : E) R₁) f k β B) :
    (∀ j ≤ k, ∀ x : E, ‖iteratedFDeriv ℝ j f x‖ ≤ B) ∧
    (∀ x y : E, ‖iteratedFDeriv ℝ k f x - iteratedFDeriv ℝ k f y‖ ≤ B * dist x y ^ β) := by
  refine ⟨fun j hj x => ?_, fun x y => ?_⟩
  · let R₁ := ‖x‖ + 1
    obtain ⟨J, M, H, hBd, hSum⟩ := hBalls R₁ (by positivity)
    have hx : x ∈ ball (0 : E) R₁ := mem_ball_zero_iff.mpr (by dsimp [R₁]; linarith)
    rw [← iteratedFDerivWithin_of_isOpen j isOpen_ball hx, ← J.agree j hj hx]
    have hM_le : M j ≤ B := by
      calc M j ≤ ∑ i ∈ Finset.range (k + 1), M i :=
            Finset.single_le_sum (fun i hi => hBd.M_nonneg i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)))
              (Finset.mem_range.mpr (Nat.lt_succ_iff.mpr hj))
        _ ≤ (∑ i ∈ Finset.range (k + 1), M i) + H := le_add_of_nonneg_right hBd.H_nonneg
        _ ≤ B := hSum
    exact (hBd.jet_le j hj x (subset_closure hx)).trans hM_le
  · by_cases hxy : x = y
    · subst hxy
      simp only [sub_self, norm_zero, dist_self]
      exact mul_nonneg hB (Real.rpow_nonneg le_rfl _)
    · let R₁ := max ‖x‖ ‖y‖ + 1
      obtain ⟨J, M, H, hBd, hSum⟩ := hBalls R₁ (by positivity)
      have hx : x ∈ ball (0 : E) R₁ := mem_ball_zero_iff.mpr (by dsimp [R₁]; linarith [le_max_left ‖x‖ ‖y‖])
      have hy : y ∈ ball (0 : E) R₁ := mem_ball_zero_iff.mpr (by dsimp [R₁]; linarith [le_max_right ‖x‖ ‖y‖])
      rw [← iteratedFDerivWithin_of_isOpen k isOpen_ball hx, ← J.agree k le_rfl hx,
        ← iteratedFDerivWithin_of_isOpen k isOpen_ball hy, ← J.agree k le_rfl hy]
      have hH_le : H ≤ B := by
        have hS_nn : 0 ≤ ∑ i ∈ Finset.range (k + 1), M i :=
          Finset.sum_nonneg fun i hi => hBd.M_nonneg i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
        linarith [hSum]
      exact (hBd.increment_le x (subset_closure hx) y (subset_closure hy) hxy).trans
        (mul_le_mul_of_nonneg_right hH_le (Real.rpow_nonneg dist_nonneg _))

private lemma approxHalfSpace_sum_holder {F : Type}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {k : ℕ} {β K₁ K₂ B : ℝ} {v w : Cartesian → F}
    (hv_cd : ContDiff ℝ k v) (hw_cd : ContDiffOn ℝ k w closedHalfSpace)
    (hv_bd : ∀ j ≤ k, ∀ x : Cartesian, ‖iteratedFDeriv ℝ j v x‖ ≤ K₁ * B)
    (hv_hold : ∀ x y : Cartesian,
      ‖iteratedFDeriv ℝ k v x - iteratedFDeriv ℝ k v y‖ ≤ K₁ * B * dist x y ^ β)
    (hw_bd : ∀ j ≤ k, ∀ x ∈ closedHalfSpace,
      ‖iteratedFDerivWithin ℝ j w closedHalfSpace x‖ ≤ K₂ * B)
    (hw_hold : ∀ x ∈ closedHalfSpace, ∀ y ∈ closedHalfSpace,
      ‖iteratedFDerivWithin ℝ k w closedHalfSpace x -
          iteratedFDerivWithin ℝ k w closedHalfSpace y‖ ≤ K₂ * B * dist x y ^ β) :
    ContDiffOn ℝ k (fun x => v x + w x) closedHalfSpace ∧
    (∀ j ≤ k, ∀ x ∈ closedHalfSpace,
      ‖iteratedFDerivWithin ℝ j (fun x => v x + w x) closedHalfSpace x‖ ≤ (K₁ + K₂) * B) ∧
    (∀ x ∈ closedHalfSpace, ∀ y ∈ closedHalfSpace,
      ‖iteratedFDerivWithin ℝ k (fun x => v x + w x) closedHalfSpace x -
          iteratedFDerivWithin ℝ k (fun x => v x + w x) closedHalfSpace y‖ ≤
        (K₁ + K₂) * B * dist x y ^ β) := by
  have hCD : ContDiffOn ℝ k (fun x => v x + w x) closedHalfSpace := hv_cd.contDiffOn.add hw_cd
  have hIter (j : ℕ) (hj : j ≤ k) (x : Cartesian) (hx : x ∈ closedHalfSpace) :
      iteratedFDerivWithin ℝ j v closedHalfSpace x = iteratedFDeriv ℝ j v x :=
    iteratedFDerivWithin_eq_iteratedFDeriv uniqueDiffOn_closedHalfSpace
      ((hv_cd.of_le (by exact_mod_cast hj)).contDiffAt) hx
  refine ⟨hCD, ?_, ?_⟩
  · intro j hj x hx
    rw [iteratedFDerivWithin_add_closedHalfSpace hv_cd.contDiffOn hw_cd j hj x hx, hIter j hj x hx]
    have hSum := add_le_add (hv_bd j hj x) (hw_bd j hj x hx)
    rw [← add_mul] at hSum
    exact (norm_add_le _ _).trans hSum
  · intro x hx y hy
    rw [iteratedFDerivWithin_add_closedHalfSpace hv_cd.contDiffOn hw_cd k le_rfl x hx,
      iteratedFDerivWithin_add_closedHalfSpace hv_cd.contDiffOn hw_cd k le_rfl y hy,
      hIter k le_rfl x hx, hIter k le_rfl y hy]
    have hRe : (iteratedFDeriv ℝ k v x + iteratedFDerivWithin ℝ k w closedHalfSpace x) -
          (iteratedFDeriv ℝ k v y + iteratedFDerivWithin ℝ k w closedHalfSpace y) =
        (iteratedFDeriv ℝ k v x - iteratedFDeriv ℝ k v y) +
          (iteratedFDerivWithin ℝ k w closedHalfSpace x -
            iteratedFDerivWithin ℝ k w closedHalfSpace y) := by abel
    rw [hRe]
    have hSum := add_le_add (hv_hold x y) (hw_hold x hx y hy)
    rw [← add_mul, ← add_mul] at hSum
    exact (norm_add_le _ _).trans hSum

private lemma holder0_of_contDiff_global {E F : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {k : ℕ} {β M : ℝ} (hβ₀ : 0 < β) (hβ₁ : β < 1) (hM : 0 ≤ M)
    {g : E → F} (hg_cd : ContDiff ℝ (⊤ : ℕ∞) g)
    (hg_bd : ∀ j ≤ k, ∀ x : E, ‖iteratedFDeriv ℝ j g x‖ ≤ M)
    (hg_hold : ∀ a b : E, ‖iteratedFDeriv ℝ k g a - iteratedFDeriv ℝ k g b‖ ≤ M * dist a b ^ β) :
    ∀ a b : E, ‖g a - g b‖ ≤ (2 * M) * dist a b ^ β := by
  intro a b
  cases k with
  | zero =>
    have h0 := hg_hold a b
    have hN : ‖g a - g b‖ = ‖iteratedFDeriv ℝ 0 g a - iteratedFDeriv ℝ 0 g b‖ := by
      let e0 := continuousMultilinearCurryFin0 ℝ E F
      have hEq : g a - g b = e0 (iteratedFDeriv ℝ 0 g a - iteratedFDeriv ℝ 0 g b) := by
        rw [e0.map_sub]; rfl
      rw [hEq, e0.norm_map]
    rw [hN]
    have hTwo : M ≤ 2 * M := le_mul_of_one_le_left hM (by norm_num : (1 : ℝ) ≤ 2)
    exact h0.trans (mul_le_mul_of_nonneg_right hTwo (Real.rpow_nonneg dist_nonneg _))
  | succ m =>
    by_cases h1 : dist a b ≤ 1
    · have hDiff : ∀ z : E, HasFDerivAt g (fderiv ℝ g z) z := fun z =>
        (hg_cd.differentiable (by norm_num) z).hasFDerivAt
      have hFbd : ∀ z ∈ (univ : Set E), ‖fderiv ℝ g z‖ ≤ M := fun z _ => by
        have h1b := hg_bd 1 (Nat.succ_le_succ (Nat.zero_le m)) z
        rwa [norm_iteratedFDeriv_one] at h1b
      have hLip : ‖g a - g b‖ ≤ M * dist a b := by
        have hMVT := convex_univ.norm_image_sub_le_of_norm_hasFDerivWithin_le
          (fun z _ => (hDiff z).hasFDerivWithinAt) hFbd (mem_univ b) (mem_univ a)
        rwa [← dist_eq_norm a b] at hMVT
      have hPow : dist a b ≤ dist a b ^ β := by
        by_cases h0 : dist a b = 0
        · rw [h0]; simp [Real.zero_rpow hβ₀.ne']
        · have hPos : 0 < dist a b := lt_of_le_of_ne dist_nonneg (Ne.symm h0)
          calc dist a b = dist a b ^ (1 - β) * dist a b ^ β := by
                rw [← Real.rpow_add hPos, sub_add_cancel, Real.rpow_one]
            _ ≤ 1 ^ (1 - β) * dist a b ^ β :=
                mul_le_mul_of_nonneg_right
                  ((Real.rpow_le_one dist_nonneg h1 (sub_nonneg.mpr hβ₁.le)).trans_eq
                    (Real.one_rpow _).symm)
                  (Real.rpow_nonneg dist_nonneg _)
            _ = dist a b ^ β := by rw [Real.one_rpow, one_mul]
      have hTwo : M ≤ 2 * M := le_mul_of_one_le_left hM (by norm_num : (1 : ℝ) ≤ 2)
      exact hLip.trans ((mul_le_mul_of_nonneg_left hPow hM).trans
        (mul_le_mul_of_nonneg_right hTwo (Real.rpow_nonneg dist_nonneg _)))
    · rw [not_le] at h1
      have hPow : 1 ≤ dist a b ^ β := Real.one_le_rpow h1.le hβ₀.le
      have ha : ‖g a‖ ≤ M := by
        have := hg_bd 0 (Nat.zero_le _) a
        rwa [norm_iteratedFDeriv_zero] at this
      have hb : ‖g b‖ ≤ M := by
        have := hg_bd 0 (Nat.zero_le _) b
        rwa [norm_iteratedFDeriv_zero] at this
      calc ‖g a - g b‖ ≤ ‖g a‖ + ‖g b‖ := norm_sub_le _ _
        _ ≤ M + M := add_le_add ha hb
        _ = (2 * M) * 1 := by ring
        _ ≤ (2 * M) * dist a b ^ β := mul_le_mul_of_nonneg_left hPow (by positivity)

private lemma stress_add_linear (η p₁ p₂ : ℝ) (G₁ G₂ : Tensor) :
    stress η (p₁ + p₂) (G₁ + G₂) = stress η p₁ G₁ + stress η p₂ G₂ := by
  refine ContinuousLinearMap.ext fun v0 => ?_
  simp only [stress, strain, map_add, add_apply, smul_apply, ContinuousLinearMap.id_apply,
    neg_add, add_smul, smul_add]
  abel

private lemma continuous_toHalfSpace_zero : Continuous fun z' : Plane => toHalfSpace z' 0 := by
  let toHS : Plane →L[ℝ] Cartesian := toHalfSpaceCLM.comp (ContinuousLinearMap.inl ℝ Plane ℝ)
  have hEq : (fun z' : Plane => toHalfSpace z' 0) = toHS := by
    ext z' i
    fin_cases i <;> rfl
  rw [hEq]
  exact toHS.continuous

private lemma integrable_plane_compact {n : ℕ} {ψ : Cartesian → Cartesian}
    (hψ_cont : Continuous ψ)
    (hψ_ball : tsupport ψ ⊆ closedBall (0 : Cartesian) ((n : ℝ) + 1))
    (h : Plane → Cartesian) (hh : Continuous h) :
    Integrable (fun z' : Plane => ⟪h z', ψ (toHalfSpace z' 0)⟫_ℝ) volume := by
  have hCont : Continuous (fun z' : Plane => ⟪h z', ψ (toHalfSpace z' 0)⟫_ℝ) :=
    hh.inner (hψ_cont.comp continuous_toHalfSpace_zero)
  refine hCont.integrable_of_hasCompactSupport ?_
  refine (isCompact_closedBall (0 : Plane) ((n : ℝ) + 1)).of_isClosed_subset (isClosed_tsupport _) ?_
  refine closure_minimal (fun z' hz => ?_) isClosed_closedBall
  rw [mem_closedBall_zero_iff]
  by_contra hlt
  apply hz
  have hNot : toHalfSpace z' 0 ∉ tsupport ψ := fun hm =>
    (not_le_of_gt (not_le.mp hlt)) (by
      rw [← norm_toHalfSpace_zero z']
      exact mem_closedBall_zero_iff.mp (hψ_ball hm))
  dsimp only
  rw [image_eq_zero_of_notMem_tsupport hNot, inner_zero_right]

private lemma frobeniusPairing_add_left (A B C : Tensor) :
    frobeniusPairing (A + B) C = frobeniusPairing A C + frobeniusPairing B C := by
  simp only [frobeniusPairing, add_apply, inner_add_left, Finset.sum_add_distrib]

private lemma approxHalfSpace_integrable_stress (η : ℝ)
    {v : Cartesian → Cartesian} {π : Cartesian → ℝ}
    {Φ : Cartesian → Tensor} {ψ : Cartesian → Cartesian}
    (hπ_2_mem : MemLp π 2 (volume.restrict halfSpace))
    (hv_grad2_mem : MemLp (fderiv ℝ v) 2 (volume.restrict halfSpace))
    (hΦ_2_mem : MemLp Φ 2 (volume.restrict halfSpace))
    (hψ_cd : ContDiff ℝ (⊤ : ℕ∞) ψ) (hψ_supp : HasCompactSupport ψ) :
    Integrable (fun x => frobeniusPairing (stress η (π x) (fderiv ℝ v x) + Φ x) (fderiv ℝ ψ x))
      (volume.restrict halfSpace) := by
  have hB2 : MemLp (fderiv ℝ ψ) 2 (volume.restrict halfSpace) :=
    ((hψ_cd.continuous_fderiv (by simp)).memLp_of_hasCompactSupport (hψ_supp.fderiv ℝ)).restrict halfSpace
  have hEq : (fun x => frobeniusPairing (stress η (π x) (fderiv ℝ v x) + Φ x) (fderiv ℝ ψ x)) =
      fun x => frobeniusPairing (stress η (π x) (fderiv ℝ v x)) (fderiv ℝ ψ x) +
        frobeniusPairing (Φ x) (fderiv ℝ ψ x) :=
    funext fun x => frobeniusPairing_add_left _ _ _
  rw [hEq]
  exact (integrable_frobeniusPairing_halfSpace
      (memLp_stress_halfSpace (η := η) hπ_2_mem hv_grad2_mem) hB2).add
    (integrable_frobeniusPairing_halfSpace hΦ_2_mem hB2)

private lemma approxHalfSpace_split_lhs {η : ℝ}
    {v w : Cartesian → Cartesian} {π q : Cartesian → ℝ}
    {Φ : Cartesian → Tensor} {ψ : Cartesian → Cartesian}
    (hπ_2_mem : MemLp π 2 (volume.restrict halfSpace))
    (hv_grad2_mem : MemLp (fderiv ℝ v) 2 (volume.restrict halfSpace))
    (hΦ_2_mem : MemLp Φ 2 (volume.restrict halfSpace))
    (hq_2_mem : MemLp q 2 (volume.restrict halfSpace))
    (hw_grad2_mem : MemLp (fderiv ℝ w) 2 (volume.restrict halfSpace))
    (hψ_cd : ContDiff ℝ (⊤ : ℕ∞) ψ) (hψ_supp : HasCompactSupport ψ)
    (hu_grad_ae : fderiv ℝ (fun x => v x + w x) =ᵐ[volume.restrict halfSpace]
      fun x => fderiv ℝ v x + fderiv ℝ w x) :
    ∫ x in halfSpace, frobeniusPairing
        (stress η (π x + q x) (fderiv ℝ (fun x => v x + w x) x) + Φ x) (fderiv ℝ ψ x) =
      (∫ x in halfSpace, frobeniusPairing (stress η (π x) (fderiv ℝ v x) + Φ x) (fderiv ℝ ψ x)) +
      ∫ x in halfSpace, frobeniusPairing (stress η (q x) (fderiv ℝ w x)) (fderiv ℝ ψ x) := by
  have hI1 := approxHalfSpace_integrable_stress η hπ_2_mem hv_grad2_mem hΦ_2_mem hψ_cd hψ_supp
  have hB2 : MemLp (fderiv ℝ ψ) 2 (volume.restrict halfSpace) :=
    ((hψ_cd.continuous_fderiv (by simp)).memLp_of_hasCompactSupport (hψ_supp.fderiv ℝ)).restrict halfSpace
  have hI2 := integrable_frobeniusPairing_halfSpace
    (memLp_stress_halfSpace (η := η) hq_2_mem hw_grad2_mem) hB2
  have hSplit_int : (fun x => frobeniusPairing
        (stress η (π x + q x) (fderiv ℝ (fun x => v x + w x) x) + Φ x) (fderiv ℝ ψ x))
      =ᵐ[volume.restrict halfSpace] fun x =>
        frobeniusPairing (stress η (π x) (fderiv ℝ v x) + Φ x) (fderiv ℝ ψ x) +
        frobeniusPairing (stress η (q x) (fderiv ℝ w x)) (fderiv ℝ ψ x) := by
    filter_upwards [hu_grad_ae] with x hGx
    have hSt : stress η (π x + q x) (fderiv ℝ (fun x => v x + w x) x) + Φ x =
        (stress η (π x) (fderiv ℝ v x) + Φ x) + stress η (q x) (fderiv ℝ w x) := by
      rw [hGx, stress_add_linear, add_right_comm]
    rw [hSt, frobeniusPairing_add_left]
  exact (integral_congr_ae hSplit_int).trans (integral_add hI1 hI2)

private lemma approxHalfSpace_cancel_plane {n : ℕ}
    {S0 b g : Plane → Cartesian} {ψ : Cartesian → Cartesian}
    (hS0_cont : Continuous S0) (hg_cont : Continuous g) (hψ_cont : Continuous ψ)
    (hψ_ball : tsupport ψ ⊆ closedBall (0 : Cartesian) ((n : ℝ) + 1))
    (hg_eq : ∀ z' : Plane, ‖z'‖ ≤ (n : ℝ) + 1 → g z' = S0 z' + b z') :
    -(∫ z' : Plane, ⟪S0 z', ψ (toHalfSpace z' 0)⟫_ℝ) +
      ∫ z' : Plane, ⟪g z', ψ (toHalfSpace z' 0)⟫_ℝ = ∫ z' : Plane, ⟪b z', ψ (toHalfSpace z' 0)⟫_ℝ := by
  have hP1 := integrable_plane_compact hψ_cont hψ_ball S0 hS0_cont
  have hP2 := integrable_plane_compact hψ_cont hψ_ball g hg_cont
  rw [add_comm, ← sub_eq_add_neg, ← integral_sub hP2 hP1]
  refine integral_congr_ae (Eventually.of_forall fun z' => ?_)
  dsimp only
  rw [← inner_sub_left]
  by_cases hz : ‖z'‖ ≤ (n : ℝ) + 1
  · rw [hg_eq z' hz, add_sub_cancel_left]
  · have hNot : toHalfSpace z' 0 ∉ tsupport ψ := fun hm =>
      (not_le_of_gt (not_le.mp hz)) (by
        rw [← norm_toHalfSpace_zero z']
        exact mem_closedBall_zero_iff.mp (hψ_ball hm))
    rw [image_eq_zero_of_notMem_tsupport hNot, inner_zero_right, inner_zero_right]

private lemma approxHalfSpace_weak {η : ℝ} {n : ℕ}
    {v w : Cartesian → Cartesian} {π q : Cartesian → ℝ}
    {f : Cartesian → Cartesian} {Φ : Cartesian → Tensor} {b g : Plane → Cartesian}
    (hS_cont : Continuous fun x => stress η (π x) (fderiv ℝ v x) + Φ x)
    (hg_cont : Continuous g)
    (hπ_2_mem : MemLp π 2 (volume.restrict halfSpace))
    (hv_grad2_mem : MemLp (fderiv ℝ v) 2 (volume.restrict halfSpace))
    (hΦ_2_mem : MemLp Φ 2 (volume.restrict halfSpace))
    (hq_2_mem : MemLp q 2 (volume.restrict halfSpace))
    (hw_grad2_mem : MemLp (fderiv ℝ w) 2 (volume.restrict halfSpace))
    (hu_grad_ae : fderiv ℝ (fun x => v x + w x) =ᵐ[volume.restrict halfSpace]
      fun x => fderiv ℝ v x + fderiv ℝ w x)
    (hg_eq : ∀ z' : Plane, ‖z'‖ ≤ (n : ℝ) + 1 →
      g z' = (stress η (π (toHalfSpace z' 0)) (fderiv ℝ v (toHalfSpace z' 0)) + Φ (toHalfSpace z' 0))
          (basisVec3 2) + b z')
    (hW1 : ∀ ψ : Cartesian → Cartesian, ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ →
      ∫ x in halfSpace, frobeniusPairing (stress η (π x) (fderiv ℝ v x) + Φ x) (fderiv ℝ ψ x) =
        (∫ x in halfSpace, ⟪f x, ψ x⟫_ℝ) -
          ∫ z' : Plane, ⟪(stress η (π (toHalfSpace z' 0)) (fderiv ℝ v (toHalfSpace z' 0)) +
              Φ (toHalfSpace z' 0)) (basisVec3 2), ψ (toHalfSpace z' 0)⟫_ℝ)
    (hW2 : ∀ ψ : Cartesian → Cartesian, ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ →
      ∫ x in halfSpace, frobeniusPairing (stress η (q x) (fderiv ℝ w x)) (fderiv ℝ ψ x) =
        ∫ z' : Plane, ⟪g z', ψ (toHalfSpace z' 0)⟫_ℝ) :
    ∀ ψ : Cartesian → Cartesian, ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ →
      tsupport ψ ⊆ closedBall (0 : Cartesian) ((n : ℝ) + 1) →
      ∫ x in halfSpace, frobeniusPairing
          (stress η (π x + q x) (fderiv ℝ (fun x => v x + w x) x) + Φ x) (fderiv ℝ ψ x) =
        (∫ x in halfSpace, ⟪f x, ψ x⟫_ℝ) + ∫ z' : Plane, ⟪b z', ψ (toHalfSpace z' 0)⟫_ℝ := by
  intro ψ hψ_cd hψ_supp hψ_ball
  have hVol_split := approxHalfSpace_split_lhs (η := η) (Φ := Φ) hπ_2_mem hv_grad2_mem hΦ_2_mem
    hq_2_mem hw_grad2_mem hψ_cd hψ_supp hu_grad_ae
  have hS0_cont : Continuous fun z' : Plane =>
      (stress η (π (toHalfSpace z' 0)) (fderiv ℝ v (toHalfSpace z' 0)) + Φ (toHalfSpace z' 0))
        (basisVec3 2) :=
    ((ContinuousLinearMap.apply ℝ Cartesian (basisVec3 2)).continuous.comp hS_cont).comp
      continuous_toHalfSpace_zero
  have hCancel := approxHalfSpace_cancel_plane hS0_cont hg_cont hψ_cd.continuous hψ_ball hg_eq
  rw [hVol_split, hW1 ψ hψ_cd hψ_supp, hW2 ψ hψ_cd hψ_supp, sub_eq_add_neg, add_assoc, hCancel]

private noncomputable def wsBaseConst (η β : ℝ) (hη : 0 < η) (hβ₀ : 0 < β) (hβ₁ : β < 1) : ℕ → ℝ
  | 0 => (wholeSpace_holder_zero hη hβ₀ hβ₁).choose
  | m + 1 => (wholeSpace_holder_force_succ hη m hβ₀ hβ₁).choose

private lemma wsBaseConst_nonneg (η β : ℝ) (hη : 0 < η) (hβ₀ : 0 < β) (hβ₁ : β < 1) :
    ∀ k : ℕ, 0 ≤ wsBaseConst η β hη hβ₀ hβ₁ k
  | 0 => (wholeSpace_holder_zero hη hβ₀ hβ₁).choose_spec.1
  | m + 1 => (wholeSpace_holder_force_succ hη m hβ₀ hβ₁).choose_spec.1

private lemma exists_approxHalfSpacePair_consts {η β : ℝ} (hη : 0 < η) (hβ₀ : 0 < β) (hβ₁ : β < 1)
    (k : ℕ) {R₀ : ℝ} (hR₀ : 0 < R₀) :
    ∃ C_h C_e : ℝ, 0 ≤ C_h ∧ 0 ≤ C_e ∧
      ∀ {Bf BΦ Bd Bb : ℝ}, 0 ≤ Bf → 0 ≤ BΦ → 0 ≤ Bd → 0 ≤ Bb →
      ∀ {f : Cartesian → Cartesian} {Φ : Cartesian → Tensor} {d : Cartesian → ℝ} {b : Plane → Cartesian},
        HasCompactSupport f → ContDiff ℝ (⊤ : ℕ∞) f →
        HasCompactSupport Φ → ContDiff ℝ (⊤ : ℕ∞) Φ →
        HasCompactSupport d → ContDiff ℝ (⊤ : ℕ∞) d →
        HasCompactSupport b → ContDiff ℝ (⊤ : ℕ∞) b →
        tsupport f ⊆ ball (0 : Cartesian) R₀ →
        tsupport Φ ⊆ ball (0 : Cartesian) R₀ →
        tsupport d ⊆ ball (0 : Cartesian) R₀ →
        tsupport b ⊆ ball (0 : Plane) R₀ →
        (∀ x : Cartesian, ‖f x‖ ≤ Bf) →
        ForceBallBound R₀ β f Bf k →
        HolderData (ball (0 : Cartesian) R₀) Φ k β BΦ →
        HolderData (ball (0 : Cartesian) R₀) d k β Bd →
        HolderData (ball (0 : Plane) R₀) b k β Bb →
        ∀ n : ℕ, ∃ P : ApproxHalfSpacePair η β k R₀ (Bf + BΦ + Bd + Bb) f Φ d b n,
          P.C_h = C_h ∧ P.C_e = C_e := by
  let C_ws_base : ℝ := wsBaseConst η β hη hβ₀ hβ₁ k
  have hC_ws_nn : 0 ≤ C_ws_base := wsBaseConst_nonneg η β hη hβ₀ hβ₁ k
  obtain ⟨C_dec_ws, hC_dec_ws_nn, hFar_dec⟩ := wholeSpace_far_decay hη
  obtain ⟨C_v6, hC_v6_nn, hV6_le⟩ := wholeSpace_vel_eLpNorm6_le hη hβ₀ hβ₁ hR₀
  obtain ⟨C_hs, hC_hs_nn, hHS_schauder⟩ := halfSpaceTraction_schauder k hη hβ₀ hβ₁
  obtain ⟨C_tv, hC_tv_nn, hTV_6⟩ := halfSpaceTraction_vel_eLpNorm6_le hη hβ₀ hβ₁
  obtain ⟨C_tg, hC_tg_nn, hTG_2⟩ := halfSpaceTraction_grad_eLpNorm2_le hη hβ₀ hβ₁
  obtain ⟨C_tp, hC_tp_nn, hTP_2⟩ := halfSpaceTraction_pressure_eLpNorm2_le hη hβ₀ hβ₁
  obtain ⟨B_bm, hB_bm_nn, hBump_bd⟩ := bumpScale_global_bounds k hβ₀ hβ₁
  have hFin2_plane : (Module.finrank ℝ Plane : ℝ) < (6 / 5 : ℝ) * 2 := by
    have : Module.finrank ℝ Plane = 2 := by simp [Plane]
    rw [this]; norm_num
  have hFin3_cart : (Module.finrank ℝ Cartesian : ℝ) < (2 : ℝ) * 2 := by
    have : Module.finrank ℝ Cartesian = 3 := by simp [Cartesian]
    rw [this]; norm_num
  let R_dec : ℝ := max 1 (2 * R₀)
  have hR_dec_pos : 0 < R_dec := by positivity
  obtain ⟨C_lp65, hC_lp65_nn, hLP65_dec⟩ :=
    eLpNorm_le_of_decay (E := Plane) (F := Cartesian) (p := 6 / 5) (R := R_dec) (α := 2)
      (by norm_num) hR_dec_pos hFin2_plane
  obtain ⟨C_lp2_T, hC_lp2_T_nn, hLP2_dec_T⟩ :=
    eLpNorm_le_of_decay (E := Cartesian) (F := Tensor) (p := 2) (R := R_dec) (α := 2)
      (by norm_num) hR_dec_pos hFin3_cart
  obtain ⟨C_lp2_R, hC_lp2_R_nn, hLP2_dec_R⟩ :=
    eLpNorm_le_of_decay (E := Cartesian) (F := ℝ) (p := 2) (R := R_dec) (α := 2)
      (by norm_num) hR_dec_pos hFin3_cart
  obtain ⟨C_prod, hC_prod_nn, hProd_bilin⟩ := exists_closedPatchJets_bilinear (E := Plane) k
  let K_ws : ℝ := C_ws_base * (1 + volume.real (ball (0 : Cartesian) R₀))
  have hK_ws_nn : 0 ≤ K_ws := by positivity
  let K_s0 : ℝ := (1 + 2 * η) * K_ws + ((k : ℝ) + 2) + 1
  have hK_s0_nn : 0 ≤ K_s0 := by positivity
  let K_gn_holder : ℝ := C_prod * ((k : ℝ) + 2) * B_bm * ((k : ℝ) + 2) * K_s0
  have hK_gn_holder_nn : 0 ≤ K_gn_holder := by positivity
  let K_d_65 : ℝ := (1 + 2 * η) * C_dec_ws * volume.real (ball (0 : Cartesian) R₀)
  have hK_d_65_nn : 0 ≤ K_d_65 := by positivity
  let K_m65 : ℝ := C_lp65 * (K_gn_holder + K_d_65)
  have hK_m65_nn : 0 ≤ K_m65 := by positivity
  let C_w : ℝ := C_hs * (K_gn_holder + K_m65)
  have hCw_nn : 0 ≤ C_w := by positivity
  let C_h : ℝ := K_ws + C_w
  let C_v_grad2 : ℝ := C_lp2_T * (K_ws + C_dec_ws * volume.real (ball (0 : Cartesian) R₀))
  let C_v_p2 : ℝ := C_lp2_R * (K_ws + C_dec_ws * volume.real (ball (0 : Cartesian) R₀))
  let C_e : ℝ := max (4 * C_v6 + C_tv * (K_gn_holder + K_m65))
    (max (C_v_grad2 + C_tg * (K_gn_holder + K_m65)) (C_v_p2 + C_tp * (K_gn_holder + K_m65)))
  have hCh_nn : 0 ≤ C_h := by positivity
  have hCe_nn : 0 ≤ C_e := by positivity
  refine ⟨C_h, C_e, hCh_nn, hCe_nn, ?_⟩
  intro Bf BΦ Bd Bb hBf hBΦ hBd hBb f Φ d b hf_supp hf_cd hΦ_supp hΦ_cd hd_supp hd_cd
    hb_supp hb_cd hf_sub hΦ_sub hd_sub hb_sub hf_pt hf_fb hΦ_h hd_h hb_h n
  let B_tot := Bf + BΦ + Bd + Bb
  have hBtot_nn : 0 ≤ B_tot := by positivity
  have hΦ_glob := compact_tsupport_global_bounds hR₀ hβ₀.le hBΦ (hΦ_cd.of_le (by simp)) hΦ_sub hΦ_h
  have hd_glob := compact_tsupport_global_bounds hR₀ hβ₀.le hBd (hd_cd.of_le (by simp)) hd_sub hd_h
  have hb_glob := compact_tsupport_global_bounds hR₀ hβ₀.le hBb (hb_cd.of_le (by simp)) hb_sub hb_h
  let v := wholeSpaceVelocity η f Φ d hf_supp hf_cd hΦ_supp hΦ_cd hd_supp hd_cd
  let π := wholeSpacePressure η f Φ d hf_supp hf_cd hΦ_supp hΦ_cd hd_supp hd_cd
  obtain ⟨hv_cd, hπ_cd⟩ := wholeSpace_smooth_of_mollified hη hR₀ hf_supp hf_cd hΦ_supp hΦ_cd
    hd_supp hd_cd hf_sub hΦ_sub hd_sub
  have hv_balls : ∀ R₁ : ℝ, 0 < R₁ →
      HolderData (ball (0 : Cartesian) R₁) v (k + 1) β (K_ws * (Bf + BΦ + Bd)) ∧
      HolderData (ball (0 : Cartesian) R₁) π k β (K_ws * (Bf + BΦ + Bd)) := by
    intro R₁ hR₁
    cases k with
    | zero =>
      have hRes := (wholeSpace_holder_zero hη hβ₀ hβ₁).choose_spec.2 hR₀ hR₁ hBf hBΦ hBd f Φ d
        hf_supp hf_cd hΦ_supp hΦ_cd hd_supp hd_cd hf_sub hΦ_sub hd_sub hf_fb hΦ_h hd_h
      dsimp only [C_ws_base, wsBaseConst, K_ws]
      exact hRes
    | succ m =>
      have hRes := (wholeSpace_holder_force_succ hη m hβ₀ hβ₁).choose_spec.2 hR₀ hR₁ hBf hBΦ hBd
        f Φ d hf_supp hf_cd hΦ_supp hΦ_cd hd_supp hd_cd hf_sub hΦ_sub hd_sub hf_fb hΦ_h hd_h
      dsimp only [C_ws_base, wsBaseConst, K_ws]
      exact hRes
  have hv_glob := holder_global_of_all_balls (mul_nonneg hK_ws_nn (by positivity : 0 ≤ Bf + BΦ + Bd))
    (hv_cd.of_le (by simp)) (fun R₁ hR₁ => (hv_balls R₁ hR₁).1)
  have hπ_glob := holder_global_of_all_balls (mul_nonneg hK_ws_nn (by positivity : 0 ≤ Bf + BΦ + Bd))
    (hπ_cd.of_le (by simp)) (fun R₁ hR₁ => (hv_balls R₁ hR₁).2)
  let toHS : Plane →L[ℝ] Cartesian := toHalfSpaceCLM.comp (ContinuousLinearMap.inl ℝ Plane ℝ)
  have hToHS_eq : ∀ z' : Plane, toHS z' = toHalfSpace z' 0 := fun z' => by
    ext i
    fin_cases i <;> rfl
  have hToHS_norm : ‖toHS‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z' => ?_
    rw [one_mul, hToHS_eq, norm_toHalfSpace_zero]
  let S_n : Cartesian → Tensor := fun x => stress η (π x) (fderiv ℝ v x) + Φ x
  let traceCLM : Tensor →L[ℝ] Cartesian := ContinuousLinearMap.apply ℝ Cartesian (basisVec3 2)
  have hTrace_norm : ‖traceCLM‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun A => ?_
    rw [one_mul]
    calc ‖A (basisVec3 2)‖ ≤ ‖A‖ * ‖basisVec3 2‖ := A.le_opNorm (basisVec3 2)
      _ = ‖A‖ := by simp [basisVec3]
  let g₀ : Plane → Cartesian := fun z' => S_n (toHS z') (basisVec3 2) + b z'
  let g : Plane → Cartesian := fun z' => bumpScale n z' • g₀ z'
  have hS_cd_top : ContDiff ℝ (⊤ : ℕ∞) S_n := by
    let idCLM : ℝ →L[ℝ] Tensor :=
      ContinuousLinearMap.smulRight (-ContinuousLinearMap.id ℝ ℝ) (ContinuousLinearMap.id ℝ Cartesian)
    have hV_fderiv_top : ContDiff ℝ (⊤ : ℕ∞) (fderiv ℝ v) := hv_cd.fderiv_right (by simp)
    have hStr_eq : (fun x => stress η (π x) (fderiv ℝ v x)) =
        fun x => idCLM (π x) + (stressStrainCLM η) (fderiv ℝ v x) := by
      ext x u i
      change ((-π x) • ContinuousLinearMap.id ℝ Cartesian + (2 * η) • strain (fderiv ℝ v x)) u i = _
      rfl
    have hStr_top : ContDiff ℝ (⊤ : ℕ∞) (fun x => stress η (π x) (fderiv ℝ v x)) := by
      rw [hStr_eq]
      exact (idCLM.contDiff.comp hπ_cd).add ((stressStrainCLM η).contDiff.comp hV_fderiv_top)
    exact hStr_top.add hΦ_cd
  have hS_balls (R₁ : ℝ) (hR₁ : 0 < R₁) :
      HolderData (ball (0 : Cartesian) R₁) S_n k β (((1 + 2 * η) * K_ws + ((k : ℝ) + 2)) * B_tot) := by
    have hStr_h : HolderData (ball (0 : Cartesian) R₁) (fun x => stress η (π x) (fderiv ℝ v x)) k β
        ((1 + 2 * η) * K_ws * (Bf + BΦ + Bd)) := by
      have hRes := holderData_stress_of_open hη (hv_balls R₁ hR₁).2
        (holderData_fderiv_of_open (hv_balls R₁ hR₁).1)
      have hEqB : K_ws * (Bf + BΦ + Bd) + 2 * η * (K_ws * (Bf + BΦ + Bd)) =
          (1 + 2 * η) * K_ws * (Bf + BΦ + Bd) := by ring
      rwa [hEqB] at hRes
    have hΦ_ball : HolderData (ball (0 : Cartesian) R₁) Φ k β (((k : ℝ) + 2) * BΦ) :=
      holderData_of_contDiff_global hβ₀.le hBΦ (hΦ_cd.of_le (by simp)) hΦ_glob.1 hΦ_glob.2 isOpen_ball
    rcases hStr_h with ⟨JS, MS, HS, hBS, hSS⟩
    rcases hΦ_ball with ⟨JΦ, MΦ, HΦ, hBΦ', hSΦ⟩
    obtain ⟨MA, HA, hBA, hSA⟩ := holderBudget_closedPatchJetsAdd ⟨MS, HS, hBS, hSS⟩ ⟨MΦ, HΦ, hBΦ', hSΦ⟩
    refine ⟨closedPatchJetsAdd JS JΦ, MA, HA, hBA, hSA.trans ?_⟩
    have hLe_fΦd : Bf + BΦ + Bd ≤ B_tot := by
      dsimp [B_tot]
      linarith only [hBb]
    have hLe_Φ : BΦ ≤ B_tot := by
      dsimp [B_tot]
      linarith only [hBf, hBd, hBb]
    calc (1 + 2 * η) * K_ws * (Bf + BΦ + Bd) + ((k : ℝ) + 2) * BΦ
        ≤ (1 + 2 * η) * K_ws * B_tot + ((k : ℝ) + 2) * B_tot :=
          add_le_add (mul_le_mul_of_nonneg_left hLe_fΦd (by positivity))
            (mul_le_mul_of_nonneg_left hLe_Φ (by positivity))
      _ = ((1 + 2 * η) * K_ws + ((k : ℝ) + 2)) * B_tot := by ring
  have hS_glob := holder_global_of_all_balls
    (mul_nonneg (by positivity : 0 ≤ (1 + 2 * η) * K_ws + ((k : ℝ) + 2)) hBtot_nn)
    (hS_cd_top.of_le (by simp)) hS_balls
  have hg₀_cd : ContDiff ℝ k g₀ :=
    (((traceCLM.contDiff.comp hS_cd_top).comp toHS.contDiff).add hb_cd).of_le (by simp)
  have hTrS_glob := holderData_comp_clm_left
    (mul_nonneg (by positivity : 0 ≤ (1 + 2 * η) * K_ws + ((k : ℝ) + 2)) hBtot_nn)
    (mul_nonneg (by positivity : 0 ≤ (1 + 2 * η) * K_ws + ((k : ℝ) + 2)) hBtot_nn)
    traceCLM hTrace_norm (hS_cd_top.of_le (by simp)) hS_glob.1 hS_glob.2
  have hTrSHS_glob := holderData_comp_contraction hβ₀.le hβ₁.le
    (mul_nonneg (by positivity : 0 ≤ (1 + 2 * η) * K_ws + ((k : ℝ) + 2)) hBtot_nn)
    (mul_nonneg (by positivity : 0 ≤ (1 + 2 * η) * K_ws + ((k : ℝ) + 2)) hBtot_nn)
    toHS hToHS_norm ((traceCLM.contDiff.comp hS_cd_top).of_le (by simp)) hTrS_glob.1 hTrS_glob.2
  have hg₀_bd : ∀ j ≤ k, ∀ z' : Plane, ‖iteratedFDeriv ℝ j g₀ z'‖ ≤ K_s0 * B_tot := by
    intro j hj z'
    have hAdd : iteratedFDeriv ℝ j g₀ z' =
        iteratedFDeriv ℝ j (fun w => S_n (toHS w) (basisVec3 2)) z' + iteratedFDeriv ℝ j b z' := by
      have h1 : ContDiff ℝ j (fun w => S_n (toHS w) (basisVec3 2)) :=
        ((traceCLM.contDiff.comp hS_cd_top).comp toHS.contDiff).of_le (by simp)
      have h2 : ContDiff ℝ j b := hb_cd.of_le (by simp)
      exact congrFun (iteratedFDeriv_add h1 h2) z'
    rw [hAdd]
    have h1 := hTrSHS_glob.1 j hj z'
    have h2 : ‖iteratedFDeriv ℝ j b z'‖ ≤ B_tot :=
      (hb_glob.1 j hj z').trans (by dsimp [B_tot]; linarith only [hBf, hBΦ, hBd])
    have hAddK : ((1 + 2 * η) * K_ws + ((k : ℝ) + 2)) * B_tot + B_tot = K_s0 * B_tot := by
      dsimp [K_s0]
      ring
    exact (norm_add_le _ _).trans ((add_le_add h1 h2).trans_eq hAddK)
  have hg₀_hold : ∀ a b' : Plane,
      ‖iteratedFDeriv ℝ k g₀ a - iteratedFDeriv ℝ k g₀ b'‖ ≤ K_s0 * B_tot * dist a b' ^ β := by
    intro a b'
    have hAdd (w : Plane) : iteratedFDeriv ℝ k g₀ w =
        iteratedFDeriv ℝ k (fun y => S_n (toHS y) (basisVec3 2)) w + iteratedFDeriv ℝ k b w := by
      have h1 : ContDiff ℝ k (fun y => S_n (toHS y) (basisVec3 2)) :=
        ((traceCLM.contDiff.comp hS_cd_top).comp toHS.contDiff).of_le (by simp)
      have h2 : ContDiff ℝ k b := hb_cd.of_le (by simp)
      exact congrFun (iteratedFDeriv_add h1 h2) w
    rw [hAdd a, hAdd b']
    have hRe : (iteratedFDeriv ℝ k (fun y => S_n (toHS y) (basisVec3 2)) a + iteratedFDeriv ℝ k b a) -
          (iteratedFDeriv ℝ k (fun y => S_n (toHS y) (basisVec3 2)) b' + iteratedFDeriv ℝ k b b') =
        (iteratedFDeriv ℝ k (fun y => S_n (toHS y) (basisVec3 2)) a -
            iteratedFDeriv ℝ k (fun y => S_n (toHS y) (basisVec3 2)) b') +
          (iteratedFDeriv ℝ k b a - iteratedFDeriv ℝ k b b') := by abel
    rw [hRe]
    have hP : 0 ≤ dist a b' ^ β := Real.rpow_nonneg dist_nonneg _
    have h1 := hTrSHS_glob.2 a b'
    have h2 : ‖iteratedFDeriv ℝ k b a - iteratedFDeriv ℝ k b b'‖ ≤ B_tot * dist a b' ^ β :=
      (hb_glob.2 a b').trans (mul_le_mul_of_nonneg_right
        (by dsimp [B_tot]; linarith only [hBf, hBΦ, hBd]) hP)
    have hAddK : ((1 + 2 * η) * K_ws + ((k : ℝ) + 2)) * B_tot * dist a b' ^ β + B_tot * dist a b' ^ β =
        K_s0 * B_tot * dist a b' ^ β := by
      dsimp [K_s0]
      ring
    exact (norm_add_le _ _).trans ((add_le_add h1 h2).trans_eq hAddK)
  have hg_cd_top : ContDiff ℝ (⊤ : ℕ∞) g :=
    (bumpScale_contDiff n).smul (((traceCLM.contDiff.comp hS_cd_top).comp toHS.contDiff).add hb_cd)
  have hg_supp : HasCompactSupport g := (bumpScale_hasCompactSupport n).smul_right
  have hg_balls (R₁ : ℝ) (hR₁ : 0 < R₁) :
      HolderData (ball (0 : Plane) R₁) g k β (K_gn_holder * B_tot) := by
    have hB_ball : HolderData (ball (0 : Plane) R₁) (bumpScale n) k β (((k : ℝ) + 2) * B_bm) :=
      holderData_of_contDiff_global hβ₀.le hB_bm_nn ((bumpScale_contDiff n).of_le (by simp))
        (hBump_bd n).1 (hBump_bd n).2 isOpen_ball
    have hg0_ball : HolderData (ball (0 : Plane) R₁) g₀ k β (((k : ℝ) + 2) * (K_s0 * B_tot)) :=
      holderData_of_contDiff_global hβ₀.le (mul_nonneg hK_s0_nn hBtot_nn) hg₀_cd
        hg₀_bd hg₀_hold isOpen_ball
    rcases hB_ball with ⟨JB, MB, HB, hBdB, hSumB⟩
    rcases hg0_ball with ⟨Jg, Mg, Hg, hBdg, hSumg⟩
    obtain ⟨J, hBJ⟩ := hProd_bilin (ContinuousLinearMap.lsmul ℝ ℝ) 1 zero_le_one
      (fun r v => by
        change ‖r • v‖ ≤ 1 * ‖r‖ * ‖v‖
        rw [one_mul, norm_smul, Real.norm_eq_abs])
      (convex_ball (0 : Plane) R₁) JB Jg hβ₀.le hβ₁.le ⟨MB, HB, hBdB, hSumB⟩ ⟨Mg, Hg, hBdg, hSumg⟩
    rcases hBJ with ⟨M_prod, H_prod, hBd_prod, hSum_prod⟩
    refine ⟨J, M_prod, H_prod, hBd_prod, hSum_prod.trans_eq ?_⟩
    dsimp [K_gn_holder]
    ring
  have hg_glob := holder_global_of_all_balls (mul_nonneg hK_gn_holder_nn hBtot_nn)
    (hg_cd_top.of_le (by simp)) hg_balls
  have hg_decay : ∀ z' : Plane, R_dec ≤ ‖z'‖ → ‖g z'‖ ≤ K_d_65 * B_tot * ‖z'‖ ^ (-2 : ℝ) := by
    intro z' hz
    have hz_gt : R₀ < ‖z'‖ :=
      lt_of_lt_of_le (by linarith only [hR₀] : R₀ < 2 * R₀) ((le_max_right 1 (2 * R₀)).trans hz)
    have hTo_not_Φ : toHS z' ∉ tsupport Φ := fun h => by
      have h1 := mem_ball_zero_iff.mp (hΦ_sub h)
      rw [hToHS_eq, norm_toHalfSpace_zero] at h1
      linarith only [hz_gt, h1]
    have hNot_b : z' ∉ tsupport b := fun h => by
      linarith only [hz_gt, mem_ball_zero_iff.mp (hb_sub h)]
    have hΦ0 : Φ (toHS z') = 0 := image_eq_zero_of_notMem_tsupport hTo_not_Φ
    have hb0 : b z' = 0 := image_eq_zero_of_notMem_tsupport hNot_b
    have hFar_x : max 1 (2 * R₀) ≤ ‖toHS z'‖ := by
      rw [hToHS_eq, norm_toHalfSpace_zero]; exact hz
    have hΦ_pt : ∀ y : Cartesian, ‖Φ y‖ ≤ BΦ := fun y => by
      simpa using hΦ_glob.1 0 (Nat.zero_le k) y
    have hd_pt : ∀ y : Cartesian, ‖d y‖ ≤ Bd := fun y => by
      simpa using hd_glob.1 0 (Nat.zero_le k) y
    have hDec := hFar_dec hR₀ hBf hBΦ hBd f Φ d hf_supp hf_cd hΦ_supp hΦ_cd hd_supp hd_cd
      hf_sub hΦ_sub hd_sub hf_pt hΦ_pt hd_pt (toHS z') hFar_x
    have hZ_norm : ‖toHS z'‖ = ‖z'‖ := by rw [hToHS_eq, norm_toHalfSpace_zero]
    have hg0_eq : g₀ z' = stress η (π (toHS z')) (fderiv ℝ v (toHS z')) (basisVec3 2) := by
      simp [g₀, S_n, hΦ0, hb0]
    calc ‖g z'‖ = |bumpScale n z'| * ‖g₀ z'‖ := norm_smul _ _
      _ ≤ 1 * ‖g₀ z'‖ := mul_le_mul_of_nonneg_right
          ((abs_of_nonneg (bumpScale_nonneg n z')).trans_le (bumpScale_le_one n z')) (norm_nonneg _)
      _ = ‖stress η (π (toHS z')) (fderiv ℝ v (toHS z')) (basisVec3 2)‖ := by rw [one_mul, hg0_eq]
      _ ≤ |π (toHS z')| + 2 * η * ‖fderiv ℝ v (toHS z')‖ := stress_apply_basis_norm_le hη _ _
      _ ≤ C_dec_ws * volume.real (ball (0 : Cartesian) R₀) * (Bf + BΦ + Bd) * ‖z'‖ ^ (-2 : ℝ) +
          2 * η * (C_dec_ws * volume.real (ball (0 : Cartesian) R₀) * (Bf + BΦ + Bd) * ‖z'‖ ^ (-2 : ℝ)) := by
          rw [← Real.norm_eq_abs, ← hZ_norm]
          exact add_le_add hDec.2.2 (mul_le_mul_of_nonneg_left hDec.2.1 (by positivity))
      _ = (1 + 2 * η) * C_dec_ws * volume.real (ball (0 : Cartesian) R₀) * (Bf + BΦ + Bd) * ‖z'‖ ^ (-2 : ℝ) := by
          ring
      _ ≤ K_d_65 * B_tot * ‖z'‖ ^ (-2 : ℝ) := by
          have hP : 0 ≤ ‖z'‖ ^ (-2 : ℝ) := Real.rpow_nonneg (norm_nonneg _) _
          have hLe : Bf + BΦ + Bd ≤ B_tot := by dsimp [B_tot]; linarith only [hBb]
          calc (1 + 2 * η) * C_dec_ws * volume.real (ball (0 : Cartesian) R₀) *
                (Bf + BΦ + Bd) * ‖z'‖ ^ (-2 : ℝ)
              = K_d_65 * (Bf + BΦ + Bd) * ‖z'‖ ^ (-2 : ℝ) := by dsimp [K_d_65]
            _ ≤ K_d_65 * B_tot * ‖z'‖ ^ (-2 : ℝ) :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hLe hK_d_65_nn) hP
  have hg_eLp : eLpNorm g conjugateDataExponent volume ≤ ENNReal.ofReal (K_m65 * B_tot) := by
    have hE := hLP65_dec (f := g) (C₀ := K_gn_holder * B_tot) (D := K_d_65 * B_tot)
      (mul_nonneg hK_gn_holder_nn hBtot_nn) (mul_nonneg hK_d_65_nn hBtot_nn)
      (hg_cd_top.continuous.aestronglyMeasurable)
      (fun z' _ => by simpa using hg_glob.1 0 (Nat.zero_le k) z') hg_decay
    simpa only [conjugateDataExponent, K_m65, mul_add, add_mul, mul_assoc] using hE
  have hg_memLp : MemLp g conjugateDataExponent volume :=
    ⟨hg_cd_top.continuous.aestronglyMeasurable, hg_eLp.trans_lt ENNReal.ofReal_lt_top⟩
  have hg_lp65 : lpNorm g conjugateDataExponent volume ≤ K_m65 * B_tot := by
    rw [lpNorm]
    split_ifs with hM
    · exact ENNReal.toReal_le_of_le_ofReal (mul_nonneg hK_m65_nn hBtot_nn) hg_eLp
    · exact absurd hg_cd_top.continuous.aestronglyMeasurable hM
  let w := halfSpaceTractionVelocity η g
  let q := halfSpaceTractionPressure η g
  have hwq_schauder := hHS_schauder (B_G := K_gn_holder * B_tot) (H := K_gn_holder * B_tot)
    (M_65 := K_m65 * B_tot) (mul_nonneg hK_gn_holder_nn hBtot_nn) (mul_nonneg hK_gn_holder_nn hBtot_nn)
    (mul_nonneg hK_m65_nn hBtot_nn) (hg_cd_top.of_le (by simp)) hg_glob.1 hg_glob.2 hg_memLp hg_lp65
  rcases hwq_schauder with ⟨hw_cd, hw_bd, hw_hold, hq_cd, hq_bd, hq_hold⟩
  let u : Cartesian → Cartesian := fun x => v x + w x
  let p : Cartesian → ℝ := fun x => π x + q x
  have hLe_fΦd' : Bf + BΦ + Bd ≤ B_tot := by dsimp [B_tot]; linarith only [hBb]
  have hCw_eq : C_hs * (K_gn_holder * B_tot + K_m65 * B_tot) = C_w * B_tot := by
    rw [← add_mul]
    exact (mul_assoc C_hs (K_gn_holder + K_m65) B_tot).symm
  obtain ⟨hu_cd, hu_bd, hu_hold⟩ := approxHalfSpace_sum_holder (K₁ := K_ws) (K₂ := C_w)
    (hv_cd.of_le (by simp)) hw_cd
    (fun j hj x => (hv_glob.1 j hj x).trans (mul_le_mul_of_nonneg_left hLe_fΦd' hK_ws_nn))
    (fun x y => (hv_glob.2 x y).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hLe_fΦd' hK_ws_nn) (Real.rpow_nonneg dist_nonneg _)))
    (fun j hj x hx => (hw_bd j hj x hx).trans_eq hCw_eq)
    (fun x hx y hy => (hw_hold x hx y hy).trans_eq (congrArg (· * dist x y ^ β) hCw_eq))
  obtain ⟨hp_cd, hp_bd, hp_hold⟩ := approxHalfSpace_sum_holder (K₁ := K_ws) (K₂ := C_w)
    (hπ_cd.of_le (by simp)) hq_cd
    (fun j hj x => (hπ_glob.1 j hj x).trans (mul_le_mul_of_nonneg_left hLe_fΦd' hK_ws_nn))
    (fun x y => (hπ_glob.2 x y).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hLe_fΦd' hK_ws_nn) (Real.rpow_nonneg dist_nonneg _)))
    (fun j hj x hx => (hq_bd j hj x hx).trans_eq hCw_eq)
    (fun x hx y hy => (hq_hold x hx y hy).trans_eq (congrArg (· * dist x y ^ β) hCw_eq))
  have hΦ_pt : ∀ y : Cartesian, ‖Φ y‖ ≤ BΦ := fun y => by
    have h1 := hΦ_glob.1 0 (Nat.zero_le k) y
    rwa [norm_iteratedFDeriv_zero] at h1
  have hd_pt : ∀ y : Cartesian, ‖d y‖ ≤ Bd := fun y => by
    have h1 := hd_glob.1 0 (Nat.zero_le k) y
    rwa [norm_iteratedFDeriv_zero] at h1
  obtain ⟨hv_mem6, hv_grad2_mem, hπ_2_mem⟩ := wholeSpace_energy_memLp hη hR₀ hBf hBΦ hBd
    hf_supp hf_cd hΦ_supp hΦ_cd hd_supp hd_cd hf_sub hΦ_sub hd_sub hf_pt hΦ_pt hd_pt
  have hg_cont0 : ContDiff ℝ 0 g := hg_cd_top.of_le (by simp)
  have hg_bd0 : ∀ z' : Plane, ‖g z'‖ ≤ K_gn_holder * B_tot := fun z' => by
    have h1 := hg_glob.1 0 (Nat.zero_le k) z'
    rwa [norm_iteratedFDeriv_zero] at h1
  have hg_hold0 : ∀ a b : Plane, ‖g a - g b‖ ≤ (2 * K_gn_holder * B_tot) * dist a b ^ β := by
    have hG := holder0_of_contDiff_global hβ₀ hβ₁ (mul_nonneg hK_gn_holder_nn hBtot_nn)
      hg_cd_top hg_glob.1 hg_glob.2
    intro a b
    simpa only [mul_assoc] using hG a b
  have hv_6_le : eLpNorm v 6 (volume.restrict halfSpace) ≤ ENNReal.ofReal (4 * C_v6 * B_tot) := by
    have hΦ_0 : HolderData (ball (0 : Cartesian) R₀) Φ 0 β (4 * BΦ) :=
      holderData_ofLe_convex (convex_ball (0 : Cartesian) R₀) (Nat.zero_le k) hβ₀.le hβ₁.le hΦ_h
    have hd_0 : HolderData (ball (0 : Cartesian) R₀) d 0 β (4 * Bd) :=
      holderData_ofLe_convex (convex_ball (0 : Cartesian) R₀) (Nat.zero_le k) hβ₀.le hβ₁.le hd_h
    have hE0 := hV6_le hBf (mul_nonneg (by norm_num) hBΦ) (mul_nonneg (by norm_num) hBd)
      hf_supp hf_cd hΦ_supp hΦ_cd hd_supp hd_cd
      hf_sub hΦ_sub hd_sub hf_pt hΦ_0 hd_0
    have hE1 : ENNReal.ofReal (C_v6 * (Bf + 4 * BΦ + 4 * Bd)) ≤ ENNReal.ofReal (4 * C_v6 * B_tot) := by
      apply ENNReal.ofReal_le_ofReal
      have hLe4 : Bf + 4 * BΦ + 4 * Bd ≤ 4 * B_tot := by
        dsimp [B_tot]
        linarith only [hBf, hBΦ, hBd, hBb]
      calc C_v6 * (Bf + 4 * BΦ + 4 * Bd) ≤ C_v6 * (4 * B_tot) :=
            mul_le_mul_of_nonneg_left hLe4 hC_v6_nn
        _ = 4 * C_v6 * B_tot := by ring
    exact (eLpNorm_mono_measure v Measure.restrict_le_self).trans (hE0.trans hE1)
  have h2_eq : ENNReal.ofReal (2 : ℝ) = (2 : ℝ≥0∞) := by simp
  have hCdecVol_nn : 0 ≤ C_dec_ws * volume.real (ball (0 : Cartesian) R₀) * B_tot :=
    mul_nonneg (mul_nonneg hC_dec_ws_nn ENNReal.toReal_nonneg) hBtot_nn
  have hv_grad_le : eLpNorm (fderiv ℝ v) 2 (volume.restrict halfSpace) ≤
      ENNReal.ofReal (C_v_grad2 * B_tot) := by
    have hDec2 := hLP2_dec_T (f := fderiv ℝ v) (C₀ := K_ws * B_tot)
      (D := C_dec_ws * volume.real (ball (0 : Cartesian) R₀) * B_tot)
      (mul_nonneg hK_ws_nn hBtot_nn) hCdecVol_nn
      ((hv_cd.continuous_fderiv (by simp)).aestronglyMeasurable)
      (fun x _ => by
        have h1 : ‖iteratedFDeriv ℝ 1 v x‖ ≤ K_ws * (Bf + BΦ + Bd) :=
          hv_glob.1 1 (by omega) x
        have hEq : ‖fderiv ℝ v x‖ = ‖iteratedFDeriv ℝ 1 v x‖ := by
          rw [norm_iteratedFDeriv_one]
        rw [hEq]
        exact h1.trans (mul_le_mul_of_nonneg_left (by dsimp [B_tot]; linarith only [hBb]) hK_ws_nn))
      (fun x hx => by
        have hDec := (hFar_dec hR₀ hBf hBΦ hBd f Φ d hf_supp hf_cd hΦ_supp hΦ_cd hd_supp hd_cd
          hf_sub hΦ_sub hd_sub hf_pt hΦ_pt hd_pt x hx).2.1
        have hP : 0 ≤ ‖x‖ ^ (-2 : ℝ) := Real.rpow_nonneg (norm_nonneg _) _
        have hLe : Bf + BΦ + Bd ≤ B_tot := by dsimp [B_tot]; linarith only [hBb]
        exact hDec.trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hLe (mul_nonneg hC_dec_ws_nn ENNReal.toReal_nonneg)) hP))
    have hEq2 : C_lp2_T * (K_ws * B_tot + C_dec_ws * volume.real (ball (0 : Cartesian) R₀) * B_tot) =
        C_v_grad2 * B_tot := by
      rw [← add_mul]
      exact (mul_assoc C_lp2_T (K_ws + C_dec_ws * volume.real (ball (0 : Cartesian) R₀)) B_tot).symm
    rw [h2_eq, hEq2] at hDec2
    exact (eLpNorm_mono_measure _ Measure.restrict_le_self).trans hDec2
  have hπ_2_le : eLpNorm π 2 (volume.restrict halfSpace) ≤ ENNReal.ofReal (C_v_p2 * B_tot) := by
    have hDec2 := hLP2_dec_R (f := π) (C₀ := K_ws * B_tot)
      (D := C_dec_ws * volume.real (ball (0 : Cartesian) R₀) * B_tot)
      (mul_nonneg hK_ws_nn hBtot_nn) hCdecVol_nn
      (hπ_cd.continuous.aestronglyMeasurable)
      (fun x _ => by
        have h1 : ‖iteratedFDeriv ℝ 0 π x‖ ≤ K_ws * (Bf + BΦ + Bd) :=
          hπ_glob.1 0 (Nat.zero_le k) x
        have hEq : ‖π x‖ = ‖iteratedFDeriv ℝ 0 π x‖ := (norm_iteratedFDeriv_zero).symm
        rw [hEq]
        exact h1.trans (mul_le_mul_of_nonneg_left (by dsimp [B_tot]; linarith only [hBb]) hK_ws_nn))
      (fun x hx => by
        have hDec := (hFar_dec hR₀ hBf hBΦ hBd f Φ d hf_supp hf_cd hΦ_supp hΦ_cd hd_supp hd_cd
          hf_sub hΦ_sub hd_sub hf_pt hΦ_pt hd_pt x hx).2.2
        have hP : 0 ≤ ‖x‖ ^ (-2 : ℝ) := Real.rpow_nonneg (norm_nonneg _) _
        have hLe : Bf + BΦ + Bd ≤ B_tot := by dsimp [B_tot]; linarith only [hBb]
        exact hDec.trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hLe (mul_nonneg hC_dec_ws_nn ENNReal.toReal_nonneg)) hP))
    have hEq2 : C_lp2_R * (K_ws * B_tot + C_dec_ws * volume.real (ball (0 : Cartesian) R₀) * B_tot) =
        C_v_p2 * B_tot := by
      rw [← add_mul]
      exact (mul_assoc C_lp2_R (K_ws + C_dec_ws * volume.real (ball (0 : Cartesian) R₀)) B_tot).symm
    rw [h2_eq, hEq2] at hDec2
    exact (eLpNorm_mono_measure _ Measure.restrict_le_self).trans hDec2
  have hKgnB_nn : 0 ≤ K_gn_holder * B_tot := mul_nonneg hK_gn_holder_nn hBtot_nn
  have h2KgnB_nn : 0 ≤ 2 * K_gn_holder * B_tot :=
    mul_nonneg (mul_nonneg (by norm_num) hK_gn_holder_nn) hBtot_nn
  have hKm65B_nn : 0 ≤ K_m65 * B_tot := mul_nonneg hK_m65_nn hBtot_nn
  have hKgnKm_nn : 0 ≤ K_gn_holder + K_m65 := add_nonneg hK_gn_holder_nn hK_m65_nn
  have hw_6_le : eLpNorm w 6 (volume.restrict halfSpace) ≤
      ENNReal.ofReal (C_tv * (K_gn_holder + K_m65) * B_tot) := by
    have hT := hTV_6 hKgnB_nn h2KgnB_nn hKm65B_nn hg_cont0 hg_bd0 hg_hold0 hg_memLp hg_lp65
    rw [← add_mul, ← mul_assoc] at hT
    exact hT
  have hw_grad_le : eLpNorm (fderiv ℝ w) 2 (volume.restrict halfSpace) ≤
      ENNReal.ofReal (C_tg * (K_gn_holder + K_m65) * B_tot) := by
    have hT := hTG_2 hKgnB_nn h2KgnB_nn hKm65B_nn hg_cont0 hg_bd0 hg_hold0 hg_memLp hg_lp65
    rw [← add_mul, ← mul_assoc] at hT
    exact hT
  have hq_2_le : eLpNorm q 2 (volume.restrict halfSpace) ≤
      ENNReal.ofReal (C_tp * (K_gn_holder + K_m65) * B_tot) := by
    have hT := hTP_2 hKgnB_nn h2KgnB_nn hKm65B_nn hg_cont0 hg_bd0 hg_hold0 hg_memLp hg_lp65
    rw [← add_mul, ← mul_assoc] at hT
    exact hT
  obtain ⟨hw_mem6, hw_grad2_mem, hq_2_mem, _⟩ := halfSpaceTraction_energy_memLp hη hβ₀ hβ₁
    hKgnB_nn h2KgnB_nn hKm65B_nn hg_cont0 hg_bd0 hg_hold0 hg_memLp hg_lp65
  have hu_vel6 : eLpNorm u 6 (volume.restrict halfSpace) ≤ ENNReal.ofReal (C_e * B_tot) := by
    have hAdd := eLpNorm_add_le (hv_mem6.restrict halfSpace).aestronglyMeasurable
      hw_mem6.aestronglyMeasurable (by norm_num : (1 : ℝ≥0∞) ≤ 6)
    refine hAdd.trans ((add_le_add hv_6_le hw_6_le).trans ?_)
    rw [← ENNReal.ofReal_add (mul_nonneg (mul_nonneg (by norm_num) hC_v6_nn) hBtot_nn)
      (mul_nonneg (mul_nonneg hC_tv_nn hKgnKm_nn) hBtot_nn)]
    apply ENNReal.ofReal_le_ofReal
    have hLe : 4 * C_v6 + C_tv * (K_gn_holder + K_m65) ≤ C_e := le_max_left _ _
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right hLe hBtot_nn
  have hu_grad_ae : fderiv ℝ u =ᵐ[volume.restrict halfSpace] fun x => fderiv ℝ v x + fderiv ℝ w x := by
    filter_upwards [ae_restrict_mem measurableSet_halfSpace] with x hx
    have hDv : DifferentiableAt ℝ v x := hv_cd.differentiable (by simp) x
    have hDw : DifferentiableAt ℝ w x :=
      ((hw_cd.differentiableOn (by norm_num)) x (halfSpace_subset_closedHalfSpace hx)).differentiableAt
        (Filter.mem_of_superset (isOpen_halfSpace.mem_nhds hx) halfSpace_subset_closedHalfSpace)
    exact fderiv_add hDv hDw
  have hCvgrad_nn : 0 ≤ C_v_grad2 :=
    mul_nonneg hC_lp2_T_nn (add_nonneg hK_ws_nn (mul_nonneg hC_dec_ws_nn ENNReal.toReal_nonneg))
  have hCvp_nn : 0 ≤ C_v_p2 :=
    mul_nonneg hC_lp2_R_nn (add_nonneg hK_ws_nn (mul_nonneg hC_dec_ws_nn ENNReal.toReal_nonneg))
  have hu_grad2 : eLpNorm (fderiv ℝ u) 2 (volume.restrict halfSpace) ≤ ENNReal.ofReal (C_e * B_tot) := by
    rw [eLpNorm_congr_ae hu_grad_ae]
    have hAdd := eLpNorm_add_le (hv_grad2_mem.restrict halfSpace).aestronglyMeasurable
      hw_grad2_mem.aestronglyMeasurable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
    refine hAdd.trans ((add_le_add hv_grad_le hw_grad_le).trans ?_)
    rw [← ENNReal.ofReal_add (mul_nonneg hCvgrad_nn hBtot_nn)
      (mul_nonneg (mul_nonneg hC_tg_nn hKgnKm_nn) hBtot_nn)]
    apply ENNReal.ofReal_le_ofReal
    have hLe : C_v_grad2 + C_tg * (K_gn_holder + K_m65) ≤ C_e :=
      le_trans (le_max_left _ _) (le_max_right _ _)
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right hLe hBtot_nn
  have hp_2 : eLpNorm p 2 (volume.restrict halfSpace) ≤ ENNReal.ofReal (C_e * B_tot) := by
    have hAdd := eLpNorm_add_le (hπ_2_mem.restrict halfSpace).aestronglyMeasurable
      hq_2_mem.aestronglyMeasurable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
    refine hAdd.trans ((add_le_add hπ_2_le hq_2_le).trans ?_)
    rw [← ENNReal.ofReal_add (mul_nonneg hCvp_nn hBtot_nn)
      (mul_nonneg (mul_nonneg hC_tp_nn hKgnKm_nn) hBtot_nn)]
    apply ENNReal.ofReal_le_ofReal
    have hLe : C_v_p2 + C_tp * (K_gn_holder + K_m65) ≤ C_e :=
      le_trans (le_max_right _ _) (le_max_right _ _)
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right hLe hBtot_nn
  have hDiv_u : ∀ x ∈ halfSpace, divergenceOf (fderiv ℝ u x) = d x := by
    intro x hx
    have hDv : DifferentiableAt ℝ v x := hv_cd.differentiable (by simp) x
    have hDw : DifferentiableAt ℝ w x :=
      ((hw_cd.differentiableOn (by norm_num)) x (halfSpace_subset_closedHalfSpace hx)).differentiableAt
        (Filter.mem_of_superset (isOpen_halfSpace.mem_nhds hx) halfSpace_subset_closedHalfSpace)
    rw [show fderiv ℝ u x = fderiv ℝ v x + fderiv ℝ w x from fderiv_add hDv hDw]
    have hLin : divergenceOf (fderiv ℝ v x + fderiv ℝ w x) =
        divergenceOf (fderiv ℝ v x) + divergenceOf (fderiv ℝ w x) := by
      simp [divergenceOf, Finset.sum_add_distrib]
    rw [hLin, wholeSpace_halfSpace_div_eq hη hf_supp hf_cd hΦ_supp hΦ_cd hd_supp hd_cd x,
      halfSpaceTraction_div_zero hη hg_cd_top hg_supp x hx, add_zero]
  have hWeak_u : ∀ ψ : Cartesian → Cartesian, ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ →
      tsupport ψ ⊆ closedBall (0 : Cartesian) ((n : ℝ) + 1) →
      ∫ x in halfSpace, frobeniusPairing (stress η (p x) (fderiv ℝ u x) + Φ x) (fderiv ℝ ψ x) =
        (∫ x in halfSpace, ⟪f x, ψ x⟫_ℝ) + ∫ z' : Plane, ⟪b z', ψ (toHalfSpace z' 0)⟫_ℝ :=
    approxHalfSpace_weak hS_cd_top.continuous hg_cd_top.continuous
      (hπ_2_mem.restrict halfSpace) (hv_grad2_mem.restrict halfSpace)
      ((hΦ_cd.continuous.memLp_of_hasCompactSupport hΦ_supp).restrict halfSpace)
      hq_2_mem hw_grad2_mem hu_grad_ae
      (fun z' hz => by
        simp [g, g₀, S_n, bumpScale_eq_one_of_norm_le n hz, hToHS_eq])
      (fun ψ hψ_cd hψ_supp =>
        wholeSpace_halfSpace_weak_eq hη hf_supp hf_cd hΦ_supp hΦ_cd hd_supp hd_cd hψ_cd hψ_supp)
      (fun ψ hψ_cd hψ_supp =>
        halfSpaceTraction_weak_eq hη hg_cd_top hg_supp hψ_cd hψ_supp)
  exact ⟨⟨u, p, C_h, C_e, hCh_nn, hCe_nn, hu_cd, hp_cd, hu_bd, hu_hold, hp_bd, hp_hold,
    hu_vel6, hu_grad2, hp_2, hDiv_u, hWeak_u⟩, rfl, rfl⟩

end ApproxPairs

/-! ## Section 4: Global compactly supported and local half-space Schauder existence -/

section HalfSpaceSchauder

private noncomputable def hestenesExtConst (k : ℕ) (r₀ R₀ β : ℝ) : ℝ :=
  let cNode : Fin (k + 1) → ℝ := fun j => max 1 |hestenesNode k j|
  let K_sup : ℝ := 1 + ∑ j : Fin (k + 1), |hestenesCoeff k j| * (cNode j) ^ k
  let H_half_fac : ℝ := 1 + 1 / (R₀ - r₀) ^ β
  let H_neg_fac : ℝ := ∑ j : Fin (k + 1), |hestenesCoeff k j| * (cNode j) ^ ((k : ℝ) + β)
  ((k : ℝ) + 2) * (K_sup + (1 + H_neg_fac) * H_half_fac)

private lemma hestenesExtConst_nonneg (k : ℕ) {r₀ R₀ β : ℝ} (hr₀R₀ : r₀ < R₀) (_hβ₀ : 0 ≤ β) :
    0 ≤ hestenesExtConst k r₀ R₀ β := by
  dsimp only [hestenesExtConst]
  have h1 : 0 ≤ ∑ j : Fin (k + 1), |hestenesCoeff k j| * (max 1 |hestenesNode k j|) ^ k :=
    Finset.sum_nonneg fun j _ =>
      mul_nonneg (abs_nonneg _) (pow_nonneg (le_trans zero_le_one (le_max_left 1 _)) _)
  have h2 : 0 ≤ 1 / (R₀ - r₀) ^ β :=
    div_nonneg zero_le_one (Real.rpow_nonneg (sub_nonneg.mpr hr₀R₀.le) _)
  have h3 : 0 ≤ ∑ j : Fin (k + 1),
      |hestenesCoeff k j| * (max 1 |hestenesNode k j|) ^ ((k : ℝ) + β) :=
    Finset.sum_nonneg fun j _ =>
      mul_nonneg (abs_nonneg _) (Real.rpow_nonneg (le_trans zero_le_one (le_max_left 1 _)) _)
  have hK : 0 ≤ 1 + ∑ j : Fin (k + 1), |hestenesCoeff k j| * (max 1 |hestenesNode k j|) ^ k :=
    add_nonneg zero_le_one h1
  have hHf : 0 ≤ 1 + 1 / (R₀ - r₀) ^ β := add_nonneg zero_le_one h2
  have hNf : 0 ≤ 1 + ∑ j : Fin (k + 1),
      |hestenesCoeff k j| * (max 1 |hestenesNode k j|) ^ ((k : ℝ) + β) := add_nonneg zero_le_one h3
  have hk2 : 0 ≤ (k : ℝ) + 2 := by positivity
  exact mul_nonneg hk2 (add_nonneg hK (mul_nonneg hNf hHf))

private lemma iteratedFDeriv_comp_clm {E F : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (m : ℕ) (L : E →L[ℝ] E) {g : E → F} (hg : ContDiff ℝ m g) (x : E) :
    iteratedFDeriv ℝ m (fun y => g (L y)) x =
      (iteratedFDeriv ℝ m g (L x)).compContinuousLinearMap (fun _ => L) := by
  induction m generalizing x with
  | zero =>
    ext v
    simp [iteratedFDeriv_zero_apply]
  | succ m ih =>
    have hg_m : ContDiff ℝ m g := hg.of_le (by exact_mod_cast Nat.le_succ m)
    have hFunEq : iteratedFDeriv ℝ m (fun y => g (L y)) = fun y =>
        (iteratedFDeriv ℝ m g (L y)).compContinuousLinearMap (fun _ => L) :=
      funext (fun y => ih hg_m y)
    let Φ_L : (E [×m]→L[ℝ] F) →L[ℝ] (E [×m]→L[ℝ] F) :=
      LinearMap.mkContinuous
        { toFun := fun M => M.compContinuousLinearMap (fun _ => L)
          map_add' := fun M₁ M₂ => by ext v; simp
          map_smul' := fun c M => by ext v; simp }
        (‖L‖ ^ m)
        fun M => by
          refine ContinuousMultilinearMap.opNorm_le_bound
            (mul_nonneg (pow_nonneg (norm_nonneg L) m) (norm_nonneg M)) fun v => ?_
          change ‖M (fun i => L (v i))‖ ≤ ‖L‖ ^ m * ‖M‖ * ∏ i : Fin m, ‖v i‖
          calc ‖M (fun i => L (v i))‖
              ≤ ‖M‖ * ∏ i : Fin m, ‖L (v i)‖ := M.le_opNorm _
            _ ≤ ‖M‖ * ∏ i : Fin m, (‖L‖ * ‖v i‖) :=
                mul_le_mul_of_nonneg_left
                  (Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun i _ => L.le_opNorm (v i))
                  (norm_nonneg M)
            _ = ‖L‖ ^ m * ‖M‖ * ∏ i : Fin m, ‖v i‖ := by
                rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
                ring
    have hDiff_g : DifferentiableAt ℝ (iteratedFDeriv ℝ m g) (L x) :=
      (hg.differentiable_iteratedFDeriv (by exact_mod_cast Nat.lt_succ_self m) (L x))
    have hHasFDeriv : HasFDerivAt (fun y => Φ_L (iteratedFDeriv ℝ m g (L y)))
        ((Φ_L.comp (fderiv ℝ (iteratedFDeriv ℝ m g) (L x))).comp L) x :=
      (Φ_L.hasFDerivAt.comp (L x) hDiff_g.hasFDerivAt).comp x L.hasFDerivAt
    have hS := congrArg (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (m + 1) => E) F)
      (congrFun (iteratedFDeriv_succ_eq_comp_left (𝕜 := ℝ) (f := fun y => g (L y)) (n := m)) x)
    dsimp only [Function.comp_apply] at hS
    rw [(continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (m + 1) => E) F).apply_symm_apply] at hS
    have hSg := congrArg (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (m + 1) => E) F)
      (congrFun (iteratedFDeriv_succ_eq_comp_left (𝕜 := ℝ) (f := g) (n := m)) (L x))
    dsimp only [Function.comp_apply] at hSg
    rw [(continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (m + 1) => E) F).apply_symm_apply] at hSg
    ext v
    have hL0 : iteratedFDeriv ℝ (m + 1) (fun y => g (L y)) x v =
        (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (m + 1) => E) F)
          (iteratedFDeriv ℝ (m + 1) (fun y => g (L y)) x) (v 0) (Fin.tail v) := by
      change iteratedFDeriv ℝ (m + 1) (fun y => g (L y)) x v =
        iteratedFDeriv ℝ (m + 1) (fun y => g (L y)) x (Fin.cons (v 0) (Fin.tail v))
      rw [Fin.cons_self_tail]
    have hFderivEq : fderiv ℝ (iteratedFDeriv ℝ m (fun y => g (L y))) x =
        (Φ_L.comp (fderiv ℝ (iteratedFDeriv ℝ m g) (L x))).comp L := by
      rw [hFunEq]
      exact hHasFDeriv.fderiv
    have hS_app := congrArg (fun T : E →L[ℝ] (E [×m]→L[ℝ] F) => T (v 0) (Fin.tail v)) hS
    rw [hFderivEq] at hS_app
    have hSg_app := congrArg
      (fun T : E →L[ℝ] (E [×m]→L[ℝ] F) => T (L (v 0)) (fun i => L (Fin.tail v i))) hSg
    have hR0 : (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (m + 1) => E) F)
        (iteratedFDeriv ℝ (m + 1) g (L x)) (L (v 0)) (fun i => L (Fin.tail v i)) =
        iteratedFDeriv ℝ (m + 1) g (L x) (fun i => L (v i)) := by
      change iteratedFDeriv ℝ (m + 1) g (L x) (Fin.cons (L (v 0)) (fun i => L (Fin.tail v i))) = _
      congr 1
      ext i
      cases i using Fin.cases with
      | zero => rfl
      | succ j => rfl
    rw [hL0, hS_app]
    change (fderiv ℝ (iteratedFDeriv ℝ m g) (L x) (L (v 0))) (fun i => L (Fin.tail v i)) = _
    rw [← hSg_app, hR0]
    rfl

private lemma isOpen_negHalfSpace : IsOpen {x : Cartesian | x 2 < 0} :=
  isOpen_lt (PiLp.continuous_apply 2 (fun _ => ℝ) 2) continuous_const

private lemma hestenesPatchExtend_univ_holder {F : Type}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {k : ℕ} {r₀ R₀ β B : ℝ} (hr₀ : 0 < r₀) (hr₀R₀ : r₀ < R₀)
    (hβ₀ : 0 < β) (hβ₁ : β < 1) (hB : 0 ≤ B) {f : Cartesian → F}
    (J : ClosedPatchJets (halfSpace ∩ ball (0 : Cartesian) R₀) f k)
    (hJ : HolderBudget J β B)
    (hfSupp : ∀ x ∈ halfSpace, r₀ ≤ ‖x‖ → f x = 0) :
    ContDiff ℝ k (hestenesPatchExtend k J) ∧
    HasCompactSupport (hestenesPatchExtend k J) ∧
    tsupport (hestenesPatchExtend k J) ⊆ closedBall (0 : Cartesian) r₀ ∧
    (∀ x ∈ halfSpace, hestenesPatchExtend k J x = f x) ∧
    (∀ m ≤ k, ∀ x : Cartesian,
      ‖iteratedFDeriv ℝ m (hestenesPatchExtend k J) x‖ ≤ hestenesExtConst k r₀ R₀ β * B) ∧
    (∀ x y : Cartesian,
      ‖iteratedFDeriv ℝ k (hestenesPatchExtend k J) x -
          iteratedFDeriv ℝ k (hestenesPatchExtend k J) y‖ ≤
        hestenesExtConst k r₀ R₀ β * B * dist x y ^ β) := by
  let g : Cartesian → F := hestenesPatchExtend k J
  obtain ⟨_, _, hg_cd, hg_supp, hg_tsupp, hg_hs, _⟩ :=
    hestenesPatchExtend_contDiff_holder (hr₀.trans hr₀R₀) hr₀ hr₀R₀ hβ₀ hβ₁ J hJ hfSupp
  obtain ⟨M, H, hBound, hSum⟩ := hJ
  have hM_le (m : ℕ) (hm : m ≤ k) : M m ≤ B := by
    have hMem : m ∈ Finset.range (k + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hm)
    have hSub : M m ≤ ∑ i ∈ Finset.range (k + 1), M i :=
      Finset.single_le_sum (fun i hi => hBound.M_nonneg i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))) hMem
    linarith [hBound.H_nonneg]
  have hH_le : H ≤ B := by
    have hSumM_nn : 0 ≤ ∑ i ∈ Finset.range (k + 1), M i :=
      Finset.sum_nonneg fun i hi => hBound.M_nonneg i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
    linarith
  have hg_zero_ball (m : ℕ) {x : Cartesian} (hx_gt : r₀ < ‖x‖) :
      iteratedFDeriv ℝ m g x = 0 := by
    have hx_not_ball : x ∉ closedBall (0 : Cartesian) r₀ := by
      rw [mem_closedBall_zero_iff]; exact not_le.mpr hx_gt
    have hx_not_supp : x ∉ tsupport g := fun h => hx_not_ball (hg_tsupp h)
    have hEv : g =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp hx_not_supp
    rw [(hEv.iteratedFDeriv ℝ m).eq_of_nhds]
    simp
  have hHalf_jet (m : ℕ) (hm : m ≤ k) {x : Cartesian}
      (hx : x ∈ halfSpace ∩ ball (0 : Cartesian) R₀) :
      iteratedFDeriv ℝ m g x = J.jet m x := by
    have hOpenU : IsOpen (halfSpace ∩ ball (0 : Cartesian) R₀) :=
      isOpen_halfSpace.inter isOpen_ball
    have hEv : g =ᶠ[𝓝 x] f :=
      Filter.eventuallyEq_of_mem (hOpenU.mem_nhds hx) fun y hy => hg_hs y hy.1
    rw [(hEv.iteratedFDeriv ℝ m).eq_of_nhds, ← iteratedFDerivWithin_of_isOpen m hOpenU hx]
    exact (J.agree m hm hx).symm
  have hHalf_zero_r₀ (m : ℕ) (hm : m ≤ k) {x : Cartesian} (hx_hs : x ∈ halfSpace)
      (hx_ge : r₀ ≤ ‖x‖) : iteratedFDeriv ℝ m g x = 0 := by
    have hTend : Tendsto (fun n : ℕ => ((1 : ℝ) + 1 / ((n : ℝ) + 1)) • x) atTop (𝓝 x) := by
      have hSc : Tendsto (fun n : ℕ => (1 : ℝ) + 1 / ((n : ℝ) + 1)) atTop (𝓝 ((1 : ℝ) + 0)) :=
        tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat
      simpa using hSc.smul (tendsto_const_nhds (x := x))
    have hZero_seq : ∀ n : ℕ, iteratedFDeriv ℝ m g (((1 : ℝ) + 1 / ((n : ℝ) + 1)) • x) = 0 := by
      intro n
      refine hg_zero_ball m ?_
      have hSc_pos : 0 ≤ (1 : ℝ) + 1 / ((n : ℝ) + 1) := by positivity
      have hSc_gt : (1 : ℝ) < 1 + 1 / ((n : ℝ) + 1) := by
        have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
        linarith
      rw [norm_smul, Real.norm_of_nonneg hSc_pos]
      have hNorm_pos : 0 < ‖x‖ := lt_of_lt_of_le hr₀ hx_ge
      calc r₀ ≤ ‖x‖ := hx_ge
        _ = 1 * ‖x‖ := (one_mul _).symm
        _ < ((1 : ℝ) + 1 / ((n : ℝ) + 1)) * ‖x‖ := mul_lt_mul_of_pos_right hSc_gt hNorm_pos
    have hCont : ContinuousAt (iteratedFDeriv ℝ m g) x :=
      (hg_cd.continuous_iteratedFDeriv (by exact_mod_cast hm)).continuousAt
    exact tendsto_nhds_unique (hCont.tendsto.comp hTend)
      (tendsto_const_nhds.congr fun n => (hZero_seq n).symm)
  have hHalf_norm (m : ℕ) (hm : m ≤ k) {x : Cartesian} (hx_hs : x ∈ halfSpace) :
      ‖iteratedFDeriv ℝ m g x‖ ≤ B := by
    by_cases hx_ball : ‖x‖ < R₀
    · rw [hHalf_jet m hm ⟨hx_hs, mem_ball_zero_iff.mpr hx_ball⟩]
      exact (hBound.jet_le m hm x (subset_closure ⟨hx_hs, mem_ball_zero_iff.mpr hx_ball⟩)).trans
        (hM_le m hm)
    · have hx_ge : r₀ ≤ ‖x‖ := hr₀R₀.le.trans (not_lt.mp hx_ball)
      rw [hHalf_zero_r₀ m hm hx_hs hx_ge, norm_zero]
      exact hB
  let H_half_fac : ℝ := 1 + 1 / (R₀ - r₀) ^ β
  have hH_half_nn : 0 ≤ H_half_fac := by
    have : 0 ≤ 1 / (R₀ - r₀) ^ β := div_nonneg zero_le_one (Real.rpow_nonneg (sub_nonneg.mpr hr₀R₀.le) _)
    linarith
  have hHalf_hold {x y : Cartesian} (hx_hs : x ∈ halfSpace) (hy_hs : y ∈ halfSpace) :
      ‖iteratedFDeriv ℝ k g x - iteratedFDeriv ℝ k g y‖ ≤ H_half_fac * B * dist x y ^ β := by
    by_cases hxy : x = y
    · subst hxy; simp [dist_self]; positivity
    by_cases hx_r₀ : ‖x‖ < r₀ <;> by_cases hy_r₀ : ‖y‖ < r₀
    · have hxU : x ∈ halfSpace ∩ ball (0 : Cartesian) R₀ :=
        ⟨hx_hs, mem_ball_zero_iff.mpr (hx_r₀.trans hr₀R₀)⟩
      have hyU : y ∈ halfSpace ∩ ball (0 : Cartesian) R₀ :=
        ⟨hy_hs, mem_ball_zero_iff.mpr (hy_r₀.trans hr₀R₀)⟩
      rw [hHalf_jet k le_rfl hxU, hHalf_jet k le_rfl hyU]
      have hI := (hBound.increment_le x (subset_closure hxU) y (subset_closure hyU) hxy).trans
        (mul_le_mul_of_nonneg_right hH_le (Real.rpow_nonneg dist_nonneg _))
      exact hI.trans (mul_le_mul_of_nonneg_right
        (le_mul_of_one_le_left hB (by dsimp [H_half_fac]; linarith [div_nonneg zero_le_one (Real.rpow_nonneg (sub_nonneg.mpr hr₀R₀.le) β)]))
        (Real.rpow_nonneg dist_nonneg _))
    · have hy_ge : r₀ ≤ ‖y‖ := not_lt.mp hy_r₀
      by_cases hy_R₀ : ‖y‖ < R₀
      · have hxU : x ∈ halfSpace ∩ ball (0 : Cartesian) R₀ :=
          ⟨hx_hs, mem_ball_zero_iff.mpr (hx_r₀.trans hr₀R₀)⟩
        have hyU : y ∈ halfSpace ∩ ball (0 : Cartesian) R₀ :=
          ⟨hy_hs, mem_ball_zero_iff.mpr hy_R₀⟩
        rw [hHalf_jet k le_rfl hxU, hHalf_jet k le_rfl hyU]
        have hI := (hBound.increment_le x (subset_closure hxU) y (subset_closure hyU) hxy).trans
          (mul_le_mul_of_nonneg_right hH_le (Real.rpow_nonneg dist_nonneg _))
        exact hI.trans (mul_le_mul_of_nonneg_right
          (le_mul_of_one_le_left hB (by dsimp [H_half_fac]; linarith [div_nonneg zero_le_one (Real.rpow_nonneg (sub_nonneg.mpr hr₀R₀.le) β)]))
          (Real.rpow_nonneg dist_nonneg _))
      · have hy_R : R₀ ≤ ‖y‖ := not_lt.mp hy_R₀
        rw [hHalf_zero_r₀ k le_rfl hy_hs hy_ge, sub_zero]
        have hDist : R₀ - r₀ ≤ dist x y := by
          rw [dist_eq_norm, norm_sub_rev]
          have h1 : ‖y‖ - ‖x‖ ≤ ‖y - x‖ := norm_sub_norm_le y x
          linarith
        have hPow : (R₀ - r₀) ^ β ≤ dist x y ^ β :=
          Real.rpow_le_rpow (sub_nonneg.mpr hr₀R₀.le) hDist hβ₀.le
        have hPow_pos : 0 < (R₀ - r₀) ^ β := Real.rpow_pos_of_pos (sub_pos.mpr hr₀R₀) β
        have hOne : 1 ≤ (1 / (R₀ - r₀) ^ β) * dist x y ^ β := by
          rw [one_div, inv_mul_eq_div, le_div_iff₀ hPow_pos, one_mul]
          exact hPow
        calc ‖iteratedFDeriv ℝ k g x‖
            ≤ B := hHalf_norm k le_rfl hx_hs
          _ ≤ B * ((1 / (R₀ - r₀) ^ β) * dist x y ^ β) := le_mul_of_one_le_right hB hOne
          _ = (1 / (R₀ - r₀) ^ β) * B * dist x y ^ β := by ring
          _ ≤ H_half_fac * B * dist x y ^ β := by
              refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg dist_nonneg _)
              refine mul_le_mul_of_nonneg_right ?_ hB
              dsimp [H_half_fac]; linarith
    · have hx_ge : r₀ ≤ ‖x‖ := not_lt.mp hx_r₀
      by_cases hx_R₀ : ‖x‖ < R₀
      · have hxU : x ∈ halfSpace ∩ ball (0 : Cartesian) R₀ :=
          ⟨hx_hs, mem_ball_zero_iff.mpr hx_R₀⟩
        have hyU : y ∈ halfSpace ∩ ball (0 : Cartesian) R₀ :=
          ⟨hy_hs, mem_ball_zero_iff.mpr (hy_r₀.trans hr₀R₀)⟩
        rw [hHalf_jet k le_rfl hxU, hHalf_jet k le_rfl hyU]
        have hI := (hBound.increment_le x (subset_closure hxU) y (subset_closure hyU) hxy).trans
          (mul_le_mul_of_nonneg_right hH_le (Real.rpow_nonneg dist_nonneg _))
        exact hI.trans (mul_le_mul_of_nonneg_right
          (le_mul_of_one_le_left hB (by dsimp [H_half_fac]; linarith [div_nonneg zero_le_one (Real.rpow_nonneg (sub_nonneg.mpr hr₀R₀.le) β)]))
          (Real.rpow_nonneg dist_nonneg _))
      · have hx_R : R₀ ≤ ‖x‖ := not_lt.mp hx_R₀
        rw [hHalf_zero_r₀ k le_rfl hx_hs hx_ge, zero_sub, norm_neg]
        have hDist : R₀ - r₀ ≤ dist x y := by
          rw [dist_eq_norm]
          have h1 : ‖x‖ - ‖y‖ ≤ ‖x - y‖ := norm_sub_norm_le x y
          linarith
        have hPow : (R₀ - r₀) ^ β ≤ dist x y ^ β :=
          Real.rpow_le_rpow (sub_nonneg.mpr hr₀R₀.le) hDist hβ₀.le
        have hPow_pos : 0 < (R₀ - r₀) ^ β := Real.rpow_pos_of_pos (sub_pos.mpr hr₀R₀) β
        have hOne : 1 ≤ (1 / (R₀ - r₀) ^ β) * dist x y ^ β := by
          rw [one_div, inv_mul_eq_div, le_div_iff₀ hPow_pos, one_mul]
          exact hPow
        calc ‖iteratedFDeriv ℝ k g y‖
            ≤ B := hHalf_norm k le_rfl hy_hs
          _ ≤ B * ((1 / (R₀ - r₀) ^ β) * dist x y ^ β) := le_mul_of_one_le_right hB hOne
          _ = (1 / (R₀ - r₀) ^ β) * B * dist x y ^ β := by ring
          _ ≤ H_half_fac * B * dist x y ^ β := by
              refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg dist_nonneg _)
              refine mul_le_mul_of_nonneg_right ?_ hB
              dsimp [H_half_fac]; linarith
    · rw [hHalf_zero_r₀ k le_rfl hx_hs (not_lt.mp hx_r₀),
          hHalf_zero_r₀ k le_rfl hy_hs (not_lt.mp hy_r₀), sub_self, norm_zero]
      exact mul_nonneg (mul_nonneg hH_half_nn hB) (Real.rpow_nonneg dist_nonneg _)
  let e₂ : Cartesian := WithLp.toLp 2 ![0, 0, 1]
  have he2_val : e₂ 2 = 1 := rfl
  have hClosed_norm (m : ℕ) (hm : m ≤ k) {x : Cartesian} (hx_cl : x ∈ closedHalfSpace) :
      ‖iteratedFDeriv ℝ m g x‖ ≤ B := by
    let seq (n : ℕ) : Cartesian := x + (1 / ((n : ℝ) + 1)) • e₂
    have hSeq_hs (n : ℕ) : seq n ∈ halfSpace := by
      change 0 < (seq n) 2
      have hx2 : 0 ≤ x 2 := hx_cl
      have hPos : 0 < 1 / ((n : ℝ) + 1) := by positivity
      change 0 < x 2 + (1 / ((n : ℝ) + 1)) * e₂ 2
      rw [he2_val, mul_one]; linarith
    have hSeq_lim : Tendsto seq atTop (𝓝 x) := by
      have hLim0 : Tendsto (fun n : ℕ => (1 / ((n : ℝ) + 1)) • e₂) atTop (𝓝 (0 : Cartesian)) := by
        rw [← zero_smul ℝ e₂]
        exact tendsto_one_div_add_atTop_nhds_zero_nat.smul (tendsto_const_nhds (x := e₂))
      rw [← add_zero x]
      exact (tendsto_const_nhds (x := x)).add hLim0
    have hCont : ContinuousAt (fun z => ‖iteratedFDeriv ℝ m g z‖) x :=
      (hg_cd.continuous_iteratedFDeriv (by exact_mod_cast hm)).continuousAt.norm
    exact le_of_tendsto (hCont.tendsto.comp hSeq_lim)
      (Eventually.of_forall fun n => hHalf_norm m hm (hSeq_hs n))
  have hClosed_hold {x y : Cartesian} (hx_cl : x ∈ closedHalfSpace) (hy_cl : y ∈ closedHalfSpace) :
      ‖iteratedFDeriv ℝ k g x - iteratedFDeriv ℝ k g y‖ ≤ H_half_fac * B * dist x y ^ β := by
    let seq (z : Cartesian) (n : ℕ) : Cartesian := z + (1 / ((n : ℝ) + 1)) • e₂
    have hSeq_hs (z : Cartesian) (hz : z ∈ closedHalfSpace) (n : ℕ) : seq z n ∈ halfSpace := by
      change 0 < z 2 + (1 / ((n : ℝ) + 1)) * e₂ 2
      have hz2 : 0 ≤ z 2 := hz
      have hPos : 0 < 1 / ((n : ℝ) + 1) := by positivity
      rw [he2_val, mul_one]; linarith
    have hSeq_lim (z : Cartesian) : Tendsto (seq z) atTop (𝓝 z) := by
      have hLim0 : Tendsto (fun n : ℕ => (1 / ((n : ℝ) + 1)) • e₂) atTop (𝓝 (0 : Cartesian)) := by
        rw [← zero_smul ℝ e₂]
        exact tendsto_one_div_add_atTop_nhds_zero_nat.smul (tendsto_const_nhds (x := e₂))
      conv_rhs => rw [← add_zero z]
      exact (tendsto_const_nhds (x := z)).add hLim0
    have hContL : Tendsto (fun n => ‖iteratedFDeriv ℝ k g (seq x n) - iteratedFDeriv ℝ k g (seq y n)‖)
        atTop (𝓝 ‖iteratedFDeriv ℝ k g x - iteratedFDeriv ℝ k g y‖) :=
      (((hg_cd.continuous_iteratedFDeriv le_rfl).continuousAt.tendsto.comp (hSeq_lim x)).sub
        ((hg_cd.continuous_iteratedFDeriv le_rfl).continuousAt.tendsto.comp (hSeq_lim y))).norm
    have hDist_lim : Tendsto (fun n => dist (seq x n) (seq y n)) atTop (𝓝 (dist x y)) :=
      (hSeq_lim x).dist (hSeq_lim y)
    have hContR : Tendsto (fun n => H_half_fac * B * dist (seq x n) (seq y n) ^ β)
        atTop (𝓝 (H_half_fac * B * dist x y ^ β)) :=
      tendsto_const_nhds.mul (hDist_lim.rpow_const (Or.inr hβ₀.le))
    exact le_of_tendsto_of_tendsto hContL hContR
      (Eventually.of_forall fun n => hHalf_hold (hSeq_hs x hx_cl n) (hSeq_hs y hy_cl n))
  have hNeg_eq {x : Cartesian} (hx_neg : x 2 < 0) :
      g =ᶠ[𝓝 x] fun y => ∑ j : Fin (k + 1), hestenesCoeff k j • g (scaleZCLM (hestenesNode k j) y) := by
    refine Filter.eventuallyEq_of_mem (isOpen_negHalfSpace.mem_nhds hx_neg) fun y hy => ?_
    have hy_not : ¬ (0 ≤ y 2) := not_le.mpr hy
    change hestenesPatchExtend k J y = _
    dsimp only [hestenesPatchExtend, hestenesExtend]
    simp only [hy_not, ↓reduceIte]
    refine Finset.sum_congr rfl fun j _ => ?_
    congr 1
    have hj_hs : 0 ≤ (scaleZCLM (hestenesNode k j) y) 2 := by
      simp only [scaleZCLM_apply_two]
      exact mul_nonneg_of_nonpos_of_nonpos (hestenesNode_neg k j).le (le_of_lt hy)
    dsimp only [g, hestenesPatchExtend]
    rw [hestenesExtend_eq_of_mem k _ hj_hs]
  let cNode : Fin (k + 1) → ℝ := fun j => max 1 |hestenesNode k j|
  let K_sup : ℝ := 1 + ∑ j : Fin (k + 1), |hestenesCoeff k j| * (cNode j) ^ k
  let H_neg_fac : ℝ := ∑ j : Fin (k + 1), |hestenesCoeff k j| * (cNode j) ^ ((k : ℝ) + β)
  have hNeg_deriv (m : ℕ) (hm : m ≤ k) {x : Cartesian} (hx_neg : x 2 < 0) :
      iteratedFDeriv ℝ m g x = ∑ j : Fin (k + 1), hestenesCoeff k j •
        (iteratedFDeriv ℝ m g (scaleZCLM (hestenesNode k j) x)).compContinuousLinearMap
          (fun _ => scaleZCLM (hestenesNode k j)) := by
    rw [((hNeg_eq hx_neg).iteratedFDeriv ℝ m).eq_of_nhds]
    have hg_m : ContDiff ℝ m g := hg_cd.of_le (by exact_mod_cast hm)
    have hTerm_cd (j : Fin (k + 1)) :
        ContDiff ℝ m (fun y => hestenesCoeff k j • g (scaleZCLM (hestenesNode k j) y)) :=
      (hg_m.comp (scaleZCLM (hestenesNode k j)).contDiff).const_smul (hestenesCoeff k j)
    rw [iteratedFDeriv_fun_sum_apply (fun j _ => (hTerm_cd j).contDiffAt)]
    refine Finset.sum_congr rfl fun j _ => ?_
    refine (iteratedFDeriv_const_smul_apply
      ((hg_m.comp (scaleZCLM (hestenesNode k j)).contDiff).contDiffAt)).trans ?_
    congr 1
    exact iteratedFDeriv_comp_clm m (scaleZCLM (hestenesNode k j)) hg_m x
  have hNeg_norm (m : ℕ) (hm : m ≤ k) {x : Cartesian} (hx_neg : x 2 < 0) :
      ‖iteratedFDeriv ℝ m g x‖ ≤ K_sup * B := by
    rw [hNeg_deriv m hm hx_neg]
    refine (norm_sum_le _ _).trans ?_
    have hTerm_le (j : Fin (k + 1)) :
        ‖hestenesCoeff k j • (iteratedFDeriv ℝ m g (scaleZCLM (hestenesNode k j) x)).compContinuousLinearMap
          (fun _ => scaleZCLM (hestenesNode k j))‖ ≤
          |hestenesCoeff k j| * (cNode j) ^ k * B := by
      rw [norm_smul, Real.norm_eq_abs]
      have hComp : ‖(iteratedFDeriv ℝ m g (scaleZCLM (hestenesNode k j) x)).compContinuousLinearMap
          (fun _ => scaleZCLM (hestenesNode k j))‖ ≤ (cNode j) ^ m * B := by
        refine ContinuousMultilinearMap.opNorm_le_bound (mul_nonneg (pow_nonneg (by positivity) _) hB) fun v => ?_
        have hScale_hs : scaleZCLM (hestenesNode k j) x ∈ halfSpace := by
          change 0 < hestenesNode k j * x 2
          exact mul_pos_of_neg_of_neg (hestenesNode_neg k j) hx_neg
        have hBd_g := hHalf_norm m hm hScale_hs
        have hNorm_S : ‖scaleZCLM (hestenesNode k j)‖ ≤ cNode j := norm_scaleZCLM_le _
        calc ‖iteratedFDeriv ℝ m g (scaleZCLM (hestenesNode k j) x)
              (fun i => scaleZCLM (hestenesNode k j) (v i))‖
            ≤ ‖iteratedFDeriv ℝ m g (scaleZCLM (hestenesNode k j) x)‖ *
                ∏ i : Fin m, ‖scaleZCLM (hestenesNode k j) (v i)‖ :=
              ContinuousMultilinearMap.le_opNorm _ _
          _ ≤ B * ∏ i : Fin m, (cNode j * ‖v i‖) :=
              mul_le_mul hBd_g
                (Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun i _ =>
                  ((scaleZCLM (hestenesNode k j)).le_opNorm (v i)).trans
                    (mul_le_mul_of_nonneg_right hNorm_S (norm_nonneg (v i))))
                (Finset.prod_nonneg fun _ _ => norm_nonneg _) hB
          _ = (cNode j) ^ m * B * ∏ i : Fin m, ‖v i‖ := by
              rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
              ring
      have hc_ge1 : 1 ≤ cNode j := le_max_left 1 _
      have hPow_le : (cNode j) ^ m ≤ (cNode j) ^ k := pow_le_pow_right₀ hc_ge1 hm
      calc |hestenesCoeff k j| *
            ‖(iteratedFDeriv ℝ m g (scaleZCLM (hestenesNode k j) x)).compContinuousLinearMap
              (fun _ => scaleZCLM (hestenesNode k j))‖
          ≤ |hestenesCoeff k j| * ((cNode j) ^ m * B) :=
            mul_le_mul_of_nonneg_left hComp (abs_nonneg _)
        _ ≤ |hestenesCoeff k j| * ((cNode j) ^ k * B) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hPow_le hB) (abs_nonneg _)
        _ = |hestenesCoeff k j| * (cNode j) ^ k * B := by ring
    calc ∑ j : Fin (k + 1), _
        ≤ ∑ j : Fin (k + 1), |hestenesCoeff k j| * (cNode j) ^ k * B :=
          Finset.sum_le_sum fun j _ => hTerm_le j
      _ = (∑ j : Fin (k + 1), |hestenesCoeff k j| * (cNode j) ^ k) * B := (Finset.sum_mul _ _ _).symm
      _ ≤ K_sup * B := by
          refine mul_le_mul_of_nonneg_right ?_ hB
          dsimp [K_sup]; linarith
  have hGlob_norm (m : ℕ) (hm : m ≤ k) (x : Cartesian) :
      ‖iteratedFDeriv ℝ m g x‖ ≤ K_sup * B := by
    by_cases hx : 0 ≤ x 2
    · have hS : 0 ≤ ∑ j : Fin (k + 1), |hestenesCoeff k j| * (cNode j) ^ k :=
        Finset.sum_nonneg fun j _ => mul_nonneg (abs_nonneg _) (pow_nonneg (by positivity) _)
      exact (hClosed_norm m hm hx).trans (le_mul_of_one_le_left hB (le_add_of_le_of_nonneg le_rfl hS))
    · exact hNeg_norm m hm (not_le.mp hx)
  have hNeg_hold {x y : Cartesian} (hx_neg : x 2 < 0) (hy_neg : y 2 < 0) :
      ‖iteratedFDeriv ℝ k g x - iteratedFDeriv ℝ k g y‖ ≤
        H_neg_fac * H_half_fac * B * dist x y ^ β := by
    rw [hNeg_deriv k le_rfl hx_neg, hNeg_deriv k le_rfl hy_neg, ← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    have hTerm (j : Fin (k + 1)) :
        ‖hestenesCoeff k j •
            (iteratedFDeriv ℝ k g (scaleZCLM (hestenesNode k j) x)).compContinuousLinearMap
              (fun _ => scaleZCLM (hestenesNode k j)) -
          hestenesCoeff k j •
            (iteratedFDeriv ℝ k g (scaleZCLM (hestenesNode k j) y)).compContinuousLinearMap
              (fun _ => scaleZCLM (hestenesNode k j))‖ ≤
          (|hestenesCoeff k j| * (cNode j) ^ ((k : ℝ) + β)) *
            (H_half_fac * B * dist x y ^ β) := by
      rw [← smul_sub, norm_smul, Real.norm_eq_abs]
      let sx := scaleZCLM (hestenesNode k j) x
      let sy := scaleZCLM (hestenesNode k j) y
      have hsx : sx ∈ halfSpace := mul_pos_of_neg_of_neg (hestenesNode_neg k j) hx_neg
      have hsy : sy ∈ halfSpace := mul_pos_of_neg_of_neg (hestenesNode_neg k j) hy_neg
      have hDiff_bd := hHalf_hold hsx hsy
      have hNorm_S : ‖scaleZCLM (hestenesNode k j)‖ ≤ cNode j := norm_scaleZCLM_le _
      have hDist_S : dist sx sy ≤ cNode j * dist x y := by
        rw [dist_eq_norm, dist_eq_norm, ← ContinuousLinearMap.map_sub]
        exact ((scaleZCLM (hestenesNode k j)).le_opNorm (x - y)).trans
          (mul_le_mul_of_nonneg_right hNorm_S (norm_nonneg _))
      have hPow_S : dist sx sy ^ β ≤ (cNode j) ^ β * dist x y ^ β := by
        calc dist sx sy ^ β ≤ (cNode j * dist x y) ^ β :=
              Real.rpow_le_rpow dist_nonneg hDist_S hβ₀.le
          _ = (cNode j) ^ β * dist x y ^ β :=
              Real.mul_rpow (by positivity) dist_nonneg
      have hOp : ‖(iteratedFDeriv ℝ k g sx).compContinuousLinearMap (fun _ => scaleZCLM (hestenesNode k j)) -
            (iteratedFDeriv ℝ k g sy).compContinuousLinearMap (fun _ => scaleZCLM (hestenesNode k j))‖ ≤
            (cNode j) ^ k * (H_half_fac * B * dist sx sy ^ β) := by
        refine ContinuousMultilinearMap.opNorm_le_bound
          (mul_nonneg (pow_nonneg (by positivity) _)
            (mul_nonneg (mul_nonneg hH_half_nn hB) (Real.rpow_nonneg dist_nonneg _))) fun v => ?_
        have hSubApp : ((iteratedFDeriv ℝ k g sx).compContinuousLinearMap (fun _ => scaleZCLM (hestenesNode k j)) -
            (iteratedFDeriv ℝ k g sy).compContinuousLinearMap (fun _ => scaleZCLM (hestenesNode k j))) v =
            (iteratedFDeriv ℝ k g sx - iteratedFDeriv ℝ k g sy)
              (fun i => scaleZCLM (hestenesNode k j) (v i)) := rfl
        rw [hSubApp]
        calc ‖(iteratedFDeriv ℝ k g sx - iteratedFDeriv ℝ k g sy)
                (fun i => scaleZCLM (hestenesNode k j) (v i))‖
            ≤ ‖iteratedFDeriv ℝ k g sx - iteratedFDeriv ℝ k g sy‖ *
                ∏ i : Fin k, ‖scaleZCLM (hestenesNode k j) (v i)‖ :=
              ContinuousMultilinearMap.le_opNorm _ _
          _ ≤ (H_half_fac * B * dist sx sy ^ β) * ∏ i : Fin k, (cNode j * ‖v i‖) :=
              mul_le_mul hDiff_bd
                (Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun i _ =>
                  ((scaleZCLM (hestenesNode k j)).le_opNorm (v i)).trans
                    (mul_le_mul_of_nonneg_right hNorm_S (norm_nonneg (v i))))
                (Finset.prod_nonneg fun _ _ => norm_nonneg _)
                (mul_nonneg (mul_nonneg hH_half_nn hB) (Real.rpow_nonneg dist_nonneg _))
          _ = (cNode j) ^ k * (H_half_fac * B * dist sx sy ^ β) * ∏ i : Fin k, ‖v i‖ := by
              rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
              ring
      have hc_pos : 0 < cNode j := lt_of_lt_of_le zero_lt_one (le_max_left 1 _)
      have hRpow_add : (cNode j) ^ k * (cNode j) ^ β = (cNode j) ^ ((k : ℝ) + β) := by
        rw [← Real.rpow_natCast (cNode j) k, ← Real.rpow_add hc_pos]
      calc |hestenesCoeff k j| *
            ‖(iteratedFDeriv ℝ k g sx).compContinuousLinearMap (fun _ => scaleZCLM (hestenesNode k j)) -
              (iteratedFDeriv ℝ k g sy).compContinuousLinearMap (fun _ => scaleZCLM (hestenesNode k j))‖
          ≤ |hestenesCoeff k j| * ((cNode j) ^ k * (H_half_fac * B * dist sx sy ^ β)) :=
            mul_le_mul_of_nonneg_left hOp (abs_nonneg _)
        _ ≤ |hestenesCoeff k j| * ((cNode j) ^ k * (H_half_fac * B * ((cNode j) ^ β * dist x y ^ β))) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left hPow_S (mul_nonneg hH_half_nn hB))
                (pow_nonneg hc_pos.le k))
              (abs_nonneg _)
        _ = |hestenesCoeff k j| * ((cNode j) ^ k * (cNode j) ^ β) * (H_half_fac * B * dist x y ^ β) := by
            ring
        _ = (|hestenesCoeff k j| * (cNode j) ^ ((k : ℝ) + β)) * (H_half_fac * B * dist x y ^ β) := by
            rw [hRpow_add]
    calc ∑ j : Fin (k + 1), _
        ≤ ∑ j : Fin (k + 1), (|hestenesCoeff k j| * (cNode j) ^ ((k : ℝ) + β)) *
            (H_half_fac * B * dist x y ^ β) := Finset.sum_le_sum fun j _ => hTerm j
      _ = H_neg_fac * (H_half_fac * B * dist x y ^ β) := (Finset.sum_mul _ _ _).symm
      _ = H_neg_fac * H_half_fac * B * dist x y ^ β := by ring
  have hNeg_cl_hold {x y : Cartesian} (hx_le : x 2 ≤ 0) (hy_neg : y 2 < 0) :
      ‖iteratedFDeriv ℝ k g x - iteratedFDeriv ℝ k g y‖ ≤
        H_neg_fac * H_half_fac * B * dist x y ^ β := by
    let seq (n : ℕ) : Cartesian := x - (1 / ((n : ℝ) + 1)) • e₂
    have hSeq_neg (n : ℕ) : (seq n) 2 < 0 := by
      have hPos : 0 < 1 / ((n : ℝ) + 1) := by positivity
      change (x - (1 / ((n : ℝ) + 1)) • e₂) 2 < 0
      change x 2 - (1 / ((n : ℝ) + 1)) * e₂ 2 < 0
      rw [he2_val, mul_one]; linarith
    have hSeq_lim : Tendsto seq atTop (𝓝 x) := by
      have hLim0 : Tendsto (fun n : ℕ => (1 / ((n : ℝ) + 1)) • e₂) atTop (𝓝 (0 : Cartesian)) := by
        rw [← zero_smul ℝ e₂]
        exact tendsto_one_div_add_atTop_nhds_zero_nat.smul (tendsto_const_nhds (x := e₂))
      rw [← sub_zero x]
      exact (tendsto_const_nhds (x := x)).sub hLim0
    have hContL : Tendsto (fun n => ‖iteratedFDeriv ℝ k g (seq n) - iteratedFDeriv ℝ k g y‖)
        atTop (𝓝 ‖iteratedFDeriv ℝ k g x - iteratedFDeriv ℝ k g y‖) :=
      (((hg_cd.continuous_iteratedFDeriv le_rfl).continuousAt.tendsto.comp hSeq_lim).sub
        tendsto_const_nhds).norm
    have hDist_lim : Tendsto (fun n => dist (seq n) y) atTop (𝓝 (dist x y)) :=
      hSeq_lim.dist tendsto_const_nhds
    have hContR : Tendsto (fun n => H_neg_fac * H_half_fac * B * dist (seq n) y ^ β)
        atTop (𝓝 (H_neg_fac * H_half_fac * B * dist x y ^ β)) :=
      tendsto_const_nhds.mul (hDist_lim.rpow_const (Or.inr hβ₀.le))
    exact le_of_tendsto_of_tendsto hContL hContR
      (Eventually.of_forall fun n => hNeg_hold (hSeq_neg n) hy_neg)
  have hGlob_hold (x y : Cartesian) :
      ‖iteratedFDeriv ℝ k g x - iteratedFDeriv ℝ k g y‖ ≤
        (1 + H_neg_fac) * H_half_fac * B * dist x y ^ β := by
    have hH_neg_nn : 0 ≤ H_neg_fac :=
      Finset.sum_nonneg fun j _ => mul_nonneg (abs_nonneg _) (Real.rpow_nonneg (by positivity) _)
    by_cases hx : 0 ≤ x 2 <;> by_cases hy : 0 ≤ y 2
    · refine (hClosed_hold hx hy).trans (mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg dist_nonneg _))
      have h1 : (1 : ℝ) ≤ 1 + H_neg_fac := le_add_of_le_of_nonneg le_rfl hH_neg_nn
      exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hH_half_nn h1) hB
    · have hy_neg : y 2 < 0 := not_le.mp hy
      let t : ℝ := x 2 / (x 2 - y 2)
      let z : Cartesian := (1 - t) • x + t • y
      have hDen : 0 < x 2 - y 2 := sub_pos.mpr (lt_of_lt_of_le hy_neg hx)
      have ht_nn : 0 ≤ t := div_nonneg hx hDen.le
      have ht_le1 : t ≤ 1 := (div_le_one hDen).mpr (by linarith)
      have hz0 : z 2 = 0 := by
        change (1 - t) * x 2 + t * y 2 = 0
        dsimp only [t]; field_simp [hDen.ne']; ring
      have hxz : dist x z ≤ dist x y := by
        rw [dist_eq_norm, dist_eq_norm]
        have hSub : x - z = t • (x - y) := by
          change x - ((1 - t) • x + t • y) = t • (x - y); module
        rw [hSub, norm_smul, Real.norm_of_nonneg ht_nn]
        exact mul_le_of_le_one_left (norm_nonneg _) ht_le1
      have hzy : dist z y ≤ dist x y := by
        rw [dist_eq_norm, dist_eq_norm]
        have hSub : z - y = (1 - t) • (x - y) := by
          change (1 - t) • x + t • y - y = (1 - t) • (x - y); module
        rw [hSub, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr ht_le1)]
        exact mul_le_of_le_one_left (norm_nonneg _) (by linarith)
      have h1 : ‖iteratedFDeriv ℝ k g x - iteratedFDeriv ℝ k g z‖ ≤ H_half_fac * B * dist x y ^ β :=
        (hClosed_hold hx hz0.ge).trans
          (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow dist_nonneg hxz hβ₀.le) (mul_nonneg hH_half_nn hB))
      have h2 : ‖iteratedFDeriv ℝ k g z - iteratedFDeriv ℝ k g y‖ ≤
          H_neg_fac * H_half_fac * B * dist x y ^ β :=
        (hNeg_cl_hold hz0.le hy_neg).trans
          (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow dist_nonneg hzy hβ₀.le)
            (mul_nonneg (mul_nonneg hH_neg_nn hH_half_nn) hB))
      calc ‖iteratedFDeriv ℝ k g x - iteratedFDeriv ℝ k g y‖
          ≤ ‖iteratedFDeriv ℝ k g x - iteratedFDeriv ℝ k g z‖ +
              ‖iteratedFDeriv ℝ k g z - iteratedFDeriv ℝ k g y‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ ≤ H_half_fac * B * dist x y ^ β + H_neg_fac * H_half_fac * B * dist x y ^ β := add_le_add h1 h2
        _ = (1 + H_neg_fac) * H_half_fac * B * dist x y ^ β := by ring
    · have hx_neg : x 2 < 0 := not_le.mp hx
      let t : ℝ := y 2 / (y 2 - x 2)
      let z : Cartesian := (1 - t) • y + t • x
      have hDen : 0 < y 2 - x 2 := sub_pos.mpr (lt_of_lt_of_le hx_neg hy)
      have ht_nn : 0 ≤ t := div_nonneg hy hDen.le
      have ht_le1 : t ≤ 1 := (div_le_one hDen).mpr (by linarith)
      have hz0 : z 2 = 0 := by
        change (1 - t) * y 2 + t * x 2 = 0
        dsimp only [t]; field_simp [hDen.ne']; ring
      have hxz : dist x z ≤ dist x y := by
        rw [dist_eq_norm, dist_eq_norm]
        have hSub : x - z = (1 - t) • (x - y) := by
          change x - ((1 - t) • y + t • x) = (1 - t) • (x - y); module
        rw [hSub, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr ht_le1)]
        exact mul_le_of_le_one_left (norm_nonneg _) (by linarith)
      have hzy : dist z y ≤ dist x y := by
        rw [dist_eq_norm, dist_eq_norm]
        have hSub : z - y = t • (x - y) := by
          change (1 - t) • y + t • x - y = t • (x - y); module
        rw [hSub, norm_smul, Real.norm_of_nonneg ht_nn]
        exact mul_le_of_le_one_left (norm_nonneg _) ht_le1
      have h1 : ‖iteratedFDeriv ℝ k g x - iteratedFDeriv ℝ k g z‖ ≤
          H_neg_fac * H_half_fac * B * dist x y ^ β := by
        rw [norm_sub_rev]
        exact (hNeg_cl_hold hz0.le hx_neg).trans
          (mul_le_mul_of_nonneg_left (by rw [dist_comm]; exact Real.rpow_le_rpow dist_nonneg hxz hβ₀.le)
            (mul_nonneg (mul_nonneg hH_neg_nn hH_half_nn) hB))
      have h2 : ‖iteratedFDeriv ℝ k g z - iteratedFDeriv ℝ k g y‖ ≤ H_half_fac * B * dist x y ^ β :=
        (hClosed_hold hz0.ge hy).trans
          (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow dist_nonneg hzy hβ₀.le) (mul_nonneg hH_half_nn hB))
      calc ‖iteratedFDeriv ℝ k g x - iteratedFDeriv ℝ k g y‖
          ≤ ‖iteratedFDeriv ℝ k g x - iteratedFDeriv ℝ k g z‖ +
              ‖iteratedFDeriv ℝ k g z - iteratedFDeriv ℝ k g y‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ ≤ H_neg_fac * H_half_fac * B * dist x y ^ β + H_half_fac * B * dist x y ^ β := add_le_add h1 h2
        _ = (1 + H_neg_fac) * H_half_fac * B * dist x y ^ β := by ring
    · refine (hNeg_hold (not_le.mp hx) (not_le.mp hy)).trans
        (mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg dist_nonneg _))
      have h1 : H_neg_fac ≤ 1 + H_neg_fac := le_add_of_nonneg_left zero_le_one
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 hH_half_nn) hB
  have hH_neg_nn : 0 ≤ H_neg_fac :=
    Finset.sum_nonneg fun j _ => mul_nonneg (abs_nonneg _) (Real.rpow_nonneg (by positivity) _)
  have hNH_nn : 0 ≤ (1 + H_neg_fac) * H_half_fac :=
    mul_nonneg (add_nonneg zero_le_one hH_neg_nn) hH_half_nn
  have hK_nn : 0 ≤ K_sup := by
    have hSum : 0 ≤ ∑ j : Fin (k + 1), |hestenesCoeff k j| * (cNode j) ^ k :=
      Finset.sum_nonneg fun j _ => mul_nonneg (abs_nonneg _) (pow_nonneg (by positivity) _)
    dsimp [K_sup]; linarith
  have hk2_ge1 : (1 : ℝ) ≤ (k : ℝ) + 2 := by linarith
  have hK_le : K_sup * B ≤ hestenesExtConst k r₀ R₀ β * B := by
    refine mul_le_mul_of_nonneg_right ?_ hB
    exact (le_add_of_le_of_nonneg le_rfl hNH_nn).trans
      (le_mul_of_one_le_left (add_nonneg hK_nn hNH_nn) hk2_ge1)
  have hHN_le : (1 + H_neg_fac) * H_half_fac * B ≤ hestenesExtConst k r₀ R₀ β * B := by
    refine mul_le_mul_of_nonneg_right ?_ hB
    exact (le_add_of_nonneg_left hK_nn).trans
      (le_mul_of_one_le_left (add_nonneg hK_nn hNH_nn) hk2_ge1)
  exact ⟨hg_cd, hg_supp, hg_tsupp, hg_hs,
    fun m hm x => (hGlob_norm m hm x).trans hK_le,
    fun x y => (hGlob_hold x y).trans (mul_le_mul_of_nonneg_right hHN_le (Real.rpow_nonneg dist_nonneg _))⟩

private lemma compact_plane_holder_extend_univ {k : ℕ} {r₀ R₀ β Bb : ℝ}
    (hr₀ : 0 < r₀) (hr₀R₀ : r₀ < R₀) (hβ₀ : 0 ≤ β) (hBb : 0 ≤ Bb)
    {b : Plane → Cartesian}
    (hbSupp : ∀ z' : Plane, r₀ ≤ ‖z'‖ → b z' = 0)
    (hbHold : HolderData (ball (0 : Plane) R₀) b k β Bb) :
    ContDiff ℝ k b ∧
    HasCompactSupport b ∧
    tsupport b ⊆ closedBall (0 : Plane) r₀ ∧
    ∀ R₁ : ℝ, 0 < R₁ → HolderData (ball (0 : Plane) R₁) b k β (((k : ℝ) + 2) * Bb) := by
  obtain ⟨J, hJ_bud⟩ := hbHold
  have hb_cd : ContDiff ℝ k b := by
    rw [contDiff_iff_contDiffAt]
    intro z'
    by_cases hz : ‖z'‖ < R₀
    · exact J.contDiffOn.contDiffAt (isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hz))
    · have hz_gt : r₀ < ‖z'‖ := lt_of_lt_of_le hr₀R₀ (not_lt.mp hz)
      have hOpen_out : IsOpen (closedBall (0 : Plane) r₀)ᶜ := isClosed_closedBall.isOpen_compl
      have hz_out : z' ∈ (closedBall (0 : Plane) r₀)ᶜ := by
        rw [mem_compl_iff, mem_closedBall_zero_iff]; exact not_le.mpr hz_gt
      have hEv0 : b =ᶠ[𝓝 z'] 0 :=
        Filter.eventuallyEq_of_mem (hOpen_out.mem_nhds hz_out) fun w hw => by
          rw [mem_compl_iff, mem_closedBall_zero_iff] at hw
          exact hbSupp w (not_le.mp hw).le
      exact contDiffAt_const.congr_of_eventuallyEq hEv0
  have hb_tsupp : tsupport b ⊆ closedBall (0 : Plane) r₀ := by
    refine closure_minimal (fun z' hz => ?_) isClosed_closedBall
    rw [mem_closedBall_zero_iff]
    by_contra hGt
    exact hz (hbSupp z' (not_le.mp hGt).le)
  have hb_supp : HasCompactSupport b :=
    (isCompact_closedBall (0 : Plane) r₀).of_isClosed_subset (isClosed_tsupport b) hb_tsupp
  have hb_tsupp_R₀ : tsupport b ⊆ ball (0 : Plane) R₀ :=
    hb_tsupp.trans (closedBall_subset_ball hr₀R₀)
  obtain ⟨hb_bd, hb_hold⟩ :=
    compact_tsupport_global_bounds (hr₀.trans hr₀R₀) hβ₀ hBb hb_cd hb_tsupp_R₀ ⟨J, hJ_bud⟩
  exact ⟨hb_cd, hb_supp, hb_tsupp,
    fun R₁ _ => holderData_of_contDiff_global hβ₀ hBb hb_cd hb_bd hb_hold isOpen_ball⟩

private lemma eLpNorm_le_of_tendsto_halfSpace {F : Type} [NormedAddCommGroup F]
    {q : ℝ≥0∞} (hq0 : q ≠ 0) (hq_top : q ≠ ⊤)
    {g_seq : ℕ → Cartesian → F} {g : Cartesian → F} {M : ℝ} (_hM : 0 ≤ M)
    (hg_seq_meas : ∀ n, AEStronglyMeasurable (g_seq n) (volume.restrict halfSpace))
    (_hg_meas : AEStronglyMeasurable g (volume.restrict halfSpace))
    (hLim : ∀ x ∈ halfSpace, Tendsto (fun n => g_seq n x) atTop (𝓝 (g x)))
    (hBd : ∀ n, eLpNorm (g_seq n) q (volume.restrict halfSpace) ≤ ENNReal.ofReal M) :
    eLpNorm g q (volume.restrict halfSpace) ≤ ENNReal.ofReal M := by
  let μ := volume.restrict halfSpace
  have hq_pos : 0 < q.toReal := ENNReal.toReal_pos hq0 hq_top
  have hInv_pos : 0 ≤ 1 / q.toReal := div_nonneg zero_le_one hq_pos.le
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hq0 hq_top]
  have hLe_lint : ∫⁻ x, (‖g x‖ₑ) ^ q.toReal ∂μ ≤ (ENNReal.ofReal M) ^ q.toReal := by
    have hAe_eq : (fun x => (‖g x‖ₑ) ^ q.toReal) =ᵐ[μ]
        (fun x => Filter.liminf (fun n => (‖g_seq n x‖ₑ) ^ q.toReal) atTop) := by
      refine (ae_restrict_mem measurableSet_halfSpace).mono fun x hx => ?_
      have hT_real : Tendsto (fun n => ‖g_seq n x‖ ^ q.toReal) atTop (𝓝 (‖g x‖ ^ q.toReal)) :=
        ((hLim x hx).norm).rpow_const (Or.inr hq_pos.le)
      have hT_enn : Tendsto (fun n => (‖g_seq n x‖ₑ) ^ q.toReal) atTop (𝓝 ((‖g x‖ₑ) ^ q.toReal)) := by
        have hEq_n (n : ℕ) : (‖g_seq n x‖ₑ) ^ q.toReal = ENNReal.ofReal (‖g_seq n x‖ ^ q.toReal) := by
          rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hq_pos.le]
        have hEq_g : (‖g x‖ₑ) ^ q.toReal = ENNReal.ofReal (‖g x‖ ^ q.toReal) := by
          rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hq_pos.le]
        simp_rw [hEq_n, hEq_g]
        exact ENNReal.continuous_ofReal.tendsto _ |>.comp hT_real
      exact hT_enn.liminf_eq.symm
    rw [lintegral_congr_ae hAe_eq]
    have hFatou : ∫⁻ x, Filter.liminf (fun n => (‖g_seq n x‖ₑ) ^ q.toReal) atTop ∂μ ≤
        Filter.liminf (fun n => ∫⁻ x, (‖g_seq n x‖ₑ) ^ q.toReal ∂μ) atTop :=
      MeasureTheory.lintegral_liminf_le' fun n => (hg_seq_meas n).enorm.pow_const q.toReal
    have hEv_n : ∀ᶠ n in atTop, ∫⁻ x, (‖g_seq n x‖ₑ) ^ q.toReal ∂μ ≤ (ENNReal.ofReal M) ^ q.toReal := by
      refine Filter.Eventually.of_forall fun n => ?_
      have hN := hBd n
      rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hq0 hq_top] at hN
      calc ∫⁻ x, (‖g_seq n x‖ₑ) ^ q.toReal ∂μ
          = ((∫⁻ x, (‖g_seq n x‖ₑ) ^ q.toReal ∂μ) ^ (1 / q.toReal)) ^ q.toReal := by
            rw [← ENNReal.rpow_mul, one_div_mul_cancel hq_pos.ne', ENNReal.rpow_one]
        _ ≤ (ENNReal.ofReal M) ^ q.toReal :=
            ENNReal.rpow_le_rpow hN hq_pos.le
    exact hFatou.trans (Filter.liminf_le_of_le
      (⟨(0 : ℝ≥0∞), Filter.Eventually.of_forall fun _ => zero_le⟩)
      fun _ hb => let ⟨_, hbn, hna⟩ := (hb.and hEv_n).exists; hbn.trans hna)
  calc (∫⁻ x, (‖g x‖ₑ) ^ q.toReal ∂μ) ^ (1 / q.toReal)
      ≤ ((ENNReal.ofReal M) ^ q.toReal) ^ (1 / q.toReal) := ENNReal.rpow_le_rpow hLe_lint hInv_pos
    _ = ENNReal.ofReal M := by
        rw [← ENNReal.rpow_mul, mul_one_div_cancel hq_pos.ne', ENNReal.rpow_one]

private lemma eLpNorm2_inner_sub_tendsto_zero {f_seq : ℕ → Cartesian → Cartesian}
    {f : Cartesian → Cartesian} {ψ : Cartesian → Cartesian}
    (hf_seq_mem : ∀ n, MemLp (f_seq n) 2 volume) (hf_mem : MemLp f 2 volume)
    (hψ_cd : ContDiff ℝ (⊤ : ℕ∞) ψ) (hψ_supp : HasCompactSupport ψ)
    (hL2_lim : Tendsto (fun n => eLpNorm (fun x => f_seq n x - f x) 2 volume) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x in halfSpace, ⟪f_seq n x, ψ x⟫_ℝ) atTop
      (𝓝 (∫ x in halfSpace, ⟪f x, ψ x⟫_ℝ)) := by
  have hψ_mem : MemLp ψ 2 (volume.restrict halfSpace) :=
    (hψ_cd.continuous.memLp_of_hasCompactSupport hψ_supp).restrict halfSpace
  have hInt_inner {g : Cartesian → Cartesian} (hg : MemLp g 2 (volume.restrict halfSpace)) :
      Integrable (fun x => ⟪g x, ψ x⟫_ℝ) (volume.restrict halfSpace) :=
    (hg.norm.integrable_mul hψ_mem.norm).mono'
      (hg.aestronglyMeasurable.inner hψ_mem.aestronglyMeasurable)
      (Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs]; exact abs_real_inner_le_norm _ _)
  have hInt_f : Integrable (fun x => ⟪f x, ψ x⟫_ℝ) (volume.restrict halfSpace) :=
    hInt_inner (hf_mem.restrict halfSpace)
  have hInt_n (n : ℕ) : Integrable (fun x => ⟪f_seq n x, ψ x⟫_ℝ) (volume.restrict halfSpace) :=
    hInt_inner ((hf_seq_mem n).restrict halfSpace)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hBd (n : ℕ) :
      ‖(∫ x in halfSpace, ⟪f_seq n x, ψ x⟫_ℝ) - ∫ x in halfSpace, ⟪f x, ψ x⟫_ℝ‖ ≤
        (eLpNorm (fun x => f_seq n x - f x) 2 volume).toReal *
          (eLpNorm ψ 2 (volume.restrict halfSpace)).toReal := by
    rw [← integral_sub (hInt_n n) hInt_f]
    have hSubEq : (fun x => ⟪f_seq n x, ψ x⟫_ℝ - ⟪f x, ψ x⟫_ℝ) =
        fun x => ⟪f_seq n x - f x, ψ x⟫_ℝ := by
      ext x; rw [inner_sub_left]
    rw [hSubEq]
    have hDiff_mem : MemLp (fun x => f_seq n x - f x) 2 (volume.restrict halfSpace) :=
      ((hf_seq_mem n).sub hf_mem).restrict halfSpace
    calc ‖∫ x in halfSpace, ⟪f_seq n x - f x, ψ x⟫_ℝ‖
        ≤ ∫ x in halfSpace, ‖⟪f_seq n x - f x, ψ x⟫_ℝ‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ x in halfSpace, ‖f_seq n x - f x‖ * ‖ψ x‖ := by
          refine integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _) ?_
            (Eventually.of_forall fun x => norm_inner_le_norm _ _)
          exact hDiff_mem.norm.integrable_mul hψ_mem.norm
      _ ≤ (eLpNorm (fun x => f_seq n x - f x) 2 (volume.restrict halfSpace)).toReal *
            (eLpNorm ψ 2 (volume.restrict halfSpace)).toReal := by
          have hConj : (2 : ℝ).HolderConjugate 2 := Real.holderConjugate_iff.mpr ⟨by norm_num, by norm_num⟩
          have hL := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict halfSpace) hConj
            hDiff_mem.aestronglyMeasurable.enorm hψ_mem.aestronglyMeasurable.enorm
          have hNorm1 : (eLpNorm (fun x => f_seq n x - f x) 2 (volume.restrict halfSpace)) =
              (∫⁻ x in halfSpace, (‖f_seq n x - f x‖ₑ) ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) := by
            rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num), ENNReal.toReal_ofNat]
          have hNorm2 : (eLpNorm ψ 2 (volume.restrict halfSpace)) =
              (∫⁻ x in halfSpace, (‖ψ x‖ₑ) ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) := by
            rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num), ENNReal.toReal_ofNat]
          have hIntEq : (∫ x in halfSpace, ‖f_seq n x - f x‖ * ‖ψ x‖) =
              (∫⁻ x in halfSpace, ‖f_seq n x - f x‖ₑ * ‖ψ x‖ₑ).toReal := by
            have hNonneg : ∀ x, 0 ≤ ‖f_seq n x - f x‖ * ‖ψ x‖ :=
              fun x => mul_nonneg (norm_nonneg _) (norm_nonneg _)
            rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hNonneg)
              (hDiff_mem.norm.aestronglyMeasurable.mul hψ_mem.norm.aestronglyMeasurable)]
            congr 1
            refine lintegral_congr_ae (Eventually.of_forall fun x => ?_)
            dsimp only
            rw [ENNReal.ofReal_mul (norm_nonneg _), ofReal_norm, ofReal_norm]
          rw [hIntEq, hNorm1, hNorm2]
          have hTop1 : (∫⁻ x in halfSpace, (‖f_seq n x - f x‖ₑ) ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) ≠ ⊤ := by
            rw [← hNorm1]; exact hDiff_mem.eLpNorm_ne_top
          have hTop2 : (∫⁻ x in halfSpace, (‖ψ x‖ₑ) ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) ≠ ⊤ := by
            rw [← hNorm2]; exact hψ_mem.eLpNorm_ne_top
          calc (∫⁻ x in halfSpace, ‖f_seq n x - f x‖ₑ * ‖ψ x‖ₑ).toReal
              ≤ ((∫⁻ x in halfSpace, (‖f_seq n x - f x‖ₑ) ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) *
                  (∫⁻ x in halfSpace, (‖ψ x‖ₑ) ^ (2 : ℝ)) ^ (1 / (2 : ℝ))).toReal :=
                ENNReal.toReal_mono (ENNReal.mul_ne_top hTop1 hTop2) hL
            _ = _ := ENNReal.toReal_mul
      _ ≤ (eLpNorm (fun x => f_seq n x - f x) 2 volume).toReal *
            (eLpNorm ψ 2 (volume.restrict halfSpace)).toReal := by
          refine mul_le_mul_of_nonneg_right ?_ ENNReal.toReal_nonneg
          exact ENNReal.toReal_mono ((hf_seq_mem n).sub hf_mem).eLpNorm_ne_top
            (eLpNorm_mono_measure _ Measure.restrict_le_self)
  refine squeeze_zero (fun _ => norm_nonneg _) hBd ?_
  have hToReal : Tendsto (fun n => (eLpNorm (fun x => f_seq n x - f x) 2 volume).toReal) atTop (𝓝 0) :=
    (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hL2_lim
  simpa using hToReal.mul_const (eLpNorm ψ 2 (volume.restrict halfSpace)).toReal

private lemma continuous_divergenceOf : Continuous divergenceOf := by
  unfold divergenceOf
  refine continuous_finsetSum _ fun i _ => ?_
  exact (PiLp.continuous_apply 2 (fun _ => ℝ) i).comp
    (ContinuousLinearMap.apply ℝ Cartesian (EuclideanSpace.single i (1 : ℝ))).continuous

private lemma continuous_stress (η : ℝ) : Continuous (fun z : ℝ × Tensor => stress η z.1 z.2) := by
  have hEq : (fun z : ℝ × Tensor => stress η z.1 z.2) =
      fun z => (2 * η) • strainCLM z.2 - z.1 • ContinuousLinearMap.id ℝ Cartesian := by
    ext z v i
    simp [stress, strainCLM, strain, sub_eq_add_neg]; ring
  rw [hEq]
  exact ((continuous_const (y := (2 * η : ℝ))).smul (strainCLM.continuous.comp continuous_snd)).sub
    (continuous_fst.smul (continuous_const : Continuous fun _ : ℝ × Tensor => ContinuousLinearMap.id ℝ Cartesian))

private lemma continuous_frobeniusPairing :
    Continuous (fun z : Tensor × Tensor => frobeniusPairing z.1 z.2) := by
  unfold frobeniusPairing
  refine continuous_finsetSum _ fun j _ => ?_
  exact ((ContinuousLinearMap.apply ℝ Cartesian (EuclideanSpace.single j (1 : ℝ))).continuous.comp
    continuous_fst).inner
    ((ContinuousLinearMap.apply ℝ Cartesian (EuclideanSpace.single j (1 : ℝ))).continuous.comp
      continuous_snd)

private lemma norm_frobeniusPairing_le (S A : Tensor) :
    ‖frobeniusPairing S A‖ ≤ 3 * ‖S‖ * ‖A‖ := by
  rw [Real.norm_eq_abs]
  unfold frobeniusPairing
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ j : Fin 3, |⟪S (EuclideanSpace.single j (1 : ℝ)), A (EuclideanSpace.single j (1 : ℝ))⟫_ℝ|
      ≤ ∑ _j : Fin 3, ‖S‖ * ‖A‖ := by
        refine Finset.sum_le_sum fun j _ => ?_
        have hj : ‖(EuclideanSpace.single j (1 : ℝ) : Cartesian)‖ = 1 := by simp [PiLp.norm_single]
        refine (abs_real_inner_le_norm _ _).trans ?_
        calc ‖S (EuclideanSpace.single j (1 : ℝ))‖ * ‖A (EuclideanSpace.single j (1 : ℝ))‖
            ≤ (‖S‖ * ‖(EuclideanSpace.single j (1 : ℝ) : Cartesian)‖) *
                (‖A‖ * ‖(EuclideanSpace.single j (1 : ℝ) : Cartesian)‖) :=
              mul_le_mul (S.le_opNorm _) (A.le_opNorm _) (norm_nonneg _) (by positivity)
          _ = ‖S‖ * ‖A‖ := by rw [hj, mul_one, mul_one]
    _ = 3 * ‖S‖ * ‖A‖ := by simp; ring

private lemma stress_norm_le {η : ℝ} (hη : 0 < η) {p : ℝ} {G : Tensor} {M : ℝ}
    (hp : ‖p‖ ≤ M) (hG : ‖G‖ ≤ M) :
    ‖stress η p G‖ ≤ |2 * η| * M + ‖ContinuousLinearMap.id ℝ Cartesian‖ * M := by
  have hEq : stress η p G = stressStrainCLM η G - p • ContinuousLinearMap.id ℝ Cartesian := by
    ext v i; simp [stress, stressStrainCLM, sub_eq_add_neg]; ring
  rw [hEq]
  refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
  · calc ‖stressStrainCLM η G‖
        ≤ ‖stressStrainCLM η‖ * ‖G‖ := (stressStrainCLM η).le_opNorm G
      _ ≤ (2 * η) * M := mul_le_mul (stressStrainCLM_norm_le hη) hG (norm_nonneg G) (by positivity)
      _ = |2 * η| * M := by rw [abs_of_pos (mul_pos (by norm_num) hη)]
  · rw [norm_smul, Real.norm_eq_abs]
    have hM_nn : 0 ≤ M := (norm_nonneg p).trans hp
    rw [Real.norm_eq_abs] at hp
    exact (mul_le_mul hp le_rfl (norm_nonneg _) hM_nn).trans_eq (mul_comm _ _)

private lemma continuousOn_stress_apply {η : ℝ} {p : Cartesian → ℝ} {G : Cartesian → Tensor}
    {s : Set Cartesian} (hp : ContinuousOn p s) (hG : ContinuousOn G s) (v : Cartesian) :
    ContinuousOn (fun x => stress η (p x) (G x) v) s := by
  have hEq : (fun x => stress η (p x) (G x) v) =
      fun x => (2 * η) • (strainCLM (G x) v) - p x • v := by
    ext x i; simp [stress, strainCLM, strain, sub_eq_add_neg]; ring
  rw [hEq]
  have hEval : Continuous (fun A : Tensor => A v) :=
    (ContinuousLinearMap.apply ℝ Cartesian v).continuous
  have hStrain : ContinuousOn (fun x => strainCLM (G x) v) s :=
    (hEval.comp strainCLM.continuous).comp_continuousOn hG
  exact (hStrain.const_smul (2 * η)).sub (hp.smul continuousOn_const)

private lemma weak_lhs_tendsto_of_subseq {η M_lim BΦ C_ext : ℝ} (hη : 0 < η)
    {p_seq : ℕ → Cartesian → ℝ} {u_seq : ℕ → Cartesian → Cartesian}
    {Φ_seq : ℕ → Cartesian → Tensor} {p : Cartesian → ℝ} {u : Cartesian → Cartesian}
    {Φ ψ : Cartesian → Tensor}
    (hp_cont_seq : ∀ r, ContinuousOn (p_seq r) halfSpace)
    (hu_fderiv_cont_seq : ∀ r, ContinuousOn (fderiv ℝ (u_seq r)) halfSpace)
    (hΦ_cont_seq : ∀ r, Continuous (Φ_seq r))
    (hp_bd : ∀ r, ∀ x ∈ halfSpace, ‖p_seq r x‖ ≤ M_lim)
    (hu_bd : ∀ r, ∀ x ∈ halfSpace, ‖fderiv ℝ (u_seq r) x‖ ≤ M_lim)
    (hΦ_bd : ∀ r, ∀ x : Cartesian, ‖Φ_seq r x‖ ≤ C_ext * BΦ)
    (hp_pt : ∀ x ∈ halfSpace, Tendsto (fun r => p_seq r x) atTop (𝓝 (p x)))
    (hu_pt : ∀ x ∈ halfSpace, Tendsto (fun r => fderiv ℝ (u_seq r) x) atTop (𝓝 (fderiv ℝ u x)))
    (hΦ_pt : ∀ x ∈ halfSpace, Tendsto (fun r => Φ_seq r x) atTop (𝓝 (Φ x)))
    {ψ_vec : Cartesian → Cartesian} (hψ_eq : ψ = fderiv ℝ ψ_vec)
    (hψ_cd : ContDiff ℝ (⊤ : ℕ∞) ψ_vec) (hψ_supp : HasCompactSupport ψ_vec) :
    Tendsto (fun r => ∫ x in halfSpace,
        frobeniusPairing (stress η (p_seq r x) (fderiv ℝ (u_seq r) x) + Φ_seq r x) (ψ x))
      atTop (𝓝 (∫ x in halfSpace,
        frobeniusPairing (stress η (p x) (fderiv ℝ u x) + Φ x) (ψ x))) := by
  subst hψ_eq
  have hψ_fderiv_cont : Continuous (fderiv ℝ ψ_vec) := hψ_cd.continuous_fderiv (by simp)
  have hψ_fderiv_supp : HasCompactSupport (fderiv ℝ ψ_vec) := hψ_supp.fderiv ℝ
  let C_dom : ℝ := 3 * (|2 * η| * M_lim + ‖ContinuousLinearMap.id ℝ Cartesian‖ * M_lim + C_ext * BΦ)
  have hDom_int : Integrable (fun x => C_dom * ‖fderiv ℝ ψ_vec x‖) (volume.restrict halfSpace) := by
    have hI0 : Integrable (fun x => ‖fderiv ℝ ψ_vec x‖) volume :=
      hψ_fderiv_cont.norm.integrable_of_hasCompactSupport hψ_fderiv_supp.norm
    exact hI0.restrict.const_mul C_dom
  have hMeas (r : ℕ) : AEStronglyMeasurable (fun x =>
      frobeniusPairing (stress η (p_seq r x) (fderiv ℝ (u_seq r) x) + Φ_seq r x) (fderiv ℝ ψ_vec x))
      (volume.restrict halfSpace) := by
    have hTerm (j : Fin 3) : AEStronglyMeasurable (fun x =>
        ⟪(stress η (p_seq r x) (fderiv ℝ (u_seq r) x) + Φ_seq r x) (EuclideanSpace.single j (1 : ℝ)),
          (fderiv ℝ ψ_vec x) (EuclideanSpace.single j (1 : ℝ))⟫_ℝ) (volume.restrict halfSpace) := by
      let ej : Cartesian := EuclideanSpace.single j (1 : ℝ)
      have hEval : Continuous (fun A : Tensor => A ej) :=
        (ContinuousLinearMap.apply ℝ Cartesian ej).continuous
      have hStr_cont : ContinuousOn (fun x =>
          (stress η (p_seq r x) (fderiv ℝ (u_seq r) x) + Φ_seq r x) ej) halfSpace := by
        change ContinuousOn (fun x => stress η (p_seq r x) (fderiv ℝ (u_seq r) x) ej + Φ_seq r x ej)
          halfSpace
        exact (continuousOn_stress_apply (hp_cont_seq r) (hu_fderiv_cont_seq r) ej).add
          (hEval.comp (hΦ_cont_seq r)).continuousOn
      have hPsi_cont : ContinuousOn (fun x => (fderiv ℝ ψ_vec x) ej) halfSpace :=
        (hEval.comp hψ_fderiv_cont).continuousOn
      exact (hStr_cont.inner hPsi_cont).aestronglyMeasurable measurableSet_halfSpace
    have hEqSum : (fun x => frobeniusPairing (stress η (p_seq r x) (fderiv ℝ (u_seq r) x) + Φ_seq r x)
        (fderiv ℝ ψ_vec x)) =
        fun x =>
          (⟪(stress η (p_seq r x) (fderiv ℝ (u_seq r) x) + Φ_seq r x) (EuclideanSpace.single 0 (1 : ℝ)),
              (fderiv ℝ ψ_vec x) (EuclideanSpace.single 0 (1 : ℝ))⟫_ℝ +
            ⟪(stress η (p_seq r x) (fderiv ℝ (u_seq r) x) + Φ_seq r x) (EuclideanSpace.single 1 (1 : ℝ)),
              (fderiv ℝ ψ_vec x) (EuclideanSpace.single 1 (1 : ℝ))⟫_ℝ) +
          ⟪(stress η (p_seq r x) (fderiv ℝ (u_seq r) x) + Φ_seq r x) (EuclideanSpace.single 2 (1 : ℝ)),
            (fderiv ℝ ψ_vec x) (EuclideanSpace.single 2 (1 : ℝ))⟫_ℝ := by
      funext x
      change (∑ j : Fin 3,
        ⟪(stress η (p_seq r x) (fderiv ℝ (u_seq r) x) + Φ_seq r x) (EuclideanSpace.single j (1 : ℝ)),
          (fderiv ℝ ψ_vec x) (EuclideanSpace.single j (1 : ℝ))⟫_ℝ) = _
      exact Fin.sum_univ_three _
    rw [hEqSum]
    exact ((hTerm 0).add (hTerm 1)).add (hTerm 2)
  have hBound (r : ℕ) : ∀ᵐ x ∂volume.restrict halfSpace,
      ‖frobeniusPairing (stress η (p_seq r x) (fderiv ℝ (u_seq r) x) + Φ_seq r x) (fderiv ℝ ψ_vec x)‖ ≤
        C_dom * ‖fderiv ℝ ψ_vec x‖ := by
    refine (ae_restrict_mem measurableSet_halfSpace).mono fun x hx => ?_
    have hStr_norm := stress_norm_le hη (hp_bd r x hx) (hu_bd r x hx)
    have hS_norm : ‖stress η (p_seq r x) (fderiv ℝ (u_seq r) x) + Φ_seq r x‖ ≤
        |2 * η| * M_lim + ‖ContinuousLinearMap.id ℝ Cartesian‖ * M_lim + C_ext * BΦ :=
      (norm_add_le _ _).trans (add_le_add hStr_norm (hΦ_bd r x))
    have hF := norm_frobeniusPairing_le (stress η (p_seq r x) (fderiv ℝ (u_seq r) x) + Φ_seq r x)
      (fderiv ℝ ψ_vec x)
    exact hF.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hS_norm (by norm_num)) (norm_nonneg _))
  have hLim : ∀ᵐ x ∂volume.restrict halfSpace, Tendsto (fun r =>
      frobeniusPairing (stress η (p_seq r x) (fderiv ℝ (u_seq r) x) + Φ_seq r x) (fderiv ℝ ψ_vec x))
      atTop (𝓝 (frobeniusPairing (stress η (p x) (fderiv ℝ u x) + Φ x) (fderiv ℝ ψ_vec x))) := by
    refine (ae_restrict_mem measurableSet_halfSpace).mono fun x hx => ?_
    change Tendsto (fun r => ∑ j : Fin 3,
        ⟪(stress η (p_seq r x) (fderiv ℝ (u_seq r) x) + Φ_seq r x) (EuclideanSpace.single j (1 : ℝ)),
          (fderiv ℝ ψ_vec x) (EuclideanSpace.single j (1 : ℝ))⟫_ℝ)
      atTop (𝓝 (∑ j : Fin 3,
        ⟪(stress η (p x) (fderiv ℝ u x) + Φ x) (EuclideanSpace.single j (1 : ℝ)),
          (fderiv ℝ ψ_vec x) (EuclideanSpace.single j (1 : ℝ))⟫_ℝ))
    refine tendsto_finsetSum (Finset.univ : Finset (Fin 3)) fun j _ => ?_
    let ej : Cartesian := EuclideanSpace.single j (1 : ℝ)
    have hEval : Continuous (fun A : Tensor => A ej) :=
      (ContinuousLinearMap.apply ℝ Cartesian ej).continuous
    have hStrain_tend : Tendsto (fun r => strainCLM (fderiv ℝ (u_seq r) x) ej)
        atTop (𝓝 (strainCLM (fderiv ℝ u x) ej)) :=
      (hEval.comp strainCLM.continuous |>.tendsto _).comp (hu_pt x hx)
    have hStr_tend : Tendsto (fun r => stress η (p_seq r x) (fderiv ℝ (u_seq r) x) ej)
        atTop (𝓝 (stress η (p x) (fderiv ℝ u x) ej)) := by
      have hEqS (q : ℝ) (A : Tensor) :
          stress η q A ej = (2 * η) • (strainCLM A ej) - q • ej := by
        ext i; simp [stress, strainCLM, strain, sub_eq_add_neg]; ring
      simp_rw [hEqS]
      exact (tendsto_const_nhds.smul hStrain_tend).sub ((hp_pt x hx).smul tendsto_const_nhds)
    have hSum_tend : Tendsto (fun r =>
        (stress η (p_seq r x) (fderiv ℝ (u_seq r) x) + Φ_seq r x) ej)
        atTop (𝓝 ((stress η (p x) (fderiv ℝ u x) + Φ x) ej)) := by
      change Tendsto (fun r => stress η (p_seq r x) (fderiv ℝ (u_seq r) x) ej + Φ_seq r x ej)
        atTop (𝓝 (stress η (p x) (fderiv ℝ u x) ej + Φ x ej))
      exact hStr_tend.add ((hEval.tendsto _).comp (hΦ_pt x hx))
    exact hSum_tend.inner tendsto_const_nhds
  exact tendsto_integral_of_dominated_convergence (fun x => C_dom * ‖fderiv ℝ ψ_vec x‖)
    hMeas hDom_int hBound hLim

/-- Global flat half-space Stokes Schauder existence and `L⁶`/`L²` energy bounds for compactly
supported data `(f, Φ, d)` in `halfSpace ∩ ball 0 r₀` and `b` in `ball 0 r₀` (`0 < r₀ < R₀`),
with weak formulation valid against every compactly supported smooth test field on `ℝ³`. -/
theorem halfSpace_schauder_compact {η β : ℝ} (hη : 0 < η) (hβ₀ : 0 < β) (hβ₁ : β < 1)
    (k : ℕ) {r₀ R₀ : ℝ} (hr₀ : 0 < r₀) (hr₀R₀ : r₀ < R₀) :
    ∃ C_h C_e : ℝ, 0 ≤ C_h ∧ 0 ≤ C_e ∧
      ∀ {Bf BΦ Bd Bb : ℝ}, 0 ≤ Bf → 0 ≤ BΦ → 0 ≤ Bd → 0 ≤ Bb →
      ∀ {f : Cartesian → Cartesian} {Φ : Cartesian → Tensor} {d : Cartesian → ℝ}
        {b : Plane → Cartesian},
        (∀ x ∈ halfSpace, r₀ ≤ ‖x‖ → f x = 0) →
        (∀ x ∈ halfSpace, r₀ ≤ ‖x‖ → Φ x = 0) →
        (∀ x ∈ halfSpace, r₀ ≤ ‖x‖ → d x = 0) →
        (∀ z' : Plane, r₀ ≤ ‖z'‖ → b z' = 0) →
        ForceBound (halfSpace ∩ ball (0 : Cartesian) R₀) β f Bf k →
        HolderData (halfSpace ∩ ball (0 : Cartesian) R₀) Φ k β BΦ →
        HolderData (halfSpace ∩ ball (0 : Cartesian) R₀) d k β Bd →
        HolderData (ball (0 : Plane) R₀) b k β Bb →
        ∃ (u : Cartesian → Cartesian) (p : Cartesian → ℝ),
          ContDiffOn ℝ (k + 1) u halfSpace ∧
          ContDiffOn ℝ k p halfSpace ∧
          ContinuousOn u closedHalfSpace ∧
          ContinuousOn p closedHalfSpace ∧
          (∀ r₁ : ℝ, 0 < r₁ →
            HolderData (halfSpace ∩ ball (0 : Cartesian) r₁) u (k + 1) β
              (C_h * (Bf + BΦ + Bd + Bb))) ∧
          (∀ r₁ : ℝ, 0 < r₁ →
            HolderData (halfSpace ∩ ball (0 : Cartesian) r₁) p k β
              (C_h * (Bf + BΦ + Bd + Bb))) ∧
          eLpNorm u 6 (volume.restrict halfSpace) ≤
            ENNReal.ofReal (C_e * (Bf + BΦ + Bd + Bb)) ∧
          eLpNorm (fderiv ℝ u) 2 (volume.restrict halfSpace) ≤
            ENNReal.ofReal (C_e * (Bf + BΦ + Bd + Bb)) ∧
          eLpNorm p 2 (volume.restrict halfSpace) ≤
            ENNReal.ofReal (C_e * (Bf + BΦ + Bd + Bb)) ∧
          (∀ x ∈ halfSpace, divergenceOf (fderiv ℝ u x) = d x) ∧
          (∀ ψ : Cartesian → Cartesian, ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ →
            ∫ x in halfSpace,
              frobeniusPairing (stress η (p x) (fderiv ℝ u x) + Φ x) (fderiv ℝ ψ x) =
              (∫ x in halfSpace, ⟪f x, ψ x⟫_ℝ) +
                ∫ z' : Plane, ⟪b z', ψ (toHalfSpace z' 0)⟫_ℝ) := by
  have hR₀ : 0 < R₀ := hr₀.trans hr₀R₀
  obtain ⟨C_h₀, C_e₀, hCh₀_nn, hCe₀_nn, hPairs⟩ :=
    exists_approxHalfSpacePair_consts hη hβ₀ hβ₁ k hR₀
  let C_ext_f : ℝ := match k with | 0 => 1 | m + 1 => ((m : ℝ) + 2) * hestenesExtConst m r₀ R₀ β
  have hC_ext_f_nn : 0 ≤ C_ext_f := by
    cases k with
    | zero => exact zero_le_one
    | succ m =>
      exact mul_nonneg (by positivity) (hestenesExtConst_nonneg m hr₀R₀ hβ₀.le)
  let C_ext_k : ℝ := ((k : ℝ) + 2) * hestenesExtConst k r₀ R₀ β
  have hC_ext_k_nn : 0 ≤ C_ext_k :=
    mul_nonneg (by positivity) (hestenesExtConst_nonneg k hr₀R₀ hβ₀.le)
  let C_ext : ℝ := max 1 (max C_ext_k (max C_ext_f ((k : ℝ) + 2)))
  have hC_ext_ge1 : 1 ≤ C_ext := le_max_left _ _
  have hC_ext_nn : 0 ≤ C_ext := zero_le_one.trans hC_ext_ge1
  let C_h : ℝ := ((k : ℝ) + 3) * C_h₀ * C_ext
  let C_e : ℝ := C_e₀ * C_ext
  refine ⟨C_h, C_e, by positivity, by positivity, ?_⟩
  intro Bf BΦ Bd Bb hBf hBΦ hBd hBb f Φ d b hf_supp hΦ_supp hd_supp hb_supp
    hf_force hΦ_hold hd_hold hb_hold
  have hC_ext_k_le : C_ext_k ≤ C_ext := (le_max_left _ _).trans (le_max_right _ _)
  have hC_ext_f_le : C_ext_f ≤ C_ext := ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  have hCk2_le : (k : ℝ) + 2 ≤ C_ext := ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  obtain ⟨JΦ, hJΦ⟩ := hΦ_hold
  obtain ⟨Jd, hJd⟩ := hd_hold
  obtain ⟨hΦ_cd, hΦ_csupp, hΦ_tsupp, hΦ_hs, hΦ_bd, hΦ_hold_gl⟩ :=
    hestenesPatchExtend_univ_holder hr₀ hr₀R₀ hβ₀ hβ₁ hBΦ JΦ hJΦ hΦ_supp
  obtain ⟨hd_cd, hd_csupp, hd_tsupp, hd_hs, hd_bd, hd_hold_gl⟩ :=
    hestenesPatchExtend_univ_holder hr₀ hr₀R₀ hβ₀ hβ₁ hBd Jd hJd hd_supp
  obtain ⟨hb_cd, hb_csupp, hb_tsupp, hb_allBalls⟩ :=
    compact_plane_holder_extend_univ hr₀ hr₀R₀ hβ₀.le hBb hb_supp hb_hold
  let ΦExt : Cartesian → Tensor := hestenesPatchExtend k JΦ
  let dExt : Cartesian → ℝ := hestenesPatchExtend k Jd
  have hδ_max_pos : 0 < (R₀ - r₀) / 2 := half_pos (sub_pos.mpr hr₀R₀)
  obtain ⟨N₀, hN₀⟩ := exists_nat_one_div_lt hδ_max_pos
  let δ (n : ℕ) : ℝ := 1 / (((n + N₀ : ℕ) : ℝ) + 1)
  have hδ_pos (n : ℕ) : 0 < δ n := by positivity
  have hδ_lt (n : ℕ) : δ n < (R₀ - r₀) / 2 := by
    refine lt_of_le_of_lt ?_ hN₀
    exact div_le_div_of_nonneg_left zero_le_one (by positivity)
      (by exact_mod_cast Nat.add_le_add_right (Nat.le_add_left N₀ n) 1)
  have hr₀δ_lt (n : ℕ) : r₀ + δ n < R₀ := by linarith [hδ_lt n]
  let Φ_n (n : ℕ) : Cartesian → Tensor := mollify volume (bumpKernel (E := Cartesian) (δ n) (hδ_pos n)) ΦExt
  let d_n (n : ℕ) : Cartesian → ℝ := mollify volume (bumpKernel (E := Cartesian) (δ n) (hδ_pos n)) dExt
  let b_n (n : ℕ) : Plane → Cartesian := mollify volume (bumpKernel (E := Plane) (δ n) (hδ_pos n)) b
  have hΦ_n_cd (n : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (Φ_n n) :=
    contDiff_mollify volume (bumpKernel_contDiff _ _) (bumpKernel_hasCompactSupport _ _)
      hΦ_cd.continuous.locallyIntegrable
  have hd_n_cd (n : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (d_n n) :=
    contDiff_mollify volume (bumpKernel_contDiff _ _) (bumpKernel_hasCompactSupport _ _)
      hd_cd.continuous.locallyIntegrable
  have hb_n_cd (n : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (b_n n) :=
    contDiff_mollify volume (bumpKernel_contDiff _ _) (bumpKernel_hasCompactSupport _ _)
      hb_cd.continuous.locallyIntegrable
  have hΦ_n_tsupp (n : ℕ) : tsupport (Φ_n n) ⊆ ball (0 : Cartesian) R₀ := by
    refine (tsupport_mollify_bump_subset (hδ_pos n) hr₀.le fun x hx => ?_).trans
      (closedBall_subset_ball (hr₀δ_lt n))
    have hx_not : x ∉ closedBall (0 : Cartesian) r₀ := by rw [mem_closedBall_zero_iff]; exact not_le.mpr hx
    exact image_eq_zero_of_notMem_tsupport fun h => hx_not (hΦ_tsupp h)
  have hd_n_tsupp (n : ℕ) : tsupport (d_n n) ⊆ ball (0 : Cartesian) R₀ := by
    refine (tsupport_mollify_bump_subset (hδ_pos n) hr₀.le fun x hx => ?_).trans
      (closedBall_subset_ball (hr₀δ_lt n))
    have hx_not : x ∉ closedBall (0 : Cartesian) r₀ := by rw [mem_closedBall_zero_iff]; exact not_le.mpr hx
    exact image_eq_zero_of_notMem_tsupport fun h => hx_not (hd_tsupp h)
  have hb_n_tsupp (n : ℕ) : tsupport (b_n n) ⊆ ball (0 : Plane) R₀ := by
    refine (tsupport_mollify_bump_subset (hδ_pos n) hr₀.le fun z' hz => ?_).trans
      (closedBall_subset_ball (hr₀δ_lt n))
    exact hb_supp z' hz.le
  have hΦ_n_supp (n : ℕ) : HasCompactSupport (Φ_n n) :=
    (isCompact_closedBall (0 : Cartesian) R₀).of_isClosed_subset (isClosed_tsupport _)
      ((hΦ_n_tsupp n).trans ball_subset_closedBall)
  have hd_n_supp (n : ℕ) : HasCompactSupport (d_n n) :=
    (isCompact_closedBall (0 : Cartesian) R₀).of_isClosed_subset (isClosed_tsupport _)
      ((hd_n_tsupp n).trans ball_subset_closedBall)
  have hb_n_supp (n : ℕ) : HasCompactSupport (b_n n) :=
    (isCompact_closedBall (0 : Plane) R₀).of_isClosed_subset (isClosed_tsupport _)
      ((hb_n_tsupp n).trans ball_subset_closedBall)
  have hΦ_glob_R (R₁ : ℝ) (_hR₁ : 0 < R₁) :
      HolderData (ball (0 : Cartesian) R₁) ΦExt k β (C_ext * BΦ) := by
    have hH_nn : 0 ≤ hestenesExtConst k r₀ R₀ β * BΦ :=
      mul_nonneg (hestenesExtConst_nonneg k hr₀R₀ hβ₀.le) hBΦ
    have h1 := holderData_of_contDiff_global hβ₀.le hH_nn hΦ_cd hΦ_bd hΦ_hold_gl
      (isOpen_ball (x := (0 : Cartesian)) (ε := R₁))
    rcases h1 with ⟨J₁, M₁, H₁, hB₁, hS₁⟩
    refine ⟨J₁, M₁, H₁, hB₁, hS₁.trans ?_⟩
    calc ((k : ℝ) + 2) * (hestenesExtConst k r₀ R₀ β * BΦ)
        = C_ext_k * BΦ := by dsimp [C_ext_k]; ring
      _ ≤ C_ext * BΦ := mul_le_mul_of_nonneg_right hC_ext_k_le hBΦ
  have hd_glob_R (R₁ : ℝ) (_hR₁ : 0 < R₁) :
      HolderData (ball (0 : Cartesian) R₁) dExt k β (C_ext * Bd) := by
    have hH_nn : 0 ≤ hestenesExtConst k r₀ R₀ β * Bd :=
      mul_nonneg (hestenesExtConst_nonneg k hr₀R₀ hβ₀.le) hBd
    have h1 := holderData_of_contDiff_global hβ₀.le hH_nn hd_cd hd_bd hd_hold_gl
      (isOpen_ball (x := (0 : Cartesian)) (ε := R₁))
    rcases h1 with ⟨J₁, M₁, H₁, hB₁, hS₁⟩
    refine ⟨J₁, M₁, H₁, hB₁, hS₁.trans ?_⟩
    calc ((k : ℝ) + 2) * (hestenesExtConst k r₀ R₀ β * Bd)
        = C_ext_k * Bd := by dsimp [C_ext_k]; ring
      _ ≤ C_ext * Bd := mul_le_mul_of_nonneg_right hC_ext_k_le hBd
  have hΦ_n_hold (n : ℕ) : HolderData (ball (0 : Cartesian) R₀) (Φ_n n) k β (C_ext * BΦ) :=
    holderData_mollify_bump (hδ_pos n) hR₀ hβ₀ hΦ_cd (hΦ_glob_R (R₀ + δ n) (by positivity))
  have hd_n_hold (n : ℕ) : HolderData (ball (0 : Cartesian) R₀) (d_n n) k β (C_ext * Bd) :=
    holderData_mollify_bump (hδ_pos n) hR₀ hβ₀ hd_cd (hd_glob_R (R₀ + δ n) (by positivity))
  have hb_n_hold (n : ℕ) : HolderData (ball (0 : Plane) R₀) (b_n n) k β (C_ext * Bb) := by
    have h1 := holderData_mollify_bump (hδ_pos n) hR₀ hβ₀ hb_cd (hb_allBalls (R₀ + δ n) (by positivity))
    rcases h1 with ⟨Jb, Mb, Hb, hBb₁, hSb₁⟩
    exact ⟨Jb, Mb, Hb, hBb₁, hSb₁.trans (mul_le_mul_of_nonneg_right hCk2_le hBb)⟩
  have hΦ_n_pt (n : ℕ) (x : Cartesian) : ‖Φ_n n x‖ ≤ C_ext * BΦ := by
    have hBd_ext (y : Cartesian) : ‖ΦExt y‖ ≤ C_ext * BΦ := by
      have h0 := (hΦ_bd 0 (Nat.zero_le k) y).trans
        (mul_le_mul_of_nonneg_right
          (le_trans (le_mul_of_one_le_left (hestenesExtConst_nonneg k hr₀R₀ hβ₀.le) (by linarith : (1 : ℝ) ≤ (k : ℝ) + 2))
            hC_ext_k_le) hBΦ)
      rwa [norm_iteratedFDeriv_zero] at h0
    exact mollify_bump_norm_le (hδ_pos n) (mul_nonneg hC_ext_nn hBΦ)
      hΦ_cd.continuous.locallyIntegrable hBd_ext x
  have hb_n_pt (n : ℕ) (z' : Plane) : ‖b_n n z'‖ ≤ C_ext * Bb := by
    have hBd_b (w : Plane) : ‖b w‖ ≤ C_ext * Bb := by
      by_cases hw : w ∈ ball (0 : Plane) R₀
      · rcases hb_hold with ⟨Jb, Mb, Hb, hBd_b, hSum_b⟩
        have h0 : ‖b w‖ ≤ Mb 0 := by
          have h := hBd_b.jet_le 0 (Nat.zero_le k) w (subset_closure hw)
          rw [Jb.agree 0 (Nat.zero_le k) hw, iteratedFDerivWithin_of_isOpen 0 isOpen_ball hw,
            norm_iteratedFDeriv_zero] at h
          exact h
        have hMb0 : Mb 0 ≤ ∑ i ∈ Finset.range (k + 1), Mb i :=
          Finset.single_le_sum (fun i hi => hBd_b.M_nonneg i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)))
            (Finset.mem_range.mpr (Nat.zero_lt_succ k))
        have hLe_Bb : ‖b w‖ ≤ Bb := by linarith [hBd_b.H_nonneg]
        exact hLe_Bb.trans (le_mul_of_one_le_left hBb hC_ext_ge1)
      · rw [mem_ball_zero_iff] at hw
        rw [hb_supp w (hr₀R₀.le.trans (not_lt.mp hw)), norm_zero]
        exact mul_nonneg hC_ext_nn hBb
    exact mollify_bump_norm_le (hδ_pos n) (mul_nonneg hC_ext_nn hBb)
      hb_cd.continuous.locallyIntegrable hBd_b z'
  have hForce_data : ∃ (f_lim : Cartesian → Cartesian) (f_n : ℕ → Cartesian → Cartesian),
      (∀ n, ContDiff ℝ (⊤ : ℕ∞) (f_n n)) ∧
      (∀ n, HasCompactSupport (f_n n)) ∧
      (∀ n, tsupport (f_n n) ⊆ ball (0 : Cartesian) R₀) ∧
      (∀ n x, ‖f_n n x‖ ≤ C_ext * Bf) ∧
      (∀ n, ForceBallBound R₀ β (f_n n) (C_ext * Bf) k) ∧
      (f_lim =ᵐ[volume.restrict halfSpace] f) ∧
      (∀ n, MemLp (f_n n) 2 volume) ∧
      MemLp f_lim 2 volume ∧
      Tendsto (fun n => eLpNorm (fun x => f_n n x - f_lim x) 2 volume) atTop (𝓝 0) := by
    cases k with
    | zero =>
      dsimp only [ForceBound] at hf_force
      let S_f : Set Cartesian := halfSpace ∩ ball (0 : Cartesian) r₀
      have hS_meas : MeasurableSet S_f := measurableSet_halfSpace.inter measurableSet_ball
      let f_ind : Cartesian → Cartesian := S_f.indicator f
      have hf_ind_aem : AEStronglyMeasurable f_ind volume := by
        rw [aestronglyMeasurable_indicator_iff hS_meas]
        exact hf_force.2.1.mono_set (inter_subset_inter_right halfSpace (ball_subset_ball hr₀R₀.le))
      let f_lim : Cartesian → Cartesian := fun x => if ‖f_ind x‖ ≤ Bf then f_ind x else 0
      have hf_lim_aem : AEStronglyMeasurable f_lim volume := by
        obtain ⟨g_m, hg_m_str, hg_m_ae⟩ := hf_ind_aem
        refine ⟨fun x => if ‖g_m x‖ ≤ Bf then g_m x else 0, ?_, ?_⟩
        · exact hg_m_str.ite (measurableSet_le hg_m_str.norm.measurable measurable_const)
            stronglyMeasurable_const
        · exact hg_m_ae.mono fun x hx => by simp [f_lim, hx]
      have hf_lim_bd (x : Cartesian) : ‖f_lim x‖ ≤ Bf := by
        dsimp [f_lim]
        split_ifs with h
        · exact h
        · rw [norm_zero]; exact hBf
      have hf_lim_zero {x : Cartesian} (hx : r₀ < ‖x‖) : f_lim x = 0 := by
        have hx_not : x ∉ S_f := fun h => not_le.mpr hx (mem_ball_zero_iff.mp h.2).le
        have hInd0 : f_ind x = 0 := Set.indicator_of_notMem hx_not f
        dsimp [f_lim]
        simp [hInd0]
      have hf_lim_mem : MemLp f_lim 2 volume := by
        refine ⟨hf_lim_aem, ?_⟩
        have hBall_fin : volume (closedBall (0 : Cartesian) r₀) < ⊤ := measure_closedBall_lt_top
        have hDom : eLpNorm f_lim 2 volume ≤
            ENNReal.ofReal Bf * (volume (closedBall (0 : Cartesian) r₀)) ^ (1 / (2 : ℝ)) := by
          have hSub : eLpNorm f_lim 2 volume ≤
              eLpNorm ((closedBall (0 : Cartesian) r₀).indicator (fun _ => Bf)) 2 volume := by
            refine eLpNorm_mono_ae (Eventually.of_forall fun x => ?_)
            by_cases hx : x ∈ closedBall (0 : Cartesian) r₀
            · rw [Set.indicator_of_mem hx, Real.norm_of_nonneg hBf]
              exact hf_lim_bd x
            · have hx_gt : r₀ < ‖x‖ := not_le.mp (fun h => hx (mem_closedBall_zero_iff.mpr h))
              rw [hf_lim_zero hx_gt, norm_zero, Set.indicator_of_notMem hx, norm_zero]
          refine hSub.trans ?_
          rw [eLpNorm_indicator_const measurableSet_closedBall (by norm_num) (by norm_num),
            ENNReal.toReal_ofNat, Real.enorm_eq_ofReal_abs, abs_of_nonneg hBf]
        exact lt_of_le_of_lt hDom
          (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.rpow_lt_top_of_nonneg (by norm_num) hBall_fin.ne))
      have hf_lim_ae : f_lim =ᵐ[volume.restrict halfSpace] f := by
        have hSplit : halfSpace = S_f ∪ (halfSpace \ ball (0 : Cartesian) r₀) := by
          ext x
          by_cases hx : x ∈ ball (0 : Cartesian) r₀ <;> simp [S_f]
        change ∀ᵐ x ∂volume.restrict halfSpace, f_lim x = f x
        rw [hSplit, ae_restrict_union_iff]
        refine ⟨?_, ?_⟩
        · have hAe_sub : ∀ᵐ x ∂volume.restrict S_f, ‖f x‖ ≤ Bf :=
            ae_restrict_of_ae_restrict_of_subset
              (inter_subset_inter_right halfSpace (ball_subset_ball hr₀R₀.le)) hf_force.2.2
          exact (ae_restrict_mem hS_meas).mp (hAe_sub.mono fun x hx_bd hxS => by
            dsimp [f_lim, f_ind]
            split_ifs with hle
            · exact Set.indicator_of_mem hxS f
            · exact absurd (by simpa [Set.indicator_of_mem hxS] using hx_bd) hle)
        · refine (ae_restrict_mem (measurableSet_halfSpace.diff measurableSet_ball)).mono
            fun x ⟨hx_hs, hx_not_ball⟩ => ?_
          have hx_ge : r₀ ≤ ‖x‖ := not_lt.mp (fun h => hx_not_ball (mem_ball_zero_iff.mpr h))
          have hx_notS : x ∉ S_f := fun h => hx_not_ball h.2
          have hInd0 : f_ind x = 0 := Set.indicator_of_notMem hx_notS f
          dsimp [f_lim]
          have h0_le : ‖(0 : Cartesian)‖ ≤ Bf := by rw [norm_zero]; exact hBf
          simp only [hInd0, h0_le, ↓reduceIte, hf_supp x hx_hs hx_ge]
      let f_n (n : ℕ) : Cartesian → Cartesian :=
        mollify volume (bumpKernel (E := Cartesian) (δ n) (hδ_pos n)) f_lim
      have hf_n_cd (n : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (f_n n) :=
        contDiff_mollify volume (bumpKernel_contDiff _ _) (bumpKernel_hasCompactSupport _ _)
          (hf_lim_mem.locallyIntegrable (by norm_num))
      have hf_n_tsupp (n : ℕ) : tsupport (f_n n) ⊆ ball (0 : Cartesian) R₀ :=
        (tsupport_mollify_bump_subset (hδ_pos n) hr₀.le fun x hx => hf_lim_zero hx).trans
          (closedBall_subset_ball (hr₀δ_lt n))
      have hf_n_supp (n : ℕ) : HasCompactSupport (f_n n) :=
        (isCompact_closedBall (0 : Cartesian) R₀).of_isClosed_subset (isClosed_tsupport _)
          ((hf_n_tsupp n).trans ball_subset_closedBall)
      have hf_n_bd (n : ℕ) (x : Cartesian) : ‖f_n n x‖ ≤ C_ext * Bf :=
        (mollify_bump_norm_le (hδ_pos n) hBf
          (hf_lim_mem.locallyIntegrable (by norm_num)) hf_lim_bd x).trans
          (le_mul_of_one_le_left hBf hC_ext_ge1)
      have hf_n_mem (n : ℕ) : MemLp (f_n n) 2 volume :=
        (hf_n_cd n).continuous.memLp_of_hasCompactSupport (hf_n_supp n)
      have hTend := (tendsto_mollify_bump_L2 hf_lim_mem).comp (tendsto_add_atTop_nat N₀)
      exact ⟨f_lim, f_n, hf_n_cd, hf_n_supp, hf_n_tsupp, hf_n_bd, hf_n_bd,
        hf_lim_ae, hf_n_mem, hf_lim_mem, hTend⟩
    | succ m =>
      obtain ⟨Jf, hJf⟩ := hf_force
      obtain ⟨hf_cd, hf_csupp, hf_tsupp, hf_hs, hf_bd, hf_hold_gl⟩ :=
        hestenesPatchExtend_univ_holder hr₀ hr₀R₀ hβ₀ hβ₁ hBf Jf hJf hf_supp
      let f_lim : Cartesian → Cartesian := hestenesPatchExtend m Jf
      let f_n (n : ℕ) : Cartesian → Cartesian :=
        mollify volume (bumpKernel (E := Cartesian) (δ n) (hδ_pos n)) f_lim
      have hf_n_cd (n : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (f_n n) :=
        contDiff_mollify volume (bumpKernel_contDiff _ _) (bumpKernel_hasCompactSupport _ _)
          hf_cd.continuous.locallyIntegrable
      have hf_n_tsupp (n : ℕ) : tsupport (f_n n) ⊆ ball (0 : Cartesian) R₀ := by
        refine (tsupport_mollify_bump_subset (hδ_pos n) hr₀.le fun x hx => ?_).trans
          (closedBall_subset_ball (hr₀δ_lt n))
        have hx_not : x ∉ closedBall (0 : Cartesian) r₀ := by rw [mem_closedBall_zero_iff]; exact not_le.mpr hx
        exact image_eq_zero_of_notMem_tsupport fun h => hx_not (hf_tsupp h)
      have hf_n_supp (n : ℕ) : HasCompactSupport (f_n n) :=
        (isCompact_closedBall (0 : Cartesian) R₀).of_isClosed_subset (isClosed_tsupport _)
          ((hf_n_tsupp n).trans ball_subset_closedBall)
      have hf_glob_R (R₁ : ℝ) (_hR₁ : 0 < R₁) :
          HolderData (ball (0 : Cartesian) R₁) f_lim m β (C_ext * Bf) := by
        have hH_nn : 0 ≤ hestenesExtConst m r₀ R₀ β * Bf :=
          mul_nonneg (hestenesExtConst_nonneg m hr₀R₀ hβ₀.le) hBf
        have h1 := holderData_of_contDiff_global hβ₀.le hH_nn hf_cd hf_bd hf_hold_gl
          (isOpen_ball (x := (0 : Cartesian)) (ε := R₁))
        rcases h1 with ⟨J₁, M₁, H₁, hB₁, hS₁⟩
        refine ⟨J₁, M₁, H₁, hB₁, hS₁.trans ?_⟩
        have hCef_eq : ((m : ℝ) + 2) * hestenesExtConst m r₀ R₀ β = C_ext_f := rfl
        calc ((m : ℝ) + 2) * (hestenesExtConst m r₀ R₀ β * Bf)
            = C_ext_f * Bf := by rw [← hCef_eq]; ring
          _ ≤ C_ext * Bf := mul_le_mul_of_nonneg_right hC_ext_f_le hBf
      have hf_n_hold (n : ℕ) : HolderData (ball (0 : Cartesian) R₀) (f_n n) m β (C_ext * Bf) :=
        holderData_mollify_bump (hδ_pos n) hR₀ hβ₀ hf_cd (hf_glob_R (R₀ + δ n) (by positivity))
      have hf_n_bd (n : ℕ) (x : Cartesian) : ‖f_n n x‖ ≤ C_ext * Bf := by
        have hBd_ext (y : Cartesian) : ‖f_lim y‖ ≤ C_ext * Bf := by
          have hCef_eq : ((m : ℝ) + 2) * hestenesExtConst m r₀ R₀ β = C_ext_f := rfl
          have h0 := (hf_bd 0 (Nat.zero_le m) y).trans
            (mul_le_mul_of_nonneg_right
              (le_trans (le_mul_of_one_le_left (hestenesExtConst_nonneg m hr₀R₀ hβ₀.le) (by linarith : (1 : ℝ) ≤ (m : ℝ) + 2))
                hC_ext_f_le) hBf)
          rwa [norm_iteratedFDeriv_zero] at h0
        exact mollify_bump_norm_le (hδ_pos n) (mul_nonneg hC_ext_nn hBf)
          hf_cd.continuous.locallyIntegrable hBd_ext x
      have hf_lim_mem : MemLp f_lim 2 volume := hf_cd.continuous.memLp_of_hasCompactSupport hf_csupp
      have hf_n_mem (n : ℕ) : MemLp (f_n n) 2 volume :=
        (hf_n_cd n).continuous.memLp_of_hasCompactSupport (hf_n_supp n)
      have hf_lim_ae : f_lim =ᵐ[volume.restrict halfSpace] f :=
        (ae_restrict_mem measurableSet_halfSpace).mono fun x hx => hf_hs x hx
      have hTend := (tendsto_mollify_bump_L2 hf_lim_mem).comp (tendsto_add_atTop_nat N₀)
      exact ⟨f_lim, f_n, hf_n_cd, hf_n_supp, hf_n_tsupp, hf_n_bd, hf_n_hold,
        hf_lim_ae, hf_n_mem, hf_lim_mem, hTend⟩
  obtain ⟨f_lim, f_n, hf_n_cd, hf_n_supp, hf_n_tsupp, hf_n_bd, hf_n_force,
    hf_lim_ae, hf_n_mem, hf_lim_mem, hf_L2_tend⟩ := hForce_data
  let B_in : ℝ := Bf + BΦ + Bd + Bb
  have hB_in_nn : 0 ≤ B_in := by dsimp [B_in]; linarith
  have hB_tot_eq : C_ext * Bf + C_ext * BΦ + C_ext * Bd + C_ext * Bb = C_ext * B_in := by
    dsimp [B_in]; ring
  have hP_exists (n : ℕ) :=
    hPairs (mul_nonneg hC_ext_nn hBf) (mul_nonneg hC_ext_nn hBΦ)
      (mul_nonneg hC_ext_nn hBd) (mul_nonneg hC_ext_nn hBb)
      (hf_n_supp n) (hf_n_cd n) (hΦ_n_supp n) (hΦ_n_cd n)
      (hd_n_supp n) (hd_n_cd n) (hb_n_supp n) (hb_n_cd n)
      (hf_n_tsupp n) (hΦ_n_tsupp n) (hd_n_tsupp n) (hb_n_tsupp n)
      (hf_n_bd n) (hf_n_force n) (hΦ_n_hold n) (hd_n_hold n) (hb_n_hold n) n
  let P (n : ℕ) := (hP_exists n).choose
  have hP_Ch (n : ℕ) : (P n).C_h = C_h₀ := (hP_exists n).choose_spec.1
  have hP_Ce (n : ℕ) : (P n).C_e = C_e₀ := (hP_exists n).choose_spec.2
  have hu_bounds : ∀ R : ℝ, 0 < R → ∃ M H : ℝ, 0 ≤ M ∧ 0 ≤ H ∧
      (∀ n, ∀ j ≤ k + 1, ∀ x ∈ closedHalfSpace ∩ closedBall (0 : Cartesian) R,
        ‖iteratedFDerivWithin ℝ j (P n).u closedHalfSpace x‖ ≤ M) ∧
      (∀ n, ∀ x ∈ closedHalfSpace ∩ closedBall (0 : Cartesian) R,
        ∀ y ∈ closedHalfSpace ∩ closedBall (0 : Cartesian) R,
        ‖iteratedFDerivWithin ℝ (k + 1) (P n).u closedHalfSpace x -
            iteratedFDerivWithin ℝ (k + 1) (P n).u closedHalfSpace y‖ ≤ H * dist x y ^ β) := by
    intro R _
    refine ⟨C_h₀ * (C_ext * B_in), C_h₀ * (C_ext * B_in),
      mul_nonneg hCh₀_nn (mul_nonneg hC_ext_nn hB_in_nn),
      mul_nonneg hCh₀_nn (mul_nonneg hC_ext_nn hB_in_nn), ?_, ?_⟩
    · intro n j hj x hx
      exact ((P n).hu_bd j hj x hx.1).trans_eq (by rw [hP_Ch n, hB_tot_eq])
    · intro n x hx y hy
      exact ((P n).hu_hold x hx.1 y hy.1).trans_eq (by rw [hP_Ch n, hB_tot_eq])
  obtain ⟨φ₁, u, Ju, hφ₁_mono, hu_cd, hJu_cont, hJu_eq, hJu0, hJu_lim⟩ :=
    subseq_closedHalfSpace_jets (k + 1) hβ₀ hβ₁.le (fun n => (P n).u)
      (fun n => (P n).hu_cd) hu_bounds
  have hp_bounds : ∀ R : ℝ, 0 < R → ∃ M H : ℝ, 0 ≤ M ∧ 0 ≤ H ∧
      (∀ r, ∀ j ≤ k, ∀ x ∈ closedHalfSpace ∩ closedBall (0 : Cartesian) R,
        ‖iteratedFDerivWithin ℝ j (P (φ₁ r)).p closedHalfSpace x‖ ≤ M) ∧
      (∀ r, ∀ x ∈ closedHalfSpace ∩ closedBall (0 : Cartesian) R,
        ∀ y ∈ closedHalfSpace ∩ closedBall (0 : Cartesian) R,
        ‖iteratedFDerivWithin ℝ k (P (φ₁ r)).p closedHalfSpace x -
            iteratedFDerivWithin ℝ k (P (φ₁ r)).p closedHalfSpace y‖ ≤ H * dist x y ^ β) := by
    intro R _
    refine ⟨C_h₀ * (C_ext * B_in), C_h₀ * (C_ext * B_in),
      mul_nonneg hCh₀_nn (mul_nonneg hC_ext_nn hB_in_nn),
      mul_nonneg hCh₀_nn (mul_nonneg hC_ext_nn hB_in_nn), ?_, ?_⟩
    · intro r j hj x hx
      exact ((P (φ₁ r)).hp_bd j hj x hx.1).trans_eq (by rw [hP_Ch (φ₁ r), hB_tot_eq])
    · intro r x hx y hy
      exact ((P (φ₁ r)).hp_hold x hx.1 y hy.1).trans_eq (by rw [hP_Ch (φ₁ r), hB_tot_eq])
  obtain ⟨φ₂, p, Jp, hφ₂_mono, hp_cd, hJp_cont, hJp_eq, hJp0, hJp_lim⟩ :=
    subseq_closedHalfSpace_jets k hβ₀ hβ₁.le (fun r => (P (φ₁ r)).p)
      (fun r => (P (φ₁ r)).hp_cd) hp_bounds
  let φ : ℕ → ℕ := φ₁ ∘ φ₂
  have hφ_mono : StrictMono φ := hφ₁_mono.comp hφ₂_mono
  have hu_cont : ContinuousOn u closedHalfSpace := by
    have hEq : Set.EqOn (fun x => Ju 0 x Fin.elim0) u closedHalfSpace := fun x hx => hJu0 x hx
    have hC : ContinuousOn (fun x => Ju 0 x Fin.elim0) closedHalfSpace :=
      (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 0 => Cartesian) Cartesian Fin.elim0).continuous.comp_continuousOn
        (hJu_cont 0 (Nat.zero_le _))
    exact hC.congr fun x hx => (hEq hx).symm
  have hp_cont : ContinuousOn p closedHalfSpace := by
    have hEq : Set.EqOn (fun x => Jp 0 x Fin.elim0) p closedHalfSpace := fun x hx => hJp0 x hx
    have hC : ContinuousOn (fun x => Jp 0 x Fin.elim0) closedHalfSpace :=
      (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 0 => Cartesian) ℝ Fin.elim0).continuous.comp_continuousOn
        (hJp_cont 0 (Nat.zero_le _))
    exact hC.congr fun x hx => (hEq hx).symm
  have hJu_pt_lim {R : ℝ} (hR : 0 < R) (j : ℕ) (hj : j ≤ k + 1)
      {x : Cartesian} (hx : x ∈ closedHalfSpace ∩ closedBall (0 : Cartesian) R) :
      Tendsto (fun r => iteratedFDerivWithin ℝ j (P (φ r)).u closedHalfSpace x)
        atTop (𝓝 (Ju j x)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hLim := (hJu_lim R hR j hj).comp hφ₂_mono.tendsto_atTop
    refine squeeze_zero (fun _ => norm_nonneg _) (fun r => ?_) hLim
    refine le_ciSup (f := fun z : ↥(closedHalfSpace ∩ closedBall (0 : Cartesian) R) =>
      ‖iteratedFDerivWithin ℝ j (P (φ r)).u closedHalfSpace z.1 - Ju j z.1‖) ?_ ⟨x, hx⟩
    have hComp : IsCompact (closedHalfSpace ∩ closedBall (0 : Cartesian) R) :=
      (isCompact_closedBall (0 : Cartesian) R).inter_left isClosed_closedHalfSpace
    have : CompactSpace ↥(closedHalfSpace ∩ closedBall (0 : Cartesian) R) :=
      isCompact_iff_compactSpace.mp hComp
    have hC : Continuous (fun z : ↥(closedHalfSpace ∩ closedBall (0 : Cartesian) R) =>
        ‖iteratedFDerivWithin ℝ j (P (φ r)).u closedHalfSpace z.1 - Ju j z.1‖) :=
      continuous_norm.comp ((((P (φ r)).hu_cd.continuousOn_iteratedFDerivWithin
        (by exact_mod_cast hj) uniqueDiffOn_closedHalfSpace).mono inter_subset_left).sub
        ((hJu_cont j hj).mono inter_subset_left)).domRestrict
    exact (isCompact_range hC).bddAbove
  have hJp_pt_lim {R : ℝ} (hR : 0 < R) (j : ℕ) (hj : j ≤ k)
      {x : Cartesian} (hx : x ∈ closedHalfSpace ∩ closedBall (0 : Cartesian) R) :
      Tendsto (fun r => iteratedFDerivWithin ℝ j (P (φ r)).p closedHalfSpace x)
        atTop (𝓝 (Jp j x)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hLim := hJp_lim R hR j hj
    refine squeeze_zero (fun _ => norm_nonneg _) (fun r => ?_) hLim
    refine le_ciSup (f := fun z : ↥(closedHalfSpace ∩ closedBall (0 : Cartesian) R) =>
      ‖iteratedFDerivWithin ℝ j (P (φ r)).p closedHalfSpace z.1 - Jp j z.1‖) ?_ ⟨x, hx⟩
    have hComp : IsCompact (closedHalfSpace ∩ closedBall (0 : Cartesian) R) :=
      (isCompact_closedBall (0 : Cartesian) R).inter_left isClosed_closedHalfSpace
    have : CompactSpace ↥(closedHalfSpace ∩ closedBall (0 : Cartesian) R) :=
      isCompact_iff_compactSpace.mp hComp
    have hC : Continuous (fun z : ↥(closedHalfSpace ∩ closedBall (0 : Cartesian) R) =>
        ‖iteratedFDerivWithin ℝ j (P (φ r)).p closedHalfSpace z.1 - Jp j z.1‖) :=
      continuous_norm.comp ((((P (φ r)).hp_cd.continuousOn_iteratedFDerivWithin
        (by exact_mod_cast hj) uniqueDiffOn_closedHalfSpace).mono inter_subset_left).sub
        ((hJp_cont j hj).mono inter_subset_left)).domRestrict
    exact (isCompact_range hC).bddAbove
  let M_lim : ℝ := C_h₀ * (C_ext * B_in)
  have hM_lim_nn : 0 ≤ M_lim := mul_nonneg hCh₀_nn (mul_nonneg hC_ext_nn hB_in_nn)
  have hJu_bd (j : ℕ) (hj : j ≤ k + 1) {x : Cartesian} (hx : x ∈ closedHalfSpace) :
      ‖Ju j x‖ ≤ M_lim := by
    let R := ‖x‖ + 1
    have hLim := (hJu_pt_lim (by positivity : 0 < R) j hj
      ⟨hx, mem_closedBall_zero_iff.mpr (by dsimp [R]; linarith)⟩).norm
    exact le_of_tendsto hLim (Eventually.of_forall fun r =>
      ((P (φ r)).hu_bd j hj x hx).trans_eq (by rw [hP_Ch (φ r), hB_tot_eq]))
  have hJu_hold {x y : Cartesian} (hx : x ∈ closedHalfSpace) (hy : y ∈ closedHalfSpace) :
      ‖Ju (k + 1) x - Ju (k + 1) y‖ ≤ M_lim * dist x y ^ β := by
    let R := max ‖x‖ ‖y‖ + 1
    have hR : 0 < R := by positivity
    have hxR : x ∈ closedHalfSpace ∩ closedBall (0 : Cartesian) R :=
      ⟨hx, mem_closedBall_zero_iff.mpr (by dsimp [R]; linarith [le_max_left ‖x‖ ‖y‖])⟩
    have hyR : y ∈ closedHalfSpace ∩ closedBall (0 : Cartesian) R :=
      ⟨hy, mem_closedBall_zero_iff.mpr (by dsimp [R]; linarith [le_max_right ‖x‖ ‖y‖])⟩
    have hLim : Tendsto (fun r => ‖iteratedFDerivWithin ℝ (k + 1) (P (φ r)).u closedHalfSpace x -
        iteratedFDerivWithin ℝ (k + 1) (P (φ r)).u closedHalfSpace y‖)
        atTop (𝓝 ‖Ju (k + 1) x - Ju (k + 1) y‖) :=
      ((hJu_pt_lim hR (k + 1) le_rfl hxR).sub (hJu_pt_lim hR (k + 1) le_rfl hyR)).norm
    exact le_of_tendsto hLim (Eventually.of_forall fun r =>
      ((P (φ r)).hu_hold x hx y hy).trans_eq (by rw [hP_Ch (φ r), hB_tot_eq]))
  have hJp_bd (j : ℕ) (hj : j ≤ k) {x : Cartesian} (hx : x ∈ closedHalfSpace) :
      ‖Jp j x‖ ≤ M_lim := by
    let R := ‖x‖ + 1
    have hLim := (hJp_pt_lim (by positivity : 0 < R) j hj
      ⟨hx, mem_closedBall_zero_iff.mpr (by dsimp [R]; linarith)⟩).norm
    exact le_of_tendsto hLim (Eventually.of_forall fun r =>
      ((P (φ r)).hp_bd j hj x hx).trans_eq (by rw [hP_Ch (φ r), hB_tot_eq]))
  have hJp_hold {x y : Cartesian} (hx : x ∈ closedHalfSpace) (hy : y ∈ closedHalfSpace) :
      ‖Jp k x - Jp k y‖ ≤ M_lim * dist x y ^ β := by
    let R := max ‖x‖ ‖y‖ + 1
    have hR : 0 < R := by positivity
    have hxR : x ∈ closedHalfSpace ∩ closedBall (0 : Cartesian) R :=
      ⟨hx, mem_closedBall_zero_iff.mpr (by dsimp [R]; linarith [le_max_left ‖x‖ ‖y‖])⟩
    have hyR : y ∈ closedHalfSpace ∩ closedBall (0 : Cartesian) R :=
      ⟨hy, mem_closedBall_zero_iff.mpr (by dsimp [R]; linarith [le_max_right ‖x‖ ‖y‖])⟩
    have hLim : Tendsto (fun r => ‖iteratedFDerivWithin ℝ k (P (φ r)).p closedHalfSpace x -
        iteratedFDerivWithin ℝ k (P (φ r)).p closedHalfSpace y‖)
        atTop (𝓝 ‖Jp k x - Jp k y‖) :=
      ((hJp_pt_lim hR k le_rfl hxR).sub (hJp_pt_lim hR k le_rfl hyR)).norm
    exact le_of_tendsto hLim (Eventually.of_forall fun r =>
      ((P (φ r)).hp_hold x hx y hy).trans_eq (by rw [hP_Ch (φ r), hB_tot_eq]))
  have hu_hold_balls (r₁ : ℝ) (_hr₁ : 0 < r₁) :
      HolderData (halfSpace ∩ ball (0 : Cartesian) r₁) u (k + 1) β (C_h * B_in) := by
    let U := halfSpace ∩ ball (0 : Cartesian) r₁
    have hU_open : IsOpen U := isOpen_halfSpace.inter isOpen_ball
    have hU_sub : U ⊆ halfSpace := inter_subset_left
    have hCl_sub : closure U ⊆ closedHalfSpace :=
      closure_minimal (hU_sub.trans halfSpace_subset_closedHalfSpace) isClosed_closedHalfSpace
    let Ju_patch : ClosedPatchJets U u (k + 1) :=
      { isOpen := hU_open
        contDiffOn := hu_cd.mono hU_sub
        jet := Ju
        agree := fun j hj x hx => by
          rw [hJu_eq j hj x (hU_sub hx),
            iteratedFDerivWithin_of_isOpen j hU_open hx,
            iteratedFDerivWithin_of_isOpen j isOpen_halfSpace (hU_sub hx)]
        continuous := fun j hj => (hJu_cont j hj).mono hCl_sub }
    refine ⟨Ju_patch, fun _ => M_lim, M_lim,
      ⟨fun _ _ => hM_lim_nn, hM_lim_nn,
        fun j hj x hx => hJu_bd j hj (hCl_sub hx),
        fun x hx y hy _ => hJu_hold (hCl_sub hx) (hCl_sub hy)⟩, ?_⟩
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_add,
      Nat.cast_one]
    have hEq_C : ((k : ℝ) + 1 + 1) * M_lim + M_lim = ((k : ℝ) + 3) * M_lim := by ring
    rw [hEq_C]
    dsimp [C_h, M_lim]
    linarith
  have hp_hold_balls (r₁ : ℝ) (_hr₁ : 0 < r₁) :
      HolderData (halfSpace ∩ ball (0 : Cartesian) r₁) p k β (C_h * B_in) := by
    let U := halfSpace ∩ ball (0 : Cartesian) r₁
    have hU_open : IsOpen U := isOpen_halfSpace.inter isOpen_ball
    have hU_sub : U ⊆ halfSpace := inter_subset_left
    have hCl_sub : closure U ⊆ closedHalfSpace :=
      closure_minimal (hU_sub.trans halfSpace_subset_closedHalfSpace) isClosed_closedHalfSpace
    let Jp_patch : ClosedPatchJets U p k :=
      { isOpen := hU_open
        contDiffOn := hp_cd.mono hU_sub
        jet := Jp
        agree := fun j hj x hx => by
          rw [hJp_eq j hj x (hU_sub hx),
            iteratedFDerivWithin_of_isOpen j hU_open hx,
            iteratedFDerivWithin_of_isOpen j isOpen_halfSpace (hU_sub hx)]
        continuous := fun j hj => (hJp_cont j hj).mono hCl_sub }
    refine ⟨Jp_patch, fun _ => M_lim, M_lim,
      ⟨fun _ _ => hM_lim_nn, hM_lim_nn,
        fun j hj x hx => hJp_bd j hj (hCl_sub hx),
        fun x hx y hy _ => hJp_hold (hCl_sub hx) (hCl_sub hy)⟩, ?_⟩
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
    have hLe_C : ((k : ℝ) + 1) * M_lim + M_lim ≤ ((k : ℝ) + 3) * M_lim := by linarith
    exact hLe_C.trans (by dsimp [C_h, M_lim]; nlinarith)
  have hu_pt (x : Cartesian) (hx : x ∈ halfSpace) :
      Tendsto (fun r => (P (φ r)).u x) atTop (𝓝 (u x)) := by
    let R := ‖x‖ + 1
    have hLim := hJu_pt_lim (by positivity : 0 < R) 0 (Nat.zero_le _)
      ⟨halfSpace_subset_closedHalfSpace hx, mem_closedBall_zero_iff.mpr (by dsimp [R]; linarith)⟩
    have hEv := (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 0 => Cartesian) Cartesian Fin.elim0).continuous.tendsto (Ju 0 x) |>.comp hLim
    have hEq_n : (fun r => (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 0 => Cartesian) Cartesian Fin.elim0)
        (iteratedFDerivWithin ℝ 0 (P (φ r)).u closedHalfSpace x)) = fun r => (P (φ r)).u x := by
      ext r; simp [iteratedFDerivWithin_zero_apply]
    have hEq_u : (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 0 => Cartesian) Cartesian Fin.elim0) (Ju 0 x) = u x :=
      hJu0 x (halfSpace_subset_closedHalfSpace hx)
    change Tendsto (fun r => (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 0 => Cartesian) Cartesian Fin.elim0)
      (iteratedFDerivWithin ℝ 0 (P (φ r)).u closedHalfSpace x)) atTop
      (𝓝 ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin 0 => Cartesian) Cartesian Fin.elim0) (Ju 0 x))) at hEv
    rwa [hEq_n, hEq_u] at hEv
  have hp_pt (x : Cartesian) (hx : x ∈ halfSpace) :
      Tendsto (fun r => (P (φ r)).p x) atTop (𝓝 (p x)) := by
    let R := ‖x‖ + 1
    have hLim := hJp_pt_lim (by positivity : 0 < R) 0 (Nat.zero_le _)
      ⟨halfSpace_subset_closedHalfSpace hx, mem_closedBall_zero_iff.mpr (by dsimp [R]; linarith)⟩
    have hEv := (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 0 => Cartesian) ℝ Fin.elim0).continuous.tendsto (Jp 0 x) |>.comp hLim
    have hEq_n : (fun r => (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 0 => Cartesian) ℝ Fin.elim0)
        (iteratedFDerivWithin ℝ 0 (P (φ r)).p closedHalfSpace x)) = fun r => (P (φ r)).p x := by
      ext r; simp [iteratedFDerivWithin_zero_apply]
    have hEq_p : (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 0 => Cartesian) ℝ Fin.elim0) (Jp 0 x) = p x :=
      hJp0 x (halfSpace_subset_closedHalfSpace hx)
    change Tendsto (fun r => (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 0 => Cartesian) ℝ Fin.elim0)
      (iteratedFDerivWithin ℝ 0 (P (φ r)).p closedHalfSpace x)) atTop
      (𝓝 ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin 0 => Cartesian) ℝ Fin.elim0) (Jp 0 x))) at hEv
    rwa [hEq_n, hEq_p] at hEv
  have hu_fderiv_pt (x : Cartesian) (hx : x ∈ halfSpace) :
      Tendsto (fun r => fderiv ℝ (P (φ r)).u x) atTop (𝓝 (fderiv ℝ u x)) := by
    let R := ‖x‖ + 1
    have hLim := hJu_pt_lim (by positivity : 0 < R) 1 (by omega)
      ⟨halfSpace_subset_closedHalfSpace hx, mem_closedBall_zero_iff.mpr (by dsimp [R]; linarith)⟩
    let curry1 := continuousMultilinearCurryFin1 ℝ Cartesian Cartesian
    have hEq_u : curry1 (Ju 1 x) = fderiv ℝ u x := by
      rw [hJu_eq 1 (by omega) x hx, iteratedFDerivWithin_of_isOpen 1 isOpen_halfSpace hx]
      ext v
      simp [curry1, iteratedFDeriv_one_apply]
    have hEq_n (r : ℕ) :
        curry1 (iteratedFDerivWithin ℝ 1 (P (φ r)).u closedHalfSpace x) = fderiv ℝ (P (φ r)).u x := by
      have hSub : iteratedFDerivWithin ℝ 1 (P (φ r)).u closedHalfSpace x =
          iteratedFDerivWithin ℝ 1 (P (φ r)).u halfSpace x := by
        rw [← iteratedFDerivWithin_inter_open isOpen_halfSpace hx,
          inter_eq_self_of_subset_right halfSpace_subset_closedHalfSpace]
      rw [hSub, iteratedFDerivWithin_of_isOpen 1 isOpen_halfSpace hx]
      ext v
      simp [curry1, iteratedFDeriv_one_apply]
    have hCont := curry1.continuous.tendsto (Ju 1 x) |>.comp hLim
    have hFn : (fun r => curry1 (iteratedFDerivWithin ℝ 1 (P (φ r)).u closedHalfSpace x)) =
        fun r => fderiv ℝ (P (φ r)).u x := funext hEq_n
    change Tendsto (fun r => curry1 (iteratedFDerivWithin ℝ 1 (P (φ r)).u closedHalfSpace x))
      atTop (𝓝 (curry1 (Ju 1 x))) at hCont
    rwa [hFn, hEq_u] at hCont
  have hu_vel6 : eLpNorm u 6 (volume.restrict halfSpace) ≤ ENNReal.ofReal (C_e * B_in) :=
    eLpNorm_le_of_tendsto_halfSpace (by norm_num) (by norm_num) (mul_nonneg (by positivity) hB_in_nn)
      (fun r => ((P (φ r)).hu_cd.continuousOn.mono halfSpace_subset_closedHalfSpace).aestronglyMeasurable
        measurableSet_halfSpace)
      (hu_cd.continuousOn.aestronglyMeasurable measurableSet_halfSpace)
      hu_pt
      fun r => ((P (φ r)).hu_vel6).trans_eq (by rw [hP_Ce (φ r), hB_tot_eq, mul_assoc])
  have hu_grad2 : eLpNorm (fderiv ℝ u) 2 (volume.restrict halfSpace) ≤ ENNReal.ofReal (C_e * B_in) :=
    eLpNorm_le_of_tendsto_halfSpace (by norm_num) (by norm_num) (mul_nonneg (by positivity) hB_in_nn)
      (fun r => by
        have hCont : ContinuousOn (fderiv ℝ (P (φ r)).u) halfSpace := by
          intro x hx
          have hC1 : ContinuousAt (fderiv ℝ (P (φ r)).u) x := by
            have hCD1 : ContDiffAt ℝ 1 (P (φ r)).u x :=
              ((P (φ r)).hu_cd.of_le (by exact_mod_cast Nat.le_add_left 1 k)).contDiffAt
                (Filter.mem_of_superset (isOpen_halfSpace.mem_nhds hx) halfSpace_subset_closedHalfSpace)
            exact hCD1.continuousAt_fderiv one_ne_zero
          exact hC1.continuousWithinAt
        exact hCont.aestronglyMeasurable measurableSet_halfSpace)
      (by
        have hCont : ContinuousOn (fderiv ℝ u) halfSpace := by
          intro x hx
          have hC1 : ContinuousAt (fderiv ℝ u) x :=
            (hu_cd.of_le (by exact_mod_cast Nat.le_add_left 1 k)).contDiffAt
              (isOpen_halfSpace.mem_nhds hx) |>.continuousAt_fderiv one_ne_zero
          exact hC1.continuousWithinAt
        exact hCont.aestronglyMeasurable measurableSet_halfSpace)
      hu_fderiv_pt
      fun r => ((P (φ r)).hu_grad2).trans_eq (by rw [hP_Ce (φ r), hB_tot_eq, mul_assoc])
  have hp_2 : eLpNorm p 2 (volume.restrict halfSpace) ≤ ENNReal.ofReal (C_e * B_in) :=
    eLpNorm_le_of_tendsto_halfSpace (by norm_num) (by norm_num) (mul_nonneg (by positivity) hB_in_nn)
      (fun r => ((P (φ r)).hp_cd.continuousOn.mono halfSpace_subset_closedHalfSpace).aestronglyMeasurable
        measurableSet_halfSpace)
      (hp_cd.continuousOn.aestronglyMeasurable measurableSet_halfSpace)
      hp_pt
      fun r => ((P (φ r)).hp_2).trans_eq (by rw [hP_Ce (φ r), hB_tot_eq, mul_assoc])
  have hd_unif := (tendsto_mollify_bump_uniform_of_compactSupport hd_cd.continuous hd_csupp).comp
    ((tendsto_add_atTop_nat N₀).comp hφ_mono.tendsto_atTop)
  have hΦ_unif := (tendsto_mollify_bump_uniform_of_compactSupport hΦ_cd.continuous hΦ_csupp).comp
    ((tendsto_add_atTop_nat N₀).comp hφ_mono.tendsto_atTop)
  have hb_unif := (tendsto_mollify_bump_uniform_of_compactSupport hb_cd.continuous hb_csupp).comp
    ((tendsto_add_atTop_nat N₀).comp hφ_mono.tendsto_atTop)
  have hd_pt {x : Cartesian} (hx : x ∈ halfSpace) :
      Tendsto (fun r => d_n (φ r) x) atTop (𝓝 (d x)) := by
    have hLim := squeeze_zero (fun _ => norm_nonneg _)
      (fun r => le_ciSup (f := fun y : Cartesian => ‖d_n (φ r) y - dExt y‖) ?_ x) hd_unif
    · rw [← hd_hs x hx]
      exact tendsto_iff_norm_sub_tendsto_zero.mpr hLim
    · have hCont : Continuous (fun y : Cartesian => ‖d_n (φ r) y - dExt y‖) :=
        ((hd_n_cd (φ r)).continuous.sub hd_cd.continuous).norm
      have hSupp : HasCompactSupport (fun y : Cartesian => ‖d_n (φ r) y - dExt y‖) :=
        HasCompactSupport.norm ((hd_n_supp (φ r)).sub hd_csupp)
      exact hCont.bddAbove_range_of_hasCompactSupport hSupp
  have hΦ_pt {x : Cartesian} (hx : x ∈ halfSpace) :
      Tendsto (fun r => Φ_n (φ r) x) atTop (𝓝 (Φ x)) := by
    have hLim := squeeze_zero (fun _ => norm_nonneg _)
      (fun r => le_ciSup (f := fun y : Cartesian => ‖Φ_n (φ r) y - ΦExt y‖) ?_ x) hΦ_unif
    · rw [← hΦ_hs x hx]
      exact tendsto_iff_norm_sub_tendsto_zero.mpr hLim
    · have hCont : Continuous (fun y : Cartesian => ‖Φ_n (φ r) y - ΦExt y‖) :=
        ((hΦ_n_cd (φ r)).continuous.sub hΦ_cd.continuous).norm
      have hSupp : HasCompactSupport (fun y : Cartesian => ‖Φ_n (φ r) y - ΦExt y‖) :=
        HasCompactSupport.norm ((hΦ_n_supp (φ r)).sub hΦ_csupp)
      exact hCont.bddAbove_range_of_hasCompactSupport hSupp
  have hb_pt (z' : Plane) :
      Tendsto (fun r => b_n (φ r) z') atTop (𝓝 (b z')) := by
    have hLim := squeeze_zero (fun _ => norm_nonneg _)
      (fun r => le_ciSup (f := fun w : Plane => ‖b_n (φ r) w - b w‖) ?_ z') hb_unif
    · exact tendsto_iff_norm_sub_tendsto_zero.mpr hLim
    · have hCont : Continuous (fun w : Plane => ‖b_n (φ r) w - b w‖) :=
        ((hb_n_cd (φ r)).continuous.sub hb_cd.continuous).norm
      have hSupp : HasCompactSupport (fun w : Plane => ‖b_n (φ r) w - b w‖) :=
        HasCompactSupport.norm ((hb_n_supp (φ r)).sub hb_csupp)
      exact hCont.bddAbove_range_of_hasCompactSupport hSupp
  have hDiv_lim : ∀ x ∈ halfSpace, divergenceOf (fderiv ℝ u x) = d x := by
    intro x hx
    have hL : Tendsto (fun r => divergenceOf (fderiv ℝ (P (φ r)).u x)) atTop
        (𝓝 (divergenceOf (fderiv ℝ u x))) :=
      continuous_divergenceOf.tendsto _ |>.comp (hu_fderiv_pt x hx)
    have hEq_div (r : ℕ) : divergenceOf (fderiv ℝ (P (φ r)).u x) = d_n (φ r) x :=
      (P (φ r)).hDiv x hx
    simp_rw [hEq_div] at hL
    exact tendsto_nhds_unique hL (hd_pt hx)
  have hWeak_lim : ∀ ψ : Cartesian → Cartesian, ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ →
      ∫ x in halfSpace,
        frobeniusPairing (stress η (p x) (fderiv ℝ u x) + Φ x) (fderiv ℝ ψ x) =
        (∫ x in halfSpace, ⟪f x, ψ x⟫_ℝ) +
          ∫ z' : Plane, ⟪b z', ψ (toHalfSpace z' 0)⟫_ℝ := by
    intro ψ hψ_cd hψ_supp
    obtain ⟨R_ψ₀, hψ_ball₀⟩ := hψ_supp.isBounded.subset_closedBall (0 : Cartesian)
    let R_ψ : ℝ := max 1 R_ψ₀
    have hψ_ball : tsupport ψ ⊆ closedBall (0 : Cartesian) R_ψ :=
      hψ_ball₀.trans (closedBall_subset_closedBall (le_max_right 1 R_ψ₀))
    let N_ψ : ℕ := Nat.ceil R_ψ
    have hWeak_tail (r : ℕ) (hr : N_ψ ≤ r) :
        ∫ x in halfSpace, frobeniusPairing
            (stress η ((P (φ r)).p x) (fderiv ℝ (P (φ r)).u x) + Φ_n (φ r) x) (fderiv ℝ ψ x) =
          (∫ x in halfSpace, ⟪f_n (φ r) x, ψ x⟫_ℝ) +
            ∫ z' : Plane, ⟪b_n (φ r) z', ψ (toHalfSpace z' 0)⟫_ℝ := by
      refine (P (φ r)).hWeak ψ hψ_cd hψ_supp (hψ_ball.trans (closedBall_subset_closedBall ?_))
      have hr_le_φ : r ≤ φ r := hφ_mono.id_le r
      have h1 : R_ψ ≤ (N_ψ : ℝ) := Nat.le_ceil R_ψ
      have h2 : (N_ψ : ℝ) ≤ (φ r : ℝ) := by exact_mod_cast hr.trans hr_le_φ
      linarith
    have hLHS_tend : Tendsto (fun r => ∫ x in halfSpace, frobeniusPairing
          (stress η ((P (φ r)).p x) (fderiv ℝ (P (φ r)).u x) + Φ_n (φ r) x) (fderiv ℝ ψ x))
        atTop (𝓝 (∫ x in halfSpace,
          frobeniusPairing (stress η (p x) (fderiv ℝ u x) + Φ x) (fderiv ℝ ψ x))) := by
      refine weak_lhs_tendsto_of_subseq hη
        (fun r => (P (φ r)).hp_cd.continuousOn.mono halfSpace_subset_closedHalfSpace)
        (fun r x hx =>
          (((P (φ r)).hu_cd.of_le (by exact_mod_cast Nat.le_add_left 1 k)).contDiffAt
            (Filter.mem_of_superset (isOpen_halfSpace.mem_nhds hx)
              halfSpace_subset_closedHalfSpace) |>.continuousAt_fderiv one_ne_zero).continuousWithinAt)
        (fun r => (hΦ_n_cd (φ r)).continuous)
        (fun r x hx => by
          have h := ((P (φ r)).hp_bd 0 (Nat.zero_le k) x (halfSpace_subset_closedHalfSpace hx)).trans_eq
            (by rw [hP_Ch (φ r), hB_tot_eq])
          rwa [norm_iteratedFDerivWithin_zero] at h)
        (fun r x hx => by
          have h := ((P (φ r)).hu_bd 1 (by omega) x (halfSpace_subset_closedHalfSpace hx)).trans_eq
            (by rw [hP_Ch (φ r), hB_tot_eq])
          have hSub : iteratedFDerivWithin ℝ 1 (P (φ r)).u closedHalfSpace x =
              iteratedFDeriv ℝ 1 (P (φ r)).u x := by
            rw [← iteratedFDerivWithin_inter_open isOpen_halfSpace hx,
              inter_eq_self_of_subset_right halfSpace_subset_closedHalfSpace,
              iteratedFDerivWithin_of_isOpen 1 isOpen_halfSpace hx]
          rw [hSub, norm_iteratedFDeriv_one] at h
          exact h)
        (fun r x => hΦ_n_pt (φ r) x)
        hp_pt hu_fderiv_pt (fun x hx => hΦ_pt hx) rfl hψ_cd hψ_supp
    have hF_tend : Tendsto (fun r => ∫ x in halfSpace, ⟪f_n (φ r) x, ψ x⟫_ℝ) atTop
        (𝓝 (∫ x in halfSpace, ⟪f x, ψ x⟫_ℝ)) := by
      have hEq_f : ∫ x in halfSpace, ⟪f_lim x, ψ x⟫_ℝ = ∫ x in halfSpace, ⟪f x, ψ x⟫_ℝ :=
        integral_congr_ae (hf_lim_ae.mono fun x hx => by dsimp only; rw [hx])
      rw [← hEq_f]
      exact eLpNorm2_inner_sub_tendsto_zero (fun r => hf_n_mem (φ r)) hf_lim_mem hψ_cd hψ_supp
        (hf_L2_tend.comp hφ_mono.tendsto_atTop)
    have hB_tend : Tendsto (fun r => ∫ z' : Plane, ⟪b_n (φ r) z', ψ (toHalfSpace z' 0)⟫_ℝ)
        atTop (𝓝 (∫ z' : Plane, ⟪b z', ψ (toHalfSpace z' 0)⟫_ℝ)) := by
      have hψ_plane_cont : Continuous (fun z' : Plane => ψ (toHalfSpace z' 0)) :=
        hψ_cd.continuous.comp continuous_toHalfSpace_zero
      have hψ_plane_supp : HasCompactSupport (fun z' : Plane => ψ (toHalfSpace z' 0)) := by
        refine (isCompact_closedBall (0 : Plane) R_ψ).of_isClosed_subset (isClosed_tsupport _)
          (closure_minimal (fun z' hz => ?_) isClosed_closedBall)
        rw [mem_closedBall_zero_iff]
        have hIn : toHalfSpace z' 0 ∈ tsupport ψ := subset_tsupport ψ hz
        rw [← norm_toHalfSpace_zero z']
        exact mem_closedBall_zero_iff.mp (hψ_ball hIn)
      have hDom_int : Integrable (fun z' : Plane => (C_ext * Bb) * ‖ψ (toHalfSpace z' 0)‖) volume :=
        (hψ_plane_cont.norm.integrable_of_hasCompactSupport hψ_plane_supp.norm).const_mul _
      refine tendsto_integral_of_dominated_convergence
        (fun z' => (C_ext * Bb) * ‖ψ (toHalfSpace z' 0)‖)
        (fun r => ((hb_n_cd (φ r)).continuous.inner hψ_plane_cont).aestronglyMeasurable)
        hDom_int
        (fun r => Eventually.of_forall fun z' =>
          (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hb_n_pt (φ r) z') (norm_nonneg _)))
        (Eventually.of_forall fun z' => (hb_pt z').inner tendsto_const_nhds)
    have hRHS_tend : Tendsto (fun r => (∫ x in halfSpace, ⟪f_n (φ r) x, ψ x⟫_ℝ) +
        ∫ z' : Plane, ⟪b_n (φ r) z', ψ (toHalfSpace z' 0)⟫_ℝ)
        atTop (𝓝 ((∫ x in halfSpace, ⟪f x, ψ x⟫_ℝ) +
          ∫ z' : Plane, ⟪b z', ψ (toHalfSpace z' 0)⟫_ℝ)) :=
      hF_tend.add hB_tend
    have hEv_eq : ∀ᶠ r in atTop,
        (∫ x in halfSpace, frobeniusPairing
            (stress η ((P (φ r)).p x) (fderiv ℝ (P (φ r)).u x) + Φ_n (φ r) x) (fderiv ℝ ψ x)) =
          (∫ x in halfSpace, ⟪f_n (φ r) x, ψ x⟫_ℝ) +
            ∫ z' : Plane, ⟪b_n (φ r) z', ψ (toHalfSpace z' 0)⟫_ℝ :=
      eventually_atTop.mpr ⟨N_ψ, hWeak_tail⟩
    exact tendsto_nhds_unique (hLHS_tend.congr' hEv_eq) hRHS_tend
  exact ⟨u, p, hu_cd, hp_cd, hu_cont, hp_cont, hu_hold_balls, hp_hold_balls,
    hu_vel6, hu_grad2, hp_2, hDiv_lim, hWeak_lim⟩

private lemma convex_halfSpace : Convex ℝ halfSpace := by
  intro x hx y hy a b ha hb hab
  change 0 < (a • x + b • y) 2
  have h1 : (a • x + b • y) 2 = a * x 2 + b * y 2 := by simp
  rw [h1]
  have hx2 : 0 < x 2 := hx
  have hy2 : 0 < y 2 := hy
  by_cases ha0 : a = 0
  · subst ha0; rw [zero_add] at hab; subst hab; simpa using hy2
  · have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
    have hax : 0 < a * x 2 := mul_pos ha_pos hx2
    have hby : 0 ≤ b * y 2 := mul_nonneg hb hy2.le
    linarith

private lemma hasCompactSupport_iteratedFDeriv_of {E F : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : E → F} (hg : HasCompactSupport g) (j : ℕ) :
    HasCompactSupport (iteratedFDeriv ℝ j g) :=
  hg.of_isClosed_subset (isClosed_tsupport _) (tsupport_iteratedFDeriv_subset j)

private lemma cut_holder_const {E F : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (k : ℕ) {β : ℝ} (hβ₀ : 0 < β) (hβ₁ : β < 1)
    {χ : E → ℝ} (hχ_cd : ContDiff ℝ (⊤ : ℕ∞) χ) (hχ_supp : HasCompactSupport χ) :
    ∃ C_cut : ℝ, 0 ≤ C_cut ∧ ∀ {U : Set E}, IsOpen U → Convex ℝ U → ∀ {g : E → F} {B : ℝ},
      0 ≤ B → HolderData U g k β B → HolderData U (fun x => χ x • g x) k β (C_cut * B) := by
  obtain ⟨C_bil, hC_bil, hBil⟩ := exists_closedPatchJets_bilinear (E := E) k
  have hM_exists (j : ℕ) : ∃ M : ℝ, 0 ≤ M ∧ ∀ x : E, ‖iteratedFDeriv ℝ j χ x‖ ≤ M := by
    have hCont : Continuous (iteratedFDeriv ℝ j χ) :=
      hχ_cd.continuous_iteratedFDeriv (by simp)
    have hSupp : HasCompactSupport (iteratedFDeriv ℝ j χ) :=
      hasCompactSupport_iteratedFDeriv_of hχ_supp j
    obtain ⟨M, hM⟩ := hSupp.exists_bound_of_continuous hCont
    exact ⟨max 0 M, le_max_left 0 M, fun x => (hM x).trans (le_max_right 0 M)⟩
  let M_fn (j : ℕ) : ℝ := Classical.choose (hM_exists j)
  have hM_nn (j : ℕ) : 0 ≤ M_fn j := (Classical.choose_spec (hM_exists j)).1
  have hM_bd (j : ℕ) (x : E) : ‖iteratedFDeriv ℝ j χ x‖ ≤ M_fn j :=
    (Classical.choose_spec (hM_exists j)).2 x
  let M_sup : ℝ := (∑ j ∈ Finset.range (k + 2), M_fn j) + 2 * M_fn k
  have hM_sup_nn : 0 ≤ M_sup :=
    add_nonneg (Finset.sum_nonneg fun j _ => hM_nn j) (mul_nonneg (by norm_num) (hM_nn k))
  have hM_le_sup (j : ℕ) (hj : j ≤ k + 1) : M_fn j ≤ M_sup := by
    have hS := Finset.single_le_sum (fun i _ => hM_nn i) (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))
    linarith [hM_nn k]
  have hχ_hold (x y : E) :
      ‖iteratedFDeriv ℝ k χ x - iteratedFDeriv ℝ k χ y‖ ≤ M_sup * dist x y ^ β := by
    by_cases hDist : dist x y < 1
    · have hDiff : Differentiable ℝ (iteratedFDeriv ℝ k χ) :=
        hχ_cd.differentiable_iteratedFDeriv (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top k))
      have hFderiv_bd : ∀ z : E, ‖fderiv ℝ (iteratedFDeriv ℝ k χ) z‖ ≤ M_fn (k + 1) := by
        intro z
        have hS := congrFun (iteratedFDeriv_succ_eq_comp_left (𝕜 := ℝ) (f := χ) (n := k)) z
        dsimp only [Function.comp_apply] at hS
        have hA := congrArg (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k + 1) => E) ℝ) hS
        rw [(continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k + 1) => E) ℝ).apply_symm_apply] at hA
        rw [← hA, LinearIsometryEquiv.norm_map]
        exact hM_bd (k + 1) z
      have hLip : ‖iteratedFDeriv ℝ k χ x - iteratedFDeriv ℝ k χ y‖ ≤ M_fn (k + 1) * dist x y := by
        rw [← norm_sub_rev]
        have hN := convex_univ.norm_image_sub_le_of_norm_fderiv_le
          (fun z _ => hDiff z) (fun z _ => hFderiv_bd z) (mem_univ y) (mem_univ x)
        simpa [dist_eq_norm, norm_sub_rev] using hN
      have hPow : dist x y ≤ dist x y ^ β := by
        by_cases h0 : dist x y = 0
        · rw [h0, Real.zero_rpow hβ₀.ne']
        · have hPos : 0 < dist x y := lt_of_le_of_ne dist_nonneg (Ne.symm h0)
          calc dist x y = dist x y ^ (1 : ℝ) := (Real.rpow_one _).symm
            _ ≤ dist x y ^ β := Real.rpow_le_rpow_of_exponent_ge hPos hDist.le hβ₁.le
      calc ‖iteratedFDeriv ℝ k χ x - iteratedFDeriv ℝ k χ y‖
          ≤ M_fn (k + 1) * dist x y := hLip
        _ ≤ M_fn (k + 1) * dist x y ^ β := mul_le_mul_of_nonneg_left hPow (hM_nn (k + 1))
        _ ≤ M_sup * dist x y ^ β :=
            mul_le_mul_of_nonneg_right (hM_le_sup (k + 1) le_rfl) (Real.rpow_nonneg dist_nonneg _)
    · have h1 : (1 : ℝ) ≤ dist x y := not_lt.mp hDist
      have hPow : (1 : ℝ) ≤ dist x y ^ β := Real.one_le_rpow h1 hβ₀.le
      have h2M : 2 * M_fn k ≤ M_sup := by
        have hS : 0 ≤ ∑ j ∈ Finset.range (k + 2), M_fn j := Finset.sum_nonneg fun j _ => hM_nn j
        dsimp [M_sup]; linarith
      calc ‖iteratedFDeriv ℝ k χ x - iteratedFDeriv ℝ k χ y‖
          ≤ ‖iteratedFDeriv ℝ k χ x‖ + ‖iteratedFDeriv ℝ k χ y‖ := norm_sub_le _ _
        _ ≤ M_fn k + M_fn k := add_le_add (hM_bd k x) (hM_bd k y)
        _ = 2 * M_fn k := by ring
        _ ≤ M_sup * 1 := by linarith
        _ ≤ M_sup * dist x y ^ β := mul_le_mul_of_nonneg_left hPow hM_sup_nn
  let B_χ : ℝ := ((k : ℝ) + 2) * M_sup
  refine ⟨C_bil * B_χ, by positivity, ?_⟩
  intro U hU_open hU_conv g B hB hg_hold
  have hχ_data : HolderData U χ k β B_χ :=
    holderData_of_contDiff_global hβ₀.le hM_sup_nn (hχ_cd.of_le (by simp))
      (fun j hj x => (hM_bd j x).trans (hM_le_sup j (hj.trans (Nat.le_succ k)))) hχ_hold hU_open
  obtain ⟨Jχ, hJχ⟩ := hχ_data
  obtain ⟨Jg, hJg⟩ := hg_hold
  let Bsmul : ℝ →L[ℝ] F →L[ℝ] F := ContinuousLinearMap.lsmul ℝ ℝ
  have hBsmul_bd : ∀ a : ℝ, ∀ v : F, ‖Bsmul a v‖ ≤ 1 * ‖a‖ * ‖v‖ := fun a v => by
    simp [Bsmul, norm_smul]
  obtain ⟨J_prod, hJ_prod⟩ := hBil Bsmul 1 zero_le_one hBsmul_bd hU_conv Jχ Jg hβ₀.le hβ₁.le hJχ hJg
  refine ⟨J_prod, ?_⟩
  have hEq : C_bil * 1 * B_χ * B = C_bil * B_χ * B := by ring
  rwa [hEq] at hJ_prod

private lemma cut_force_const (k : ℕ) {β : ℝ} (hβ₀ : 0 < β) (hβ₁ : β < 1)
    {χ : Cartesian → ℝ} (hχ_cd : ContDiff ℝ (⊤ : ℕ∞) χ) (hχ_supp : HasCompactSupport χ)
    (hχ_bd : ∀ x, |χ x| ≤ 1) :
    ∃ C_cut : ℝ, 0 ≤ C_cut ∧ ∀ {U : Set Cartesian}, IsOpen U → Convex ℝ U →
      ∀ {f : Cartesian → Cartesian} {Bf : ℝ}, 0 ≤ Bf → ForceBound U β f Bf k →
      ForceBound U β (fun x => χ x • f x) (C_cut * Bf) k := by
  cases k with
  | zero =>
    refine ⟨1, zero_le_one, fun {U _ _ f Bf} _ hf => ?_⟩
    rw [one_mul]
    dsimp only [ForceBound] at hf ⊢
    refine ⟨hf.1,
      (hχ_cd.continuous.aestronglyMeasurable.mono_measure Measure.restrict_le_self).smul hf.2.1,
      hf.2.2.mono fun x hx => ?_⟩
    rw [norm_smul, Real.norm_eq_abs]
    calc |χ x| * ‖f x‖ ≤ 1 * ‖f x‖ := mul_le_mul_of_nonneg_right (hχ_bd x) (norm_nonneg _)
      _ = ‖f x‖ := one_mul _
      _ ≤ Bf := hx
  | succ m =>
    exact cut_holder_const (E := Cartesian) (F := Cartesian) m hβ₀ hβ₁ hχ_cd hχ_supp

/-- Local flat half-space Stokes Schauder existence on `halfSpace ∩ ball 0 r₀` from
`ForceBound` / `HolderData` on `halfSpace ∩ ball 0 R₀` (`0 < r₀ < R₀`), obtained by smooth cutoff
and `halfSpace_schauder_compact`. -/
theorem halfSpace_schauder_succ {η β : ℝ} (hη : 0 < η) (hβ₀ : 0 < β) (hβ₁ : β < 1)
    (k : ℕ) {r₀ R₀ : ℝ} (hr₀ : 0 < r₀) (hr₀R₀ : r₀ < R₀) :
    ∃ C_h C_e : ℝ, 0 ≤ C_h ∧ 0 ≤ C_e ∧
      ∀ {Bf BΦ Bd Bb : ℝ}, 0 ≤ Bf → 0 ≤ BΦ → 0 ≤ Bd → 0 ≤ Bb →
      ∀ {f : Cartesian → Cartesian} {Φ : Cartesian → Tensor} {d : Cartesian → ℝ}
        {b : Plane → Cartesian},
        ForceBound (halfSpace ∩ ball (0 : Cartesian) R₀) β f Bf k →
        HolderData (halfSpace ∩ ball (0 : Cartesian) R₀) Φ k β BΦ →
        HolderData (halfSpace ∩ ball (0 : Cartesian) R₀) d k β Bd →
        HolderData (ball (0 : Plane) R₀) b k β Bb →
        ∃ (u : Cartesian → Cartesian) (p : Cartesian → ℝ),
          ContDiffOn ℝ (k + 1) u halfSpace ∧
          ContDiffOn ℝ k p halfSpace ∧
          ContinuousOn u closedHalfSpace ∧
          ContinuousOn p closedHalfSpace ∧
          HolderData (halfSpace ∩ ball (0 : Cartesian) r₀) u (k + 1) β
            (C_h * (Bf + BΦ + Bd + Bb)) ∧
          HolderData (halfSpace ∩ ball (0 : Cartesian) r₀) p k β
            (C_h * (Bf + BΦ + Bd + Bb)) ∧
          eLpNorm u 6 (volume.restrict halfSpace) ≤
            ENNReal.ofReal (C_e * (Bf + BΦ + Bd + Bb)) ∧
          eLpNorm (fderiv ℝ u) 2 (volume.restrict halfSpace) ≤
            ENNReal.ofReal (C_e * (Bf + BΦ + Bd + Bb)) ∧
          eLpNorm p 2 (volume.restrict halfSpace) ≤
            ENNReal.ofReal (C_e * (Bf + BΦ + Bd + Bb)) ∧
          (∀ x ∈ halfSpace ∩ ball (0 : Cartesian) r₀, divergenceOf (fderiv ℝ u x) = d x) ∧
          (∀ ψ : Cartesian → Cartesian, ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ →
            tsupport ψ ⊆ ball (0 : Cartesian) r₀ →
            ∫ x in halfSpace,
              frobeniusPairing (stress η (p x) (fderiv ℝ u x) + Φ x) (fderiv ℝ ψ x) =
              (∫ x in halfSpace, ⟪f x, ψ x⟫_ℝ) +
                ∫ z' : Plane, ⟪b z', ψ (toHalfSpace z' 0)⟫_ℝ) := by
  let r_mid : ℝ := (r₀ + R₀) / 2
  have hr_mid_pos : 0 < r_mid := by dsimp [r_mid]; linarith
  have hr₀_mid : r₀ < r_mid := by dsimp [r_mid]; linarith
  have hrmid_R₀ : r_mid < R₀ := by dsimp [r_mid]; linarith
  let bumpC : ContDiffBump (0 : Cartesian) := ⟨r₀, r_mid, hr₀, hr₀_mid⟩
  let χ : Cartesian → ℝ := bumpC
  have hχ_cd : ContDiff ℝ (⊤ : ℕ∞) χ := bumpC.contDiff
  have hχ_supp : HasCompactSupport χ := bumpC.hasCompactSupport
  let bumpP : ContDiffBump (0 : Plane) := ⟨r₀, r_mid, hr₀, hr₀_mid⟩
  let χP : Plane → ℝ := bumpP
  have hχP_cd : ContDiff ℝ (⊤ : ℕ∞) χP := bumpP.contDiff
  have hχP_supp : HasCompactSupport χP := bumpP.hasCompactSupport
  have hχ_one {x : Cartesian} (hx : x ∈ ball (0 : Cartesian) r₀) : χ x = 1 :=
    bumpC.one_of_mem_closedBall (ball_subset_closedBall hx)
  have hχ_zero {x : Cartesian} (hx : r_mid ≤ ‖x‖) : χ x = 0 := by
    by_contra hne
    have hMem : x ∈ Function.support χ := hne
    rw [bumpC.support_eq, mem_ball_zero_iff] at hMem
    linarith
  have hχP_one {z' : Plane} (hz : z' ∈ ball (0 : Plane) r₀) : χP z' = 1 :=
    bumpP.one_of_mem_closedBall (ball_subset_closedBall hz)
  have hχP_zero {z' : Plane} (hz : r_mid ≤ ‖z'‖) : χP z' = 0 := by
    by_contra hne
    have hMem : z' ∈ Function.support χP := hne
    rw [bumpP.support_eq, mem_ball_zero_iff] at hMem
    linarith
  have hχ_abs (x : Cartesian) : |χ x| ≤ 1 := by
    rw [abs_of_nonneg bumpC.nonneg]
    exact bumpC.le_one
  obtain ⟨C_cut_f, hC_cut_f, hCut_f⟩ := cut_force_const k hβ₀ hβ₁ hχ_cd hχ_supp hχ_abs
  obtain ⟨C_cut_T, hC_cut_T, hCut_T⟩ :=
    cut_holder_const (E := Cartesian) (F := Tensor) k hβ₀ hβ₁ hχ_cd hχ_supp
  obtain ⟨C_cut_R, hC_cut_R, hCut_R⟩ :=
    cut_holder_const (E := Cartesian) (F := ℝ) k hβ₀ hβ₁ hχ_cd hχ_supp
  obtain ⟨C_cut_P, hC_cut_P, hCut_P⟩ :=
    cut_holder_const (E := Plane) (F := Cartesian) k hβ₀ hβ₁ hχP_cd hχP_supp
  obtain ⟨C_h₀, C_e₀, hCh₀_nn, hCe₀_nn, hCompact⟩ :=
    halfSpace_schauder_compact hη hβ₀ hβ₁ k hr_mid_pos hrmid_R₀
  let C_cut : ℝ := max C_cut_f (max C_cut_T (max C_cut_R C_cut_P))
  have hC_cut_nn : 0 ≤ C_cut := le_trans hC_cut_f (le_max_left _ _)
  refine ⟨C_h₀ * C_cut, C_e₀ * C_cut, mul_nonneg hCh₀_nn hC_cut_nn, mul_nonneg hCe₀_nn hC_cut_nn, ?_⟩
  intro Bf BΦ Bd Bb hBf hBΦ hBd hBb f Φ d b hf_force hΦ_hold hd_hold hb_hold
  let f_cut : Cartesian → Cartesian := fun x => χ x • f x
  let Φ_cut : Cartesian → Tensor := fun x => χ x • Φ x
  let d_cut : Cartesian → ℝ := fun x => χ x • d x
  let b_cut : Plane → Cartesian := fun z' => χP z' • b z'
  have hU_open : IsOpen (halfSpace ∩ ball (0 : Cartesian) R₀) := isOpen_halfSpace.inter isOpen_ball
  have hU_conv : Convex ℝ (halfSpace ∩ ball (0 : Cartesian) R₀) :=
    convex_halfSpace.inter (convex_ball 0 R₀)
  have hf_cut := hCut_f hU_open hU_conv hBf hf_force
  have hΦ_cut := hCut_T hU_open hU_conv hBΦ hΦ_hold
  have hd_cut := hCut_R hU_open hU_conv hBd hd_hold
  have hb_cut := hCut_P (isOpen_ball (x := (0 : Plane)) (ε := R₀)) (convex_ball 0 R₀) hBb hb_hold
  obtain ⟨u, p, hu_cd, hp_cd, hu_cont, hp_cont, hu_hold, hp_hold, hu_vel6, hu_grad2, hp_2,
    hDiv, hWeak⟩ :=
    hCompact (mul_nonneg hC_cut_f hBf) (mul_nonneg hC_cut_T hBΦ)
      (mul_nonneg hC_cut_R hBd) (mul_nonneg hC_cut_P hBb)
      (fun x _ hx => by rw [hχ_zero hx]; exact zero_smul ℝ (f x))
      (fun x _ hx => by rw [hχ_zero hx]; exact zero_smul ℝ (Φ x))
      (fun x _ hx => by rw [hχ_zero hx]; exact zero_smul ℝ (d x))
      (fun z' hz => by rw [hχP_zero hz]; exact zero_smul ℝ (b z'))
      hf_cut hΦ_cut hd_cut hb_cut
  have hSum_cut : C_cut_f * Bf + C_cut_T * BΦ + C_cut_R * Bd + C_cut_P * Bb ≤
      C_cut * (Bf + BΦ + Bd + Bb) := by
    have h1 : C_cut_f ≤ C_cut := le_max_left _ _
    have h2 : C_cut_T ≤ C_cut := (le_max_left _ _).trans (le_max_right _ _)
    have h3 : C_cut_R ≤ C_cut := ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
    have h4 : C_cut_P ≤ C_cut := ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
    calc C_cut_f * Bf + C_cut_T * BΦ + C_cut_R * Bd + C_cut_P * Bb
        ≤ C_cut * Bf + C_cut * BΦ + C_cut * Bd + C_cut * Bb := by gcongr
      _ = C_cut * (Bf + BΦ + Bd + Bb) := by ring
  have hHolder_u : HolderData (halfSpace ∩ ball (0 : Cartesian) r₀) u (k + 1) β
      (C_h₀ * C_cut * (Bf + BΦ + Bd + Bb)) := by
    rcases hu_hold r₀ hr₀ with ⟨Ju, Mu, Hu, hBu, hSu⟩
    refine ⟨Ju, Mu, Hu, hBu, hSu.trans ?_⟩
    calc C_h₀ * (C_cut_f * Bf + C_cut_T * BΦ + C_cut_R * Bd + C_cut_P * Bb)
        ≤ C_h₀ * (C_cut * (Bf + BΦ + Bd + Bb)) := mul_le_mul_of_nonneg_left hSum_cut hCh₀_nn
      _ = C_h₀ * C_cut * (Bf + BΦ + Bd + Bb) := by ring
  have hHolder_p : HolderData (halfSpace ∩ ball (0 : Cartesian) r₀) p k β
      (C_h₀ * C_cut * (Bf + BΦ + Bd + Bb)) := by
    rcases hp_hold r₀ hr₀ with ⟨Jp, Mp, Hp, hBp, hSp⟩
    refine ⟨Jp, Mp, Hp, hBp, hSp.trans ?_⟩
    calc C_h₀ * (C_cut_f * Bf + C_cut_T * BΦ + C_cut_R * Bd + C_cut_P * Bb)
        ≤ C_h₀ * (C_cut * (Bf + BΦ + Bd + Bb)) := mul_le_mul_of_nonneg_left hSum_cut hCh₀_nn
      _ = C_h₀ * C_cut * (Bf + BΦ + Bd + Bb) := by ring
  have hCe_mono : ENNReal.ofReal (C_e₀ * (C_cut_f * Bf + C_cut_T * BΦ + C_cut_R * Bd + C_cut_P * Bb)) ≤
      ENNReal.ofReal (C_e₀ * C_cut * (Bf + BΦ + Bd + Bb)) :=
    ENNReal.ofReal_le_ofReal (by
      calc C_e₀ * (C_cut_f * Bf + C_cut_T * BΦ + C_cut_R * Bd + C_cut_P * Bb)
          ≤ C_e₀ * (C_cut * (Bf + BΦ + Bd + Bb)) := mul_le_mul_of_nonneg_left hSum_cut hCe₀_nn
        _ = C_e₀ * C_cut * (Bf + BΦ + Bd + Bb) := by ring)
  refine ⟨u, p, hu_cd, hp_cd, hu_cont, hp_cont, hHolder_u, hHolder_p,
    hu_vel6.trans hCe_mono, hu_grad2.trans hCe_mono, hp_2.trans hCe_mono, ?_, ?_⟩
  · intro x hx
    have hD := hDiv x hx.1
    change divergenceOf (fderiv ℝ u x) = χ x • d x at hD
    rw [hχ_one hx.2, smul_eq_mul, one_mul] at hD
    exact hD
  · intro ψ hψ_cd hψ_supp hψ_ball
    have hW := hWeak ψ hψ_cd hψ_supp
    have hLHS_eq : ∫ x in halfSpace, frobeniusPairing (stress η (p x) (fderiv ℝ u x) + Φ_cut x) (fderiv ℝ ψ x) =
        ∫ x in halfSpace, frobeniusPairing (stress η (p x) (fderiv ℝ u x) + Φ x) (fderiv ℝ ψ x) := by
      refine integral_congr_ae ((ae_restrict_mem measurableSet_halfSpace).mono fun x _ => ?_)
      by_cases hx : x ∈ ball (0 : Cartesian) r₀
      · change frobeniusPairing (stress η (p x) (fderiv ℝ u x) + χ x • Φ x) _ = _
        rw [hχ_one hx, one_smul]
      · have hx_not : x ∉ tsupport ψ := fun h => hx (hψ_ball h)
        have hEv : ψ =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp hx_not
        have hFD0 : fderiv ℝ ψ x = 0 := by rw [hEv.fderiv_eq]; simp
        simp [frobeniusPairing, hFD0]
    have hF_eq : ∫ x in halfSpace, ⟪f_cut x, ψ x⟫_ℝ = ∫ x in halfSpace, ⟪f x, ψ x⟫_ℝ := by
      refine integral_congr_ae ((ae_restrict_mem measurableSet_halfSpace).mono fun x _ => ?_)
      by_cases hx : x ∈ ball (0 : Cartesian) r₀
      · change ⟪χ x • f x, ψ x⟫_ℝ = _; rw [hχ_one hx, one_smul]
      · have hx_not : x ∉ tsupport ψ := fun h => hx (hψ_ball h)
        have hψ0 : ψ x = 0 := image_eq_zero_of_notMem_tsupport hx_not
        simp [hψ0]
    have hB_eq : ∫ z' : Plane, ⟪b_cut z', ψ (toHalfSpace z' 0)⟫_ℝ =
        ∫ z' : Plane, ⟪b z', ψ (toHalfSpace z' 0)⟫_ℝ := by
      refine integral_congr_ae (Eventually.of_forall fun z' => ?_)
      by_cases hz : z' ∈ ball (0 : Plane) r₀
      · change ⟪χP z' • b z', _⟫_ℝ = _; rw [hχP_one hz, one_smul]
      · have hx_not : toHalfSpace z' 0 ∉ tsupport ψ := fun h => by
          have hBall := mem_ball_zero_iff.mp (hψ_ball h)
          exact hz (mem_ball_zero_iff.mpr (by rw [← norm_toHalfSpace_zero z']; exact hBall))
        have hψ0 : ψ (toHalfSpace z' 0) = 0 := image_eq_zero_of_notMem_tsupport hx_not
        simp [hψ0]
    rw [hLHS_eq, hF_eq, hB_eq] at hW
    exact hW

/-- Local flat half-space Stokes Schauder existence for `k = 0` (`L^∞` force). -/
theorem halfSpace_schauder_zero {η β : ℝ} (hη : 0 < η) (hβ₀ : 0 < β) (hβ₁ : β < 1)
    {r₀ R₀ : ℝ} (hr₀ : 0 < r₀) (hr₀R₀ : r₀ < R₀) :
    ∃ C_h C_e : ℝ, 0 ≤ C_h ∧ 0 ≤ C_e ∧
      ∀ {Bf BΦ Bd Bb : ℝ}, 0 ≤ Bf → 0 ≤ BΦ → 0 ≤ Bd → 0 ≤ Bb →
      ∀ {f : Cartesian → Cartesian} {Φ : Cartesian → Tensor} {d : Cartesian → ℝ}
        {b : Plane → Cartesian},
        AEStronglyMeasurable f (volume.restrict (halfSpace ∩ ball (0 : Cartesian) R₀)) →
        (∀ᵐ x ∂volume.restrict (halfSpace ∩ ball (0 : Cartesian) R₀), ‖f x‖ ≤ Bf) →
        HolderData (halfSpace ∩ ball (0 : Cartesian) R₀) Φ 0 β BΦ →
        HolderData (halfSpace ∩ ball (0 : Cartesian) R₀) d 0 β Bd →
        HolderData (ball (0 : Plane) R₀) b 0 β Bb →
        ∃ (u : Cartesian → Cartesian) (p : Cartesian → ℝ),
          ContDiffOn ℝ 1 u halfSpace ∧
          ContDiffOn ℝ 0 p halfSpace ∧
          ContinuousOn u closedHalfSpace ∧
          ContinuousOn p closedHalfSpace ∧
          HolderData (halfSpace ∩ ball (0 : Cartesian) r₀) u 1 β
            (C_h * (Bf + BΦ + Bd + Bb)) ∧
          HolderData (halfSpace ∩ ball (0 : Cartesian) r₀) p 0 β
            (C_h * (Bf + BΦ + Bd + Bb)) ∧
          eLpNorm u 6 (volume.restrict halfSpace) ≤
            ENNReal.ofReal (C_e * (Bf + BΦ + Bd + Bb)) ∧
          eLpNorm (fderiv ℝ u) 2 (volume.restrict halfSpace) ≤
            ENNReal.ofReal (C_e * (Bf + BΦ + Bd + Bb)) ∧
          eLpNorm p 2 (volume.restrict halfSpace) ≤
            ENNReal.ofReal (C_e * (Bf + BΦ + Bd + Bb)) ∧
          (∀ x ∈ halfSpace ∩ ball (0 : Cartesian) r₀, divergenceOf (fderiv ℝ u x) = d x) ∧
          (∀ ψ : Cartesian → Cartesian, ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ →
            tsupport ψ ⊆ ball (0 : Cartesian) r₀ →
            ∫ x in halfSpace,
              frobeniusPairing (stress η (p x) (fderiv ℝ u x) + Φ x) (fderiv ℝ ψ x) =
              (∫ x in halfSpace, ⟪f x, ψ x⟫_ℝ) +
                ∫ z' : Plane, ⟪b z', ψ (toHalfSpace z' 0)⟫_ℝ) := by
  obtain ⟨C_h, C_e, hCh, hCe, hMain⟩ :=
    halfSpace_schauder_succ hη hβ₀ hβ₁ 0 hr₀ hr₀R₀
  exact ⟨C_h, C_e, hCh, hCe, fun {Bf BΦ Bd Bb} hBf hBΦ hBd hBb {f Φ d b} hf_meas hf_bd =>
    hMain hBf hBΦ hBd hBb ⟨hBf, hf_meas, hf_bd⟩⟩

/-- Local flat half-space Stokes Schauder existence for `k = m + 1` (`C^{m,β}` force). -/
theorem halfSpace_schauder_force_succ {η β : ℝ} (hη : 0 < η) (hβ₀ : 0 < β) (hβ₁ : β < 1)
    (m : ℕ) {r₀ R₀ : ℝ} (hr₀ : 0 < r₀) (hr₀R₀ : r₀ < R₀) :
    ∃ C_h C_e : ℝ, 0 ≤ C_h ∧ 0 ≤ C_e ∧
      ∀ {Bf BΦ Bd Bb : ℝ}, 0 ≤ Bf → 0 ≤ BΦ → 0 ≤ Bd → 0 ≤ Bb →
      ∀ {f : Cartesian → Cartesian} {Φ : Cartesian → Tensor} {d : Cartesian → ℝ}
        {b : Plane → Cartesian},
        HolderData (halfSpace ∩ ball (0 : Cartesian) R₀) f m β Bf →
        HolderData (halfSpace ∩ ball (0 : Cartesian) R₀) Φ (m + 1) β BΦ →
        HolderData (halfSpace ∩ ball (0 : Cartesian) R₀) d (m + 1) β Bd →
        HolderData (ball (0 : Plane) R₀) b (m + 1) β Bb →
        ∃ (u : Cartesian → Cartesian) (p : Cartesian → ℝ),
          ContDiffOn ℝ (m + 2) u halfSpace ∧
          ContDiffOn ℝ (m + 1) p halfSpace ∧
          ContinuousOn u closedHalfSpace ∧
          ContinuousOn p closedHalfSpace ∧
          HolderData (halfSpace ∩ ball (0 : Cartesian) r₀) u (m + 2) β
            (C_h * (Bf + BΦ + Bd + Bb)) ∧
          HolderData (halfSpace ∩ ball (0 : Cartesian) r₀) p (m + 1) β
            (C_h * (Bf + BΦ + Bd + Bb)) ∧
          eLpNorm u 6 (volume.restrict halfSpace) ≤
            ENNReal.ofReal (C_e * (Bf + BΦ + Bd + Bb)) ∧
          eLpNorm (fderiv ℝ u) 2 (volume.restrict halfSpace) ≤
            ENNReal.ofReal (C_e * (Bf + BΦ + Bd + Bb)) ∧
          eLpNorm p 2 (volume.restrict halfSpace) ≤
            ENNReal.ofReal (C_e * (Bf + BΦ + Bd + Bb)) ∧
          (∀ x ∈ halfSpace ∩ ball (0 : Cartesian) r₀, divergenceOf (fderiv ℝ u x) = d x) ∧
          (∀ ψ : Cartesian → Cartesian, ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ →
            tsupport ψ ⊆ ball (0 : Cartesian) r₀ →
            ∫ x in halfSpace,
              frobeniusPairing (stress η (p x) (fderiv ℝ u x) + Φ x) (fderiv ℝ ψ x) =
              (∫ x in halfSpace, ⟪f x, ψ x⟫_ℝ) +
                ∫ z' : Plane, ⟪b z', ψ (toHalfSpace z' 0)⟫_ℝ) :=
  halfSpace_schauder_succ hη hβ₀ hβ₁ (m + 1) hr₀ hr₀R₀

end HalfSpaceSchauder

end DropFormation.Manuscript.AppA.Lemma05HalfSpaceSchauder




