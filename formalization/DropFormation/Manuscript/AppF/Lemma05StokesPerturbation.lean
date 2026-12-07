import DropFormation.Manuscript.AppC.Prop01GraphChange
import DropFormation.Manuscript.AppF.Lemma05BoundaryJets
import DropFormation.Manuscript.AppF.Lemma05GraphPullbackJets
import DropFormation.Manuscript.AppF.Lemma05StokesAgreement
import DropFormation.Manuscript.AppF.Lemma05TubeAlgebra
import DropFormation.Manuscript.S07.Lemma02Core
import DropFormation.Manuscript.S07.Lemma02HolderBridge
import DropFormation.Manuscript.S07.Lemma02Statement

/-!
# Perturbative Stokes estimates on a fixed reference tube

Given a fixed positive reference profile `h₀ : HolderProfile L 10 ν` and any nearby
profile `h : HolderProfile L 10 ν` (`‖h - h₀‖ ≤ δ`), pulling back a classical Stokes
solution `(u, p)` on `Ω_h` along `fiberMap h₀ h` gives `(v, q)` on `Ω_{h₀}` solving
an augmented Stokes problem with forcing `(f, d, δb, c)` whose norms in
`C^{7+ν}(Ω_{h₀}) × C^{8+ν}(Ω_{h₀}) × C^{8+ν}(Σ_{h₀}) × ℝ` are bounded by
`C * ‖h - h₀‖ * (1 + ‖v‖_{9,ν} + ‖q‖_{8,ν})`. Combining this with `S07.Lemma02`
and absorbing `‖v - u₀‖_{9,ν} + ‖q - p₀‖_{8,ν}` closes the local Lipschitz/continuity
estimate at `h₀`.
-/

namespace DropFormation.Manuscript.AppF.Lemma05StokesPerturbation

open ContinuousLinearMap Filter MeasureTheory Set
open scoped BigOperators ContDiff ENNReal InnerProductSpace Topology
open AppA.Lemma05ClosedPatchAlgebra AppA.Lemma05Statement AppB.Lemma01OrthogonalAction
  AppC.Prop01GraphBoundary AppC.Prop01GraphChange
open S07.Lemma02HolderBridge S07.Lemma02Statement
open Lemma05BoundaryJets Lemma05GraphPullbackJets Lemma05StokesAgreement Lemma05TubeAlgebra

noncomputable section

section HelperLemmas

private theorem wallParam_mem_liftedSurface {L : ℝ} {h : AddCircle L → ℝ}
    (hc : Continuous h) (hp : ∀ z, 0 < h z) (q : ℝ × ℝ) :
    wallParam (liftCircle L h) q.1 q.2 ∈ liftedSurface h := by
  change periodicProjection L (wallParam (liftCircle L h) q.1 q.2) ∈ surface h
  rw [surface_eq_radiusGraph hc hp]
  change ‖(periodicProjection L (wallParam (liftCircle L h) q.1 q.2)).1‖ = liftCircle L h q.2
  have hPos : 0 ≤ liftCircle L h q.2 := (hp _).le
  apply (sq_eq_sq₀ (norm_nonneg _) hPos).mp
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  change (liftCircle L h q.2 * Real.cos q.1) ^ 2 + (liftCircle L h q.2 * Real.sin q.1) ^ 2 =
    (liftCircle L h q.2) ^ 2
  linear_combination (liftCircle L h q.2) ^ 2 * Real.cos_sq_add_sin_sq q.1

private theorem eqOn_closure_of_continuousOn {E G : Type*} [TopologicalSpace E] [TopologicalSpace G]
    [T2Space G] {s : Set E} {f g : E → G} (hf : ContinuousOn f (closure s))
    (hg : ContinuousOn g (closure s)) (hEq : EqOn f g s) : EqOn f g (closure s) := by
  intro x hx
  have : (𝓝[s] x).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hx
  have h1 : Tendsto f (𝓝[s] x) (𝓝 (f x)) :=
    (hf x hx).mono_left (nhdsWithin_mono x subset_closure)
  have h2 : Tendsto g (𝓝[s] x) (𝓝 (g x)) :=
    (hg x hx).mono_left (nhdsWithin_mono x subset_closure)
  exact tendsto_nhds_unique h1 (h2.congr' (eventually_mem_nhdsWithin.mono fun _ hy => (hEq hy).symm))

private theorem mem_liftedClosedTube_of_mem_liftedSurface {L : ℝ} {h : AddCircle L → ℝ}
    {x : Cartesian} (hx : x ∈ liftedSurface h) : x ∈ liftedClosedTube h := by
  change periodicProjection L x ∈ closure (tube h)
  rw [closure_eq_self_union_frontier]
  exact Or.inr hx

private theorem mem_closure_tube_of_mem_surface {L : ℝ} {h : AddCircle L → ℝ}
    {r : PeriodicSpace L} (hr : r ∈ surface h) : r ∈ closure (tube h) := by
  rw [closure_eq_self_union_frontier]
  exact Or.inr hr

private theorem derivative_value_eq_fderivWithin_open {E G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {U : Set E} {f : E → G} {k : ℕ} (J : ClosedPatchJets U f (k + 1)) {x : E} (hx : x ∈ U) :
    J.derivative.value x = fderivWithin ℝ f U x := by
  have h0 := J.derivative.agree 0 (Nat.zero_le k) hx
  have h1 : J.derivative.value x = (continuousMultilinearCurryFin0 ℝ E (E →L[ℝ] G)) (J.derivative.jet 0 x) :=
    congrArg (J.derivative.jet 0 x) (Subsingleton.elim (Fin.elim0 : Fin 0 → E) 0)
  rw [h1, h0]
  rfl

private theorem closedTubeHolderData_with_eqOn {L : ℝ} {h : AddCircle L → ℝ} {k : ℕ} {ν : ℝ}
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {g : PeriodicSpace L → F}
    (hg : HasClosedTubeHolder L h k ν g) :
    ∃ J : ClosedPatchJets (liftedTube h) (liftField L g) k,
      EqOn J.value (liftField L g) (liftedClosedTube h) ∧
      HolderBudget J ν (closedTubeHolderNorm L h k ν g) := by
  obtain ⟨J, hVal, M, H, hBound⟩ := hg
  have hBud : HolderBudget J ν (closedTubeHolderNorm L h k ν g) := by
    rw [← closedTubeHolderNorm_eq_holderNorm J hVal]
    exact holderBudget_of_holderBound hBound
  exact ⟨J, hVal, hBud⟩

private theorem continuousOn_value {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {U : Set E} {f : E → F} {k : ℕ}
    (J : ClosedPatchJets U f k) : ContinuousOn J.value (closure U) := by
  have hEq : J.value = fun x => continuousMultilinearCurryFin0 ℝ E F (J.jet 0 x) :=
    funext fun x => congrArg (J.jet 0 x) (Subsingleton.elim (Fin.elim0 : Fin 0 → E) 0)
  rw [hEq]
  exact (continuousMultilinearCurryFin0 ℝ E F).continuous.comp_continuousOn
    (J.continuous 0 (Nat.zero_le k))

private theorem holderBudget_transfer {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {U : Set E} {f g : E → F} {k : ℕ}
    {J : ClosedPatchJets U f k} (hfg : EqOn f g U) {β B : ℝ} (hJ : HolderBudget J β B) :
    HolderBudget (J.transfer hfg) β B :=
  let ⟨M, H, hB, hSum⟩ := hJ
  ⟨M, H, ⟨hB.M_nonneg, hB.H_nonneg, hB.jet_le, hB.increment_le⟩, hSum⟩

private theorem holderBudget_derivative {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {U : Set E} {f : E → F} {k : ℕ}
    {J : ClosedPatchJets U f (k + 1)} {β B : ℝ} (hJ : HolderBudget J β B) :
    HolderBudget J.derivative β B := by
  obtain ⟨M, H, hB, hSum⟩ := hJ
  refine ⟨fun j => M (j + 1), H, hB.derivative, ?_⟩
  have hS : ∑ i ∈ Finset.range (k + 1), M (i + 1) ≤ ∑ i ∈ Finset.range (k + 1 + 1), M i := by
    conv_rhs => rw [Finset.sum_range_succ']
    linarith [hB.M_nonneg 0 (Nat.zero_le _)]
  linarith

private theorem closedPatchJets_const {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {U : Set E} (hU : IsOpen U) (c : F) (k : ℕ) (ν : ℝ) :
    ∃ J : ClosedPatchJets U (fun _ : E => c) k,
      (∀ x, J.value x = c) ∧ HolderBudget J ν ‖c‖ := by
  let J : ClosedPatchJets U (fun _ : E => c) k :=
    { isOpen := hU
      contDiffOn := contDiffOn_const
      jet := fun j _ =>
        match j with
        | 0 => (continuousMultilinearCurryFin0 ℝ E F).symm c
        | _ + 1 => 0
      agree := fun j _ x _ => by
        cases j with
        | zero =>
          ext v
          rw [iteratedFDerivWithin_zero_apply]
          change ((continuousMultilinearCurryFin0 ℝ E F).symm c) v = c
          rw [show v = 0 from Subsingleton.elim _ _]
          exact (continuousMultilinearCurryFin0 ℝ E F).apply_symm_apply c
        | succ j =>
          rw [iteratedFDerivWithin_const_of_ne (Nat.succ_ne_zero j) c]
          ext v; simp
      continuous := fun j _ => by cases j <;> exact continuousOn_const }
  have hVal : ∀ x, J.value x = c := fun x => by
    change ((continuousMultilinearCurryFin0 ℝ E F).symm c) Fin.elim0 = c
    rw [show (Fin.elim0 : Fin 0 → E) = 0 from Subsingleton.elim _ _]
    exact (continuousMultilinearCurryFin0 ℝ E F).apply_symm_apply c
  refine ⟨J, hVal, fun j => if j = 0 then ‖c‖ else 0, 0, ⟨?_, le_rfl, ?_, ?_⟩, ?_⟩
  · intro j _
    split_ifs <;> simp [norm_nonneg]
  · intro j _ x _
    cases j with
    | zero => simp [J]
    | succ j => simp [J]
  · intro x _ y _
    cases k with
    | zero => simp [J]
    | succ k => simp [J]
  · rw [Finset.sum_range_succ']
    simp

private theorem exists_closedPatchJetsCompCLM_bound {E F₁ F₂ : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
    [NormedAddCommGroup F₂] [NormedSpace ℝ F₂]
    {U : Set E} {f : E → F₁} {k : ℕ}
    (L : F₁ →L[ℝ] F₂) {C_L : ℝ} (hC_nn : 0 ≤ C_L) (hL_op : ∀ x, ‖L x‖ ≤ C_L * ‖x‖)
    {J : ClosedPatchJets U f k} {β B : ℝ} (hJ : HolderBudget J β B) :
    ∃ J' : ClosedPatchJets U (fun x => L (f x)) k, HolderBudget J' β (C_L * B) := by
  let J' := closedPatchJetsCompCLM L J
  obtain ⟨M, H, hBound, hSum⟩ := hJ
  refine ⟨J', fun j => C_L * M j, C_L * H, ⟨fun j hj => mul_nonneg hC_nn (hBound.M_nonneg j hj),
    mul_nonneg hC_nn hBound.H_nonneg, ?_, ?_⟩, ?_⟩
  · intro j hj x hx
    change ‖L.compContinuousMultilinearMap (J.jet j x)‖ ≤ C_L * M j
    refine ContinuousMultilinearMap.opNorm_le_bound (mul_nonneg hC_nn (hBound.M_nonneg j hj)) fun m => ?_
    calc ‖L (J.jet j x m)‖ ≤ C_L * ‖J.jet j x m‖ := hL_op _
      _ ≤ C_L * (‖J.jet j x‖ * ∏ i, ‖m i‖) := mul_le_mul_of_nonneg_left ((J.jet j x).le_opNorm m) hC_nn
      _ ≤ C_L * (M j * ∏ i, ‖m i‖) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hBound.jet_le j hj x hx)
            (Finset.prod_nonneg fun _ _ => norm_nonneg _)) hC_nn
      _ = (C_L * M j) * ∏ i, ‖m i‖ := by ring
  · intro x hx y hy hxy
    let compMap := ContinuousLinearMap.compContinuousMultilinearMapL ℝ (fun _ : Fin k => E) F₁ F₂ L
    change ‖compMap (J.jet k x) - compMap (J.jet k y)‖ ≤ (C_L * H) * dist x y ^ β
    rw [← compMap.map_sub]
    refine ContinuousMultilinearMap.opNorm_le_bound
      (mul_nonneg (mul_nonneg hC_nn hBound.H_nonneg) (Real.rpow_nonneg dist_nonneg _)) fun m => ?_
    change ‖L ((J.jet k x - J.jet k y) m)‖ ≤ _
    calc ‖L ((J.jet k x - J.jet k y) m)‖ ≤ C_L * ‖(J.jet k x - J.jet k y) m‖ := hL_op _
      _ ≤ C_L * (‖J.jet k x - J.jet k y‖ * ∏ i, ‖m i‖) :=
          mul_le_mul_of_nonneg_left ((J.jet k x - J.jet k y).le_opNorm m) hC_nn
      _ ≤ C_L * (H * dist x y ^ β * ∏ i, ‖m i‖) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hBound.increment_le x hx y hy hxy)
            (Finset.prod_nonneg fun _ _ => norm_nonneg _)) hC_nn
      _ = (C_L * H) * dist x y ^ β * ∏ i, ‖m i‖ := by ring
  · rw [← Finset.mul_sum, ← mul_add]
    exact mul_le_mul_of_nonneg_left hSum hC_nn

private theorem closedPatchJets_zero {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {U : Set E} (hU : IsOpen U) (k : ℕ) (ν : ℝ) :
    ∃ J : ClosedPatchJets U (fun _ : E => (0 : F)) k, HolderBudget J ν 0 := by
  obtain ⟨J, _, hB⟩ := closedPatchJets_const (E := E) (F := F) hU 0 k ν
  rw [norm_zero] at hB
  exact ⟨J, hB⟩

private theorem hasClosedTubeHolder_zero {L : ℝ} {h : AddCircle L → ℝ}
    (hc : Continuous h) (k : ℕ) (ν : ℝ) {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] :
    HasClosedTubeHolder L h k ν (0 : PeriodicSpace L → F) := by
  obtain ⟨J, hVal, M, H, hBd, _⟩ := closedPatchJets_const (E := Cartesian) (F := F) (isOpen_liftedTube hc) 0 k ν
  exact ⟨J, fun x _ => hVal x, M, H, hBd⟩

private theorem closedPatchJets_finset_sum {E F ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {U : Set E} (hU : IsOpen U) {k : ℕ} {ν : ℝ}
    (s : Finset ι) (f : ι → E → F) (B : ι → ℝ)
    (hJ : ∀ i ∈ s, ∃ J : ClosedPatchJets U (f i) k, HolderBudget J ν (B i)) :
    ∃ J : ClosedPatchJets U (fun x => ∑ i ∈ s, f i x) k,
      HolderBudget J ν (∑ i ∈ s, B i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    obtain ⟨J0, hJ0⟩ := closedPatchJets_zero (E := E) (F := F) hU k ν
    refine ⟨J0.transfer (fun _ _ => by simp), holderBudget_transfer _ hJ0⟩
  | @insert a s ha ih =>
    obtain ⟨Ja, hJa⟩ := hJ a (Finset.mem_insert_self a s)
    obtain ⟨Js, hJs⟩ := ih (fun i hi => hJ i (Finset.mem_insert_of_mem hi))
    have hEq : EqOn (fun x => f a x + ∑ i ∈ s, f i x)
        (fun x => ∑ i ∈ insert a s, f i x) U := fun x _ => by
      dsimp only
      rw [Finset.sum_insert ha]
    refine ⟨(addClosedPatchJets Ja Js).transfer hEq, ?_⟩
    rw [Finset.sum_insert ha]
    exact holderBudget_transfer hEq (holderBudget_addClosedPatchJets hJa hJs)

private theorem closedPatchJets_ofLe_tube {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {U : Set E} {K_q : ℝ}
    (hMVT : QuasiconvexMVT U K_q) {f : E → F} {k m : ℕ} (hm : m ≤ k)
    (J : ClosedPatchJets U f k) {ν B : ℝ} (hν₀ : 0 ≤ ν) (hν₁ : ν ≤ 1)
    (hB : HolderBudget J ν B) :
    HolderBudget (closedPatchJetsOfLe J hm) ν ((3 + K_q) * B) :=
  holderBudget_ofLe_mvt hMVT J hν₀ hν₁ hB hm

private theorem norm_strain_le (A : Cartesian →L[ℝ] Cartesian) : ‖strain A‖ ≤ 1 * ‖A‖ := by
  dsimp [strain]
  rw [one_mul, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  have hNorm : ‖A + ContinuousLinearMap.adjoint A‖ ≤ 2 * ‖A‖ := by
    calc ‖A + ContinuousLinearMap.adjoint A‖
        ≤ ‖A‖ + ‖ContinuousLinearMap.adjoint A‖ := norm_add_le _ _
      _ = 2 * ‖A‖ := by rw [LinearIsometryEquiv.norm_map]; ring
  linarith

private noncomputable def strainCLM :
    (Cartesian →L[ℝ] Cartesian) →L[ℝ] (Cartesian →L[ℝ] Cartesian) :=
  LinearMap.mkContinuous
    { toFun := strain
      map_add' := fun A B => by
        simp [strain, map_add, smul_add]; abel
      map_smul' := fun r A => by
        simp only [strain, smul_add, map_smul, RingHom.id_apply]
        rw [smul_comm (1 / 2 : ℝ) r, smul_comm (1 / 2 : ℝ) r] }
    1 norm_strain_le

private noncomputable def strainBil :
    (Cartesian →L[ℝ] Cartesian) →L[ℝ] Cartesian →L[ℝ] Cartesian :=
  (ContinuousLinearMap.apply ℝ Cartesian).flip.comp strainCLM

private theorem norm_strainBil_le (A : Cartesian →L[ℝ] Cartesian) (n : Cartesian) :
    ‖strainBil A n‖ ≤ 1 * ‖A‖ * ‖n‖ := by
  change ‖(strainCLM A) n‖ ≤ 1 * ‖A‖ * ‖n‖
  exact ((strainCLM A).le_opNorm n).trans (mul_le_mul_of_nonneg_right (norm_strain_le A) (norm_nonneg n))

private theorem norm_divergenceOf_le (A : Cartesian →L[ℝ] Cartesian) :
    ‖divergenceOf A‖ ≤ 3 * ‖A‖ := by
  dsimp [divergenceOf]
  calc ‖∑ i : Fin 3, (A (EuclideanSpace.single i 1)).ofLp i‖
      ≤ ∑ i : Fin 3, ‖(A (EuclideanSpace.single i 1)).ofLp i‖ := norm_sum_le _ _
    _ ≤ ∑ _i : Fin 3, ‖A‖ := Finset.sum_le_sum fun i _ => by
        have h1 : ‖(A (EuclideanSpace.single i 1)).ofLp i‖ ≤ ‖A (EuclideanSpace.single i 1)‖ :=
          PiLp.norm_apply_le _ i
        have h2 : ‖A (EuclideanSpace.single i 1)‖ ≤ ‖A‖ * ‖EuclideanSpace.single i (1 : ℝ)‖ :=
          A.le_opNorm _
        have h3 : ‖EuclideanSpace.single i (1 : ℝ)‖ ≤ 1 := by simp [PiLp.norm_single]
        exact h1.trans (h2.trans (mul_le_of_le_one_right (norm_nonneg A) h3))
    _ = 3 * ‖A‖ := by simp

private noncomputable def divCLM : (Cartesian →L[ℝ] Cartesian) →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := divergenceOf
      map_add' := fun A B => by
        simp only [divergenceOf, add_apply, PiLp.add_apply, Finset.sum_add_distrib]
      map_smul' := fun r A => by
        simp only [divergenceOf, smul_apply, PiLp.smul_apply, smul_eq_mul,
          Finset.mul_sum, RingHom.id_apply] }
    3 norm_divergenceOf_le

private theorem norm_divCLM_le : ‖divCLM‖ ≤ 3 :=
  ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun A => norm_divergenceOf_le A

private noncomputable def negDivCLM : (Cartesian →L[ℝ] Cartesian) →L[ℝ] ℝ := -divCLM

private theorem norm_negDivCLM_le : ‖negDivCLM‖ ≤ 3 :=
  ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun A => by
    change ‖-(divCLM A)‖ ≤ 3 * ‖A‖
    rw [norm_neg]
    exact norm_divergenceOf_le A

private noncomputable def toDualSymmCLM : StrongDual ℝ Cartesian →L[ℝ] Cartesian :=
  (InnerProductSpace.toDual ℝ Cartesian).symm.toLinearIsometry.toContinuousLinearMap

private theorem norm_toDualSymmCLM_le : ‖toDualSymmCLM‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun φ => by
    change ‖(InnerProductSpace.toDual ℝ Cartesian).symm φ‖ ≤ 1 * ‖φ‖
    rw [one_mul, LinearIsometryEquiv.norm_map]

private theorem wallHolderNorm_le_of_budget {L : ℝ} {h : AddCircle L → ℝ} {k : ℕ} {ν : ℝ}
    {b : PeriodicSpace L → Cartesian}
    (J : ClosedPatchJets (univ : Set (ℝ × ℝ)) (wallPullback L h b) k) {B : ℝ}
    (hB : HolderBudget J ν B) :
    wallHolderNorm L h k ν b ≤ B := by
  rw [← wallHolderNorm_eq_holderNorm J]
  obtain ⟨M, H, hBd, hSum⟩ := hB
  exact hBd.holderNorm_le.trans hSum

private theorem closedTubeHolderNorm_add_le {L : ℝ} {h : AddCircle L → ℝ} {k : ℕ} {ν : ℝ}
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {g₁ g₂ : PeriodicSpace L → F}
    (_hc : Continuous h) (_hp : ∀ z, 0 < h z)
    (h₁ : HasClosedTubeHolder L h k ν g₁) (h₂ : HasClosedTubeHolder L h k ν g₂) :
    HasClosedTubeHolder L h k ν (g₁ + g₂) ∧
      closedTubeHolderNorm L h k ν (g₁ + g₂) ≤
        closedTubeHolderNorm L h k ν g₁ + closedTubeHolderNorm L h k ν g₂ := by
  obtain ⟨J₁, hV₁, hB₁⟩ := closedTubeHolderData_with_eqOn h₁
  obtain ⟨J₂, hV₂, hB₂⟩ := closedTubeHolderData_with_eqOn h₂
  have hEq : EqOn (liftField L g₁ + liftField L g₂) (liftField L (g₁ + g₂)) (liftedTube h) :=
    fun _ _ => rfl
  let J := (addClosedPatchJets J₁ J₂).transfer hEq
  have hBud : HolderBudget J ν (closedTubeHolderNorm L h k ν g₁ + closedTubeHolderNorm L h k ν g₂) :=
    holderBudget_transfer hEq (holderBudget_addClosedPatchJets hB₁ hB₂)
  have hV : EqOn J.value (liftField L (g₁ + g₂)) (liftedClosedTube h) := fun x hx => by
    change J₁.value x + J₂.value x = liftField L g₁ x + liftField L g₂ x
    rw [hV₁ hx, hV₂ hx]
  obtain ⟨M, H, hBd, hSum⟩ := hBud
  refine ⟨⟨J, hV, M, H, hBd⟩, closedTubeHolderNorm_le_of_holderData J hV ⟨M, H, hBd, hSum⟩⟩

private theorem closedTubeHolderNorm_sub_triangle {L : ℝ} {h : AddCircle L → ℝ} {k : ℕ} {ν : ℝ}
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {g g₀ : PeriodicSpace L → F}
    (hc : Continuous h) (hp : ∀ z, 0 < h z)
    (hDiff : HasClosedTubeHolder L h k ν (g - g₀)) (h₀ : HasClosedTubeHolder L h k ν g₀) :
    closedTubeHolderNorm L h k ν g ≤
      closedTubeHolderNorm L h k ν (g - g₀) + closedTubeHolderNorm L h k ν g₀ := by
  have hEq : EqOn ((g - g₀) + g₀) g (closure (tube h)) := fun x _ => sub_add_cancel _ _
  have hSum := closedTubeHolderNorm_add_le hc hp hDiff h₀
  rw [(hasClosedTubeHolder_of_eqOn hc hp hEq).2] at hSum
  exact hSum.2

private theorem psiMap_add_e2z {L : ℝ} (h₀ h : AddCircle L → ℝ) (n : ℤ) (x : Cartesian) :
    psiMap h₀ h (x + e2z L n) = psiMap h₀ h x + e2z L n :=
  phiMap_add_e2z h h₀ n x

private theorem fderiv_psiMap_add_e2z {L : ℝ} {h₀ h : AddCircle L → ℝ}
    (hc₀ : ContDiff ℝ 1 (liftCircle L h₀)) (hc : ContDiff ℝ 1 (liftCircle L h))
    (hp : ∀ z, 0 < h z) (n : ℤ) (y : Cartesian) :
    fderiv ℝ (psiMap h₀ h) (y + e2z L n) = fderiv ℝ (psiMap h₀ h) y := by
  have hPsiDiff : ContDiff ℝ 1 (psiMap h₀ h) := contDiff_radialMap (hc₀.div hc fun z => (hp _).ne')
  have hDiff : DifferentiableAt ℝ (psiMap h₀ h) y :=
    (hPsiDiff.differentiable (by norm_num)) y
  have hDiffS : DifferentiableAt ℝ (psiMap h₀ h) (y + e2z L n) :=
    (hPsiDiff.differentiable (by norm_num)) (y + e2z L n)
  have hL : HasFDerivAt (fun z => psiMap h₀ h (z + e2z L n))
      (fderiv ℝ (psiMap h₀ h) (y + e2z L n)) y := by
    simpa [Function.comp_def] using hDiffS.hasFDerivAt.comp y ((hasFDerivAt_id y).add_const (e2z L n))
  have hR : HasFDerivAt (fun z => psiMap h₀ h z + e2z L n)
      (fderiv ℝ (psiMap h₀ h) y) y :=
    hDiff.hasFDerivAt.add_const (e2z L n)
  have hEq : (fun z => psiMap h₀ h (z + e2z L n)) = fun z => psiMap h₀ h z + e2z L n :=
    funext (psiMap_add_e2z h₀ h n)
  rw [← hEq] at hR
  exact hL.unique hR

private theorem fderiv2_psiMap_add_e2z {L : ℝ} {h₀ h : AddCircle L → ℝ}
    (hc₀ : ContDiff ℝ 2 (liftCircle L h₀)) (hc : ContDiff ℝ 2 (liftCircle L h))
    (hp : ∀ z, 0 < h z) (n : ℤ) (y : Cartesian) :
    fderiv ℝ (fun z => fderiv ℝ (psiMap h₀ h) z - ContinuousLinearMap.id ℝ Cartesian) (y + e2z L n) =
      fderiv ℝ (fun z => fderiv ℝ (psiMap h₀ h) z - ContinuousLinearMap.id ℝ Cartesian) y := by
  let g : Cartesian → (Cartesian →L[ℝ] Cartesian) :=
    fun z => fderiv ℝ (psiMap h₀ h) z - ContinuousLinearMap.id ℝ Cartesian
  have hEqFun : (fun z => g (z + e2z L n)) = g := funext fun z => by
    dsimp [g]
    rw [fderiv_psiMap_add_e2z (hc₀.of_le (by norm_num)) (hc.of_le (by norm_num)) hp n z]
  have hGdiff : ContDiff ℝ 1 g := by
    have hPsiDiff2 : ContDiff ℝ 2 (psiMap h₀ h) := contDiff_radialMap (hc₀.div hc fun z => (hp _).ne')
    exact (hPsiDiff2.fderiv_right (by norm_num)).sub contDiff_const
  have hDiff : DifferentiableAt ℝ g y := (hGdiff.differentiable (by norm_num)) y
  have hDiffS : DifferentiableAt ℝ g (y + e2z L n) := (hGdiff.differentiable (by norm_num)) (y + e2z L n)
  have hL : HasFDerivAt (fun z => g (z + e2z L n)) (fderiv ℝ g (y + e2z L n)) y := by
    simpa [Function.comp_def] using hDiffS.hasFDerivAt.comp y ((hasFDerivAt_id y).add_const (e2z L n))
  have hR : HasFDerivAt g (fderiv ℝ g y) y := hDiff.hasFDerivAt
  rw [hEqFun] at hL
  exact hL.unique hR

private theorem cellRep_rotation {L : ℝ} [Fact (0 < L)] (θ : ℝ) (q : PeriodicSpace L) :
    cellRep L (rotateTransverse θ q.1, q.2) = rotateCartesian θ (cellRep L q) := by
  ext i
  fin_cases i <;> rfl

private theorem cellRep_reflection {L : ℝ} [Fact (0 < L)] (q : PeriodicSpace L) :
    cellRep L (WithLp.toLp 2 ![q.1 0, -q.1 1], q.2) = reflection (cellRep L q) := by
  ext i
  fin_cases i <;> simp [cellRep, reflection_apply]

private theorem fderiv_liftField_isometry_closed {L : ℝ} [Fact (0 < L)]
    {h₀ : AddCircle L → ℝ} (hc₀ : Continuous h₀) (hp₀ : ∀ z, 0 < h₀ z)
    (A : Cartesian ≃ₗᵢ[ℝ] Cartesian) (B : Cartesian ≃ₗᵢ[ℝ] Cartesian)
    (hMapOpen : MapsTo A (liftedTube h₀) (liftedTube h₀))
    {v : Velocity L} {k : ℕ} (J_v : ClosedPatchJets (liftedTube h₀) (liftField L v) (k + 1))
    (hEquiv : ∀ y ∈ liftedTube h₀, liftField L v (A y) = B (liftField L v y))
    {x : Cartesian} (hx : x ∈ liftedClosedTube h₀) :
    J_v.derivative.value (A x) =
      B.toLinearIsometry.toContinuousLinearMap.comp
        ((J_v.derivative.value x).comp A.symm.toLinearIsometry.toContinuousLinearMap) := by
  let lhs : Cartesian → (Cartesian →L[ℝ] Cartesian) := fun y => J_v.derivative.value (A y)
  let rhs : Cartesian → (Cartesian →L[ℝ] Cartesian) := fun y =>
    B.toLinearIsometry.toContinuousLinearMap.comp
      ((J_v.derivative.value y).comp A.symm.toLinearIsometry.toContinuousLinearMap)
  have hContL : ContinuousOn lhs (closure (liftedTube h₀)) := by
    have hMapCl : MapsTo A (closure (liftedTube h₀)) (closure (liftedTube h₀)) :=
      fun y hy => closure_mono hMapOpen.image_subset (A.continuous.continuousOn.image_closure
        (mem_image_of_mem _ hy))
    exact (continuousOn_value J_v.derivative).comp A.continuous.continuousOn hMapCl
  have hContR : ContinuousOn rhs (closure (liftedTube h₀)) := by
    let postComp : (Cartesian →L[ℝ] Cartesian) →L[ℝ] (Cartesian →L[ℝ] Cartesian) :=
      ContinuousLinearMap.compL ℝ Cartesian Cartesian Cartesian B.toLinearIsometry.toContinuousLinearMap
    let preComp : (Cartesian →L[ℝ] Cartesian) →L[ℝ] (Cartesian →L[ℝ] Cartesian) :=
      (ContinuousLinearMap.compL ℝ Cartesian Cartesian Cartesian).flip
        A.symm.toLinearIsometry.toContinuousLinearMap
    exact (postComp.comp preComp).continuous.comp_continuousOn (continuousOn_value J_v.derivative)
  have hOpenEq : EqOn lhs rhs (liftedTube h₀) := fun y hy => by
    have hD := fderivWithin_comp_isometry A B (isOpen_liftedTube hc₀).uniqueDiffOn hMapOpen
      (J_v.contDiffOn.of_le (by exact_mod_cast Nat.le_add_left 1 k)) hEquiv hy
    have h1 : fderivWithin ℝ (liftField L v) (liftedTube h₀) (A y) = lhs y :=
      (derivative_value_eq_fderivWithin_open J_v (hMapOpen hy)).symm
    have h2 : fderivWithin ℝ (liftField L v) (liftedTube h₀) y = J_v.derivative.value y :=
      (derivative_value_eq_fderivWithin_open J_v hy).symm
    change lhs y = rhs y
    dsimp only [rhs]
    rw [← h1, ← h2]
    exact hD
  have hxCl : x ∈ closure (liftedTube h₀) := (liftedClosedTube_eq_closure hc₀ hp₀).symm ▸ hx
  exact eqOn_closure_of_continuousOn hContL hContR hOpenEq hxCl

private theorem volume_fundamentalTube_lt_top {L : ℝ} (_hL : 0 < L) {h : AddCircle L → ℝ}
    {R : ℝ} (_hR_nn : 0 ≤ R) (hMax : ∀ z, liftCircle L h z ≤ R) :
    volume (fundamentalTube h) < ⊤ := by
  let equiv := (WithLp.equiv 2 (Fin 3 → ℝ))
  have hPres : MeasurePreserving equiv (volume : Measure Cartesian) (volume : Measure (Fin 3 → ℝ)) :=
    PiLp.volume_preserving_ofLp (Fin 3)
  let bigBox : Set (Fin 3 → ℝ) :=
    Set.pi univ fun i => match i with
      | 0 => Icc (-R) R
      | 1 => Icc (-R) R
      | 2 => Icc 0 L
  have hSubBig : fundamentalTube h ⊆ equiv ⁻¹' bigBox := by
    intro x hx
    simp only [mem_preimage, bigBox, Set.mem_pi]
    have hNorm : ‖(WithLp.toLp 2 ![x 0, x 1] : Transverse)‖ ≤ R :=
      (hx.1 : ‖(periodicProjection L x).1‖ < h (x 2 : AddCircle L)).le.trans (hMax (x 2))
    intro i _
    fin_cases i
    · change x 0 ∈ Icc (-R) R
      have h0 := (PiLp.norm_apply_le (WithLp.toLp 2 ![x 0, x 1] : Transverse) 0).trans hNorm
      exact abs_le.mp (by simpa [Real.norm_eq_abs] using h0)
    · change x 1 ∈ Icc (-R) R
      have h1 := (PiLp.norm_apply_le (WithLp.toLp 2 ![x 0, x 1] : Transverse) 1).trans hNorm
      exact abs_le.mp (by simpa [Real.norm_eq_abs] using h1)
    · change x 2 ∈ Icc 0 L
      exact Ico_subset_Icc_self hx.2
  have hMeasBig : MeasurableSet bigBox :=
    MeasurableSet.univ_pi fun i => by fin_cases i <;> exact measurableSet_Icc
  have hBigFin : volume bigBox < ⊤ := by
    rw [volume_pi, Measure.pi_pi, lt_top_iff_ne_top]
    exact ENNReal.prod_ne_top fun i _ => by fin_cases i <;> simp [Real.volume_Icc]
  have hPreFin : volume (equiv ⁻¹' bigBox) < ⊤ := by
    rw [hPres.measure_preimage hMeasBig.nullMeasurableSet]
    exact hBigFin
  exact lt_of_le_of_lt (measure_mono hSubBig) hPreFin

end HelperLemmas

section PullbackAndSymmetry

/-- Every solution of `ClassicalStokes 1 1 h u p` on `HolderProfile L (m + 3) ν`
satisfies `HasClosedTubeHolder (m + 2) u`, `HasClosedTubeHolder (m + 1) p`, and
full horizontal `O(2)` symmetry on `closure (tube h)`. -/
theorem classicalStokes_regularity_and_o2 (hS07 : S07.Lemma02Statement.statement)
    {L : ℝ} [Fact (0 < L)] {m : ℕ} {ν : ℝ} (hν₀ : 0 < ν) (hν₁ : ν < 1)
    (h : HolderProfile L (m + 3) ν) (hp : ∀ z, 0 < h z)
    {u : Velocity L} {p : Pressure L} (hSt : ClassicalStokes 1 1 h.val u p) :
    HasClosedTubeHolder L h.val (m + 2) ν u ∧
      HasClosedTubeHolder L h.val (m + 1) ν p ∧
      VelocityO2EquivariantOn (closure (tube h.val)) u ∧
      ScalarO2InvariantOn (closure (tube h.val)) p := by
  have hc : Continuous h.val := continuous_coinduced_dom.mpr h.property.1.continuous
  have hh2 : ContDiff ℝ 2 (liftCircle L h.val) :=
    h.property.1.of_le (by exact_mod_cast (show 2 ≤ m + 3 by omega))
  obtain ⟨C, U, P, Λ, _hC, hSol, _, _⟩ := hS07 L 1 zero_lt_one m ν hν₀ hν₁ h hp
  have hf0 : HasClosedTubeHolder L h.val m ν (0 : Velocity L) :=
    hasClosedTubeHolder_zero hc m ν
  have hf0Eq : VelocityO2EquivariantOn (closure (tube h.val)) (0 : Velocity L) := by
    intro q _
    refine ⟨fun θ => ?_, ?_⟩ <;> ext i <;> fin_cases i <;> simp [rotateCartesian]
  have hd0 : HasClosedTubeHolder L h.val (m + 1) ν (0 : Pressure L) :=
    hasClosedTubeHolder_zero hc (m + 1) ν
  have hd0Inv : ScalarO2InvariantOn (closure (tube h.val)) (0 : Pressure L) := fun _ _ =>
    ⟨fun _ => rfl, rfl⟩
  have hbCap : HasWallHolder L h.val (m + 1) ν (capillaryLoad 1 h.val) :=
    hasWallHolder_capillaryLoad 1 hν₀.le hν₁.le h hp
  have hbEquiv : VelocityO2EquivariantOn (surface h.val) (capillaryLoad 1 h.val) :=
    velocityO2EquivariantOn_capillaryLoad 1 h.val
  let uTilde := U 0 0 (capillaryLoad 1 h.val) 0
  let pTilde := P 0 0 (capillaryLoad 1 h.val) 0
  let ℓ := Λ 0 0 (capillaryLoad 1 h.val) 0
  obtain ⟨huTilde, hpTilde, hAug, _, _⟩ :=
    hSol 0 0 (capillaryLoad 1 h.val) 0 hf0 hf0Eq hd0 hd0Inv hbCap hbEquiv
  have hEll : ℓ = 0 := augmentedStokes_capillary_ell_zero hh2 hp hAug
  have hStTilde : ClassicalStokes 1 1 h.val uTilde pTilde :=
    { velocityInterior := hAug.velocityInterior
      velocityClosure := hAug.velocityClosure
      pressureInterior := hAug.pressureInterior
      pressureClosure := hAug.pressureClosure
      axisymmetric := axisymmetricOn_of_velocityO2EquivariantOn hAug.velocityEquivariant
      swirlFree := swirlFreeOn_of_velocityO2EquivariantOn hAug.velocityEquivariant
      momentum := fun x hx => by
        have hM := hAug.momentum x hx
        rw [show Λ 0 0 (capillaryLoad 1 h.val) 0 = 0 from hEll, zero_smul, add_zero] at hM
        simpa [liftField] using hM
      incompressible := fun x hx => by
        simpa [liftField] using hAug.incompressible x hx
      traction := fun x hx => by
        have hT := hAug.traction x hx
        rw [liftField_capillaryLoad] at hT
        exact hT
      axialNormalization := hAug.axialIntegral }
  have hSame : SameStokesFields h.val u uTilde p pTilde :=
    S07.Lemma02.classicalAgreement_of_inputs L 1 1 zero_lt_one zero_lt_one m ν hν₀ hν₁ h hp
      uTilde u pTilde p huTilde hpTilde hStTilde hSt
  have hRotMem : ∀ {q : PeriodicSpace L} (θ : ℝ),
      q ∈ closure (tube h.val) → (rotateTransverse θ q.1, q.2) ∈ closure (tube h.val) := by
    intro q θ hq
    have hx : cellRep L q ∈ liftedClosedTube h.val := by
      change periodicProjection L (cellRep L q) ∈ closure (tube h.val)
      rw [periodicProjection_cellRep]
      exact hq
    have hxR : rotation (θ : Real.Angle) (cellRep L q) ∈ liftedClosedTube h.val :=
      (mem_liftedClosedTube_rotation hc hp (θ : Real.Angle)).mpr hx
    have hProj : periodicProjection L (rotation (θ : Real.Angle) (cellRep L q)) =
        (rotateTransverse θ q.1, q.2) := by
      rw [rotation_real, ← cellRep_rotation, periodicProjection_cellRep]
    rw [← hProj]
    exact hxR
  have hReflMem : ∀ {q : PeriodicSpace L},
      q ∈ closure (tube h.val) → (WithLp.toLp 2 ![q.1 0, -q.1 1], q.2) ∈ closure (tube h.val) := by
    intro q hq
    have hx : cellRep L q ∈ liftedClosedTube h.val := by
      change periodicProjection L (cellRep L q) ∈ closure (tube h.val)
      rw [periodicProjection_cellRep]
      exact hq
    have hxR : reflection (cellRep L q) ∈ liftedClosedTube h.val :=
      (mem_liftedClosedTube_reflection hc hp).mpr hx
    have hProj : periodicProjection L (reflection (cellRep L q)) =
        (WithLp.toLp 2 ![q.1 0, -q.1 1], q.2) := by
      rw [← cellRep_reflection, periodicProjection_cellRep]
    rw [← hProj]
    exact hxR
  refine ⟨((hasClosedTubeHolder_of_eqOn hc hp hSame.1).1).mpr huTilde,
    ((hasClosedTubeHolder_of_eqOn hc hp hSame.2).1).mpr hpTilde, ?_, ?_⟩
  · intro q hq
    refine ⟨fun θ => ?_, ?_⟩
    · calc u (rotateTransverse θ q.1, q.2)
          = uTilde (rotateTransverse θ q.1, q.2) := hSame.1 (hRotMem θ hq)
        _ = rotateCartesian θ (uTilde q) := (hAug.velocityEquivariant q hq).1 θ
        _ = rotateCartesian θ (u q) := congrArg (rotateCartesian θ) (hSame.1 hq).symm
    · calc u (WithLp.toLp 2 ![q.1 0, -q.1 1], q.2)
          = uTilde (WithLp.toLp 2 ![q.1 0, -q.1 1], q.2) := hSame.1 (hReflMem hq)
        _ = WithLp.toLp 2 ![(uTilde q).ofLp 0, -(uTilde q).ofLp 1, (uTilde q).ofLp 2] :=
            (hAug.velocityEquivariant q hq).2
        _ = WithLp.toLp 2 ![(u q).ofLp 0, -(u q).ofLp 1, (u q).ofLp 2] := by
            rw [hSame.1 hq]
  · intro q hq
    refine ⟨fun θ => ?_, ?_⟩
    · calc p (rotateTransverse θ q.1, q.2)
          = pTilde (rotateTransverse θ q.1, q.2) := hSame.2 (hRotMem θ hq)
        _ = pTilde q := (hAug.pressureInvariant q hq).1 θ
        _ = p q := (hSame.2 hq).symm
    · calc p (WithLp.toLp 2 ![q.1 0, -q.1 1], q.2)
          = pTilde (WithLp.toLp 2 ![q.1 0, -q.1 1], q.2) := hSame.2 (hReflMem hq)
        _ = pTilde q := (hAug.pressureInvariant q hq).2
        _ = p q := (hSame.2 hq).symm

private theorem pullback_fderiv_closed {L : ℝ} [Fact (0 < L)]
    {h₀ h : AddCircle L → ℝ} (hc₀ : Continuous h₀) (hp₀ : ∀ z, 0 < h₀ z)
    (hc : Continuous h) (hp : ∀ z, 0 < h z)
    (hh₀ : ContDiff ℝ 1 (liftCircle L h₀)) (hh : ContDiff ℝ 1 (liftCircle L h))
    {u : Velocity L} {k m : ℕ}
    (J_u : ClosedPatchJets (liftedTube h) (liftField L u) (k + 1))
    (hJu_val : EqOn J_u.value (liftField L u) (liftedClosedTube h))
    (J_v : ClosedPatchJets (liftedTube h₀) (liftField L fun q => u (fiberMap h₀ h q)) (m + 1))
    {x : Cartesian} (hx : x ∈ liftedClosedTube h₀) :
    fderivWithin ℝ (liftField L u) (liftedClosedTube h) (phiMap h₀ h x) =
      (J_v.derivative.value x).comp (fderiv ℝ (psiMap h₀ h) (phiMap h₀ h x)) := by
  let v : Velocity L := fun q => u (fiberMap h₀ h q)
  have hy : phiMap h₀ h x ∈ liftedClosedTube h := mapsTo_phiMap_liftedClosedTube hc₀ hp₀ hc hp hx
  rw [fderivWithin_liftedClosedTube_eq_derivative_value hc hh hp J_u hJu_val hy]
  let lhs : Cartesian → (Cartesian →L[ℝ] Cartesian) := fun y => J_u.derivative.value (phiMap h₀ h y)
  let rhs : Cartesian → (Cartesian →L[ℝ] Cartesian) := fun y =>
    (J_v.derivative.value y).comp (fderiv ℝ (psiMap h₀ h) (phiMap h₀ h y))
  have hPhiCont : Continuous (phiMap h₀ h) := (contDiff_radialMap (hh.div hh₀ fun z => (hp₀ _).ne')).continuous
  have hContL : ContinuousOn lhs (closure (liftedTube h₀)) := by
    have hMaps : MapsTo (phiMap h₀ h) (closure (liftedTube h₀)) (closure (liftedTube h)) := fun y hy' => by
      have hy0 : y ∈ liftedClosedTube h₀ := (liftedClosedTube_eq_closure hc₀ hp₀).symm ▸ hy'
      exact (liftedClosedTube_eq_closure hc hp).symm ▸ mapsTo_phiMap_liftedClosedTube hc₀ hp₀ hc hp hy0
    exact (continuousOn_value J_u.derivative).comp hPhiCont.continuousOn hMaps
  have hContR : ContinuousOn rhs (closure (liftedTube h₀)) := by
    have hContF : Continuous (fun y => fderiv ℝ (psiMap h₀ h) (phiMap h₀ h y)) :=
      ((contDiff_radialMap (hh₀.div hh fun z => (hp _).ne')).continuous_fderiv one_ne_zero).comp hPhiCont
    let compBil := ContinuousLinearMap.compL ℝ Cartesian Cartesian Cartesian
    exact compBil.continuous₂.comp_continuousOn ((continuousOn_value J_v.derivative).prodMk hContF.continuousOn)
  have hOpenEq : EqOn lhs rhs (liftedTube h₀) := fun y hy' => by
    have hOpenU : J_u.derivative.value (phiMap h₀ h y) =
        fderiv ℝ (liftField L u) (phiMap h₀ h y) := by
      rw [derivative_value_eq_fderivWithin_open J_u (mapsTo_phiMap_liftedTube hp₀ hp hy'),
        fderivWithin_of_isOpen (isOpen_liftedTube hc) (mapsTo_phiMap_liftedTube hp₀ hp hy')]
    have hOpenV : J_v.derivative.value y = fderiv ℝ (liftField L v) y := by
      rw [derivative_value_eq_fderivWithin_open J_v hy', fderivWithin_of_isOpen (isOpen_liftedTube hc₀) hy']
    dsimp [lhs, rhs]
    rw [hOpenU, hOpenV]
    exact fderiv_comp_psiMap_at_phiMap hc₀ hp₀ hc hp hh₀ hh (J_u.contDiffOn.of_le (by norm_num)) hy'
  have hxCl : x ∈ closure (liftedTube h₀) := (liftedClosedTube_eq_closure hc₀ hp₀).symm ▸ hx
  exact eqOn_closure_of_continuousOn hContL hContR hOpenEq hxCl

end PullbackAndSymmetry

section ResidualEstimates

private theorem div_residual_core {ν C_mvt : ℝ}
    {U : Set Cartesian} (hν₀ : 0 ≤ ν) (hν₁ : ν ≤ 1) (h_mvt_nn : 0 ≤ C_mvt)
    (hMVT : QuasiconvexMVT U C_mvt) :
    ∃ C_div ≥ 0, ∀ {Bv B_E : ℝ} (_hBv_nn : 0 ≤ Bv) (_hBE_nn : 0 ≤ B_E)
      {d_u E : Cartesian → (Cartesian →L[ℝ] Cartesian)}
      (J_vd : ClosedPatchJets U d_u 8) (J_E_8 : ClosedPatchJets U E 8),
      HolderBudget J_vd ν Bv → HolderBudget J_E_8 ν B_E →
      ∃ J_d : ClosedPatchJets U (fun x => -divergenceOf ((d_u x).comp (E x))) 8,
        HolderBudget J_d ν (C_div * B_E * Bv) := by
  obtain ⟨C_bil8, hCbil8, hBil8⟩ := exists_closedPatchJets_bilinear_mvt (E := Cartesian) h_mvt_nn 8
  refine ⟨3 * C_bil8, by positivity, fun {Bv B_E} hBv_nn hBE_nn {d_u E} J_vd J_E_8 hJvd hJE => ?_⟩
  let compBil := ContinuousLinearMap.compL ℝ Cartesian Cartesian Cartesian
  have hCompNorm : ∀ (A B : Cartesian →L[ℝ] Cartesian), ‖compBil A B‖ ≤ 1 * ‖A‖ * ‖B‖ := fun A B => by
    change ‖A.comp B‖ ≤ 1 * ‖A‖ * ‖B‖
    rw [one_mul]
    exact opNorm_comp_le A B
  obtain ⟨J_comp, hJcomp⟩ := hBil8 compBil 1 zero_le_one hCompNorm hMVT J_vd J_E_8 hν₀ hν₁ hJvd hJE
  let J_d_raw := closedPatchJetsCompCLM negDivCLM J_comp
  have hEq : EqOn (fun x => negDivCLM (compBil (d_u x) (E x)))
      (fun x => -divergenceOf ((d_u x).comp (E x))) U := fun _ _ => rfl
  refine ⟨J_d_raw.transfer hEq, holderBudget_transfer hEq ?_⟩
  refine holderBudget_mono (holderBudget_closedPatchJetsCompCLM negDivCLM hJcomp) ?_
  have h1 : ‖negDivCLM‖ * (C_bil8 * 1 * Bv * B_E) ≤ 3 * (C_bil8 * 1 * Bv * B_E) :=
    mul_le_mul_of_nonneg_right norm_negDivCLM_le (by positivity)
  exact h1.trans_eq (by ring)

private theorem div_residual_jets {L ν h_max₀ C_mvt C_pert : ℝ} [Fact (0 < L)]
    (hν₀ : 0 ≤ ν) (hν₁ : ν ≤ 1) (h_mvt_nn : 0 ≤ C_mvt) (h_pert_nn : 0 ≤ C_pert)
    (h₀ : HolderProfile L 10 ν) (hp₀ : ∀ z, 0 < h₀ z)
    (hMax₀ : ∀ z : ℝ, liftCircle L h₀.val z ≤ h_max₀)
    (hMVT₀ : QuasiconvexMVT (liftedTube h₀.val) C_mvt) :
    ∃ C_d ≥ 0, ∀ (h : HolderProfile L 10 ν), (∀ z, 0 < h z) →
      ∀ (J_E : ClosedPatchJets (openStrip (h_max₀ + 1))
          (fun x => fderiv ℝ (psiMap h₀.val h.val) (phiMap h₀.val h.val x) -
            ContinuousLinearMap.id ℝ Cartesian) 9),
        HolderBudget J_E ν (C_pert * ‖h - h₀‖) →
        ∀ {u : Velocity L},
          ContDiffOn ℝ 1 (liftField L u) (liftedTube h.val) →
          (∀ y ∈ liftedTube h.val,
            divergenceOf (fderivWithin ℝ (liftField L u) (liftedTube h.val) y) = 0) →
          VelocityO2EquivariantOn (closure (tube h₀.val))
            (fun q => u (fiberMap h₀.val h.val q)) →
          HasClosedTubeHolder L h₀.val 9 ν (fun q => u (fiberMap h₀.val h.val q)) →
      ∃ d : Pressure L,
        HasClosedTubeHolder L h₀.val 8 ν d ∧
        ScalarO2InvariantOn (closure (tube h₀.val)) d ∧
        closedTubeHolderNorm L h₀.val 8 ν d ≤
          C_d * ‖h - h₀‖ * closedTubeHolderNorm L h₀.val 9 ν (fun q => u (fiberMap h₀.val h.val q)) ∧
        (∀ x ∈ liftedTube h₀.val,
          divergenceOf (fderivWithin ℝ (liftField L fun q => u (fiberMap h₀.val h.val q))
            (liftedTube h₀.val) x) = liftField L d x) := by
  have hc₀ : Continuous h₀.val := continuous_coinduced_dom.mpr h₀.property.1.continuous
  obtain ⟨C_div, hCdiv_nn, hCore⟩ := div_residual_core hν₀ hν₁ h_mvt_nn hMVT₀
  let C_d : ℝ := C_div * ((3 + C_mvt) * C_pert)
  refine ⟨C_d, by positivity, ?_⟩
  intro h hp J_E hJE_bud u hu_cont hu_incomp hv_equiv hv_9
  have hc : Continuous h.val := continuous_coinduced_dom.mpr h.property.1.continuous
  let v : Velocity L := fun q => u (fiberMap h₀.val h.val q)
  obtain ⟨J_v, _, hJv_bud⟩ := closedTubeHolderData_with_eqOn hv_9
  let Bv := closedTubeHolderNorm L h₀.val 9 ν v
  have hBv_nn : 0 ≤ Bv := closedTubeHolderNorm_nonneg v
  let B : Cartesian → (Cartesian →L[ℝ] Cartesian) :=
    fun x => fderiv ℝ (psiMap h₀.val h.val) (phiMap h₀.val h.val x)
  let E : Cartesian → (Cartesian →L[ℝ] Cartesian) :=
    fun x => B x - ContinuousLinearMap.id ℝ Cartesian
  obtain ⟨J_E_tube, _, hJE_tube_bud⟩ :=
    closedPatchJets_mono_openStrip hc₀ hp₀ (fun z => lt_of_le_of_lt (hMax₀ z) (lt_add_one _)) J_E hJE_bud
  let J_E_8 := closedPatchJetsOfLe J_E_tube (by omega : 8 ≤ 9)
  have hJE_8_bud : HolderBudget J_E_8 ν ((3 + C_mvt) * (C_pert * ‖h - h₀‖)) :=
    closedPatchJets_ofLe_tube hMVT₀ (by omega : 8 ≤ 9) J_E_tube hν₀ hν₁ hJE_tube_bud
  have hDv_bud : HolderBudget J_v.derivative ν Bv := holderBudget_derivative hJv_bud
  obtain ⟨J_d_raw0, hJd_raw0_bud⟩ := hCore hBv_nn (by positivity) J_v.derivative J_E_8 hDv_bud hJE_8_bud
  have hJd_raw0 : HolderBudget J_d_raw0 ν (C_d * ‖h - h₀‖ * Bv) :=
    holderBudget_mono hJd_raw0_bud (le_of_eq (by dsimp [C_d]; ring))
  let d_raw : Cartesian → ℝ := fun x => -divergenceOf ((J_v.derivative.value x).comp (E x))
  have hContE : Continuous E :=
    (((contDiff_radialMap (h₀.property.1.div h.property.1 fun z => (hp _).ne')).continuous_fderiv
      (by norm_num)).comp
      (contDiff_radialMap (h.property.1.div h₀.property.1 fun z => (hp₀ _).ne')).continuous).sub
      continuous_const
  have hContDraw : ContinuousOn d_raw (closure (liftedTube h₀.val)) :=
    (divCLM.continuous.comp_continuousOn
      ((continuousOn_value J_v.derivative).clm_comp hContE.continuousOn)).neg
  have hValRaw : EqOn J_d_raw0.value d_raw (closure (liftedTube h₀.val)) :=
    eqOn_closure_of_continuousOn (continuousOn_value J_d_raw0) hContDraw fun x hx => by
      rw [J_d_raw0.value_eq hx, ← derivative_value_eq_fderivWithin_open J_v hx]
  have hPerDraw : ∀ x ∈ liftedClosedTube h₀.val, ∀ n : ℤ, d_raw (x + e2z L n) = d_raw x := by
    intro x hx n
    dsimp [d_raw, E, B]
    rw [derivative_value_liftField_add_e2z hc₀ hp₀ J_v hx n, phiMap_add_e2z,
      fderiv_psiMap_add_e2z (h₀.property.1.of_le (by norm_num)) (h.property.1.of_le (by norm_num)) hp n]
  let d : Pressure L := perField L d_raw
  have hLiftD : EqOn (liftField L d) d_raw (liftedClosedTube h₀.val) :=
    liftField_perField_eqOn hPerDraw
  have hOpenD : EqOn (fun x => -divergenceOf ((fderivWithin ℝ (liftField L (fun q => u (fiberMap h₀.val h.val q))) (liftedTube h₀.val) x).comp (E x)))
      (liftField L d) (liftedTube h₀.val) := fun x hx => by
    have hxCl : x ∈ liftedClosedTube h₀.val :=
      (liftedClosedTube_eq_closure hc₀ hp₀).symm ▸ subset_closure hx
    have hEqV : fderivWithin ℝ (liftField L (fun q => u (fiberMap h₀.val h.val q))) (liftedTube h₀.val) x =
        J_v.derivative.value x :=
      (derivative_value_eq_fderivWithin_open J_v hx).symm
    change -divergenceOf ((fderivWithin ℝ (liftField L (fun q => u (fiberMap h₀.val h.val q)))
      (liftedTube h₀.val) x).comp (E x)) = liftField L d x
    rw [hEqV]
    exact (hLiftD hxCl).symm
  let J_d := J_d_raw0.transfer hOpenD
  have hJd_val : EqOn J_d.value (liftField L d) (liftedClosedTube h₀.val) := fun x hx => by
    have hxCl : x ∈ closure (liftedTube h₀.val) := (liftedClosedTube_eq_closure hc₀ hp₀).symm ▸ hx
    exact (hValRaw hxCl).trans (hLiftD hx).symm
  have hJd_bud : HolderBudget J_d ν (C_d * ‖h - h₀‖ * Bv) := holderBudget_transfer hOpenD hJd_raw0
  obtain ⟨Md, Hd, hBd, hSumd⟩ := hJd_bud
  have hd_holder : HasClosedTubeHolder L h₀.val 8 ν d := ⟨J_d, hJd_val, Md, Hd, hBd⟩
  have hIncompEq : ∀ x ∈ liftedTube h₀.val,
      divergenceOf (fderivWithin ℝ (liftField L v) (liftedTube h₀.val) x) = liftField L d x := by
    intro x hx
    have hxCl : x ∈ liftedClosedTube h₀.val :=
      (liftedClosedTube_eq_closure hc₀ hp₀).symm ▸ subset_closure hx
    have hDvOpen : fderivWithin ℝ (liftField L v) (liftedTube h₀.val) x = J_v.derivative.value x :=
      (derivative_value_eq_fderivWithin_open J_v hx).symm
    have hUinc := hu_incomp (phiMap h₀.val h.val x) (mapsTo_phiMap_liftedTube hp₀ hp hx)
    rw [fderivWithin_of_isOpen (isOpen_liftedTube hc) (mapsTo_phiMap_liftedTube hp₀ hp hx),
      fderiv_comp_psiMap_at_phiMap hc₀ hp₀ hc hp (h₀.property.1.of_le (by norm_num))
        (h.property.1.of_le (by norm_num)) hu_cont hx,
      (fderivWithin_of_isOpen (isOpen_liftedTube hc₀) hx).symm] at hUinc
    have hCompSplit : (fderivWithin ℝ (liftField L v) (liftedTube h₀.val) x).comp (B x) =
        fderivWithin ℝ (liftField L v) (liftedTube h₀.val) x +
          (J_v.derivative.value x).comp (E x) := by
      ext w
      dsimp [E, B]
      rw [← hDvOpen]
      simp [sub_eq_add_neg]
    have hAdd : divergenceOf (fderivWithin ℝ (liftField L v) (liftedTube h₀.val) x +
          (J_v.derivative.value x).comp (E x)) =
        divergenceOf (fderivWithin ℝ (liftField L v) (liftedTube h₀.val) x) +
          divergenceOf ((J_v.derivative.value x).comp (E x)) :=
      map_add divCLM _ _
    rw [hCompSplit, hAdd] at hUinc
    have hEqNeg : divergenceOf (fderivWithin ℝ (liftField L v) (liftedTube h₀.val) x) = d_raw x := by
      dsimp [d_raw]; linarith
    exact hEqNeg.trans (hLiftD hxCl).symm
  have hd_inv : ScalarO2InvariantOn (closure (tube h₀.val)) d := by
    have hContLD : ContinuousOn (liftField L d) (closure (liftedTube h₀.val)) :=
      (continuousOn_value J_d).congr fun x hx =>
        (hJd_val ((liftedClosedTube_eq_closure hc₀ hp₀).symm ▸ hx)).symm
    have hRotEq : ∀ (θ : ℝ), EqOn (fun x => liftField L d (rotation (θ : Real.Angle) x))
        (liftField L d) (closure (liftedTube h₀.val)) := by
      intro θ
      refine eqOn_closure_of_continuousOn ?_ hContLD fun x hx => ?_
      · have hMaps : MapsTo (rotation (θ : Real.Angle)) (closure (liftedTube h₀.val))
            (closure (liftedTube h₀.val)) := fun y hy => by
          have hy' : y ∈ liftedClosedTube h₀.val := (liftedClosedTube_eq_closure hc₀ hp₀).symm ▸ hy
          exact (liftedClosedTube_eq_closure hc₀ hp₀).symm ▸
            (mem_liftedClosedTube_rotation hc₀ hp₀ (θ : Real.Angle)).mpr hy'
        exact hContLD.comp (rotation (θ : Real.Angle)).continuous.continuousOn hMaps
      · have hxRot : rotation (θ : Real.Angle) x ∈ liftedTube h₀.val :=
          (mem_liftedTube_rotation hp₀ (θ : Real.Angle)).mpr hx
        rw [← hIncompEq _ hxRot, ← hIncompEq _ hx]
        have hEquivV : ∀ y ∈ liftedTube h₀.val,
            liftField L v (rotation (θ : Real.Angle) y) = rotation (θ : Real.Angle) (liftField L v y) := by
          intro y hy
          have hyCl : periodicProjection L y ∈ closure (tube h₀.val) :=
            subset_closure hy
          have hE := (hv_equiv (periodicProjection L y) hyCl).1 θ
          rw [rotation_real]
          have hP : periodicProjection L (rotateCartesian θ y) =
              (rotateTransverse θ (periodicProjection L y).1, (periodicProjection L y).2) := by
            ext i; rfl; rfl
          change v (periodicProjection L (rotateCartesian θ y)) = rotateCartesian θ (v (periodicProjection L y))
          rw [hP]
          exact hE
        have hConj := fderivWithin_comp_isometry (rotation (θ : Real.Angle)) (rotation (θ : Real.Angle))
          (isOpen_liftedTube hc₀).uniqueDiffOn
          (fun _ hy => (mem_liftedTube_rotation hp₀ (θ : Real.Angle)).mpr hy)
          (J_v.contDiffOn.of_le (by norm_num)) hEquivV hx
        rw [hConj]
        exact divergenceOf_conj_rotation (θ : Real.Angle) _
    have hReflEq : EqOn (fun x => liftField L d (reflection x)) (liftField L d)
        (closure (liftedTube h₀.val)) := by
      refine eqOn_closure_of_continuousOn ?_ hContLD fun x hx => ?_
      · have hMaps : MapsTo reflection (closure (liftedTube h₀.val)) (closure (liftedTube h₀.val)) :=
          fun y hy => by
            have hy' : y ∈ liftedClosedTube h₀.val := (liftedClosedTube_eq_closure hc₀ hp₀).symm ▸ hy
            exact (liftedClosedTube_eq_closure hc₀ hp₀).symm ▸ (mem_liftedClosedTube_reflection hc₀ hp₀).mpr hy'
        exact hContLD.comp reflection.continuous.continuousOn hMaps
      · have hxRefl : reflection x ∈ liftedTube h₀.val := (mem_liftedTube_reflection hp₀).mpr hx
        rw [← hIncompEq _ hxRefl, ← hIncompEq _ hx]
        have hEquivV : ∀ y ∈ liftedTube h₀.val, liftField L v (reflection y) = reflection (liftField L v y) := by
          intro y hy
          have hyCl : periodicProjection L y ∈ closure (tube h₀.val) := subset_closure hy
          exact (hv_equiv (periodicProjection L y) hyCl).2
        have hConj := fderivWithin_comp_isometry reflection reflection
          (isOpen_liftedTube hc₀).uniqueDiffOn
          (fun _ hy => (mem_liftedTube_reflection hp₀).mpr hy)
          (J_v.contDiffOn.of_le (by norm_num)) hEquivV hx
        rw [hConj]
        exact divergenceOf_conj_reflection _
    intro q hq
    have hx : cellRep L q ∈ closure (liftedTube h₀.val) := by
      have : cellRep L q ∈ liftedClosedTube h₀.val := by
        change periodicProjection L (cellRep L q) ∈ closure (tube h₀.val)
        rw [periodicProjection_cellRep]
        exact hq
      exact (liftedClosedTube_eq_closure hc₀ hp₀).symm ▸ this
    refine ⟨fun θ => ?_, ?_⟩
    · have h1 := hRotEq θ hx
      change d (periodicProjection L (rotation (θ : Real.Angle) (cellRep L q))) =
          d (periodicProjection L (cellRep L q)) at h1
      rw [rotation_real, ← cellRep_rotation, periodicProjection_cellRep, periodicProjection_cellRep] at h1
      exact h1
    · have h1 := hReflEq hx
      change d (periodicProjection L (reflection (cellRep L q))) =
          d (periodicProjection L (cellRep L q)) at h1
      rw [← cellRep_reflection, periodicProjection_cellRep, periodicProjection_cellRep] at h1
      exact h1
  exact ⟨d, hd_holder, hd_inv, closedTubeHolderNorm_le_of_holderData J_d hJd_val ⟨Md, Hd, hBd, hSumd⟩, hIncompEq⟩

private theorem mom_term1a_jets {K_q ν C_bil7 : ℝ}
    (hν₀ : 0 ≤ ν) (hν₁ : ν ≤ 1)
    (hBil7 : ∀ {F G H : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
        [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup H] [NormedSpace ℝ H]
        (bil : F →L[ℝ] G →L[ℝ] H) (K : ℝ), 0 ≤ K →
        (∀ x y, ‖bil x y‖ ≤ K * ‖x‖ * ‖y‖) →
        ∀ {U : Set Cartesian}, QuasiconvexMVT U K_q →
          ∀ {f : Cartesian → F} {g : Cartesian → G} (Jf : ClosedPatchJets U f 7) (Jg : ClosedPatchJets U g 7)
            {σ Mf Mg : ℝ}, 0 ≤ σ → σ ≤ 1 → HolderBudget Jf σ Mf → HolderBudget Jg σ Mg →
            ∃ J : ClosedPatchJets U (fun x => bil (f x) (g x)) 7,
              HolderBudget J σ (C_bil7 * K * Mf * Mg))
    {U : Set Cartesian} (hMVT : QuasiconvexMVT U K_q) (i : Fin 3)
    {f_vdd : Cartesian → (Cartesian →L[ℝ] (Cartesian →L[ℝ] Cartesian))}
    {fE : Cartesian → (Cartesian →L[ℝ] Cartesian)}
    (J_v_dd : ClosedPatchJets U f_vdd 7) (J_E_7 : ClosedPatchJets U fE 7)
    {Bv B_E : ℝ} (hBE_nn : 0 ≤ B_E)
    (hJvdd : HolderBudget J_v_dd ν Bv) (hJE7 : HolderBudget J_E_7 ν B_E) :
    ∃ J₁ₐ : ClosedPatchJets U (fun x => f_vdd x (fE x (EuclideanSpace.single i (1 : ℝ)))) 7,
      HolderBudget J₁ₐ ν (C_bil7 * Bv * B_E) := by
  let ei : Cartesian := EuclideanSpace.single i 1
  have hei : ‖ei‖ ≤ 1 := by simp [ei, PiLp.norm_single]
  let applyBil2 : (Cartesian →L[ℝ] (Cartesian →L[ℝ] Cartesian)) →L[ℝ]
      Cartesian →L[ℝ] (Cartesian →L[ℝ] Cartesian) :=
    ContinuousLinearMap.id ℝ (Cartesian →L[ℝ] (Cartesian →L[ℝ] Cartesian))
  have hApply2 : ∀ (T : Cartesian →L[ℝ] (Cartesian →L[ℝ] Cartesian)) (w : Cartesian),
      ‖applyBil2 T w‖ ≤ 1 * ‖T‖ * ‖w‖ :=
    fun T w => by change ‖T w‖ ≤ 1 * ‖T‖ * ‖w‖; rw [one_mul]; exact T.le_opNorm w
  let evalEi1 : (Cartesian →L[ℝ] Cartesian) →L[ℝ] Cartesian := ContinuousLinearMap.apply ℝ Cartesian ei
  have hEvalEi1 : ‖evalEi1‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun T => by
    change ‖T ei‖ ≤ 1 * ‖T‖
    rw [one_mul]
    exact (T.le_opNorm ei).trans (mul_le_of_le_one_right (norm_nonneg T) hei)
  let J_E_ei := closedPatchJetsCompCLM evalEi1 J_E_7
  have hJE_ei : HolderBudget J_E_ei ν B_E :=
    holderBudget_mono (holderBudget_closedPatchJetsCompCLM evalEi1 hJE7)
      (mul_le_of_le_one_left hBE_nn hEvalEi1)
  obtain ⟨Jt1a, hJt1a⟩ := hBil7 applyBil2 1 zero_le_one hApply2 hMVT J_v_dd J_E_ei hν₀ hν₁ hJvdd hJE_ei
  have hEq : EqOn (fun x => applyBil2 (f_vdd x) (evalEi1 (fE x)))
      (fun x => f_vdd x (fE x (EuclideanSpace.single i (1 : ℝ)))) U := fun _ _ => rfl
  exact ⟨Jt1a.transfer hEq, holderBudget_transfer hEq (holderBudget_mono hJt1a (le_of_eq (by ring)))⟩

private theorem mom_term1_jets {K_q ν C_bil7 : ℝ}
    (hν₀ : 0 ≤ ν) (hν₁ : ν ≤ 1)
    (hBil7 : ∀ {F G H : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
        [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup H] [NormedSpace ℝ H]
        (bil : F →L[ℝ] G →L[ℝ] H) (K : ℝ), 0 ≤ K →
        (∀ x y, ‖bil x y‖ ≤ K * ‖x‖ * ‖y‖) →
        ∀ {U : Set Cartesian}, QuasiconvexMVT U K_q →
          ∀ {f : Cartesian → F} {g : Cartesian → G} (Jf : ClosedPatchJets U f 7) (Jg : ClosedPatchJets U g 7)
            {σ Mf Mg : ℝ}, 0 ≤ σ → σ ≤ 1 → HolderBudget Jf σ Mf → HolderBudget Jg σ Mg →
            ∃ J : ClosedPatchJets U (fun x => bil (f x) (g x)) 7,
              HolderBudget J σ (C_bil7 * K * Mf * Mg))
    {U : Set Cartesian} (hMVT : QuasiconvexMVT U K_q) (i : Fin 3)
    {f_vdd : Cartesian → (Cartesian →L[ℝ] (Cartesian →L[ℝ] Cartesian))}
    {fE fB : Cartesian → (Cartesian →L[ℝ] Cartesian)}
    (J_v_dd : ClosedPatchJets U f_vdd 7) (J_E_7 : ClosedPatchJets U fE 7) (J_B_7 : ClosedPatchJets U fB 7)
    {Bv B_E B_B : ℝ} (hBE_nn : 0 ≤ B_E) (hBB_nn : 0 ≤ B_B)
    (hJvdd : HolderBudget J_v_dd ν Bv) (hJE7 : HolderBudget J_E_7 ν B_E) (hJB7 : HolderBudget J_B_7 ν B_B) :
    ∃ J₁ : ClosedPatchJets U (fun x =>
        (f_vdd x (fE x (EuclideanSpace.single i (1 : ℝ)))) (fB x (EuclideanSpace.single i (1 : ℝ)))) 7,
      HolderBudget J₁ ν ((C_bil7 * C_bil7) * Bv * B_E * B_B) := by
  let ei : Cartesian := EuclideanSpace.single i 1
  have hei : ‖ei‖ ≤ 1 := by simp [ei, PiLp.norm_single]
  let applyBil1 : (Cartesian →L[ℝ] Cartesian) →L[ℝ] Cartesian →L[ℝ] Cartesian :=
    (ContinuousLinearMap.apply ℝ Cartesian).flip
  have hApply1 : ∀ (T : Cartesian →L[ℝ] Cartesian) (w : Cartesian), ‖applyBil1 T w‖ ≤ 1 * ‖T‖ * ‖w‖ :=
    fun T w => by change ‖T w‖ ≤ 1 * ‖T‖ * ‖w‖; rw [one_mul]; exact T.le_opNorm w
  let evalEi1 : (Cartesian →L[ℝ] Cartesian) →L[ℝ] Cartesian := ContinuousLinearMap.apply ℝ Cartesian ei
  have hEvalEi1 : ‖evalEi1‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun T => by
    change ‖T ei‖ ≤ 1 * ‖T‖
    rw [one_mul]
    exact (T.le_opNorm ei).trans (mul_le_of_le_one_right (norm_nonneg T) hei)
  let J_B_ei := closedPatchJetsCompCLM evalEi1 J_B_7
  have hJB_ei : HolderBudget J_B_ei ν B_B :=
    holderBudget_mono (holderBudget_closedPatchJetsCompCLM evalEi1 hJB7)
      (mul_le_of_le_one_left hBB_nn hEvalEi1)
  obtain ⟨Jt1a, hJt1a⟩ := mom_term1a_jets hν₀ hν₁ hBil7 hMVT i J_v_dd J_E_7 hBE_nn hJvdd hJE7
  obtain ⟨Jt1, hJt1⟩ := hBil7 applyBil1 1 zero_le_one hApply1 hMVT Jt1a J_B_ei hν₀ hν₁ hJt1a hJB_ei
  have hEq : EqOn (fun x => applyBil1 (f_vdd x (fE x (EuclideanSpace.single i (1 : ℝ)))) (evalEi1 (fB x)))
      (fun x => (f_vdd x (fE x (EuclideanSpace.single i (1 : ℝ)))) (fB x (EuclideanSpace.single i (1 : ℝ)))) U :=
    fun _ _ => rfl
  exact ⟨Jt1.transfer hEq, holderBudget_transfer hEq (holderBudget_mono hJt1 (le_of_eq (by ring)))⟩

private theorem mom_term2_jets {K_q ν C_bil7 : ℝ}
    (hν₀ : 0 ≤ ν) (hν₁ : ν ≤ 1)
    (hBil7 : ∀ {F G H : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
        [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup H] [NormedSpace ℝ H]
        (bil : F →L[ℝ] G →L[ℝ] H) (K : ℝ), 0 ≤ K →
        (∀ x y, ‖bil x y‖ ≤ K * ‖x‖ * ‖y‖) →
        ∀ {U : Set Cartesian}, QuasiconvexMVT U K_q →
          ∀ {f : Cartesian → F} {g : Cartesian → G} (Jf : ClosedPatchJets U f 7) (Jg : ClosedPatchJets U g 7)
            {σ Mf Mg : ℝ}, 0 ≤ σ → σ ≤ 1 → HolderBudget Jf σ Mf → HolderBudget Jg σ Mg →
            ∃ J : ClosedPatchJets U (fun x => bil (f x) (g x)) 7,
              HolderBudget J σ (C_bil7 * K * Mf * Mg))
    {U : Set Cartesian} (hMVT : QuasiconvexMVT U K_q) (i : Fin 3)
    {f_vdd : Cartesian → (Cartesian →L[ℝ] (Cartesian →L[ℝ] Cartesian))}
    {fE : Cartesian → (Cartesian →L[ℝ] Cartesian)}
    (J_v_dd : ClosedPatchJets U f_vdd 7) (J_E_7 : ClosedPatchJets U fE 7)
    {Bv B_E : ℝ} (hBE_nn : 0 ≤ B_E)
    (hJvdd : HolderBudget J_v_dd ν Bv) (hJE7 : HolderBudget J_E_7 ν B_E) :
    ∃ J₂ : ClosedPatchJets U (fun x =>
        (f_vdd x (EuclideanSpace.single i (1 : ℝ))) (fE x (EuclideanSpace.single i (1 : ℝ)))) 7,
      HolderBudget J₂ ν (C_bil7 * Bv * B_E) := by
  let ei : Cartesian := EuclideanSpace.single i 1
  have hei : ‖ei‖ ≤ 1 := by simp [ei, PiLp.norm_single]
  let applyBil1 : (Cartesian →L[ℝ] Cartesian) →L[ℝ] Cartesian →L[ℝ] Cartesian :=
    (ContinuousLinearMap.apply ℝ Cartesian).flip
  have hApply1 : ∀ (T : Cartesian →L[ℝ] Cartesian) (w : Cartesian), ‖applyBil1 T w‖ ≤ 1 * ‖T‖ * ‖w‖ :=
    fun T w => by change ‖T w‖ ≤ 1 * ‖T‖ * ‖w‖; rw [one_mul]; exact T.le_opNorm w
  let evalEi1 : (Cartesian →L[ℝ] Cartesian) →L[ℝ] Cartesian := ContinuousLinearMap.apply ℝ Cartesian ei
  have hEvalEi1 : ‖evalEi1‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun T => by
    change ‖T ei‖ ≤ 1 * ‖T‖
    rw [one_mul]
    exact (T.le_opNorm ei).trans (mul_le_of_le_one_right (norm_nonneg T) hei)
  let evalEi2 : (Cartesian →L[ℝ] (Cartesian →L[ℝ] Cartesian)) →L[ℝ] (Cartesian →L[ℝ] Cartesian) :=
    ContinuousLinearMap.apply ℝ (Cartesian →L[ℝ] Cartesian) ei
  have hEvalEi2_op : ∀ T : Cartesian →L[ℝ] (Cartesian →L[ℝ] Cartesian), ‖evalEi2 T‖ ≤ 1 * ‖T‖ := fun T => by
    change ‖T ei‖ ≤ 1 * ‖T‖
    rw [one_mul]
    exact (T.le_opNorm ei).trans (mul_le_of_le_one_right (norm_nonneg T) hei)
  let J_E_ei := closedPatchJetsCompCLM evalEi1 J_E_7
  have hJE_ei : HolderBudget J_E_ei ν B_E :=
    holderBudget_mono (holderBudget_closedPatchJetsCompCLM evalEi1 hJE7)
      (mul_le_of_le_one_left hBE_nn hEvalEi1)
  obtain ⟨J_DD_ei, hJDD_ei0⟩ := exists_closedPatchJetsCompCLM_bound evalEi2 zero_le_one hEvalEi2_op hJvdd
  have hJDD_ei : HolderBudget J_DD_ei ν Bv := by simpa [one_mul] using hJDD_ei0
  obtain ⟨Jt2, hJt2⟩ := hBil7 applyBil1 1 zero_le_one hApply1 hMVT J_DD_ei J_E_ei hν₀ hν₁ hJDD_ei hJE_ei
  have hEq : EqOn (fun x => applyBil1 (evalEi2 (f_vdd x)) (evalEi1 (fE x)))
      (fun x => (f_vdd x (EuclideanSpace.single i (1 : ℝ))) (fE x (EuclideanSpace.single i (1 : ℝ)))) U :=
    fun _ _ => rfl
  exact ⟨Jt2.transfer hEq, holderBudget_transfer hEq (holderBudget_mono hJt2 (le_of_eq (by ring)))⟩

private theorem mom_term3_jets {K_q ν C_bil7 : ℝ}
    (hν₀ : 0 ≤ ν) (hν₁ : ν ≤ 1)
    (hBil7 : ∀ {F G H : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
        [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup H] [NormedSpace ℝ H]
        (bil : F →L[ℝ] G →L[ℝ] H) (K : ℝ), 0 ≤ K →
        (∀ x y, ‖bil x y‖ ≤ K * ‖x‖ * ‖y‖) →
        ∀ {U : Set Cartesian}, QuasiconvexMVT U K_q →
          ∀ {f : Cartesian → F} {g : Cartesian → G} (Jf : ClosedPatchJets U f 7) (Jg : ClosedPatchJets U g 7)
            {σ Mf Mg : ℝ}, 0 ≤ σ → σ ≤ 1 → HolderBudget Jf σ Mf → HolderBudget Jg σ Mg →
            ∃ J : ClosedPatchJets U (fun x => bil (f x) (g x)) 7,
              HolderBudget J σ (C_bil7 * K * Mf * Mg))
    {U : Set Cartesian} (hMVT : QuasiconvexMVT U K_q) (i : Fin 3)
    {f_vd : Cartesian → (Cartesian →L[ℝ] Cartesian)}
    {fF : Cartesian → (Cartesian →L[ℝ] (Cartesian →L[ℝ] Cartesian))}
    (J_v_d7 : ClosedPatchJets U f_vd 7) (J_F_7 : ClosedPatchJets U fF 7)
    {Bd B_F : ℝ} (hBF_nn : 0 ≤ B_F)
    (hJvd7 : HolderBudget J_v_d7 ν Bd) (hJF7 : HolderBudget J_F_7 ν B_F) :
    ∃ J₃ : ClosedPatchJets U (fun x =>
        f_vd x ((fF x (EuclideanSpace.single i (1 : ℝ))) (EuclideanSpace.single i (1 : ℝ)))) 7,
      HolderBudget J₃ ν (C_bil7 * Bd * B_F) := by
  let ei : Cartesian := EuclideanSpace.single i 1
  have hei : ‖ei‖ ≤ 1 := by simp [ei, PiLp.norm_single]
  let applyBil1 : (Cartesian →L[ℝ] Cartesian) →L[ℝ] Cartesian →L[ℝ] Cartesian :=
    (ContinuousLinearMap.apply ℝ Cartesian).flip
  have hApply1 : ∀ (T : Cartesian →L[ℝ] Cartesian) (w : Cartesian), ‖applyBil1 T w‖ ≤ 1 * ‖T‖ * ‖w‖ :=
    fun T w => by change ‖T w‖ ≤ 1 * ‖T‖ * ‖w‖; rw [one_mul]; exact T.le_opNorm w
  let evalEi1 : (Cartesian →L[ℝ] Cartesian) →L[ℝ] Cartesian := ContinuousLinearMap.apply ℝ Cartesian ei
  have hEvalEi1 : ‖evalEi1‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun T => by
    change ‖T ei‖ ≤ 1 * ‖T‖
    rw [one_mul]
    exact (T.le_opNorm ei).trans (mul_le_of_le_one_right (norm_nonneg T) hei)
  let evalEi2 : (Cartesian →L[ℝ] (Cartesian →L[ℝ] Cartesian)) →L[ℝ] (Cartesian →L[ℝ] Cartesian) :=
    ContinuousLinearMap.apply ℝ (Cartesian →L[ℝ] Cartesian) ei
  have hEvalEi2_op : ∀ T : Cartesian →L[ℝ] (Cartesian →L[ℝ] Cartesian), ‖evalEi2 T‖ ≤ 1 * ‖T‖ := fun T => by
    change ‖T ei‖ ≤ 1 * ‖T‖
    rw [one_mul]
    exact (T.le_opNorm ei).trans (mul_le_of_le_one_right (norm_nonneg T) hei)
  obtain ⟨J_F_ei, hJF_ei⟩ := exists_closedPatchJetsCompCLM_bound evalEi2 zero_le_one hEvalEi2_op hJF7
  let J_F_eiei := closedPatchJetsCompCLM evalEi1 J_F_ei
  have hJF_eiei : HolderBudget J_F_eiei ν B_F := by
    have h1 : HolderBudget J_F_ei ν B_F := by simpa [one_mul] using hJF_ei
    exact holderBudget_mono (holderBudget_closedPatchJetsCompCLM evalEi1 h1)
      (mul_le_of_le_one_left hBF_nn hEvalEi1)
  obtain ⟨Jt3, hJt3⟩ := hBil7 applyBil1 1 zero_le_one hApply1 hMVT J_v_d7 J_F_eiei hν₀ hν₁ hJvd7 hJF_eiei
  have hEq : EqOn (fun x => applyBil1 (f_vd x) (evalEi1 (evalEi2 (fF x))))
      (fun x => f_vd x ((fF x (EuclideanSpace.single i (1 : ℝ))) (EuclideanSpace.single i (1 : ℝ)))) U :=
    fun _ _ => rfl
  exact ⟨Jt3.transfer hEq, holderBudget_transfer hEq (holderBudget_mono hJt3 (le_of_eq (by ring)))⟩

private theorem mom_coord_residual_jets {K_q ν : ℝ}
    (hν₀ : 0 ≤ ν) (hν₁ : ν ≤ 1) (h_mvt_nn : 0 ≤ K_q)
    {U : Set Cartesian} (hMVT : QuasiconvexMVT U K_q) :
    ∃ c₁ ≥ 0, ∃ c₂ ≥ 0, ∃ c₃ ≥ 0,
      ∀ (i : Fin 3)
        {f_vd : Cartesian → (Cartesian →L[ℝ] Cartesian)}
        {f_vdd : Cartesian → (Cartesian →L[ℝ] (Cartesian →L[ℝ] Cartesian))}
        {fE fB : Cartesian → (Cartesian →L[ℝ] Cartesian)}
        {fF : Cartesian → (Cartesian →L[ℝ] (Cartesian →L[ℝ] Cartesian))}
        (J_v_d7 : ClosedPatchJets U f_vd 7) (J_v_dd : ClosedPatchJets U f_vdd 7)
        (J_E_7 : ClosedPatchJets U fE 7) (J_B_7 : ClosedPatchJets U fB 7)
        (J_F_7 : ClosedPatchJets U fF 7)
        {Bv Bd B_E B_B B_F : ℝ},
        0 ≤ Bv → 0 ≤ Bd → 0 ≤ B_E → 0 ≤ B_B → 0 ≤ B_F →
        HolderBudget J_v_dd ν Bv → HolderBudget J_v_d7 ν Bd →
        HolderBudget J_E_7 ν B_E → HolderBudget J_B_7 ν B_B →
        HolderBudget J_F_7 ν B_F →
        let ei := EuclideanSpace.single i (1 : ℝ)
        let f_coord : Cartesian → Cartesian := fun x =>
          (f_vdd x (fE x ei)) (fB x ei) + (f_vdd x ei) (fE x ei) + f_vd x ((fF x ei) ei)
        ∃ J_i : ClosedPatchJets U f_coord 7,
          HolderBudget J_i ν (c₁ * Bv * B_E * B_B + c₂ * Bv * B_E + c₃ * Bd * B_F) := by
  obtain ⟨C_bil7, hCbil7, hBil7⟩ := exists_closedPatchJets_bilinear_mvt (E := Cartesian) h_mvt_nn 7
  refine ⟨C_bil7 * C_bil7, by positivity, C_bil7, hCbil7, C_bil7, hCbil7, ?_⟩
  intro i f_vd f_vdd fE fB fF J_v_d7 J_v_dd J_E_7 J_B_7 J_F_7 Bv Bd B_E B_B B_F
    _hBv_nn _hBd_nn hBE_nn hBB_nn hBF_nn hJvdd hJvd7 hJE7 hJB7 hJF7
  obtain ⟨Jt1, hJt1⟩ := mom_term1_jets hν₀ hν₁ hBil7 hMVT i J_v_dd J_E_7 J_B_7
    hBE_nn hBB_nn hJvdd hJE7 hJB7
  obtain ⟨Jt2, hJt2⟩ := mom_term2_jets hν₀ hν₁ hBil7 hMVT i J_v_dd J_E_7
    hBE_nn hJvdd hJE7
  obtain ⟨Jt3, hJt3⟩ := mom_term3_jets hν₀ hν₁ hBil7 hMVT i J_v_d7 J_F_7
    hBF_nn hJvd7 hJF7
  exact ⟨addClosedPatchJets (addClosedPatchJets Jt1 Jt2) Jt3,
    holderBudget_addClosedPatchJets (holderBudget_addClosedPatchJets hJt1 hJt2) hJt3⟩

private theorem mom_residual_raw {K_q ν C_mvt C_pert : ℝ}
    (hν₀ : 0 ≤ ν) (hν₁ : ν ≤ 1) (h_mvt_nn : 0 ≤ K_q) (h_c_nn : 0 ≤ C_mvt) (h_pert_nn : 0 ≤ C_pert)
    {U : Set Cartesian} (hOpen : IsOpen U) (hMVT : QuasiconvexMVT U K_q) :
    ∃ C_f ≥ 0,
      ∀ {dnorm : ℝ}, 0 ≤ dnorm →
        ∀ {f_vd : Cartesian → (Cartesian →L[ℝ] Cartesian)}
          {f_vdd : Cartesian → (Cartesian →L[ℝ] (Cartesian →L[ℝ] Cartesian))}
          {fE fB : Cartesian → (Cartesian →L[ℝ] Cartesian)}
          {fF : Cartesian → (Cartesian →L[ℝ] (Cartesian →L[ℝ] Cartesian))}
          {f_qd : Cartesian → (Cartesian →L[ℝ] ℝ)}
          (J_v_d7 : ClosedPatchJets U f_vd 7) (J_v_dd : ClosedPatchJets U f_vdd 7)
          (J_E_7 : ClosedPatchJets U fE 7) (J_B_7 : ClosedPatchJets U fB 7)
          (J_F_7 : ClosedPatchJets U fF 7) (J_q_d : ClosedPatchJets U f_qd 7)
          {Bv Bq : ℝ}, 0 ≤ Bv → 0 ≤ Bq →
          HolderBudget J_v_dd ν Bv →
          HolderBudget J_v_d7 ν ((3 + C_mvt) * Bv) →
          HolderBudget J_E_7 ν (((3 + C_mvt) * C_pert) * dnorm) →
          HolderBudget J_B_7 ν ((3 + C_mvt) * C_pert) →
          HolderBudget J_F_7 ν (((3 + C_mvt) * C_pert) * dnorm) →
          HolderBudget J_q_d ν Bq →
          ∃ J_f_raw : ClosedPatchJets U (fun x =>
              (∑ i : Fin 3,
                ((f_vdd x (fE x (EuclideanSpace.single i (1 : ℝ)))) (fB x (EuclideanSpace.single i (1 : ℝ))) +
                  (f_vdd x (EuclideanSpace.single i (1 : ℝ))) (fE x (EuclideanSpace.single i (1 : ℝ))) +
                  f_vd x ((fF x (EuclideanSpace.single i (1 : ℝ))) (EuclideanSpace.single i (1 : ℝ))))) -
              toDualSymmCLM ((f_qd x).comp (fE x))) 7,
            HolderBudget J_f_raw ν (C_f * dnorm * (Bv + Bq)) := by
  obtain ⟨c₁, hc₁, c₂, hc₂, c₃, hc₃, hCoord⟩ := mom_coord_residual_jets hν₀ hν₁ h_mvt_nn hMVT
  obtain ⟨C_bil7, hCbil7, hBil7⟩ := exists_closedPatchJets_bilinear_mvt (E := Cartesian) h_mvt_nn 7
  let cE : ℝ := (3 + C_mvt) * C_pert
  let cTerm1 : ℝ := c₁ * cE * ((3 + C_mvt) * C_pert)
  let cTerm2 : ℝ := c₂ * cE
  let cTerm3 : ℝ := c₃ * (3 + C_mvt) * cE
  let cP : ℝ := C_bil7 * 1 * 1 * cE
  let C_f : ℝ := 3 * (cTerm1 + cTerm2 + cTerm3) + cP
  refine ⟨C_f, by positivity, ?_⟩
  intro dnorm hd_nn f_vd f_vdd fE fB fF f_qd J_v_d7 J_v_dd J_E_7 J_B_7 J_F_7 J_q_d
    Bv Bq hBv_nn hBq_nn hJvdd hJvd7 hJE7 hJB7 hJF7 hJqd
  let compQBil := ContinuousLinearMap.compL ℝ Cartesian Cartesian ℝ
  have hCompQ : ∀ (φ : Cartesian →L[ℝ] ℝ) (T : Cartesian →L[ℝ] Cartesian),
      ‖compQBil φ T‖ ≤ 1 * ‖φ‖ * ‖T‖ := fun φ T => by
    change ‖φ.comp T‖ ≤ 1 * ‖φ‖ * ‖T‖; rw [one_mul]; exact opNorm_comp_le φ T
  let f_coord : Fin 3 → Cartesian → Cartesian := fun i x =>
    (f_vdd x (fE x (EuclideanSpace.single i (1 : ℝ)))) (fB x (EuclideanSpace.single i (1 : ℝ))) +
      (f_vdd x (EuclideanSpace.single i (1 : ℝ))) (fE x (EuclideanSpace.single i (1 : ℝ))) +
      f_vd x ((fF x (EuclideanSpace.single i (1 : ℝ))) (EuclideanSpace.single i (1 : ℝ)))
  have hf_coord : ∀ i ∈ (Finset.univ : Finset (Fin 3)),
      ∃ J_i : ClosedPatchJets U (f_coord i) 7,
        HolderBudget J_i ν ((cTerm1 + cTerm2 + cTerm3) * dnorm * Bv) := by
    intro i _
    obtain ⟨J_i, hJi_bud⟩ := hCoord i J_v_d7 J_v_dd J_E_7 J_B_7 J_F_7
      hBv_nn (mul_nonneg (by positivity) hBv_nn)
      (mul_nonneg (by positivity) hd_nn) (by positivity)
      (mul_nonneg (by positivity) hd_nn)
      hJvdd hJvd7 hJE7 hJB7 hJF7
    exact ⟨J_i, holderBudget_mono hJi_bud (le_of_eq (by dsimp [cTerm1, cTerm2, cTerm3, cE]; ring))⟩
  obtain ⟨J_sum, hJsum⟩ := closedPatchJets_finset_sum hOpen Finset.univ f_coord
    (fun _ => (cTerm1 + cTerm2 + cTerm3) * dnorm * Bv) hf_coord
  obtain ⟨J_qp, hJqp⟩ := hBil7 compQBil 1 zero_le_one hCompQ hMVT J_q_d J_E_7 hν₀ hν₁ hJqd hJE7
  let J_pres := closedPatchJetsCompCLM (-toDualSymmCLM) J_qp
  have hJpres : HolderBudget J_pres ν (cP * dnorm * Bq) := by
    refine holderBudget_mono (holderBudget_closedPatchJetsCompCLM (-toDualSymmCLM) hJqp) ?_
    have hNegNorm : ‖-toDualSymmCLM‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun φ => by
      change ‖-(toDualSymmCLM φ)‖ ≤ 1 * ‖φ‖
      rw [norm_neg, one_mul]
      exact (toDualSymmCLM.le_opNorm φ).trans (mul_le_of_le_one_left (norm_nonneg φ) norm_toDualSymmCLM_le)
    have hcE_nn : 0 ≤ cE := by dsimp only [cE]; positivity
    have h1 := mul_le_mul_of_nonneg_right hNegNorm
      (mul_nonneg (mul_nonneg (mul_nonneg hCbil7 zero_le_one) hBq_nn) (mul_nonneg hcE_nn hd_nn))
    exact h1.trans_eq (by dsimp only [cP, cE]; ring)
  let J_f_raw0 := addClosedPatchJets J_sum J_pres
  have hOpenEq : EqOn ((fun x => ∑ i : Fin 3, f_coord i x) +
      fun x => (-toDualSymmCLM) ((compQBil (f_qd x)) (fE x)))
      (fun x => (∑ i : Fin 3, f_coord i x) - toDualSymmCLM ((f_qd x).comp (fE x))) U :=
    fun _ _ => by simp only [compQBil, Pi.add_apply, neg_apply, ContinuousLinearMap.compL_apply,
      sub_eq_add_neg]
  refine ⟨J_f_raw0.transfer hOpenEq, holderBudget_transfer hOpenEq ?_⟩
  refine holderBudget_mono (holderBudget_addClosedPatchJets hJsum hJpres) ?_
  have hSum : ∑ _i : Fin 3, (cTerm1 + cTerm2 + cTerm3) * dnorm * Bv =
      3 * (cTerm1 + cTerm2 + cTerm3) * dnorm * Bv := by
    simp [Finset.sum_const]; ring
  rw [hSum]
  have hcP_nn : 0 ≤ cP := by dsimp [cP, cE]; positivity
  have hc123_nn : 0 ≤ 3 * (cTerm1 + cTerm2 + cTerm3) := by
    dsimp [cTerm1, cTerm2, cTerm3, cE]; positivity
  have hLe1 : 3 * (cTerm1 + cTerm2 + cTerm3) * dnorm * Bv ≤ C_f * dnorm * Bv := by
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hd_nn) hBv_nn
    dsimp [C_f]; linarith [hcP_nn]
  have hLe2 : cP * dnorm * Bq ≤ C_f * dnorm * Bq := by
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hd_nn) hBq_nn
    dsimp [C_f]; linarith [hc123_nn]
  linarith

private theorem mom_residual_jets {L ν h_max₀ C_mvt C_pert : ℝ} [Fact (0 < L)]
    (hν₀ : 0 ≤ ν) (hν₁ : ν ≤ 1) (h_mvt_nn : 0 ≤ C_mvt) (h_pert_nn : 0 ≤ C_pert)
    (h₀ : HolderProfile L 10 ν) (hp₀ : ∀ z, 0 < h₀ z)
    (hMax₀ : ∀ z : ℝ, liftCircle L h₀.val z ≤ h_max₀)
    (hMVT₀ : QuasiconvexMVT (liftedTube h₀.val) C_mvt) :
    ∃ C_f ≥ 0, ∀ (h : HolderProfile L 10 ν), (∀ z, 0 < h z) →
      ∀ (J_E : ClosedPatchJets (openStrip (h_max₀ + 1))
          (fun x => fderiv ℝ (psiMap h₀.val h.val) (phiMap h₀.val h.val x) -
            ContinuousLinearMap.id ℝ Cartesian) 9),
        HolderBudget J_E ν (C_pert * ‖h - h₀‖) →
        ∀ (J_B : ClosedPatchJets (openStrip (h_max₀ + 1))
            (fun x => fderiv ℝ (psiMap h₀.val h.val) (phiMap h₀.val h.val x)) 9),
          HolderBudget J_B ν C_pert →
          ∀ (J_F : ClosedPatchJets (openStrip (h_max₀ + 1))
              (fun x => fderiv ℝ (fun y => fderiv ℝ (psiMap h₀.val h.val) y -
                ContinuousLinearMap.id ℝ Cartesian) (phiMap h₀.val h.val x)) 8),
            HolderBudget J_F ν (C_pert * ‖h - h₀‖) →
            ∀ {u : Velocity L} {p : Pressure L},
              ContDiffOn ℝ 2 (liftField L u) (liftedTube h.val) →
              ContDiffOn ℝ 1 (liftField L p) (liftedTube h.val) →
              (∀ y ∈ liftedTube h.val,
                (-1 : ℝ) • InnerProductSpace.laplacianWithin (liftField L u) (liftedTube h.val) y +
                  gradientWithin (liftField L p) (liftedTube h.val) y = 0) →
              VelocityO2EquivariantOn (closure (tube h₀.val))
                (fun q => u (fiberMap h₀.val h.val q)) →
              ScalarO2InvariantOn (closure (tube h₀.val))
                (fun q => p (fiberMap h₀.val h.val q)) →
              HasClosedTubeHolder L h₀.val 9 ν (fun q => u (fiberMap h₀.val h.val q)) →
              HasClosedTubeHolder L h₀.val 8 ν (fun q => p (fiberMap h₀.val h.val q)) →
      ∃ f : Velocity L,
        HasClosedTubeHolder L h₀.val 7 ν f ∧
        VelocityO2EquivariantOn (closure (tube h₀.val)) f ∧
        closedTubeHolderNorm L h₀.val 7 ν f ≤
          C_f * ‖h - h₀‖ *
            (closedTubeHolderNorm L h₀.val 9 ν (fun q => u (fiberMap h₀.val h.val q)) +
              closedTubeHolderNorm L h₀.val 8 ν (fun q => p (fiberMap h₀.val h.val q))) ∧
        (∀ x ∈ liftedTube h₀.val,
          (-1 : ℝ) • InnerProductSpace.laplacianWithin
            (liftField L fun q => u (fiberMap h₀.val h.val q)) (liftedTube h₀.val) x +
            gradientWithin (liftField L fun q => p (fiberMap h₀.val h.val q))
              (liftedTube h₀.val) x = liftField L f x) := by
  have hc₀ : Continuous h₀.val := continuous_coinduced_dom.mpr h₀.property.1.continuous
  obtain ⟨C_f, hCf_nn, hRaw⟩ := mom_residual_raw hν₀ hν₁ h_mvt_nn h_mvt_nn h_pert_nn
    (isOpen_liftedTube hc₀) hMVT₀
  refine ⟨C_f, hCf_nn, ?_⟩
  intro h hp J_E hJE_bud J_B hJB_bud J_F hJF_bud u p hu_cont hp_cont hu_mom hv_equiv hq_inv hv_9 hq_8
  have hc : Continuous h.val := continuous_coinduced_dom.mpr h.property.1.continuous
  let v : Velocity L := fun q => u (fiberMap h₀.val h.val q)
  let qField : Pressure L := fun r => p (fiberMap h₀.val h.val r)
  obtain ⟨J_v, _, hJv_bud⟩ := closedTubeHolderData_with_eqOn hv_9
  obtain ⟨J_q, _, hJq_bud⟩ := closedTubeHolderData_with_eqOn hq_8
  let Bv := closedTubeHolderNorm L h₀.val 9 ν v
  let Bq := closedTubeHolderNorm L h₀.val 8 ν qField
  let B : Cartesian → (Cartesian →L[ℝ] Cartesian) :=
    fun x => fderiv ℝ (psiMap h₀.val h.val) (phiMap h₀.val h.val x)
  let E : Cartesian → (Cartesian →L[ℝ] Cartesian) :=
    fun x => B x - ContinuousLinearMap.id ℝ Cartesian
  let F : Cartesian → (Cartesian →L[ℝ] Cartesian →L[ℝ] Cartesian) :=
    fun x => fderiv ℝ (fun y => fderiv ℝ (psiMap h₀.val h.val) y -
      ContinuousLinearMap.id ℝ Cartesian) (phiMap h₀.val h.val x)
  have hDiffPsi : ContDiff ℝ 10 (psiMap h₀.val h.val) :=
    contDiff_radialMap (h₀.property.1.div h.property.1 fun z => (hp _).ne')
  have hDiffPhi : ContDiff ℝ 10 (phiMap h₀.val h.val) :=
    contDiff_radialMap (h.property.1.div h₀.property.1 fun z => (hp₀ _).ne')
  have hContB : Continuous B :=
    (hDiffPsi.continuous_fderiv (by norm_num)).comp hDiffPhi.continuous
  have hContE : Continuous E := hContB.sub continuous_const
  have hContF : Continuous F :=
    (((hDiffPsi.fderiv_right (m := 1) (by norm_num)).sub contDiff_const).continuous_fderiv
      one_ne_zero).comp hDiffPhi.continuous
  have hSubMax : ∀ z : ℝ, liftCircle L h₀.val z < h_max₀ + 1 := fun z =>
    lt_of_le_of_lt (hMax₀ z) (lt_add_one _)
  obtain ⟨J_E_tube, _, hJE_bud9⟩ := closedPatchJets_mono_openStrip hc₀ hp₀ hSubMax J_E hJE_bud
  obtain ⟨J_B_tube, _, hJB_bud9⟩ := closedPatchJets_mono_openStrip hc₀ hp₀ hSubMax J_B hJB_bud
  obtain ⟨J_F_tube, _, hJF_bud8⟩ := closedPatchJets_mono_openStrip hc₀ hp₀ hSubMax J_F hJF_bud
  let J_E_7 := closedPatchJetsOfLe J_E_tube (by omega : 7 ≤ 9)
  have hJE_7 : HolderBudget J_E_7 ν (((3 + C_mvt) * C_pert) * ‖h - h₀‖) :=
    holderBudget_mono (closedPatchJets_ofLe_tube hMVT₀ (by omega : 7 ≤ 9) J_E_tube hν₀ hν₁ hJE_bud9)
      (le_of_eq (by ring))
  let J_B_7 := closedPatchJetsOfLe J_B_tube (by omega : 7 ≤ 9)
  have hJB_7 : HolderBudget J_B_7 ν ((3 + C_mvt) * C_pert) :=
    closedPatchJets_ofLe_tube hMVT₀ (by omega : 7 ≤ 9) J_B_tube hν₀ hν₁ hJB_bud9
  let J_F_7 := closedPatchJetsOfLe J_F_tube (by omega : 7 ≤ 8)
  have hJF_7 : HolderBudget J_F_7 ν (((3 + C_mvt) * C_pert) * ‖h - h₀‖) :=
    holderBudget_mono (closedPatchJets_ofLe_tube hMVT₀ (by omega : 7 ≤ 8) J_F_tube hν₀ hν₁ hJF_bud8)
      (le_of_eq (by ring))
  let J_v_d := J_v.derivative
  have hJvd_bud : HolderBudget J_v_d ν Bv := holderBudget_derivative hJv_bud
  let J_v_d7 := closedPatchJetsOfLe J_v_d (by omega : 7 ≤ 8)
  have hJvd7_bud : HolderBudget J_v_d7 ν ((3 + C_mvt) * Bv) :=
    closedPatchJets_ofLe_tube hMVT₀ (by omega : 7 ≤ 8) J_v_d hν₀ hν₁ hJvd_bud
  let J_v_dd := J_v_d.derivative
  have hJvdd_bud : HolderBudget J_v_dd ν Bv := holderBudget_derivative hJvd_bud
  let J_q_d := J_q.derivative
  have hJqd_bud : HolderBudget J_q_d ν Bq := holderBudget_derivative hJq_bud
  obtain ⟨J_f_raw0, hJf_raw0_bud⟩ := hRaw (norm_nonneg (h - h₀)) J_v_d7 J_v_dd J_E_7 J_B_7 J_F_7 J_q_d
    (closedTubeHolderNorm_nonneg (h := h₀.val) (k := 9) (ν := ν) v)
    (closedTubeHolderNorm_nonneg (h := h₀.val) (k := 8) (ν := ν) qField)
    hJvdd_bud hJvd7_bud hJE_7 hJB_7 hJF_7 hJqd_bud
  let f_coord : Fin 3 → Cartesian → Cartesian := fun i x =>
    (J_v_dd.value x (E x (EuclideanSpace.single i 1))) (B x (EuclideanSpace.single i 1)) +
      (J_v_dd.value x (EuclideanSpace.single i 1)) (E x (EuclideanSpace.single i 1)) +
      (J_v_d.value x) ((F x (EuclideanSpace.single i 1)) (EuclideanSpace.single i 1))
  let f_raw : Cartesian → Cartesian := fun x =>
    (∑ i : Fin 3, f_coord i x) - toDualSymmCLM ((J_q_d.value x).comp (E x))
  have hOpenF : EqOn (fun x =>
      (∑ i : Fin 3,
        ((fderivWithin ℝ (fderivWithin ℝ (liftField L fun q => u (fiberMap h₀.val h.val q))
            (liftedTube h₀.val)) (liftedTube h₀.val) x (E x (EuclideanSpace.single i 1)))
            (B x (EuclideanSpace.single i 1)) +
          (fderivWithin ℝ (fderivWithin ℝ (liftField L fun q => u (fiberMap h₀.val h.val q))
            (liftedTube h₀.val)) (liftedTube h₀.val) x (EuclideanSpace.single i 1))
            (E x (EuclideanSpace.single i 1)) +
          (fderivWithin ℝ (liftField L fun q => u (fiberMap h₀.val h.val q)) (liftedTube h₀.val) x)
            ((F x (EuclideanSpace.single i 1)) (EuclideanSpace.single i 1)))) -
      toDualSymmCLM ((fderivWithin ℝ (liftField L fun q => p (fiberMap h₀.val h.val q))
        (liftedTube h₀.val) x).comp (E x)))
      f_raw (liftedTube h₀.val) := fun x hx => by
    dsimp only [f_raw, f_coord, E, B, F, J_v_dd, J_v_d, J_q_d]
    rw [← derivative_value_eq_fderivWithin_open J_v.derivative hx,
      ← derivative_value_eq_fderivWithin_open J_v hx,
      ← derivative_value_eq_fderivWithin_open J_q hx]
  let J_f_raw := J_f_raw0.transfer hOpenF
  have hJf_raw_bud : HolderBudget J_f_raw ν (C_f * ‖h - h₀‖ * (Bv + Bq)) :=
    holderBudget_transfer hOpenF hJf_raw0_bud
  have hContFraw : ContinuousOn f_raw (closure (liftedTube h₀.val)) := by
    have hContSum : ContinuousOn (fun x => ∑ i : Fin 3, f_coord i x) (closure (liftedTube h₀.val)) := by
      refine continuousOn_finsetSum Finset.univ fun i _ => ?_
      let ei : Cartesian := EuclideanSpace.single i 1
      have heB : ContinuousOn (fun x => B x ei) (closure (liftedTube h₀.val)) :=
        hContB.continuousOn.clm_apply continuousOn_const
      have heE : ContinuousOn (fun x => E x ei) (closure (liftedTube h₀.val)) :=
        hContE.continuousOn.clm_apply continuousOn_const
      have heF : ContinuousOn (fun x => (F x ei) ei) (closure (liftedTube h₀.val)) :=
        (hContF.continuousOn.clm_apply continuousOn_const).clm_apply continuousOn_const
      have h1 : ContinuousOn (fun x => (J_v_dd.value x (E x ei)) (B x ei))
          (closure (liftedTube h₀.val)) :=
        ((continuousOn_value J_v_dd).clm_apply heE).clm_apply heB
      have h2 : ContinuousOn (fun x => (J_v_dd.value x ei) (E x ei))
          (closure (liftedTube h₀.val)) :=
        ((continuousOn_value J_v_dd).clm_apply continuousOn_const).clm_apply heE
      have h3 : ContinuousOn (fun x => (J_v_d.value x) ((F x ei) ei))
          (closure (liftedTube h₀.val)) :=
        (continuousOn_value J_v_d).clm_apply heF
      exact (h1.add h2).add h3
    have hContP : ContinuousOn (fun x => toDualSymmCLM ((J_q_d.value x).comp (E x)))
        (closure (liftedTube h₀.val)) :=
      toDualSymmCLM.continuous.comp_continuousOn
        ((continuousOn_value J_q_d).clm_comp hContE.continuousOn)
    exact hContSum.sub hContP
  have hValFraw : EqOn J_f_raw.value f_raw (closure (liftedTube h₀.val)) :=
    eqOn_closure_of_continuousOn (continuousOn_value J_f_raw) hContFraw fun x hx =>
      J_f_raw.value_eq hx
  have hPerFraw : ∀ x ∈ liftedClosedTube h₀.val, ∀ n : ℤ, f_raw (x + e2z L n) = f_raw x := by
    intro x hx n
    dsimp only [f_raw, f_coord, E, B, F, J_v_dd, J_v_d, J_q_d]
    simp only [phiMap_add_e2z,
      derivative2_value_liftField_add_e2z hc₀ hp₀ J_v hx n,
      derivative_value_liftField_add_e2z hc₀ hp₀ J_v hx n,
      derivative_value_liftField_add_e2z hc₀ hp₀ J_q hx n,
      fderiv_psiMap_add_e2z (h₀.property.1.of_le (by norm_num)) (h.property.1.of_le (by norm_num)) hp n,
      fderiv2_psiMap_add_e2z (h₀.property.1.of_le (by norm_num)) (h.property.1.of_le (by norm_num)) hp n]
  obtain ⟨f, hLiftF⟩ : ∃ f : Velocity L, EqOn (liftField L f) f_raw (liftedClosedTube h₀.val) :=
    ⟨perField L f_raw, liftField_perField_eqOn hPerFraw⟩
  have hOpenLiftF : EqOn f_raw (liftField L f) (liftedTube h₀.val) := fun x hx =>
    (hLiftF ((liftedClosedTube_eq_closure hc₀ hp₀).symm ▸ subset_closure hx)).symm
  let J_f := J_f_raw.transfer hOpenLiftF
  have hJf_val : EqOn J_f.value (liftField L f) (liftedClosedTube h₀.val) := fun x hx =>
    (hValFraw ((liftedClosedTube_eq_closure hc₀ hp₀).symm ▸ hx)).trans (hLiftF hx).symm
  have hJf_bud : HolderBudget J_f ν (C_f * ‖h - h₀‖ * (Bv + Bq)) :=
    holderBudget_transfer hOpenLiftF hJf_raw_bud
  obtain ⟨Mf, Hf, hBf, hSumf⟩ := hJf_bud
  have hf_holder : HasClosedTubeHolder L h₀.val 7 ν f := ⟨J_f, hJf_val, Mf, Hf, hBf⟩
  have hMomEq : ∀ x ∈ liftedTube h₀.val,
      (-1 : ℝ) • InnerProductSpace.laplacianWithin (liftField L v) (liftedTube h₀.val) x +
        gradientWithin (liftField L qField) (liftedTube h₀.val) x = liftField L f x := by
    intro x hx
    have hxCl : x ∈ liftedClosedTube h₀.val :=
      (liftedClosedTube_eq_closure hc₀ hp₀).symm ▸ subset_closure hx
    have hy : phiMap h₀.val h.val x ∈ liftedTube h.val := mapsTo_phiMap_liftedTube hp₀ hp hx
    have hUmom := hu_mom (phiMap h₀.val h.val x) hy
    rw [laplacianWithin_eq_sum_single (isOpen_liftedTube hc) hy] at hUmom
    rw [laplacianWithin_eq_sum_single (isOpen_liftedTube hc₀) hx]
    have hSumLap : (∑ i : Fin 3, ((fderiv ℝ (fderiv ℝ (liftField L u)) (phiMap h₀.val h.val x))
        (EuclideanSpace.single i 1)) (EuclideanSpace.single i 1)) =
        (∑ i : Fin 3, ((fderiv ℝ (fderiv ℝ (liftField L v)) x)
          (EuclideanSpace.single i 1)) (EuclideanSpace.single i 1)) +
        ∑ i : Fin 3, f_coord i x := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hChain2 := fderiv2_diag_comp_psiMap_at_phiMap hp₀ hc hp
        (h₀.property.1.of_le (by norm_num)) (h.property.1.of_le (by norm_num))
        hu_cont hx (EuclideanSpace.single i 1)
      have hDvOpen : fderiv ℝ (liftField L v) x = J_v_d.value x := by
        rw [← fderivWithin_of_isOpen (isOpen_liftedTube hc₀) hx,
          derivative_value_eq_fderivWithin_open J_v hx]
      have hDDvOpen : fderiv ℝ (fderiv ℝ (liftField L v)) x = J_v_dd.value x :=
        (derivative2_value_eq_fderiv2_open J_v hx).symm
      have hBsplit : B x (EuclideanSpace.single i 1) =
          EuclideanSpace.single i 1 + E x (EuclideanSpace.single i 1) := by
        dsimp [E]; simp
      rw [hChain2]
      dsimp only [f_coord]
      rw [hDvOpen, hDDvOpen]
      have hBi1 : (J_v_dd.value x (B x (EuclideanSpace.single i 1))) (B x (EuclideanSpace.single i 1)) =
          (J_v_dd.value x (EuclideanSpace.single i 1)) (EuclideanSpace.single i 1) +
          (J_v_dd.value x (E x (EuclideanSpace.single i 1))) (B x (EuclideanSpace.single i 1)) +
          (J_v_dd.value x (EuclideanSpace.single i 1)) (E x (EuclideanSpace.single i 1)) := by
        calc (J_v_dd.value x (B x (EuclideanSpace.single i 1))) (B x (EuclideanSpace.single i 1))
            = (J_v_dd.value x (EuclideanSpace.single i 1 + E x (EuclideanSpace.single i 1)))
                (B x (EuclideanSpace.single i 1)) := by rw [hBsplit]
          _ = (J_v_dd.value x (EuclideanSpace.single i 1)) (B x (EuclideanSpace.single i 1)) +
              (J_v_dd.value x (E x (EuclideanSpace.single i 1))) (B x (EuclideanSpace.single i 1)) := by
                rw [map_add, add_apply]
          _ = (J_v_dd.value x (EuclideanSpace.single i 1))
                (EuclideanSpace.single i 1 + E x (EuclideanSpace.single i 1)) +
              (J_v_dd.value x (E x (EuclideanSpace.single i 1))) (B x (EuclideanSpace.single i 1)) := by
                rw [hBsplit]
          _ = _ := by rw [map_add]; abel
      rw [hBi1]; abel
    have hGrad : gradientWithin (liftField L p) (liftedTube h.val) (phiMap h₀.val h.val x) =
        gradientWithin (liftField L qField) (liftedTube h₀.val) x +
          toDualSymmCLM ((J_q_d.value x).comp (E x)) := by
      dsimp [gradientWithin, toDualSymmCLM]
      rw [fderivWithin_of_isOpen (isOpen_liftedTube hc) hy,
        fderivWithin_of_isOpen (isOpen_liftedTube hc₀) hx,
        fderiv_comp_psiMap_at_phiMap hc₀ hp₀ hc hp (h₀.property.1.of_le (by norm_num))
          (h.property.1.of_le (by norm_num)) hp_cont hx]
      have hDqOpen : fderiv ℝ (liftField L qField) x = J_q_d.value x := by
        rw [← fderivWithin_of_isOpen (isOpen_liftedTube hc₀) hx,
          derivative_value_eq_fderivWithin_open J_q hx]
      have hSplit : (fderiv ℝ (liftField L qField) x).comp (B x) =
          fderiv ℝ (liftField L qField) x + (J_q_d.value x).comp (E x) := by
        ext w; dsimp [E]; rw [hDqOpen]; simp [sub_eq_add_neg]
      rw [hSplit, map_add]
    rw [hSumLap, hGrad, smul_add, neg_one_smul, neg_one_smul] at hUmom
    rw [hLiftF hxCl]
    dsimp [f_raw]
    rw [neg_one_smul]
    -- solve `-(Δv) + ∇q = ∑ f_coord - toDualSymmCLM (...)` from `(-(Δv) + -(∑ f_coord)) + (∇q + toDual) = 0`
    exact eq_sub_of_add_eq (by
      have hRearr : (-(∑ i : Fin 3, ((fderiv ℝ (fderiv ℝ (liftField L v)) x)
          (EuclideanSpace.single i 1)) (EuclideanSpace.single i 1)) +
          gradientWithin (liftField L qField) (liftedTube h₀.val) x) +
          toDualSymmCLM ((J_q_d.value x).comp (E x)) - ∑ i : Fin 3, f_coord i x = 0 := by
        calc (-(∑ i : Fin 3, ((fderiv ℝ (fderiv ℝ (liftField L v)) x)
              (EuclideanSpace.single i 1)) (EuclideanSpace.single i 1)) +
              gradientWithin (liftField L qField) (liftedTube h₀.val) x) +
              toDualSymmCLM ((J_q_d.value x).comp (E x)) - ∑ i : Fin 3, f_coord i x
            = ((-(∑ i : Fin 3, ((fderiv ℝ (fderiv ℝ (liftField L v)) x)
                (EuclideanSpace.single i 1)) (EuclideanSpace.single i 1)) +
                -(∑ i : Fin 3, f_coord i x)) +
              (gradientWithin (liftField L qField) (liftedTube h₀.val) x +
                toDualSymmCLM ((J_q_d.value x).comp (E x)))) := by abel
          _ = 0 := hUmom
      exact sub_eq_zero.mp hRearr)
  have hf_equiv : VelocityO2EquivariantOn (closure (tube h₀.val)) f := by
    have hContLF : ContinuousOn (liftField L f) (closure (liftedTube h₀.val)) :=
      (continuousOn_value J_f).congr fun x hx =>
        (hJf_val ((liftedClosedTube_eq_closure hc₀ hp₀).symm ▸ hx)).symm
    have hVcont2 : ContDiffOn ℝ 2 (liftField L v) (liftedTube h₀.val) :=
      J_v.contDiffOn.of_le (by norm_num)
    have hQcont1 : ContDiffOn ℝ 1 (liftField L qField) (liftedTube h₀.val) :=
      J_q.contDiffOn.of_le (by norm_num)
    have hRotEq : ∀ (θ : ℝ), EqOn (fun x => liftField L f (rotation (θ : Real.Angle) x))
        (fun x => rotation (θ : Real.Angle) (liftField L f x)) (closure (liftedTube h₀.val)) := by
      intro θ
      refine eqOn_closure_of_continuousOn ?_ ((rotation (θ : Real.Angle)).continuous.comp_continuousOn hContLF)
        fun x hx => ?_
      · have hMaps : MapsTo (rotation (θ : Real.Angle)) (closure (liftedTube h₀.val))
            (closure (liftedTube h₀.val)) := fun y hy => by
          have hy' : y ∈ liftedClosedTube h₀.val := (liftedClosedTube_eq_closure hc₀ hp₀).symm ▸ hy
          exact (liftedClosedTube_eq_closure hc₀ hp₀).symm ▸
            (mem_liftedClosedTube_rotation hc₀ hp₀ (θ : Real.Angle)).mpr hy'
        exact hContLF.comp (rotation (θ : Real.Angle)).continuous.continuousOn hMaps
      · have hxRot : rotation (θ : Real.Angle) x ∈ liftedTube h₀.val :=
          (mem_liftedTube_rotation hp₀ (θ : Real.Angle)).mpr hx
        rw [← hMomEq _ hxRot, ← hMomEq _ hx]
        have hMaps : MapsTo (rotation (θ : Real.Angle)) (liftedTube h₀.val) (liftedTube h₀.val) :=
          fun _ hy => (mem_liftedTube_rotation hp₀ (θ : Real.Angle)).mpr hy
        have hEquivV : ∀ y ∈ liftedTube h₀.val,
            liftField L v (rotation (θ : Real.Angle) y) = rotation (θ : Real.Angle) (liftField L v y) := by
          intro y hy
          have hyCl : periodicProjection L y ∈ closure (tube h₀.val) := subset_closure hy
          rw [rotation_real]
          exact (hv_equiv (periodicProjection L y) hyCl).1 θ
        have hInvQ : ∀ y ∈ liftedTube h₀.val,
            liftField L qField (rotation (θ : Real.Angle) y) = liftField L qField y := by
          intro y hy
          have hyCl : periodicProjection L y ∈ closure (tube h₀.val) := subset_closure hy
          rw [rotation_real]
          exact (hq_inv (periodicProjection L y) hyCl).1 θ
        rw [laplacianWithin_comp_isometry (rotation (θ : Real.Angle)) (rotation (θ : Real.Angle))
            (isOpen_liftedTube hc₀) hMaps hVcont2 hEquivV hx,
          gradientWithin_comp_isometry (rotation (θ : Real.Angle)) (isOpen_liftedTube hc₀)
            hMaps hQcont1 hInvQ hx]
        simp [map_add]
    have hReflEq : EqOn (fun x => liftField L f (reflection x))
        (fun x => reflection (liftField L f x)) (closure (liftedTube h₀.val)) := by
      refine eqOn_closure_of_continuousOn ?_ (reflection.continuous.comp_continuousOn hContLF)
        fun x hx => ?_
      · have hMaps : MapsTo reflection (closure (liftedTube h₀.val)) (closure (liftedTube h₀.val)) :=
          fun y hy => by
            have hy' : y ∈ liftedClosedTube h₀.val := (liftedClosedTube_eq_closure hc₀ hp₀).symm ▸ hy
            exact (liftedClosedTube_eq_closure hc₀ hp₀).symm ▸
              (mem_liftedClosedTube_reflection hc₀ hp₀).mpr hy'
        exact hContLF.comp reflection.continuous.continuousOn hMaps
      · have hxRefl : reflection x ∈ liftedTube h₀.val := (mem_liftedTube_reflection hp₀).mpr hx
        rw [← hMomEq _ hxRefl, ← hMomEq _ hx]
        have hMaps : MapsTo reflection (liftedTube h₀.val) (liftedTube h₀.val) :=
          fun _ hy => (mem_liftedTube_reflection hp₀).mpr hy
        have hEquivV : ∀ y ∈ liftedTube h₀.val,
            liftField L v (reflection y) = reflection (liftField L v y) := fun y hy =>
          (hv_equiv (periodicProjection L y) (subset_closure hy)).2
        have hInvQ : ∀ y ∈ liftedTube h₀.val,
            liftField L qField (reflection y) = liftField L qField y := fun y hy =>
          (hq_inv (periodicProjection L y) (subset_closure hy)).2
        rw [laplacianWithin_comp_isometry reflection reflection (isOpen_liftedTube hc₀)
            hMaps hVcont2 hEquivV hx,
          gradientWithin_comp_isometry reflection (isOpen_liftedTube hc₀) hMaps hQcont1 hInvQ hx]
        simp [map_add]
    intro q hq
    have hx : cellRep L q ∈ closure (liftedTube h₀.val) := by
      have : cellRep L q ∈ liftedClosedTube h₀.val := by
        change periodicProjection L (cellRep L q) ∈ closure (tube h₀.val)
        rw [periodicProjection_cellRep]
        exact hq
      exact (liftedClosedTube_eq_closure hc₀ hp₀).symm ▸ this
    refine ⟨fun θ => ?_, ?_⟩
    · have h1 := hRotEq θ hx
      change f (periodicProjection L (rotation (θ : Real.Angle) (cellRep L q))) =
          rotation (θ : Real.Angle) (f (periodicProjection L (cellRep L q))) at h1
      rw [rotation_real, ← cellRep_rotation, periodicProjection_cellRep, periodicProjection_cellRep] at h1
      exact h1
    · have h1 := hReflEq hx
      change f (periodicProjection L (reflection (cellRep L q))) =
          reflection (f (periodicProjection L (cellRep L q))) at h1
      rw [← cellRep_reflection, periodicProjection_cellRep, periodicProjection_cellRep] at h1
      exact h1
  exact ⟨f, hf_holder, hf_equiv, closedTubeHolderNorm_le_of_holderData J_f hJf_val ⟨Mf, Hf, hBf, hSumf⟩, hMomEq⟩

private theorem wall_residual_jets {L ν h_max₀ C_mvt C_pert C_w : ℝ} [Fact (0 < L)]
    (hν₀ : 0 ≤ ν) (hν₁ : ν ≤ 1) (h_mvt_nn : 0 ≤ C_mvt) (h_pert_nn : 0 ≤ C_pert) (h_w_nn : 0 ≤ C_w)
    (h₀ : HolderProfile L 10 ν) (hp₀ : ∀ z, 0 < h₀ z)
    (hMax₀ : ∀ z : ℝ, liftCircle L h₀.val z ≤ h_max₀)
    (hMVT₀ : QuasiconvexMVT (liftedTube h₀.val) C_mvt) :
    ∃ C_b ≥ 0, ∀ (h : HolderProfile L 10 ν), (∀ z, 0 < h z) →
      ∀ (J_E : ClosedPatchJets (openStrip (h_max₀ + 1))
          (fun x => fderiv ℝ (psiMap h₀.val h.val) (phiMap h₀.val h.val x) -
            ContinuousLinearMap.id ℝ Cartesian) 9),
        HolderBudget J_E ν (C_pert * ‖h - h₀‖) →
        ∀ (J_n : ClosedPatchJets (univ : Set (ℝ × ℝ)) (wallNormalProd h.val) 8),
          HolderBudget J_n ν C_w →
          ∀ (J_dn : ClosedPatchJets (univ : Set (ℝ × ℝ))
              (fun p => wallNormalProd h.val p - wallNormalProd h₀.val p) 8),
            HolderBudget J_dn ν (C_w * ‖h - h₀‖) →
            ∀ (J_dc : ClosedPatchJets (univ : Set (ℝ × ℝ))
                (fun p => capillaryWall 1 h.val p - capillaryWall 1 h₀.val p) 8),
              HolderBudget J_dc ν (C_w * ‖h - h₀‖) →
              ∀ {u : Velocity L} {p : Pressure L},
                (∀ y ∈ liftedSurface h.val,
                  let n := outwardNormal h.val (periodicProjection L y).1 (y 2)
                  stress 1 (liftField L p y) (fderivWithin ℝ (liftField L u) (liftedClosedTube h.val) y) n =
                    liftField L (capillaryLoad 1 h.val) y) →
                HasClosedTubeHolder L h.val 9 ν u →
                VelocityO2EquivariantOn (closure (tube h₀.val))
                  (fun q => u (fiberMap h₀.val h.val q)) →
                ScalarO2InvariantOn (closure (tube h₀.val))
                  (fun q => p (fiberMap h₀.val h.val q)) →
                HasClosedTubeHolder L h₀.val 9 ν (fun q => u (fiberMap h₀.val h.val q)) →
                HasClosedTubeHolder L h₀.val 8 ν (fun q => p (fiberMap h₀.val h.val q)) →
      ∃ b : PeriodicSpace L → Cartesian,
        VelocityO2EquivariantOn (surface h₀.val) (b - capillaryLoad 1 h₀.val) ∧
        HasWallHolder L h₀.val 8 ν (b - capillaryLoad 1 h₀.val) ∧
        wallHolderNorm L h₀.val 8 ν (b - capillaryLoad 1 h₀.val) ≤
          C_b * ‖h - h₀‖ *
            (1 + closedTubeHolderNorm L h₀.val 9 ν (fun q => u (fiberMap h₀.val h.val q)) +
              closedTubeHolderNorm L h₀.val 8 ν (fun q => p (fiberMap h₀.val h.val q))) ∧
        (∀ x ∈ liftedSurface h₀.val,
          let n₀ := outwardNormal h₀.val (periodicProjection L x).1 (x 2)
          stress 1 (liftField L (fun r => p (fiberMap h₀.val h.val r)) x)
            (fderivWithin ℝ (liftField L fun q => u (fiberMap h₀.val h.val q))
              (liftedClosedTube h₀.val) x) n₀ = liftField L b x) := by
  have hc₀ : Continuous h₀.val := continuous_coinduced_dom.mpr h₀.property.1.continuous
  obtain ⟨C_wallR, hCwR_nn, hWallR⟩ := wallValueCompClosedPatchJets hν₀ hν₁ h₀ hp₀ 8 (by omega : 8 ≤ 7 + 1)
  obtain ⟨C_bilW, hCbilW, hBilW⟩ := exists_closedPatchJets_bilinear (E := ℝ × ℝ) 8
  let cE8 : ℝ := (3 + C_mvt) * C_pert
  let c2a : ℝ := C_bilW * 1 * (C_wallR * 1) * C_w
  let c2b : ℝ := 2 * (C_bilW * 1 * (C_wallR * 1) * C_w)
  let c3 : ℝ := 2 * (C_bilW * 1 * (C_bilW * 1 * (C_wallR * 1) * (C_wallR * cE8)) * C_w)
  let C_b : ℝ := max C_w (max (c2b + c3) c2a)
  refine ⟨C_b, by positivity, ?_⟩
  intro h hp J_E hJE_bud J_n hJn_bud J_dn hJdn_bud J_dc hJdc_bud u p hu_trac hu_9 hv_equiv hq_inv hv_9 hq_8
  have hc : Continuous h.val := continuous_coinduced_dom.mpr h.property.1.continuous
  let v : Velocity L := fun q => u (fiberMap h₀.val h.val q)
  let qField : Pressure L := fun r => p (fiberMap h₀.val h.val r)
  obtain ⟨J_u, hJu_val, _⟩ := closedTubeHolderData_with_eqOn hu_9
  obtain ⟨J_v, hJv_val, hJv_bud⟩ := closedTubeHolderData_with_eqOn hv_9
  obtain ⟨J_q, hJq_val, hJq_bud⟩ := closedTubeHolderData_with_eqOn hq_8
  let Bv := closedTubeHolderNorm L h₀.val 9 ν v
  let Bq := closedTubeHolderNorm L h₀.val 8 ν qField
  let B : Cartesian → (Cartesian →L[ℝ] Cartesian) :=
    fun x => fderiv ℝ (psiMap h₀.val h.val) (phiMap h₀.val h.val x)
  let E : Cartesian → (Cartesian →L[ℝ] Cartesian) :=
    fun x => B x - ContinuousLinearMap.id ℝ Cartesian
  -- Define surface stress field `b_surf` on `Cartesian` and `b := perField L b_surf`
  let b_surf : Cartesian → Cartesian := fun x =>
    stress 1 (liftField L qField x) (J_v.derivative.value x)
      (outwardNormal h₀.val (periodicProjection L x).1 (x 2))
  have hPerBsurf : ∀ x ∈ liftedClosedTube h₀.val, ∀ n : ℤ, b_surf (x + e2z L n) = b_surf x := by
    intro x hx n
    dsimp [b_surf]
    have hZ : ((x 2 + n • L : ℝ) : AddCircle L) = (x 2 : AddCircle L) :=
      QuotientAddGroup.eq.mpr (AddSubgroup.mem_zmultiples_iff.mpr ⟨-n, by simp⟩)
    have hProj : periodicProjection L (x + e2z L n) = periodicProjection L x :=
      periodicProjection_add_e2z L n x
    have hQ : liftField L qField (x + e2z L n) = liftField L qField x := by
      change qField (periodicProjection L (x + e2z L n)) = qField (periodicProjection L x)
      rw [hProj]
    have hN : outwardNormal h₀.val (periodicProjection L (x + e2z L n)).1 (x 2 + n • L) =
        outwardNormal h₀.val (periodicProjection L x).1 (x 2) := by
      rw [hProj]
      exact periodic_add_zsmul (outwardNormal h₀.val (periodicProjection L x).1)
        (outwardNormal_periodic h₀.val (periodicProjection L x).1) (x 2) n
    rw [hQ, derivative_value_liftField_add_e2z hc₀ hp₀ J_v hx n]
    change stress 1 (liftField L qField x) (J_v.derivative.value x)
        (outwardNormal h₀.val (periodicProjection L (x + e2z L n)).1 (x 2 + n • L)) = _
    rw [hN]
  let b : PeriodicSpace L → Cartesian := perField L b_surf
  let δb : PeriodicSpace L → Cartesian := b - capillaryLoad 1 h₀.val
  have hLiftB : EqOn (liftField L b) b_surf (liftedClosedTube h₀.val) :=
    liftField_perField_eqOn hPerBsurf
  have hTraction : ∀ x ∈ liftedSurface h₀.val,
      let n₀ := outwardNormal h₀.val (periodicProjection L x).1 (x 2)
      stress 1 (liftField L qField x) (fderivWithin ℝ (liftField L v) (liftedClosedTube h₀.val) x) n₀ =
        liftField L b x := by
    intro x hx
    have hxCl : x ∈ liftedClosedTube h₀.val := mem_liftedClosedTube_of_mem_liftedSurface hx
    rw [hLiftB hxCl,
      fderivWithin_liftedClosedTube_eq_derivative_value hc₀ (h₀.property.1.of_le (by norm_num))
        hp₀ J_v hJv_val hxCl]
  have hb_equiv : VelocityO2EquivariantOn (surface h₀.val) b := by
    intro r hr
    have hrCl : r ∈ closure (tube h₀.val) := mem_closure_tube_of_mem_surface hr
    have hx : cellRep L r ∈ liftedClosedTube h₀.val := by
      change periodicProjection L (cellRep L r) ∈ closure (tube h₀.val)
      rw [periodicProjection_cellRep]
      exact hrCl
    have hEquivVOpen : ∀ A B : Cartesian ≃ₗᵢ[ℝ] Cartesian,
        (∀ y ∈ liftedTube h₀.val, liftField L v (A y) = B (liftField L v y)) →
        True := fun _ _ _ => trivial
    refine ⟨fun θ => ?_, ?_⟩
    · have hRotOpen : MapsTo (rotation (θ : Real.Angle)) (liftedTube h₀.val) (liftedTube h₀.val) :=
        fun _ hy => (mem_liftedTube_rotation hp₀ (θ : Real.Angle)).mpr hy
      have hEquivV : ∀ y ∈ liftedTube h₀.val,
          liftField L v (rotation (θ : Real.Angle) y) = rotation (θ : Real.Angle) (liftField L v y) := by
        intro y hy
        rw [rotation_real]
        exact (hv_equiv (periodicProjection L y) (subset_closure hy)).1 θ
      have hDv := fderiv_liftField_isometry_closed hc₀ hp₀ (rotation (θ : Real.Angle))
        (rotation (θ : Real.Angle)) hRotOpen J_v hEquivV hx
      have hQ : liftField L qField (rotation (θ : Real.Angle) (cellRep L r)) =
          liftField L qField (cellRep L r) := by
        rw [rotation_real]
        change qField (periodicProjection L (rotateCartesian θ (cellRep L r))) =
          qField (periodicProjection L (cellRep L r))
        rw [← cellRep_rotation]
        simp_rw [periodicProjection_cellRep]
        dsimp only [qField]
        exact (hq_inv r hrCl).1 θ
      have hN : outwardNormal h₀.val (rotateTransverse θ r.1) (cellRep L r 2) =
          rotation (θ : Real.Angle) (outwardNormal h₀.val r.1 (cellRep L r 2)) := by
        rw [rotation_real]
        exact outwardNormal_rotation h₀.val θ r.1 (cellRep L r 2)
      change b_surf (cellRep L (rotateTransverse θ r.1, r.2)) =
        rotateCartesian θ (b_surf (cellRep L r))
      rw [cellRep_rotation, ← rotation_real θ]
      dsimp [b_surf]
      have hProjRot : (periodicProjection L (rotation (θ : Real.Angle) (cellRep L r))).1 =
          rotateTransverse θ r.1 := by
        rw [rotation_real, ← cellRep_rotation, periodicProjection_cellRep]
      have hZRot : (rotation (θ : Real.Angle) (cellRep L r)) 2 = (cellRep L r) 2 := by
        rw [rotation_real]; rfl
      have hProjId : (periodicProjection L (cellRep L r)).1 = r.1 :=
        congrArg Prod.fst (periodicProjection_cellRep r)
      rw [hProjRot, hZRot, hProjId, hQ, hDv, hN, stress_conj_isometry, rotation_real]
    · have hReflOpen : MapsTo reflection (liftedTube h₀.val) (liftedTube h₀.val) :=
        fun _ hy => (mem_liftedTube_reflection hp₀).mpr hy
      have hEquivV : ∀ y ∈ liftedTube h₀.val, liftField L v (reflection y) = reflection (liftField L v y) :=
        fun y hy => (hv_equiv (periodicProjection L y) (subset_closure hy)).2
      have hDv := fderiv_liftField_isometry_closed hc₀ hp₀ reflection reflection hReflOpen J_v hEquivV hx
      have hQ : liftField L qField (reflection (cellRep L r)) = liftField L qField (cellRep L r) := by
        change qField (periodicProjection L (reflection (cellRep L r))) =
          qField (periodicProjection L (cellRep L r))
        rw [← cellRep_reflection]
        simp_rw [periodicProjection_cellRep]
        dsimp only [qField]
        exact (hq_inv r hrCl).2
      have hN : outwardNormal h₀.val (WithLp.toLp 2 ![r.1 0, -r.1 1]) (cellRep L r 2) =
          reflection (outwardNormal h₀.val r.1 (cellRep L r 2)) :=
        outwardNormal_reflection h₀.val r.1 (cellRep L r 2)
      change b_surf (cellRep L (WithLp.toLp 2 ![r.1 0, -r.1 1], r.2)) =
        reflection (b_surf (cellRep L r))
      rw [cellRep_reflection]
      dsimp [b_surf]
      have hProjRefl : (periodicProjection L (reflection (cellRep L r))).1 =
          WithLp.toLp 2 ![r.1 0, -r.1 1] := by
        rw [← cellRep_reflection, periodicProjection_cellRep]
      have hZRefl : (reflection (cellRep L r)) 2 = (cellRep L r) 2 := by
        simp [reflection_apply]
      have hProjId : (periodicProjection L (cellRep L r)).1 = r.1 :=
        congrArg Prod.fst (periodicProjection_cellRep r)
      rw [hProjRefl, hZRefl, hProjId, hQ, hDv, hN, stress_conj_isometry]
  have hδb_equiv : VelocityO2EquivariantOn (surface h₀.val) δb := by
    intro r hr
    have h1 := hb_equiv r hr
    have h2 := velocityO2EquivariantOn_capillaryLoad 1 h₀.val r hr
    refine ⟨fun θ => ?_, ?_⟩
    · change b (rotateTransverse θ r.1, r.2) - capillaryLoad 1 h₀.val (rotateTransverse θ r.1, r.2) =
        rotateCartesian θ (b r - capillaryLoad 1 h₀.val r)
      rw [h1.1 θ, h2.1 θ]
      simp only [← rotation_real, ← map_sub]
    · change b (WithLp.toLp 2 ![r.1 0, -r.1 1], r.2) -
          capillaryLoad 1 h₀.val (WithLp.toLp 2 ![r.1 0, -r.1 1], r.2) =
        reflection (b r - capillaryLoad 1 h₀.val r)
      rw [h1.2, h2.2]
      ext i
      fin_cases i
      all_goals simp [reflection_apply]
      all_goals ring
  -- Now construct `ClosedPatchJets univ (wallPullback L h₀.val δb) 8`
  obtain ⟨J_E_tube, hJE_tube_val, hJE_tube_bud⟩ :=
    closedPatchJets_mono_openStrip hc₀ hp₀ (fun z => lt_of_le_of_lt (hMax₀ z) (lt_add_one _)) J_E hJE_bud
  let J_E_8 := closedPatchJetsOfLe J_E_tube (by omega : 8 ≤ 9)
  have hJE_8_bud : HolderBudget J_E_8 ν (cE8 * ‖h - h₀‖) :=
    holderBudget_mono (closedPatchJets_ofLe_tube hMVT₀ (by omega : 8 ≤ 9) J_E_tube hν₀ hν₁ hJE_tube_bud)
      (le_of_eq (by dsimp [cE8]; ring))
  obtain ⟨Jw_q_raw, hJwq_raw⟩ := hWallR J_q hJq_bud
  have hEqWq : EqOn (fun q : ℝ × ℝ => J_q.value (wallParam (liftCircle L h₀.val) q.1 q.2))
      (fun q : ℝ × ℝ => liftField L qField (wallParam (liftCircle L h₀.val) q.1 q.2)) univ := by
    intro q _
    have hMem : wallParam (liftCircle L h₀.val) q.1 q.2 ∈ liftedClosedTube h₀.val := by
      rw [liftedClosedTube_eq_closure hc₀ hp₀, ← cylParam_one]
      exact cylParam_mem_liftedClosedTube hc₀ hp₀ zero_le_one le_rfl q
    exact hJq_val hMem
  let Jw_q := Jw_q_raw.transfer hEqWq
  have hJwq : HolderBudget Jw_q ν (C_wallR * Bq) := holderBudget_transfer hEqWq hJwq_raw
  obtain ⟨Jw_dv, hJwdv⟩ := hWallR J_v.derivative (holderBudget_derivative hJv_bud)
  obtain ⟨Jw_E_raw, hJwE_raw⟩ := hWallR J_E_8 hJE_8_bud
  have hEqWE : EqOn (fun q : ℝ × ℝ => J_E_8.value (wallParam (liftCircle L h₀.val) q.1 q.2))
      (fun q : ℝ × ℝ => E (wallParam (liftCircle L h₀.val) q.1 q.2)) univ := by
    intro q _
    have hMem : wallParam (liftCircle L h₀.val) q.1 q.2 ∈ liftedClosedTube h₀.val := by
      rw [liftedClosedTube_eq_closure hc₀ hp₀, ← cylParam_one]
      exact cylParam_mem_liftedClosedTube hc₀ hp₀ zero_le_one le_rfl q
    exact hJE_tube_val hMem
  let Jw_E := Jw_E_raw.transfer hEqWE
  have hJwE : HolderBudget Jw_E ν (C_wallR * (cE8 * ‖h - h₀‖)) :=
    holderBudget_transfer hEqWE hJwE_raw
  let lsmulCart : ℝ →L[ℝ] Cartesian →L[ℝ] Cartesian := ContinuousLinearMap.lsmul ℝ ℝ
  have hLsmulCart : ∀ a : ℝ, ∀ w : Cartesian, ‖lsmulCart a w‖ ≤ 1 * ‖a‖ * ‖w‖ := fun a w => by
    change ‖a • w‖ ≤ 1 * ‖a‖ * ‖w‖; rw [one_mul, norm_smul]
  have hStrainNorm : ∀ A : Cartesian →L[ℝ] Cartesian, ∀ w : Cartesian, ‖strainBil A w‖ ≤ 1 * ‖A‖ * ‖w‖ :=
    norm_strainBil_le
  let compBil := ContinuousLinearMap.compL ℝ Cartesian Cartesian Cartesian
  have hCompNorm : ∀ (A B : Cartesian →L[ℝ] Cartesian), ‖compBil A B‖ ≤ 1 * ‖A‖ * ‖B‖ := fun A B => by
    change ‖A.comp B‖ ≤ 1 * ‖A‖ * ‖B‖; rw [one_mul]; exact opNorm_comp_le A B
  let Jw_negq := closedPatchJetsCompCLM (-ContinuousLinearMap.id ℝ ℝ) Jw_q
  have hJw_negq : HolderBudget Jw_negq ν (C_wallR * Bq) :=
    holderBudget_mono (holderBudget_closedPatchJetsCompCLM (-ContinuousLinearMap.id ℝ ℝ) hJwq)
      (mul_le_of_le_one_left (mul_nonneg hCwR_nn (closedTubeHolderNorm_nonneg qField))
        (by rw [norm_neg]; exact ContinuousLinearMap.norm_id_le))
  obtain ⟨Jw_2a, hJw2a⟩ := hBilW lsmulCart 1 zero_le_one hLsmulCart convex_univ Jw_negq J_dn
    hν₀ hν₁ hJw_negq hJdn_bud
  obtain ⟨Jw_2b_raw, hJw2b_raw⟩ := hBilW strainBil 1 zero_le_one hStrainNorm convex_univ Jw_dv J_dn
    hν₀ hν₁ hJwdv hJdn_bud
  let Jw_2b := closedPatchJetsCompCLM ((2 : ℝ) • ContinuousLinearMap.id ℝ Cartesian) Jw_2b_raw
  have hJw2b : HolderBudget Jw_2b ν (c2b * ‖h - h₀‖ * Bv) := by
    have h2 : ‖(2 : ℝ) • ContinuousLinearMap.id ℝ Cartesian‖ ≤ 2 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      exact mul_le_of_le_one_right (by norm_num) ContinuousLinearMap.norm_id_le
    refine holderBudget_mono (holderBudget_closedPatchJetsCompCLM _ hJw2b_raw) ?_
    have hNn : 0 ≤ C_bilW * 1 * (C_wallR * Bv) * (C_w * ‖h - h₀‖) :=
      mul_nonneg (mul_nonneg (mul_nonneg hCbilW zero_le_one)
        (mul_nonneg hCwR_nn (closedTubeHolderNorm_nonneg v)))
        (mul_nonneg h_w_nn (norm_nonneg _))
    have h1 := mul_le_mul_of_nonneg_right h2 hNn
    exact h1.trans_eq (by dsimp [c2b]; ring)
  obtain ⟨Jw_dvE, hJwdvE⟩ := hBilW compBil 1 zero_le_one hCompNorm convex_univ Jw_dv Jw_E
    hν₀ hν₁ hJwdv hJwE
  obtain ⟨Jw_3_raw, hJw3_raw⟩ := hBilW strainBil 1 zero_le_one hStrainNorm convex_univ Jw_dvE J_n
    hν₀ hν₁ hJwdvE hJn_bud
  let Jw_3 := closedPatchJetsCompCLM ((2 : ℝ) • ContinuousLinearMap.id ℝ Cartesian) Jw_3_raw
  have hJw3 : HolderBudget Jw_3 ν (c3 * ‖h - h₀‖ * Bv) := by
    have h2 : ‖(2 : ℝ) • ContinuousLinearMap.id ℝ Cartesian‖ ≤ 2 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      exact mul_le_of_le_one_right (by norm_num) ContinuousLinearMap.norm_id_le
    refine holderBudget_mono (holderBudget_closedPatchJetsCompCLM _ hJw3_raw) ?_
    have hcE8_nn : 0 ≤ cE8 := mul_nonneg (by linarith) h_pert_nn
    have hB1 : 0 ≤ C_wallR * Bv := mul_nonneg hCwR_nn (closedTubeHolderNorm_nonneg v)
    have hB2 : 0 ≤ C_wallR * (cE8 * ‖h - h₀‖) :=
      mul_nonneg hCwR_nn (mul_nonneg hcE8_nn (norm_nonneg _))
    have hB3 : 0 ≤ C_bilW * 1 * (C_wallR * Bv) * (C_wallR * (cE8 * ‖h - h₀‖)) :=
      mul_nonneg (mul_nonneg (mul_nonneg hCbilW zero_le_one) hB1) hB2
    have hNn : 0 ≤ C_bilW * 1 * (C_bilW * 1 * (C_wallR * Bv) * (C_wallR * (cE8 * ‖h - h₀‖))) * C_w :=
      mul_nonneg (mul_nonneg (mul_nonneg hCbilW zero_le_one) hB3) h_w_nn
    have h1 := mul_le_mul_of_nonneg_right h2 hNn
    exact h1.trans_eq (by dsimp [c3]; ring)
  let Jw_err := closedPatchJetsAdd (closedPatchJetsAdd Jw_2a Jw_2b) Jw_3
  let Jw_negErr := closedPatchJetsCompCLM (-ContinuousLinearMap.id ℝ Cartesian) Jw_err
  let Jw_tot := closedPatchJetsAdd J_dc Jw_negErr
  have hEqWall : EqOn
      (fun q : ℝ × ℝ =>
        (capillaryWall 1 h.val q - capillaryWall 1 h₀.val q) +
          (-ContinuousLinearMap.id ℝ Cartesian)
            (lsmulCart ((-ContinuousLinearMap.id ℝ ℝ) (liftField L qField (wallParam (liftCircle L h₀.val) q.1 q.2)))
                (wallNormalProd h.val q - wallNormalProd h₀.val q) +
              ((2 : ℝ) • ContinuousLinearMap.id ℝ Cartesian)
                (strainBil (J_v.derivative.value (wallParam (liftCircle L h₀.val) q.1 q.2))
                  (wallNormalProd h.val q - wallNormalProd h₀.val q)) +
              ((2 : ℝ) • ContinuousLinearMap.id ℝ Cartesian)
                (strainBil ((J_v.derivative.value (wallParam (liftCircle L h₀.val) q.1 q.2)).comp
                    (E (wallParam (liftCircle L h₀.val) q.1 q.2)))
                  (wallNormalProd h.val q))))
      (wallPullback L h₀.val δb) univ := fun q _ => by
    let x := wallParam (liftCircle L h₀.val) q.1 q.2
    let y := phiMap h₀.val h.val x
    have hxSurf : x ∈ liftedSurface h₀.val := wallParam_mem_liftedSurface hc₀ hp₀ q
    have hxCl : x ∈ liftedClosedTube h₀.val := mem_liftedClosedTube_of_mem_liftedSurface hxSurf
    have hyEq : y = wallParam (liftCircle L h.val) q.1 q.2 := phiMap_wallParam hp₀ q.1 q.2
    have hySurf : y ∈ liftedSurface h.val := hyEq ▸ wallParam_mem_liftedSurface hc hp q
    have hTracY := hu_trac y hySurf
    have hDerY : fderivWithin ℝ (liftField L u) (liftedClosedTube h.val) y =
        (J_v.derivative.value x).comp (B x) :=
      pullback_fderiv_closed hc₀ hp₀ hc hp (h₀.property.1.of_le (by norm_num))
        (h.property.1.of_le (by norm_num)) J_u hJu_val J_v hxCl
    have hQxy : liftField L p y = liftField L qField x := by
      change p (periodicProjection L (phiMap h₀.val h.val x)) = p (fiberMap h₀.val h.val (periodicProjection L x))
      rw [periodicProjection_phiMap]
    have hNy : outwardNormal h.val (periodicProjection L y).1 (y 2) = wallNormalProd h.val q := by
      rw [hyEq]
      have hz : (wallParam (liftCircle L h.val) q.1 q.2) 2 = q.2 := rfl
      rw [hz]
      ext i; fin_cases i
      · change (liftCircle L h.val q.2 * Real.cos q.1 / liftCircle L h.val q.2) /
            Real.sqrt (1 + deriv (liftCircle L h.val) q.2 ^ 2) =
          Real.cos q.1 / normalFactor (liftCircle L h.val) q.2
        rw [mul_div_cancel_left₀ (Real.cos q.1) (show liftCircle L h.val q.2 ≠ 0 from (hp _).ne'), normalFactor]
      · change (liftCircle L h.val q.2 * Real.sin q.1 / liftCircle L h.val q.2) /
            Real.sqrt (1 + deriv (liftCircle L h.val) q.2 ^ 2) =
          Real.sin q.1 / normalFactor (liftCircle L h.val) q.2
        rw [mul_div_cancel_left₀ (Real.sin q.1) (show liftCircle L h.val q.2 ≠ 0 from (hp _).ne'), normalFactor]
      · rfl
    have hNx : outwardNormal h₀.val (periodicProjection L x).1 (x 2) = wallNormalProd h₀.val q := by
      have hz : x 2 = q.2 := rfl
      rw [hz]
      ext i; fin_cases i
      · change (liftCircle L h₀.val q.2 * Real.cos q.1 / liftCircle L h₀.val q.2) /
            Real.sqrt (1 + deriv (liftCircle L h₀.val) q.2 ^ 2) =
          Real.cos q.1 / normalFactor (liftCircle L h₀.val) q.2
        rw [mul_div_cancel_left₀ (Real.cos q.1) (show liftCircle L h₀.val q.2 ≠ 0 from (hp₀ _).ne'), normalFactor]
      · change (liftCircle L h₀.val q.2 * Real.sin q.1 / liftCircle L h₀.val q.2) /
            Real.sqrt (1 + deriv (liftCircle L h₀.val) q.2 ^ 2) =
          Real.sin q.1 / normalFactor (liftCircle L h₀.val) q.2
        rw [mul_div_cancel_left₀ (Real.sin q.1) (show liftCircle L h₀.val q.2 ≠ 0 from (hp₀ _).ne'), normalFactor]
      · rfl
    have hCapY : liftField L (capillaryLoad 1 h.val) y = capillaryWall 1 h.val q := by
      rw [hyEq]
      simpa [wallPullback, capillaryWall, wallNormalProd] using wallPullback_capillaryLoad 1 h.val hp q
    have hCapX : liftField L (capillaryLoad 1 h₀.val) x = capillaryWall 1 h₀.val q := by
      dsimp [x]
      simpa [wallPullback, capillaryWall, wallNormalProd] using wallPullback_capillaryLoad 1 h₀.val hp₀ q
    dsimp only at hTracY
    rw [hDerY, hQxy, hNy, hCapY] at hTracY
    have hBsplit : (J_v.derivative.value x).comp (B x) =
        J_v.derivative.value x + (J_v.derivative.value x).comp (E x) := by
      ext w; dsimp [E]; simp [sub_eq_add_neg]
    have hStressSplit : stress 1 (liftField L qField x) (J_v.derivative.value x + (J_v.derivative.value x).comp (E x))
        (wallNormalProd h.val q) =
        stress 1 (liftField L qField x) (J_v.derivative.value x) (wallNormalProd h.val q) +
          (2 : ℝ) • strainBil ((J_v.derivative.value x).comp (E x)) (wallNormalProd h.val q) := by
      dsimp [stress, strainBil]
      rw [show strain (J_v.derivative.value x + (J_v.derivative.value x).comp (E x)) =
        strain (J_v.derivative.value x) + strain ((J_v.derivative.value x).comp (E x)) from
        map_add strainCLM _ _]
      simp only [add_apply, smul_apply, id_apply, mul_one, smul_add]
      abel
    rw [hBsplit, hStressSplit] at hTracY
    have hWallDiff : stress 1 (liftField L qField x) (J_v.derivative.value x) (wallNormalProd h.val q) -
        stress 1 (liftField L qField x) (J_v.derivative.value x) (wallNormalProd h₀.val q) =
        (-(liftField L qField x)) • (wallNormalProd h.val q - wallNormalProd h₀.val q) +
          (2 : ℝ) • strainBil (J_v.derivative.value x) (wallNormalProd h.val q - wallNormalProd h₀.val q) := by
      rw [← map_sub]
      dsimp [stress, strainBil]
      simp [mul_one, show ∀ T, strainCLM T = strain T from fun _ => rfl]
    have hPB : wallPullback L h₀.val δb q = b_surf x - capillaryWall 1 h₀.val q := by
      change liftField L b x - liftField L (capillaryLoad 1 h₀.val) x = _
      rw [hLiftB hxCl, hCapX]
    rw [hPB]
    dsimp only [b_surf]
    rw [hNx]
    simp only [neg_apply, id_apply, smul_apply, lsmulCart, lsmul_apply]
    calc (capillaryWall 1 h.val q - capillaryWall 1 h₀.val q) +
          -(-(liftField L qField x) • (wallNormalProd h.val q - wallNormalProd h₀.val q) +
            (2 : ℝ) • strainBil (J_v.derivative.value x) (wallNormalProd h.val q - wallNormalProd h₀.val q) +
            (2 : ℝ) • strainBil ((J_v.derivative.value x).comp (E x)) (wallNormalProd h.val q))
        = (capillaryWall 1 h.val q - (2 : ℝ) • strainBil ((J_v.derivative.value x).comp (E x)) (wallNormalProd h.val q) -
            (-(liftField L qField x) • (wallNormalProd h.val q - wallNormalProd h₀.val q) +
              (2 : ℝ) • strainBil (J_v.derivative.value x) (wallNormalProd h.val q - wallNormalProd h₀.val q))) -
            capillaryWall 1 h₀.val q := by abel
      _ = (stress 1 (liftField L qField x) (J_v.derivative.value x) (wallNormalProd h.val q) -
            (-(liftField L qField x) • (wallNormalProd h.val q - wallNormalProd h₀.val q) +
              (2 : ℝ) • strainBil (J_v.derivative.value x) (wallNormalProd h.val q - wallNormalProd h₀.val q))) -
            capillaryWall 1 h₀.val q := by
          rw [← hTracY]; abel
      _ = stress 1 (liftField L qField x) (J_v.derivative.value x) (wallNormalProd h₀.val q) -
            capillaryWall 1 h₀.val q := by
          rw [← hWallDiff]; abel
  let Jw := Jw_tot.transfer hEqWall
  have hJw_bud : HolderBudget Jw ν (C_b * ‖h - h₀‖ * (1 + Bv + Bq)) := by
    have hErr : HolderBudget Jw_err ν (c2a * ‖h - h₀‖ * Bq + (c2b + c3) * ‖h - h₀‖ * Bv) := by
      refine holderBudget_mono (holderBudget_addClosedPatchJets
        (holderBudget_addClosedPatchJets hJw2a hJw2b) hJw3) (le_of_eq ?_)
      dsimp [c2a, c2b, c3]; ring
    have hc2a_nn : 0 ≤ c2a := by dsimp [c2a]; positivity
    have hc2b_nn : 0 ≤ c2b := by dsimp [c2b]; positivity
    have hcE8_nn : 0 ≤ cE8 := mul_nonneg (by linarith) h_pert_nn
    have hc3_nn : 0 ≤ c3 := by dsimp [c3]; positivity
    have hErr_nn : 0 ≤ c2a * ‖h - h₀‖ * Bq + (c2b + c3) * ‖h - h₀‖ * Bv :=
      add_nonneg
        (mul_nonneg (mul_nonneg hc2a_nn (norm_nonneg _)) (closedTubeHolderNorm_nonneg qField))
        (mul_nonneg (mul_nonneg (add_nonneg hc2b_nn hc3_nn) (norm_nonneg _)) (closedTubeHolderNorm_nonneg v))
    have hNegErr : HolderBudget Jw_negErr ν (c2a * ‖h - h₀‖ * Bq + (c2b + c3) * ‖h - h₀‖ * Bv) :=
      holderBudget_mono (holderBudget_closedPatchJetsCompCLM _ hErr)
        (mul_le_of_le_one_left hErr_nn
          (by rw [norm_neg]; exact ContinuousLinearMap.norm_id_le))
    refine holderBudget_transfer hEqWall (holderBudget_mono
      (holderBudget_addClosedPatchJets hJdc_bud hNegErr) ?_)
    have hcW : C_w ≤ C_b := le_max_left _ _
    have hc23 : c2b + c3 ≤ C_b := (le_max_left _ _).trans (le_max_right _ _)
    have hc2a : c2a ≤ C_b := (le_max_right _ _).trans (le_max_right _ _)
    have h1 : C_w * ‖h - h₀‖ ≤ C_b * ‖h - h₀‖ * 1 := by
      rw [mul_one]; exact mul_le_mul_of_nonneg_right hcW (norm_nonneg _)
    have h2 : (c2b + c3) * ‖h - h₀‖ * Bv ≤ C_b * ‖h - h₀‖ * Bv :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc23 (norm_nonneg _))
        (closedTubeHolderNorm_nonneg v)
    have h3 : c2a * ‖h - h₀‖ * Bq ≤ C_b * ‖h - h₀‖ * Bq :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc2a (norm_nonneg _))
        (closedTubeHolderNorm_nonneg qField)
    linarith
  obtain ⟨Mw, Hw, hBw, hSumw⟩ := hJw_bud
  exact ⟨b, hδb_equiv, ⟨Jw, Mw, Hw, hBw⟩, wallHolderNorm_le_of_budget Jw ⟨Mw, Hw, hBw, hSumw⟩, hTraction⟩

private theorem axial_residual_bound {L ν h_max₀ C_pert : ℝ} [Fact (0 < L)]
    (h_pert_nn : 0 ≤ C_pert) (h₀ : HolderProfile L 10 ν) (hp₀ : ∀ z, 0 < h₀ z)
    (hMax₀ : ∀ z : ℝ, liftCircle L h₀.val z ≤ h_max₀) :
    ∃ C_c ≥ 0, ∀ (h : HolderProfile L 10 ν), (∀ z, 0 < h z) →
      (∀ z : ℝ, |ratioFn h₀.val h.val z ^ 2 - 1| ≤ C_pert * ‖h - h₀‖) →
      ∀ {u : Velocity L},
        (∫ y in fundamentalTube h.val, (liftField L u y).ofLp 2) = 0 →
        HasClosedTubeHolder L h₀.val 9 ν (fun q => u (fiberMap h₀.val h.val q)) →
      |(∫ x in fundamentalTube h₀.val,
          (liftField L fun q => u (fiberMap h₀.val h.val q)) x 2)| ≤
        C_c * ‖h - h₀‖ *
          closedTubeHolderNorm L h₀.val 9 ν (fun q => u (fiberMap h₀.val h.val q)) := by
  have hc₀ : Continuous h₀.val := continuous_coinduced_dom.mpr h₀.property.1.continuous
  have hR_nn : 0 ≤ h_max₀ := le_trans (hp₀ 0).le (hMax₀ 0)
  have hVolFin : volume (fundamentalTube h₀.val) < ⊤ :=
    volume_fundamentalTube_lt_top (Fact.out : 0 < L) hR_nn hMax₀
  let C_c : ℝ := volume.real (fundamentalTube h₀.val) * C_pert
  refine ⟨C_c, mul_nonneg ENNReal.toReal_nonneg h_pert_nn, ?_⟩
  intro h hp hA2Pt u hu_ax hv_9
  have hc : Continuous h.val := continuous_coinduced_dom.mpr h.property.1.continuous
  let v : Velocity L := fun q => u (fiberMap h₀.val h.val q)
  let Bv := closedTubeHolderNorm L h₀.val 9 ν v
  have hVeq : liftField L v = fun x => liftField L u (phiMap h₀.val h.val x) := by
    funext x; exact congrArg u (periodicProjection_phiMap h₀.val h.val x).symm
  have hImg : phiMap h₀.val h.val '' fundamentalTube h₀.val = fundamentalTube h.val := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨mapsTo_phiMap_liftedTube hp₀ hp hx.1, hx.2⟩
    · intro hy
      refine ⟨psiMap h₀.val h.val y, ⟨mapsTo_phiMap_liftedTube hp hp₀ hy.1, hy.2⟩,
        phiMap_psiMap hp₀ hp y⟩
  have hMeas : MeasurableSet (fundamentalTube h₀.val) := measurableSet_fundamentalTube hc₀
  have hFderiv : ∀ x ∈ fundamentalTube h₀.val,
      HasFDerivWithinAt (phiMap h₀.val h.val)
        (radialDifferential (ratioFn h₀.val h.val (x 2)) (deriv (ratioFn h₀.val h.val) (x 2)) x)
        (fundamentalTube h₀.val) x := by
    intro x _
    have hD := ((contDiff_radialMap (h.property.1.div h₀.property.1 fun z => (hp₀ _).ne')).differentiable
      (by norm_num) x).hasFDerivAt
    change HasFDerivAt (phiMap h₀.val h.val) (fderiv ℝ (phiMap h₀.val h.val) x) x at hD
    rw [fderiv_phiMap (h₀.property.1.of_le (by norm_num)) (h.property.1.of_le (by norm_num)) hp₀ x] at hD
    exact hD.hasFDerivWithinAt
  have hInj : InjOn (phiMap h₀.val h.val) (fundamentalTube h₀.val) := by
    intro x _ y _ hxy
    have := congrArg (psiMap h₀.val h.val) hxy
    simpa [psiMap_phiMap hp₀ hp] using this
  have hCov := integral_image_eq_integral_abs_det_fderiv_smul volume hMeas hFderiv hInj
    (fun y => (liftField L u y).ofLp 2)
  rw [hImg, hu_ax] at hCov
  have hPushZero : (∫ x in fundamentalTube h₀.val,
      ratioFn h₀.val h.val (x 2) ^ 2 * (liftField L v x).ofLp 2) = 0 := by
    refine (setIntegral_congr_fun hMeas fun x _ => ?_).trans hCov.symm
    rw [det_radialDifferential, abs_of_nonneg (sq_nonneg _), smul_eq_mul, hVeq]
  have hMeasV2 : AEStronglyMeasurable (fun x => (liftField L v x).ofLp 2)
      (volume.restrict (fundamentalTube h₀.val)) := by
    obtain ⟨J_v, _, _⟩ := closedTubeHolderData_with_eqOn hv_9
    have hContV : ContinuousOn (fun x => (liftField L v x).ofLp 2) (liftedTube h₀.val) :=
      (EuclideanSpace.proj (2 : Fin 3)).continuous.comp_continuousOn J_v.contDiffOn.continuousOn
    exact (hContV.mono fun _ hx => hx.1).aestronglyMeasurable hMeas
  have hInt1 : IntegrableOn (fun x => (liftField L v x).ofLp 2) (fundamentalTube h₀.val) volume := by
    refine integrableOn_univ.mp (Measure.integrableOn_of_bounded (M := Bv) (by simpa using hVolFin.ne) hMeasV2 ?_)
    rw [Measure.restrict_univ]
    refine ae_restrict_of_forall_mem hMeas fun x hx => ?_
    have hxCl : x ∈ liftedClosedTube h₀.val :=
      (liftedClosedTube_eq_closure hc₀ hp₀).symm ▸ subset_closure hx.1
    rw [Real.norm_eq_abs]
    exact (PiLp.norm_apply_le _ 2).trans (norm_liftField_le_closedTubeHolderNorm hc₀ hp₀ hv_9 hxCl)
  have hInt2 : IntegrableOn (fun x => ratioFn h₀.val h.val (x 2) ^ 2 * (liftField L v x).ofLp 2)
      (fundamentalTube h₀.val) volume := by
    have hContRat : Continuous (fun x : Cartesian => ratioFn h₀.val h.val (x 2) ^ 2) :=
      (((continuous_coinduced_dom.mpr h.property.1.continuous).div
        hc₀ fun z => (hp₀ _).ne').comp continuous_coinduced_rng |>.comp
        (EuclideanSpace.proj (2 : Fin 3)).continuous).pow 2
    have hMeasP : AEStronglyMeasurable
        (fun x => ratioFn h₀.val h.val (x 2) ^ 2 * (liftField L v x).ofLp 2)
        (volume.restrict (fundamentalTube h₀.val)) :=
      (hContRat.aestronglyMeasurable).mul hMeasV2
    refine integrableOn_univ.mp (Measure.integrableOn_of_bounded (M := (1 + C_pert * ‖h - h₀‖) * Bv)
      (by simpa using hVolFin.ne) hMeasP ?_)
    rw [Measure.restrict_univ]
    refine ae_restrict_of_forall_mem hMeas fun x hx => ?_
    have hxCl : x ∈ liftedClosedTube h₀.val :=
      (liftedClosedTube_eq_closure hc₀ hp₀).symm ▸ subset_closure hx.1
    have hRatBd : |ratioFn h₀.val h.val (x 2) ^ 2| ≤ 1 + C_pert * ‖h - h₀‖ := by
      have h1 := hA2Pt (x 2)
      linarith [(abs_le.mp h1).2, show |ratioFn h₀.val h.val (x 2) ^ 2| = ratioFn h₀.val h.val (x 2) ^ 2 from
        abs_of_nonneg (sq_nonneg _)]
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul hRatBd
      ((PiLp.norm_apply_le _ 2).trans (norm_liftField_le_closedTubeHolderNorm hc₀ hp₀ hv_9 hxCl))
      (abs_nonneg _) (by positivity)
  have hDiffInt : (∫ x in fundamentalTube h₀.val, (liftField L v x).ofLp 2) =
      ∫ x in fundamentalTube h₀.val, (1 - ratioFn h₀.val h.val (x 2) ^ 2) * (liftField L v x).ofLp 2 := by
    calc (∫ x in fundamentalTube h₀.val, (liftField L v x).ofLp 2)
        = (∫ x in fundamentalTube h₀.val, (liftField L v x).ofLp 2) -
            (∫ x in fundamentalTube h₀.val, ratioFn h₀.val h.val (x 2) ^ 2 * (liftField L v x).ofLp 2) := by
          rw [hPushZero, sub_zero]
      _ = ∫ x in fundamentalTube h₀.val,
            ((liftField L v x).ofLp 2 - ratioFn h₀.val h.val (x 2) ^ 2 * (liftField L v x).ofLp 2) :=
          (integral_sub hInt1 hInt2).symm
      _ = ∫ x in fundamentalTube h₀.val,
            (1 - ratioFn h₀.val h.val (x 2) ^ 2) * (liftField L v x).ofLp 2 := by
          refine setIntegral_congr_fun hMeas fun x _ => by ring
  rw [hDiffInt]
  have hNormInt : |∫ x in fundamentalTube h₀.val,
        (1 - ratioFn h₀.val h.val (x 2) ^ 2) * (liftField L v x).ofLp 2| ≤
      ∫ x in fundamentalTube h₀.val,
        |(1 - ratioFn h₀.val h.val (x 2) ^ 2) * (liftField L v x).ofLp 2| := by
    calc |∫ x in fundamentalTube h₀.val,
            (1 - ratioFn h₀.val h.val (x 2) ^ 2) * (liftField L v x).ofLp 2|
        = ‖∫ x in fundamentalTube h₀.val,
            (1 - ratioFn h₀.val h.val (x 2) ^ 2) * (liftField L v x).ofLp 2‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∫ x in fundamentalTube h₀.val,
            ‖(1 - ratioFn h₀.val h.val (x 2) ^ 2) * (liftField L v x).ofLp 2‖ :=
          norm_integral_le_integral_norm _
      _ = ∫ x in fundamentalTube h₀.val,
            |(1 - ratioFn h₀.val h.val (x 2) ^ 2) * (liftField L v x).ofLp 2| := by
          simp_rw [Real.norm_eq_abs]
  have hPt : ∀ x ∈ fundamentalTube h₀.val,
      |(1 - ratioFn h₀.val h.val (x 2) ^ 2) * (liftField L v x).ofLp 2| ≤ C_pert * ‖h - h₀‖ * Bv := by
    intro x hx
    have hxCl : x ∈ liftedClosedTube h₀.val :=
      (liftedClosedTube_eq_closure hc₀ hp₀).symm ▸ subset_closure hx.1
    rw [abs_mul, abs_sub_comm]
    exact mul_le_mul (hA2Pt (x 2))
      ((PiLp.norm_apply_le _ 2).trans (norm_liftField_le_closedTubeHolderNorm hc₀ hp₀ hv_9 hxCl))
      (abs_nonneg _) (mul_nonneg h_pert_nn (norm_nonneg _))
  have hIntConst : IntegrableOn (fun _ : Cartesian => C_pert * ‖h - h₀‖ * Bv)
      (fundamentalTube h₀.val) volume :=
    Measure.integrableOn_of_bounded hVolFin.ne aestronglyMeasurable_const
      (M := ‖C_pert * ‖h - h₀‖ * Bv‖) (ae_of_all _ fun _ => le_rfl)
  have hMono : (∫ x in fundamentalTube h₀.val,
        |(1 - ratioFn h₀.val h.val (x 2) ^ 2) * (liftField L v x).ofLp 2|) ≤
      ∫ _ in fundamentalTube h₀.val, C_pert * ‖h - h₀‖ * Bv :=
    integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _) hIntConst
      (ae_restrict_of_forall_mem hMeas hPt)
  rw [setIntegral_const, smul_eq_mul] at hMono
  exact hNormInt.trans (hMono.trans_eq (by dsimp [C_c]; ring))

end ResidualEstimates

section MainPerturbation

/-- **Local perturbative Stokes bound on the fixed reference tube `h₀`**:
for every `h₀ : HolderProfile L 10 ν` (`0 < h₀`), there exist `δ_stokes > 0` and
`C_stokes ≥ 0` such that whenever `‖h - h₀‖ ≤ δ_stokes`, any classical Stokes
solution `(u, p)` at `h` pulled back via `fiberMap h₀ h` to `(v, q)` on `Ω_{h₀}`
differs from any classical Stokes solution `(u₀, p₀)` at `h₀` by
`‖v - u₀‖_{9,ν; h₀} + ‖q - p₀‖_{8,ν; h₀} ≤ C_stokes * (1 + ‖u₀‖_{9,ν} + ‖p₀‖_{8,ν}) * ‖h - h₀‖`. -/
theorem local_stokes_pullback_bound (hS07 : S07.Lemma02Statement.statement)
    {L : ℝ} [Fact (0 < L)] {ν : ℝ} (hν₀ : 0 < ν) (hν₁ : ν < 1)
    (h₀ : HolderProfile L 10 ν) (hp₀ : ∀ z, 0 < h₀ z) :
    ∃ (δ_stokes C_stokes : ℝ), 0 < δ_stokes ∧ 0 ≤ C_stokes ∧
      ∀ (h : HolderProfile L 10 ν), ‖h - h₀‖ ≤ δ_stokes →
        ∀ {u u₀ : Velocity L} {p p₀ : Pressure L},
          ClassicalStokes 1 1 h.val u p →
          ClassicalStokes 1 1 h₀.val u₀ p₀ →
          let v : Velocity L := fun q => u (fiberMap h₀.val h.val q)
          let qField : Pressure L := fun r => p (fiberMap h₀.val h.val r)
          (∀ z, 0 < h z) ∧
          HasClosedTubeHolder L h₀.val 9 ν v ∧
          HasClosedTubeHolder L h₀.val 8 ν qField ∧
          HasClosedTubeHolder L h₀.val 9 ν u₀ ∧
          HasClosedTubeHolder L h₀.val 8 ν p₀ ∧
          HasClosedTubeHolder L h₀.val 9 ν (v - u₀) ∧
          HasClosedTubeHolder L h₀.val 8 ν (qField - p₀) ∧
          closedTubeHolderNorm L h₀.val 9 ν (v - u₀) +
            closedTubeHolderNorm L h₀.val 8 ν (qField - p₀) ≤
              C_stokes * (1 + closedTubeHolderNorm L h₀.val 9 ν u₀ +
                closedTubeHolderNorm L h₀.val 8 ν p₀) * ‖h - h₀‖ := by
  have hc₀ : Continuous h₀.val := continuous_coinduced_dom.mpr h₀.property.1.continuous
  obtain ⟨C_inv, U, P, Λ, hCinv_nn, hSol, hAdd, _⟩ :=
    hS07 L 1 zero_lt_one 7 ν hν₀ hν₁ h₀ hp₀
  obtain ⟨δ₀, h_min₀, h_max₀, _K_lip, C_mvt, C_pert,
      hδ₀_pos, _hm0, _hle, _hK, hCmvt_nn, hCpert_nn, hBd0, hMVT₀, hBulkAll⟩ :=
    exists_bulk_perturbation_jets hν₀.le hν₁.le h₀ hp₀
  obtain ⟨δ₁, C_w, hδ₁_pos, hCw_nn, hWallAll⟩ :=
    exists_wall_perturbation_jets hν₀.le hν₁.le h₀ hp₀
  obtain ⟨C_d, hCd_nn, hDivAll⟩ := div_residual_jets hν₀.le hν₁.le hCmvt_nn hCpert_nn h₀ hp₀
    (fun z => (hBd0 z).2) hMVT₀
  obtain ⟨C_f, hCf_nn, hMomAll⟩ := mom_residual_jets hν₀.le hν₁.le hCmvt_nn hCpert_nn h₀ hp₀
    (fun z => (hBd0 z).2) hMVT₀
  obtain ⟨C_b, hCb_nn, hWallAll_res⟩ := wall_residual_jets hν₀.le hν₁.le hCmvt_nn hCpert_nn hCw_nn h₀ hp₀
    (fun z => (hBd0 z).2) hMVT₀
  obtain ⟨C_c, hCc_nn, hAxAll⟩ := axial_residual_bound hCpert_nn h₀ hp₀ (fun z => (hBd0 z).2)
  let K_tot : ℝ := C_f + C_d + C_b + C_c
  let δ_stokes : ℝ := min (min δ₀ δ₁) (1 / (2 * (C_inv * K_tot + 1)))
  let C_stokes : ℝ := 2 * C_inv * K_tot
  refine ⟨δ_stokes, C_stokes, lt_min (lt_min hδ₀_pos hδ₁_pos) (by positivity), by positivity, ?_⟩
  intro h hh_dist u u₀ p p₀ hSt hSt₀
  have hLe0 : ‖h - h₀‖ ≤ δ₀ := hh_dist.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hLe1 : ‖h - h₀‖ ≤ δ₁ := hh_dist.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hLeAbsorb : ‖h - h₀‖ ≤ 1 / (2 * (C_inv * K_tot + 1)) := hh_dist.trans (min_le_right _ _)
  obtain ⟨hp, _hBdH, _hNormH, _hPhiLip, ⟨J_E, hJE⟩, ⟨J_B, hJB⟩, ⟨J_F, hJF⟩, _hJa2, hA2Pt⟩ :=
    hBulkAll h hLe0
  obtain ⟨_, ⟨J_n, hJn⟩, ⟨J_dn, hJdn⟩, ⟨J_dc, hJdc⟩⟩ := hWallAll h hLe1
  have hc : Continuous h.val := continuous_coinduced_dom.mpr h.property.1.continuous
  obtain ⟨hu_9, hp_8, hu_eqv, hp_inv⟩ :=
    classicalStokes_regularity_and_o2 hS07 hν₀ hν₁ h hp hSt
  obtain ⟨hu₀_9, hp₀_8, hu₀_eqv, hp₀_inv⟩ :=
    classicalStokes_regularity_and_o2 hS07 hν₀ hν₁ h₀ hp₀ hSt₀
  let v : Velocity L := fun q => u (fiberMap h₀.val h.val q)
  let qField : Pressure L := fun r => p (fiberMap h₀.val h.val r)
  have hv_9 : HasClosedTubeHolder L h₀.val 9 ν v :=
    pullback_hasClosedTubeHolder hν₀.le hν₁.le h₀ h hp₀ hp (by omega : 9 ≤ 9) hu_9
  have hq_8 : HasClosedTubeHolder L h₀.val 8 ν qField :=
    pullback_hasClosedTubeHolder hν₀.le hν₁.le h₀ h hp₀ hp (by omega : 8 ≤ 9) hp_8
  have hv_eqv : VelocityO2EquivariantOn (closure (tube h₀.val)) v :=
    velocityO2EquivariantOn_comp_fiberMap hc₀ hp₀ hc hp hu_eqv
  have hq_inv : ScalarO2InvariantOn (closure (tube h₀.val)) qField :=
    scalarO2InvariantOn_comp_fiberMap hc₀ hp₀ hc hp hp_inv
  obtain ⟨d, hd_8, hd_inv, hd_norm, hd_eq⟩ :=
    hDivAll h hp J_E hJE (hSt.velocityInterior.of_le (by norm_num)) hSt.incompressible hv_eqv hv_9
  obtain ⟨f, hf_7, hf_eqv, hf_norm, hf_eq⟩ :=
    hMomAll h hp J_E hJE J_B hJB J_F hJF hSt.velocityInterior hSt.pressureInterior
      (fun y hy => by simpa [liftField] using hSt.momentum y hy) hv_eqv hq_inv hv_9 hq_8
  obtain ⟨b, hδb_eqv, hδb_8, hδb_norm, hb_trac⟩ :=
    hWallAll_res h hp J_E hJE J_n hJn J_dn hJdn J_dc hJdc
      (fun y hy => by
        have hT := hSt.traction y hy
        rw [liftField_capillaryLoad]
        convert hT using 1)
      hu_9 hv_eqv hq_inv hv_9 hq_8
  have hAx := hAxAll h hp hA2Pt hSt.axialNormalization hv_9
  let c : ℝ := ∫ x in fundamentalTube h₀.val, (liftField L v x).ofLp 2
  let δb : PeriodicSpace L → Cartesian := b - capillaryLoad 1 h₀.val
  have hbCap_8 : HasWallHolder L h₀.val 8 ν (capillaryLoad 1 h₀.val) :=
    hasWallHolder_capillaryLoad 1 hν₀.le hν₁.le h₀ hp₀
  have hbCap_eqv : VelocityO2EquivariantOn (surface h₀.val) (capillaryLoad 1 h₀.val) :=
    velocityO2EquivariantOn_capillaryLoad 1 h₀.val
  -- `b = δb + capillaryLoad 1 h₀.val` inherits `HasWallHolder` and `VelocityO2EquivariantOn`
  have hb_8 : HasWallHolder L h₀.val 8 ν b := by
    obtain ⟨J1, M1, H1, hB1⟩ := hδb_8
    obtain ⟨J2, M2, H2, hB2⟩ := hbCap_8
    have hEqW : EqOn (wallPullback L h₀.val δb + wallPullback L h₀.val (capillaryLoad 1 h₀.val))
        (wallPullback L h₀.val b) univ := fun p _ => by
      change liftField L (b - capillaryLoad 1 h₀.val) (wallParam (liftCircle L h₀.val) p.1 p.2) +
          liftField L (capillaryLoad 1 h₀.val) (wallParam (liftCircle L h₀.val) p.1 p.2) =
        liftField L b (wallParam (liftCircle L h₀.val) p.1 p.2)
      simp [liftField, sub_add_cancel]
    let Jsum := (addClosedPatchJets J1 J2).transfer hEqW
    obtain ⟨M, H, hBd, _⟩ := holderBudget_transfer hEqW
      (holderBudget_addClosedPatchJets (holderBudget_of_holderBound hB1) (holderBudget_of_holderBound hB2))
    exact ⟨Jsum, M, H, hBd⟩
  have hb_eqv : VelocityO2EquivariantOn (surface h₀.val) b := by
    intro r hr
    have h1 := hδb_eqv r hr
    have h2 := hbCap_eqv r hr
    have hBapply : ∀ q, b q = δb q + capillaryLoad 1 h₀.val q := fun q => by dsimp [δb]; abel
    refine ⟨fun θ => ?_, ?_⟩
    · have h1_rot := h1.1 θ
      change δb (rotateTransverse θ r.1, r.2) = rotateCartesian θ (δb r) at h1_rot
      rw [hBapply, hBapply r, h1_rot, h2.1 θ]
      simp only [← rotation_real, ← map_add]
    · have h1_refl := h1.2
      change δb (WithLp.toLp 2 ![r.1 0, -r.1 1], r.2) =
        WithLp.toLp 2 ![(δb r).ofLp 0, -(δb r).ofLp 1, (δb r).ofLp 2] at h1_refl
      rw [hBapply, hBapply r, h1_refl, h2.2]
      ext i
      fin_cases i
      all_goals simp
      all_goals ring
  have hPhiCont : Continuous (phiMap h₀.val h.val) :=
    (contDiff_radialMap (h.property.1.div h₀.property.1 fun z => (hp₀ _).ne')).continuous
  have hv_int : ContDiffOn ℝ 2 (liftField L v) (liftedTube h₀.val) := by
    have hEqV : liftField L v = liftField L u ∘ phiMap h₀.val h.val := by
      funext x; exact congrArg u (periodicProjection_phiMap h₀.val h.val x).symm
    rw [hEqV]
    exact hSt.velocityInterior.comp ((contDiff_radialMap (h.property.1.div h₀.property.1 fun z => (hp₀ _).ne')).of_le
      (by norm_num)).contDiffOn (mapsTo_phiMap_liftedTube hp₀ hp)
  have hv_cl : ContDiffOn ℝ 1 (liftField L v) (liftedClosedTube h₀.val) := by
    have hEqV : liftField L v = liftField L u ∘ phiMap h₀.val h.val := by
      funext x; exact congrArg u (periodicProjection_phiMap h₀.val h.val x).symm
    rw [hEqV]
    exact hSt.velocityClosure.comp ((contDiff_radialMap (h.property.1.div h₀.property.1 fun z => (hp₀ _).ne')).of_le
      (by norm_num)).contDiffOn (mapsTo_phiMap_liftedClosedTube hc₀ hp₀ hc hp)
  have hq_int : ContDiffOn ℝ 1 (liftField L qField) (liftedTube h₀.val) := by
    have hEqQ : liftField L qField = liftField L p ∘ phiMap h₀.val h.val := by
      funext x; exact congrArg p (periodicProjection_phiMap h₀.val h.val x).symm
    rw [hEqQ]
    exact hSt.pressureInterior.comp ((contDiff_radialMap (h.property.1.div h₀.property.1 fun z => (hp₀ _).ne')).of_le
      (by norm_num)).contDiffOn (mapsTo_phiMap_liftedTube hp₀ hp)
  have hq_cl : ContinuousOn (liftField L qField) (liftedClosedTube h₀.val) := by
    have hEqQ : liftField L qField = liftField L p ∘ phiMap h₀.val h.val := by
      funext x; exact congrArg p (periodicProjection_phiMap h₀.val h.val x).symm
    rw [hEqQ]
    exact hSt.pressureClosure.comp hPhiCont.continuousOn (mapsTo_phiMap_liftedClosedTube hc₀ hp₀ hc hp)
  have hAugVQ : IsAugmentedStokesSolution 1 h₀.val f d b c v qField 0 :=
    { velocityInterior := hv_int
      velocityClosure := hv_cl
      pressureInterior := hq_int
      pressureClosure := hq_cl
      velocityEquivariant := hv_eqv
      pressureInvariant := hq_inv
      momentum := fun x hx => by rw [hf_eq x hx, zero_smul, add_zero]
      incompressible := hd_eq
      traction := hb_trac
      axialIntegral := rfl }
  have hf0 : HasClosedTubeHolder L h₀.val 7 ν (0 : Velocity L) := hasClosedTubeHolder_zero hc₀ 7 ν
  have hf0Eq : VelocityO2EquivariantOn (closure (tube h₀.val)) (0 : Velocity L) := by
    intro q _
    refine ⟨fun θ => ?_, ?_⟩ <;> ext i <;> fin_cases i <;> simp [rotateCartesian]
  have hd0 : HasClosedTubeHolder L h₀.val 8 ν (0 : Pressure L) := hasClosedTubeHolder_zero hc₀ 8 ν
  have hd0Inv : ScalarO2InvariantOn (closure (tube h₀.val)) (0 : Pressure L) := fun _ _ => ⟨fun _ => rfl, rfl⟩
  have hAugU0 : IsAugmentedStokesSolution 1 h₀.val 0 0 (capillaryLoad 1 h₀.val) 0 u₀ p₀ 0 :=
    { velocityInterior := hSt₀.velocityInterior
      velocityClosure := hSt₀.velocityClosure
      pressureInterior := hSt₀.pressureInterior
      pressureClosure := hSt₀.pressureClosure
      velocityEquivariant := hu₀_eqv
      pressureInvariant := hp₀_inv
      momentum := fun x hx => by simpa [liftField] using hSt₀.momentum x hx
      incompressible := fun x hx => by simpa [liftField] using hSt₀.incompressible x hx
      traction := fun x hx => by
        have hT := hSt₀.traction x hx
        rw [liftField_capillaryLoad]
        convert hT using 1
      axialIntegral := hSt₀.axialNormalization }
  have hUniqVQ := (hSol f d b c hf_7 hf_eqv hd_8 hd_inv hb_8 hb_eqv).2.2.2.2 v qField 0 hv_9 hq_8 hAugVQ
  have hUniqU0 := (hSol 0 0 (capillaryLoad 1 h₀.val) 0 hf0 hf0Eq hd0 hd0Inv hbCap_8 hbCap_eqv).2.2.2.2
    u₀ p₀ 0 hu₀_9 hp₀_8 hAugU0
  have hAddInv := hAdd f 0 d 0 δb (capillaryLoad 1 h₀.val) c 0
    hf_7 hf_eqv hf0 hf0Eq hd_8 hd_inv hd0 hd0Inv hδb_8 hδb_eqv hbCap_8 hbCap_eqv
  have hSplitInv : SameStokesFields h₀.val (U f d b c) (U f d δb c + U 0 0 (capillaryLoad 1 h₀.val) 0)
      (P f d b c) (P f d δb c + P 0 0 (capillaryLoad 1 h₀.val) 0) := by
    have hfSum : f + 0 = f := by ext; simp
    have hdSum : d + 0 = d := by ext; simp
    have hbSum : δb + capillaryLoad 1 h₀.val = b := by ext; simp [δb]
    have hcSum : c + 0 = c := add_zero c
    have h1 := hAddInv.1
    rw [hfSum, hdSum, hbSum, hcSum] at h1
    exact h1
  have hDiffEq : SameStokesFields h₀.val (v - u₀) (U f d δb c) (qField - p₀) (P f d δb c) := by
    refine ⟨fun x hx => ?_, fun x hx => ?_⟩
    · change v x - u₀ x = U f d δb c x
      rw [hUniqVQ.1.1 hx, hUniqU0.1.1 hx, hSplitInv.1 hx]
      simp [Pi.add_apply]
    · change qField x - p₀ x = P f d δb c x
      rw [hUniqVQ.1.2 hx, hUniqU0.1.2 hx, hSplitInv.2 hx]
      simp [Pi.add_apply]
  obtain ⟨hUdiff_9, hPdiff_8, _, hEst, _⟩ := hSol f d δb c hf_7 hf_eqv hd_8 hd_inv hδb_8 hδb_eqv
  have hv_diff_9 : HasClosedTubeHolder L h₀.val 9 ν (v - u₀) :=
    ((hasClosedTubeHolder_of_eqOn hc₀ hp₀ hDiffEq.1).1).mpr hUdiff_9
  have hq_diff_8 : HasClosedTubeHolder L h₀.val 8 ν (qField - p₀) :=
    ((hasClosedTubeHolder_of_eqOn hc₀ hp₀ hDiffEq.2).1).mpr hPdiff_8
  have hNormEqV : closedTubeHolderNorm L h₀.val 9 ν (v - u₀) =
      closedTubeHolderNorm L h₀.val 9 ν (U f d δb c) :=
    (hasClosedTubeHolder_of_eqOn hc₀ hp₀ hDiffEq.1).2
  have hNormEqQ : closedTubeHolderNorm L h₀.val 8 ν (qField - p₀) =
      closedTubeHolderNorm L h₀.val 8 ν (P f d δb c) :=
    (hasClosedTubeHolder_of_eqOn hc₀ hp₀ hDiffEq.2).2
  have hTriV : closedTubeHolderNorm L h₀.val 9 ν v ≤
      closedTubeHolderNorm L h₀.val 9 ν (v - u₀) + closedTubeHolderNorm L h₀.val 9 ν u₀ :=
    closedTubeHolderNorm_sub_triangle hc₀ hp₀ hv_diff_9 hu₀_9
  have hTriQ : closedTubeHolderNorm L h₀.val 8 ν qField ≤
      closedTubeHolderNorm L h₀.val 8 ν (qField - p₀) + closedTubeHolderNorm L h₀.val 8 ν p₀ :=
    closedTubeHolderNorm_sub_triangle hc₀ hp₀ hq_diff_8 hp₀_8
  let E := closedTubeHolderNorm L h₀.val 9 ν (v - u₀) + closedTubeHolderNorm L h₀.val 8 ν (qField - p₀)
  let B₀ := closedTubeHolderNorm L h₀.val 9 ν u₀ + closedTubeHolderNorm L h₀.val 8 ν p₀
  have hE_le : E ≤ C_inv * (closedTubeHolderNorm L h₀.val 7 ν f +
      closedTubeHolderNorm L h₀.val 8 ν d + wallHolderNorm L h₀.val 8 ν δb + |c|) := by
    dsimp only [E]
    rw [hNormEqV, hNormEqQ]
    exact (le_add_of_nonneg_right (abs_nonneg _)).trans hEst
  have hRhsSum : closedTubeHolderNorm L h₀.val 7 ν f + closedTubeHolderNorm L h₀.val 8 ν d +
      wallHolderNorm L h₀.val 8 ν δb + |c| ≤
      K_tot * ‖h - h₀‖ * (1 + B₀ + E) := by
    have hBv_le : closedTubeHolderNorm L h₀.val 9 ν v ≤ B₀ + E := by
      linarith [closedTubeHolderNorm_nonneg (h := h₀.val) (k := 8) (ν := ν) p₀,
        closedTubeHolderNorm_nonneg (h := h₀.val) (k := 8) (ν := ν) (qField - p₀)]
    have hBq_le : closedTubeHolderNorm L h₀.val 8 ν qField ≤ B₀ + E := by
      linarith [closedTubeHolderNorm_nonneg (h := h₀.val) (k := 9) (ν := ν) u₀,
        closedTubeHolderNorm_nonneg (h := h₀.val) (k := 9) (ν := ν) (v - u₀)]
    have hBvBq : closedTubeHolderNorm L h₀.val 9 ν v + closedTubeHolderNorm L h₀.val 8 ν qField ≤ 1 + B₀ + E := by
      linarith
    have h1BvBq : 1 + closedTubeHolderNorm L h₀.val 9 ν v + closedTubeHolderNorm L h₀.val 8 ν qField ≤ 1 + B₀ + E := by
      linarith
    have hBv1 : closedTubeHolderNorm L h₀.val 9 ν v ≤ 1 + B₀ + E := by
      linarith [closedTubeHolderNorm_nonneg (h := h₀.val) (k := 8) (ν := ν) qField]
    have hF1 : closedTubeHolderNorm L h₀.val 7 ν f ≤ C_f * ‖h - h₀‖ * (1 + B₀ + E) :=
      hf_norm.trans (mul_le_mul_of_nonneg_left hBvBq (mul_nonneg hCf_nn (norm_nonneg _)))
    have hD1 : closedTubeHolderNorm L h₀.val 8 ν d ≤ C_d * ‖h - h₀‖ * (1 + B₀ + E) :=
      hd_norm.trans (mul_le_mul_of_nonneg_left hBv1 (mul_nonneg hCd_nn (norm_nonneg _)))
    have hB1 : wallHolderNorm L h₀.val 8 ν δb ≤ C_b * ‖h - h₀‖ * (1 + B₀ + E) :=
      hδb_norm.trans (mul_le_mul_of_nonneg_left h1BvBq (mul_nonneg hCb_nn (norm_nonneg _)))
    have hC1 : |c| ≤ C_c * ‖h - h₀‖ * (1 + B₀ + E) :=
      hAx.trans (mul_le_mul_of_nonneg_left hBv1 (mul_nonneg hCc_nn (norm_nonneg _)))
    dsimp [K_tot]; linarith
  have hSmall : C_inv * K_tot * ‖h - h₀‖ ≤ 1 / 2 := by
    have hDen : 0 < C_inv * K_tot + 1 := by positivity
    calc C_inv * K_tot * ‖h - h₀‖
        ≤ C_inv * K_tot * (1 / (2 * (C_inv * K_tot + 1))) :=
          mul_le_mul_of_nonneg_left hLeAbsorb (mul_nonneg hCinv_nn (by positivity))
      _ ≤ (C_inv * K_tot + 1) * (1 / (2 * (C_inv * K_tot + 1))) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = 1 / 2 := by field_simp [hDen.ne']
  have hE_absorb : E ≤ C_inv * K_tot * (1 + B₀) * ‖h - h₀‖ + (1 / 2) * E := by
    have hE_nn : 0 ≤ E := add_nonneg (closedTubeHolderNorm_nonneg _) (closedTubeHolderNorm_nonneg _)
    calc E ≤ C_inv * (K_tot * ‖h - h₀‖ * (1 + B₀ + E)) :=
          hE_le.trans (mul_le_mul_of_nonneg_left hRhsSum hCinv_nn)
      _ = C_inv * K_tot * (1 + B₀) * ‖h - h₀‖ + (C_inv * K_tot * ‖h - h₀‖) * E := by ring
      _ ≤ C_inv * K_tot * (1 + B₀) * ‖h - h₀‖ + (1 / 2) * E :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_right hSmall hE_nn)
  have hFinal : E ≤ C_stokes * (1 + closedTubeHolderNorm L h₀.val 9 ν u₀ +
      closedTubeHolderNorm L h₀.val 8 ν p₀) * ‖h - h₀‖ := by
    dsimp [C_stokes, B₀] at *; linarith
  exact ⟨hp, hv_9, hq_8, hu₀_9, hp₀_8, hv_diff_9, hq_diff_8, hFinal⟩

end MainPerturbation

end
end DropFormation.Manuscript.AppF.Lemma05StokesPerturbation
