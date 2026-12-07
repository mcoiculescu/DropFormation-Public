import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
import Mathlib.Analysis.Normed.Group.Bounded
import DropFormation.Definitions.LittleHolderComplete
import DropFormation.Manuscript.AppG.ExteriorShiftJets
import DropFormation.Manuscript.AppG.ExteriorShiftPartitions

/-!
# Linearized term in the exterior shift

Differentiating the conjugated graph velocity along a pullback curve uses Faà di Bruno's
formula. The one-block partition gives the linearized graph velocity. Every block in each
remaining partition has strictly smaller size.
-/

namespace DropFormation.Manuscript.AppG.ExteriorShift

open Filter
open ExteriorShiftJets ExteriorShiftPartitions
open scoped BigOperators ContDiff Topology

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- The terms in the chain rule with at least two nonempty blocks. -/
noncomputable def chainRemainder {j : ℕ} (hj : 0 < j) (F : X → Y) (g : ℝ → X) (a : ℝ) : Y :=
  ∑ c ∈ Finset.univ.erase (singleBlock j hj),
    iteratedFDeriv ℝ c.length F (g a) (fun i => iteratedDeriv (c.partSize i) g a)

/-- The top derivative of a scalar-parameter curve enters the chain rule exactly once. -/
theorem iteratedDeriv_comp_eq_linear_add_chainRemainder {j : ℕ} {F : X → Y} {g : ℝ → X}
    {a : ℝ} (hj : 0 < j) (hF : ContDiffAt ℝ (j : ℕ∞ω) F (g a))
    (hg : ContDiffAt ℝ (j : ℕ∞ω) g a) :
    iteratedDeriv j (F ∘ g) a = fderiv ℝ F (g a) (iteratedDeriv j g a) +
      chainRemainder hj F g a := by
  rw [iteratedDeriv_vcomp_eq_sum_orderedFinpartition hF hg le_rfl, chainRemainder]
  let term (c : OrderedFinpartition j) :=
    iteratedFDeriv ℝ c.length F (g a) (fun i => iteratedDeriv (c.partSize i) g a)
  have hOne : term (singleBlock j hj) = fderiv ℝ F (g a) (iteratedDeriv j g a) := by
    change iteratedFDeriv ℝ 1 F (g a) (fun _ => iteratedDeriv j g a) = _
    exact iteratedFDeriv_one_apply _
  change (∑ c, term c) = _ + ∑ c ∈ Finset.univ.erase (singleBlock j hj), term c
  rw [← hOne, add_comm]
  exact (Finset.sum_erase_add _ _ (Finset.mem_univ (singleBlock j hj))).symm

/-- A uniform bound for the remainder using only derivatives of the curve below order `j`. -/
theorem norm_chainRemainder_le {j : ℕ} {F : X → Y} {g : ℝ → X} {a A B : ℝ}
    (hj : 0 < j) (hB : 1 ≤ B)
    (hF : ∀ k : ℕ, k ≤ j → ‖iteratedFDeriv ℝ k F (g a)‖ ≤ A)
    (hg : ∀ k : ℕ, 0 < k → k < j → ‖iteratedDeriv k g a‖ ≤ B) :
    ‖chainRemainder hj F g a‖ ≤
      ((Finset.univ.erase (singleBlock j hj)).card : ℝ) * (A * B ^ j) := by
  have hA : 0 ≤ A := (norm_nonneg _).trans (hF 0 (Nat.zero_le _))
  let parts := Finset.univ.erase (singleBlock j hj)
  let term (c : OrderedFinpartition j) :=
    iteratedFDeriv ℝ c.length F (g a) (fun i => iteratedDeriv (c.partSize i) g a)
  change ‖∑ c ∈ parts, term c‖ ≤ (parts.card : ℝ) * (A * B ^ j)
  calc
    ‖∑ c ∈ parts, term c‖ ≤ ∑ c ∈ parts, ‖term c‖ := norm_sum_le _ _
    _ ≤ ∑ _c ∈ parts, A * B ^ j := by
      refine Finset.sum_le_sum fun c hc => ?_
      have hne : c ≠ singleBlock j hj := (Finset.mem_erase.mp hc).1
      have hTerm : ‖term c‖ ≤ A * ∏ _i : Fin c.length, B :=
        ContinuousMultilinearMap.le_mul_prod_of_opNorm_le_of_le (hF c.length c.length_le)
          (fun i => hg (c.partSize i) (c.partSize_pos i) (partSize_lt_of_ne_singleBlock c hj hne i))
      refine hTerm.trans ?_
      simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
        mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hB c.length_le) hA
    _ = (parts.card : ℝ) * (A * B ^ j) := by simp [nsmul_eq_mul]

/-- A compact family of profiles and cutoff translates yields one bound through order `j`
when the operator jets of the conjugated velocity depend continuously on the family. -/
theorem exists_uniform_shift_derivative_bound {Q : Type*} [TopologicalSpace Q] {K : Set Q}
    (hK : IsCompact K) (j : ℕ) (F : Q → ℝ × X → Y) (f : Q → X)
    (hCont : ∀ k : ℕ, k ≤ j →
      ContinuousOn (fun q => iteratedFDeriv ℝ k (F q) (0, f q)) K) :
    ∃ A : ℝ, ∀ q ∈ K, ∀ k : ℕ, k ≤ j → ‖iteratedFDeriv ℝ k (F q) (0, f q)‖ ≤ A := by
  let S (q : Q) : ℝ := ∑ k ∈ Finset.range (j + 1), ‖iteratedFDeriv ℝ k (F q) (0, f q)‖
  have hS : ContinuousOn S K := by
    unfold S
    refine continuousOn_finsetSum _ fun k hk => ?_
    exact (hCont k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))).norm
  obtain ⟨A, hA⟩ := hK.exists_bound_of_continuousOn hS
  refine ⟨A, fun q hq k hk => ?_⟩
  have hkMem : k ∈ Finset.range (j + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hk)
  have hLe : ‖iteratedFDeriv ℝ k (F q) (0, f q)‖ ≤ S q :=
    Finset.single_le_sum (fun i _ => norm_nonneg (iteratedFDeriv ℝ i (F q) (0, f q))) hkMem
  exact hLe.trans ((le_abs_self (S q)).trans (by simpa only [Real.norm_eq_abs] using hA q hq))

private theorem iteratedDeriv_shiftPair {g : ℝ → X} {j : ℕ}
    (hg : ContDiffAt ℝ (j : ℕ∞ω) g 0) :
    iteratedDeriv j (fun a : ℝ => (a, g a)) 0 =
      (if j = 1 then 1 else 0, iteratedDeriv j g 0) := by
  have hp : ContDiffAt ℝ (j : ℕ∞ω) (fun a : ℝ => (a, g a)) 0 :=
    contDiffAt_id.prodMk hg
  apply Prod.ext
  · change ContinuousLinearMap.fst ℝ ℝ X (iteratedDeriv j (fun a : ℝ => (a, g a)) 0) = _
    rw [evaluate_iteratedDeriv j (ContinuousLinearMap.fst ℝ ℝ X) hp]
    exact iteratedDeriv_fun_id_zero
  · change ContinuousLinearMap.snd ℝ ℝ X (iteratedDeriv j (fun a : ℝ => (a, g a)) 0) = _
    exact evaluate_iteratedDeriv j (ContinuousLinearMap.snd ℝ ℝ X) hp

/-- In the pulled-back graph-velocity identity the top shift derivative has no parameter
component. Its vertical component is acted on by the derivative of the unshifted velocity.
The bound applies to lower pullback jets and includes differentiation of the shift parameter. -/
theorem iteratedDeriv_conjugated_eq_linear_add_remainder {j : ℕ} {F : ℝ × X → Y}
    {G : X → Y} {g : ℝ → X} {v : ℝ → Y} {f : X} {A B : ℝ}
    (hj : 2 ≤ j) (hg₀ : g 0 = f) (hF : ContDiffAt ℝ (j : ℕ∞ω) F (0, f))
    (hg : ContDiffAt ℝ (j : ℕ∞ω) g 0)
    (hZero : (fun y => F (0, y)) =ᶠ[𝓝 f] G)
    (hConj : (fun a => F (a, g a)) =ᶠ[𝓝 (0 : ℝ)] v)
    (hB : 1 ≤ B) (hA : ∀ k : ℕ, k ≤ j → ‖iteratedFDeriv ℝ k F (0, f)‖ ≤ A)
    (hLow : ∀ k : ℕ, 0 < k → k < j → ‖iteratedDeriv k g 0‖ ≤ B) :
    ∃ R : Y, iteratedDeriv j v 0 = fderiv ℝ G f (iteratedDeriv j g 0) + R ∧
      ‖R‖ ≤ ((Finset.univ.erase (singleBlock j (by omega))).card : ℝ) * (A * B ^ j) := by
  have hjp : 0 < j := by omega
  let p : ℝ → ℝ × X := fun a => (a, g a)
  have hp : ContDiffAt ℝ (j : ℕ∞ω) p 0 := contDiffAt_id.prodMk hg
  have hp₀ : p 0 = (0, f) := by simp [p, hg₀]
  have hTop : iteratedDeriv j p 0 = (0, iteratedDeriv j g 0) := by
    simpa [p, show j ≠ 1 by omega] using iteratedDeriv_shiftPair hg
  have hLin (y : X) : fderiv ℝ F (0, f) (0, y) = fderiv ℝ G f y := by
    let I := ContinuousLinearMap.inr ℝ ℝ X
    have hFD : DifferentiableAt ℝ F (I f) := hF.differentiableAt (by exact_mod_cast (show j ≠ 0 by omega))
    have hDiff : HasFDerivAt (F ∘ I) ((fderiv ℝ F (0, f)).comp I) f :=
      hFD.hasFDerivAt.comp f I.hasFDerivAt
    have hEq : (F ∘ I) =ᶠ[𝓝 f] G := hZero
    rw [← hEq.fderiv_eq, hDiff.fderiv]
    rfl
  refine ⟨chainRemainder hjp F p 0, ?_, ?_⟩
  · have hFp : ContDiffAt ℝ (j : ℕ∞ω) F (p 0) := by rwa [hp₀]
    have hEvent : (F ∘ p) =ᶠ[𝓝 (0 : ℝ)] v := hConj
    rw [← hEvent.iteratedDeriv_eq j, iteratedDeriv_comp_eq_linear_add_chainRemainder hjp hFp hp]
    rw [hp₀, hTop, hLin]
  · refine norm_chainRemainder_le hjp hB (by simpa only [hp₀] using hA) ?_
    intro k hk hkJ
    have hgk : ContDiffAt ℝ (k : ℕ∞ω) g 0 := hg.of_le (by exact_mod_cast hkJ.le)
    rw [show iteratedDeriv k p 0 = _ from iteratedDeriv_shiftPair hgk, norm_prod_le_iff]
    refine ⟨?_, hLow k hk hkJ⟩
    split
    · simpa using hB
    · simpa using (zero_le_one.trans hB : 0 ≤ B)

/-- The exterior shift identity in Banach spaces with continuous point evaluations.
Analyticity here is a hypothesis on the conjugated velocity supplied by the Stokes solve. -/
theorem analytic_local_shift_linearization [CompleteSpace Y] {j : ℕ} {F : ℝ × X → Y}
    {G : X → Y} {g : ℝ → X} {v : ℝ → Y} {f : X} {A B : ℝ}
    (hj : 2 ≤ j) (evalX : ℝ → X →L[ℝ] ℝ) (evalY : ℝ → Y →L[ℝ] ℝ) (ψ : ℝ → ℝ)
    (hg₀ : g 0 = f) (hF : AnalyticAt ℝ F (0, f)) (hg : ContDiffAt ℝ (j : ℕ∞ω) g 0)
    (hZero : (fun y => F (0, y)) =ᶠ[𝓝 f] G)
    (hConj : (fun a => F (a, g a)) =ᶠ[𝓝 (0 : ℝ)] v)
    (hSmoothX : ContDiff ℝ (j : ℕ∞ω) (fun z => evalX z f))
    (hSmoothY : ContDiff ℝ (j : ℕ∞ω) (fun z => evalY z (G f)))
    (hShiftX : ∀ z : ℝ, (fun a => evalX z (g a)) =ᶠ[𝓝 (0 : ℝ)]
      (fun a => evalX (z + a * ψ z) f))
    (hShiftY : ∀ z : ℝ, (fun a => evalY z (v a)) =ᶠ[𝓝 (0 : ℝ)]
      (fun a => evalY (z + a * ψ z) (G f)))
    (hB : 1 ≤ B) (hA : ∀ k : ℕ, k ≤ j → ‖iteratedFDeriv ℝ k F (0, f)‖ ≤ A)
    (hLow : ∀ k : ℕ, 0 < k → k < j → ‖iteratedDeriv k g 0‖ ≤ B) :
    ∃ R : Y, ‖R‖ ≤ ((Finset.univ.erase (singleBlock j (by omega))).card : ℝ) * (A * B ^ j) ∧
      (∀ z : ℝ, evalX z (iteratedDeriv j g 0) = ψ z ^ j * iteratedDeriv j (fun x => evalX x f) z) ∧
      ∀ z : ℝ, ψ z ^ j * iteratedDeriv j (fun x => evalY x (G f)) z =
        evalY z (fderiv ℝ G f (iteratedDeriv j g 0)) + evalY z R := by
  obtain ⟨R, hLinear, hR⟩ :=
    iteratedDeriv_conjugated_eq_linear_add_remainder hj hg₀ hF.contDiffAt hg hZero hConj hB hA hLow
  have hPair : ContDiffAt ℝ (j : ℕ∞ω) (fun a : ℝ => (a, g a)) 0 := contDiffAt_id.prodMk hg
  have hFc : ContDiffAt ℝ (j : ℕ∞ω) F ((fun a : ℝ => (a, g a)) 0) := by
    simpa only [hg₀] using hF.contDiffAt
  have hv : ContDiffAt ℝ (j : ℕ∞ω) v 0 :=
    (hFc.comp 0 hPair).congr_of_eventuallyEq hConj.symm
  refine ⟨R, hR, fun z => evaluate_iteratedDeriv_local_shift j (evalX z) hg hSmoothX ψ z (hShiftX z), ?_⟩
  intro z
  rw [← evaluate_iteratedDeriv_local_shift j (evalY z) hv hSmoothY ψ z (hShiftY z), hLinear, map_add]

/-- Evaluation of the periodic lift at a real point. -/
noncomputable def liftEval (L : ℝ) (k : ℕ) (α z : ℝ) : LittleHolder L k α →L[ℝ] ℝ where
  toFun f := liftCircle L f z
  map_add' f g := littleHolder_add_apply f g (z : AddCircle L)
  map_smul' a f := littleHolder_smul_apply a f (z : AddCircle L)
  cont := (lipschitzWith_holderProfile_eval (k := k) (α := α) (z : AddCircle L)).continuous.comp
    continuous_subtype_val

@[simp] theorem liftEval_apply {L α z : ℝ} {k : ℕ} (f : LittleHolder L k α) :
    liftEval L k α z f = liftCircle L f z := rfl

/-- Appendix G's shift linearization on \(c^{3,\alpha}\) and \(c^{2,\alpha}\).
The pullback Stokes solve supplies the local analytic velocity `F` and its equality with `G`
along the unshifted slice and the pullback curve. -/
theorem analytic_littleHolder_shift_linearization {L α : ℝ} {j : ℕ}
    {F : ℝ × LittleHolder L 3 α → LittleHolder L 2 α}
    {G : LittleHolder L 3 α → LittleHolder L 2 α}
    {g : ℝ → LittleHolder L 3 α} {v : ℝ → LittleHolder L 2 α}
    {f : LittleHolder L 3 α} {A B : ℝ}
    (hj : 2 ≤ j) (ψ : ℝ → ℝ) (hg₀ : g 0 = f) (hF : AnalyticAt ℝ F (0, f))
    (hg : ContDiffAt ℝ (j : ℕ∞ω) g 0)
    (hZero : (fun y => F (0, y)) =ᶠ[𝓝 f] G)
    (hConj : (fun a => F (a, g a)) =ᶠ[𝓝 (0 : ℝ)] v)
    (hSmoothX : ContDiff ℝ (j : ℕ∞ω) (liftCircle L f))
    (hSmoothY : ContDiff ℝ (j : ℕ∞ω) (liftCircle L (G f)))
    (hShiftX : ∀ z : ℝ, (fun a => liftCircle L (g a) z) =ᶠ[𝓝 (0 : ℝ)]
      (fun a => liftCircle L f (z + a * ψ z)))
    (hShiftY : ∀ z : ℝ, (fun a => liftCircle L (v a) z) =ᶠ[𝓝 (0 : ℝ)]
      (fun a => liftCircle L (G f) (z + a * ψ z)))
    (hB : 1 ≤ B) (hA : ∀ k : ℕ, k ≤ j → ‖iteratedFDeriv ℝ k F (0, f)‖ ≤ A)
    (hLow : ∀ k : ℕ, 0 < k → k < j → ‖iteratedDeriv k g 0‖ ≤ B) :
    ∃ R : LittleHolder L 2 α,
      ‖R‖ ≤ ((Finset.univ.erase (singleBlock j (by omega))).card : ℝ) * (A * B ^ j) ∧
      (∀ z : ℝ, liftCircle L (iteratedDeriv j g (0 : ℝ)).val.val z =
        ψ z ^ j * iteratedDeriv j (liftCircle L f) z) ∧
      ∀ z : ℝ, ψ z ^ j * iteratedDeriv j (liftCircle L (G f)) z =
        liftCircle L (fderiv ℝ G f (iteratedDeriv j g (0 : ℝ))).val.val z + liftCircle L R z := by
  simpa only [liftEval_apply] using analytic_local_shift_linearization hj
    (liftEval L 3 α) (liftEval L 2 α) ψ hg₀ hF hg hZero hConj hSmoothX hSmoothY hShiftX hShiftY hB hA hLow

end DropFormation.Manuscript.AppG.ExteriorShift
