import DropFormation.Definitions.AxisymmetricDivergence
import DropFormation.Definitions.Stokes
import DropFormation.Manuscript.AppA.Lemma05ClosedPatchAlgebra
import DropFormation.Manuscript.AppC.Prop01GraphBoundary
import DropFormation.Manuscript.AppC.Prop01GraphChange
import DropFormation.Manuscript.S07.Lemma02Core
import DropFormation.Manuscript.S07.Lemma02HolderBridge
import DropFormation.Manuscript.AppF.Lemma05StokesAgreement
import DropFormation.Manuscript.AppF.Lemma05TubeAlgebra
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Boundary trace and `r → 1⁻` chain-rule regularity for Lemma F.5

Proves two reusable boundary regularisation theorems for `J : ClosedPatchJets U g k`
with `U ⊆ Cartesian` open:

1. `boundary_comp_contDiff_and_bound`: if `φ : ℝ → E → Cartesian` maps `univ` into `U`
   for `r ∈ Ico r₀ 1` and into `closure U` at `r = 1`, with jointly continuous derivatives
   up to order `k` on `Icc r₀ 1 ×ˢ univ`, then `p ↦ J.value (φ 1 p)` is `ContDiff ℝ k`
   on `E`, jointly continuous in `(r, p)` together with all derivatives `≤ k`, and
   satisfies a derivative norm bound linear in `sup_{j ≤ k, x ∈ closure U} ‖J.jet j x‖`
   via `boundaryChainFactor k D_φ`.
2. `wallPullbackClosedPatchJets`: restricts any `ClosedPatchJets (liftedTube h.val) (liftField L g) k`
   (`k ≤ m + 1`, `h : HolderProfile L (m + 3) ν`, `0 < h`) to `ClosedPatchJets (univ : Set (ℝ × ℝ))`
   for `wallPullback L h.val g` with `HolderBudget` linear in the interior budget `B_J`.
-/

namespace DropFormation.Manuscript.AppF.Lemma05BoundaryJets

open ContinuousLinearMap Filter MeasureTheory Set
open scoped BigOperators ContDiff ENNReal InnerProductSpace Topology
open AppA.Lemma05ClosedPatchAlgebra AppA.Lemma05Statement AppC.Prop01GraphBoundary
open S07.Lemma02HolderBridge S07.Lemma02Statement
open Lemma05StokesAgreement Lemma05TubeAlgebra

noncomputable section

section JointContinuityBilinear

/-- The `j`-th iterated derivative of `fderiv ℝ f` recovered from `iteratedFDeriv ℝ (j + 1) f`. -/
theorem iteratedFDeriv_fderiv_eq {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (j : ℕ) (f : E → F) (x : E) :
    iteratedFDeriv ℝ j (fderiv ℝ f) x =
      continuousMultilinearCurryRightEquiv' ℝ j E F (iteratedFDeriv ℝ (j + 1) f x) := by
  rw [iteratedFDeriv_succ_eq_comp_right]
  simp only [Function.comp_apply, LinearIsometryEquiv.apply_symm_apply]

/-- Joint continuity on `S ×ˢ univ` of all iterated spatial derivatives up to order `k`
of a bilinear combination `p ↦ B (f r p) (g r p)`. -/
theorem joint_continuous_iteratedFDeriv_bilinear {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (k : ℕ) {S : Set ℝ} :
    ∀ {V₁ V₂ W : Type} [NormedAddCommGroup V₁] [NormedSpace ℝ V₁]
      [NormedAddCommGroup V₂] [NormedSpace ℝ V₂] [NormedAddCommGroup W] [NormedSpace ℝ W]
      (B : V₁ →L[ℝ] V₂ →L[ℝ] W) (f : ℝ → E → V₁) (g : ℝ → E → V₂),
      (∀ r ∈ S, ContDiff ℝ (k : ℕ∞) (f r)) →
      (∀ r ∈ S, ContDiff ℝ (k : ℕ∞) (g r)) →
      (∀ j ≤ k, ContinuousOn (fun q : ℝ × E => iteratedFDeriv ℝ j (f q.1) q.2) (S ×ˢ univ)) →
      (∀ j ≤ k, ContinuousOn (fun q : ℝ × E => iteratedFDeriv ℝ j (g q.1) q.2) (S ×ˢ univ)) →
      (∀ r ∈ S, ContDiff ℝ (k : ℕ∞) (fun p => B (f r p) (g r p))) ∧
      (∀ j ≤ k, ContinuousOn (fun q : ℝ × E =>
          iteratedFDeriv ℝ j (fun p => B (f q.1 p) (g q.1 p)) q.2) (S ×ˢ univ)) := by
  induction k with
  | zero =>
    intro V₁ V₂ W _ _ _ _ _ _ B f g _hf _hg hfCont hgCont
    have hF0 : ContinuousOn (fun q : ℝ × E => f q.1 q.2) (S ×ˢ univ) := by
      have h0 := hfCont 0 le_rfl
      have hEval : Continuous (fun T : SpatialJet E V₁ 0 =>
          (continuousMultilinearCurryFin0 ℝ E V₁) T) :=
        (continuousMultilinearCurryFin0 ℝ E V₁).continuous
      exact (hEval.comp_continuousOn h0).congr fun q _ => by
        simp [iteratedFDeriv_zero_apply]
    have hG0 : ContinuousOn (fun q : ℝ × E => g q.1 q.2) (S ×ˢ univ) := by
      have h0 := hgCont 0 le_rfl
      have hEval : Continuous (fun T : SpatialJet E V₂ 0 =>
          (continuousMultilinearCurryFin0 ℝ E V₂) T) :=
        (continuousMultilinearCurryFin0 ℝ E V₂).continuous
      exact (hEval.comp_continuousOn h0).congr fun q _ => by
        simp [iteratedFDeriv_zero_apply]
    have hProdCont : ContinuousOn (fun q : ℝ × E => B (f q.1 q.2) (g q.1 q.2)) (S ×ˢ univ) :=
      B.continuous₂.comp_continuousOn (hF0.prodMk hG0)
    refine ⟨fun r hr => contDiff_zero.mpr ?_, fun j hj => ?_⟩
    · exact continuousOn_univ.mp (hProdCont.comp (continuous_const.prodMk continuous_id).continuousOn
        fun p _ => ⟨hr, mem_univ p⟩)
    · obtain rfl : j = 0 := Nat.le_zero.mp hj
      have hEq : (fun q : ℝ × E => iteratedFDeriv ℝ 0 (fun p => B (f q.1 p) (g q.1 p)) q.2) =
          fun q => (continuousMultilinearCurryFin0 ℝ E W).symm (B (f q.1 q.2) (g q.1 q.2)) := by
        funext q; ext m; simp [iteratedFDeriv_zero_apply]
      rw [hEq]
      exact (continuousMultilinearCurryFin0 ℝ E W).symm.continuous.comp_continuousOn hProdCont
  | succ k ih =>
    intro V₁ V₂ W _ _ _ _ _ _ B f g hf hg hfCont hgCont
    let B₁ : V₁ →L[ℝ] (E →L[ℝ] V₂) →L[ℝ] (E →L[ℝ] W) :=
      (ContinuousLinearMap.compL ℝ E V₂ W).comp B
    let B₂ : V₂ →L[ℝ] (E →L[ℝ] V₁) →L[ℝ] (E →L[ℝ] W) :=
      (ContinuousLinearMap.compL ℝ E V₁ W).comp B.flip
    let df : ℝ → E → (E →L[ℝ] V₁) := fun r p => fderiv ℝ (f r) p
    let dg : ℝ → E → (E →L[ℝ] V₂) := fun r p => fderiv ℝ (g r) p
    have hfK : ∀ r ∈ S, ContDiff ℝ (k : ℕ∞) (f r) := fun r hr =>
      (hf r hr).of_le (by exact_mod_cast Nat.le_succ k)
    have hgK : ∀ r ∈ S, ContDiff ℝ (k : ℕ∞) (g r) := fun r hr =>
      (hg r hr).of_le (by exact_mod_cast Nat.le_succ k)
    have hdfK : ∀ r ∈ S, ContDiff ℝ (k : ℕ∞) (df r) := fun r hr =>
      (hf r hr).fderiv_right (m := (k : ℕ∞)) (by norm_cast)
    have hdgK : ∀ r ∈ S, ContDiff ℝ (k : ℕ∞) (dg r) := fun r hr =>
      (hg r hr).fderiv_right (m := (k : ℕ∞)) (by norm_cast)
    have hfContK : ∀ j ≤ k, ContinuousOn (fun q : ℝ × E => iteratedFDeriv ℝ j (f q.1) q.2)
        (S ×ˢ univ) := fun j hj => hfCont j (hj.trans (Nat.le_succ k))
    have hgContK : ∀ j ≤ k, ContinuousOn (fun q : ℝ × E => iteratedFDeriv ℝ j (g q.1) q.2)
        (S ×ˢ univ) := fun j hj => hgCont j (hj.trans (Nat.le_succ k))
    have hdfContK : ∀ j ≤ k, ContinuousOn (fun q : ℝ × E => iteratedFDeriv ℝ j (df q.1) q.2)
        (S ×ˢ univ) := fun j hj => by
      have h1 := hfCont (j + 1) (Nat.succ_le_succ hj)
      have hEq : (fun q : ℝ × E => iteratedFDeriv ℝ j (df q.1) q.2) =
          fun q => continuousMultilinearCurryRightEquiv' ℝ j E V₁
            (iteratedFDeriv ℝ (j + 1) (f q.1) q.2) := by
        funext q; exact iteratedFDeriv_fderiv_eq j (f q.1) q.2
      rw [hEq]
      exact (continuousMultilinearCurryRightEquiv' ℝ j E V₁).continuous.comp_continuousOn h1
    have hdgContK : ∀ j ≤ k, ContinuousOn (fun q : ℝ × E => iteratedFDeriv ℝ j (dg q.1) q.2)
        (S ×ˢ univ) := fun j hj => by
      have h1 := hgCont (j + 1) (Nat.succ_le_succ hj)
      have hEq : (fun q : ℝ × E => iteratedFDeriv ℝ j (dg q.1) q.2) =
          fun q => continuousMultilinearCurryRightEquiv' ℝ j E V₂
            (iteratedFDeriv ℝ (j + 1) (g q.1) q.2) := by
        funext q; exact iteratedFDeriv_fderiv_eq j (g q.1) q.2
      rw [hEq]
      exact (continuousMultilinearCurryRightEquiv' ℝ j E V₂).continuous.comp_continuousOn h1
    obtain ⟨hT1Diff, hT1Cont⟩ := ih B₁ f dg hfK hdgK hfContK hdgContK
    obtain ⟨hT2Diff, hT2Cont⟩ := ih B₂ g df hgK hdfK hgContK hdfContK
    have hDerivEq (r : ℝ) (hr : r ∈ S) :
        fderiv ℝ (fun p => B (f r p) (g r p)) =
          fun p => B₁ (f r p) (dg r p) + B₂ (g r p) (df r p) := by
      funext p
      have hfp : HasFDerivAt (f r) (df r p) p :=
        ((hf r hr).differentiable (by exact_mod_cast Nat.succ_ne_zero k) p).hasFDerivAt
      have hgp : HasFDerivAt (g r) (dg r p) p :=
        ((hg r hr).differentiable (by exact_mod_cast Nat.succ_ne_zero k) p).hasFDerivAt
      have hBp : HasFDerivAt (fun z => B (f r z) (g r z))
          (B₁ (f r p) (dg r p) + B₂ (g r p) (df r p)) p := by
        have hB2 := (B.hasFDerivAt.comp p hfp).clm_apply hgp
        convert hB2 using 1
        ext v
        simp
        abel
      exact hBp.fderiv
    have hProdDiff : ∀ r ∈ S, ContDiff ℝ ((k + 1 : ℕ) : ℕ∞) (fun p => B (f r p) (g r p)) := by
      intro r hr
      exact B.isBoundedBilinearMap.contDiff.comp ((hf r hr).prodMk (hg r hr))
    refine ⟨hProdDiff, fun j hj => ?_⟩
    cases j with
    | zero =>
      have hF0 : ContinuousOn (fun q : ℝ × E => f q.1 q.2) (S ×ˢ univ) := by
        have h0 := hfCont 0 (Nat.zero_le _)
        exact (continuousMultilinearCurryFin0 ℝ E V₁).continuous.comp_continuousOn h0 |>.congr
          fun q _ => by simp [iteratedFDeriv_zero_apply]
      have hG0 : ContinuousOn (fun q : ℝ × E => g q.1 q.2) (S ×ˢ univ) := by
        have h0 := hgCont 0 (Nat.zero_le _)
        exact (continuousMultilinearCurryFin0 ℝ E V₂).continuous.comp_continuousOn h0 |>.congr
          fun q _ => by simp [iteratedFDeriv_zero_apply]
      have hEq : (fun q : ℝ × E => iteratedFDeriv ℝ 0 (fun p => B (f q.1 p) (g q.1 p)) q.2) =
          fun q => (continuousMultilinearCurryFin0 ℝ E W).symm (B (f q.1 q.2) (g q.1 q.2)) := by
        funext q; ext m; simp [iteratedFDeriv_zero_apply]
      rw [hEq]
      exact (continuousMultilinearCurryFin0 ℝ E W).symm.continuous.comp_continuousOn
        (B.continuous₂.comp_continuousOn (hF0.prodMk hG0))
    | succ m =>
      have hm : m ≤ k := Nat.le_of_succ_le_succ hj
      have hSumCont : ContinuousOn (fun q : ℝ × E =>
          iteratedFDeriv ℝ m (fun p => B₁ (f q.1 p) (dg q.1 p) +
            B₂ (g q.1 p) (df q.1 p)) q.2) (S ×ˢ univ) := by
        have hAddCont := (hT1Cont m hm).add (hT2Cont m hm)
        refine hAddCont.congr fun q hq => ?_
        have hr := hq.1
        rw [Pi.add_apply, show (fun p => B₁ (f q.1 p) (dg q.1 p) + B₂ (g q.1 p) (df q.1 p)) =
            (fun p => B₁ (f q.1 p) (dg q.1 p)) + (fun p => B₂ (g q.1 p) (df q.1 p)) from rfl,
          iteratedFDeriv_add ((hT1Diff q.1 hr).of_le (by exact_mod_cast hm))
            ((hT2Diff q.1 hr).of_le (by exact_mod_cast hm))]
        rfl
      have hEq : EqOn (fun q : ℝ × E => iteratedFDeriv ℝ (m + 1) (fun p => B (f q.1 p) (g q.1 p)) q.2)
          (fun q => (continuousMultilinearCurryRightEquiv' ℝ m E W).symm
            (iteratedFDeriv ℝ m (fun p => B₁ (f q.1 p) (dg q.1 p) +
              B₂ (g q.1 p) (df q.1 p)) q.2)) (S ×ˢ univ) := by
        intro q hq
        dsimp only
        rw [iteratedFDeriv_succ_eq_comp_right, Function.comp_apply, hDerivEq q.1 hq.1]
      exact ((continuousMultilinearCurryRightEquiv' ℝ m E W).symm.continuous.comp_continuousOn
        hSumCont).congr hEq

end JointContinuityBilinear

section BoundaryChainRule

/-- Recursive factor bounding the `j`-th spatial derivative (`j ≤ k`) of `g ∘ φ`
in terms of the jet bound `M_J` of `g` and `sup_{1 ≤ i ≤ k} ‖D^i φ‖ ≤ D`. -/
def boundaryChainFactor : ℕ → ℝ → ℝ
  | 0, _ => 1
  | k + 1, D => 1 + ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * boundaryChainFactor k D * D

theorem boundaryChainFactor_nonneg (k : ℕ) {D : ℝ} (hD : 0 ≤ D) :
    0 ≤ boundaryChainFactor k D := by
  induction k with
  | zero => exact zero_le_one
  | succ k ih =>
    unfold boundaryChainFactor
    refine add_nonneg zero_le_one (Finset.sum_nonneg fun i _ => ?_)
    positivity

theorem boundaryChainFactor_succ (k : ℕ) (D : ℝ) :
    boundaryChainFactor (k + 1) D =
      1 + ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * boundaryChainFactor k D * D :=
  rfl

theorem one_le_boundaryChainFactor (k : ℕ) {D : ℝ} (hD : 0 ≤ D) :
    1 ≤ boundaryChainFactor k D := by
  cases k with
  | zero => exact le_rfl
  | succ k =>
    unfold boundaryChainFactor
    have hNonneg : 0 ≤ ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) *
        boundaryChainFactor k D * D :=
      Finset.sum_nonneg fun i _ => mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
        (boundaryChainFactor_nonneg k hD)) hD
    linarith

theorem closedPatchJets_value_jet0 {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {U : Set E} {g : E → F} {k : ℕ}
    (J : ClosedPatchJets U g k) (x : E) :
    J.value x = (continuousMultilinearCurryFin0 ℝ E F) (J.jet 0 x) := by
  change J.jet 0 x Fin.elim0 = J.jet 0 x 0
  exact congrArg (J.jet 0 x) (Subsingleton.elim _ _)

/-- Isolated FTC endpoint derivative theorem: passes `r → 1⁻` for continuous families `V r`
with interior derivative `G r` to obtain `HasFDerivAt (V 1) (G 1 p) p`. -/
private theorem hasFDerivAt_boundary_endpoint {E F : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F]
    {r₀ : ℝ} (hr₀ : r₀ < 1) (V : ℝ → E → F) (G : ℝ → E → (E →L[ℝ] F))
    (hVCont : ContinuousOn (fun q : ℝ × E => V q.1 q.2) (Icc r₀ 1 ×ˢ univ))
    (hGCont : ContinuousOn (fun q : ℝ × E => G q.1 q.2) (Icc r₀ 1 ×ˢ univ))
    (hOpenDeriv : ∀ r ∈ Ico r₀ 1, ∀ p : E, HasFDerivAt (V r) (G r p) p)
    (p : E) : HasFDerivAt (V 1) (G 1 p) p := by
  rw [hasFDerivAt_iff_tendsto]
  have hContAt1 : ContinuousAt (G 1) p := by
    have hS : ContinuousOn (G 1) univ :=
      hGCont.comp (continuous_const.prodMk continuous_id).continuousOn
        fun y _ => ⟨right_mem_Icc.mpr hr₀.le, mem_univ y⟩
    exact (continuousOn_univ.mp hS).continuousAt
  rw [Metric.tendsto_nhds_nhds]
  intro ε hε
  obtain ⟨δ, hδ, hBall⟩ := Metric.continuousAt_iff.mp hContAt1 (ε / 2) (half_pos hε)
  refine ⟨δ, hδ, fun {y} hy => ?_⟩
  by_cases hyp : y = p
  · subst hyp; simp [hε]
  · have hNormPos : 0 < ‖y - p‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hyp)
    let rSeq : ℕ → ℝ := fun n => 1 - (1 - r₀) / ((n : ℝ) + 2)
    have hrSeqMem (n : ℕ) : rSeq n ∈ Ico r₀ 1 := by
      dsimp [rSeq]
      have h1mr : 0 < 1 - r₀ := sub_pos.mpr hr₀
      have hDen : (1 : ℝ) < (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
      have hDivLt : (1 - r₀) / ((n : ℝ) + 2) < 1 - r₀ := div_lt_self h1mr hDen
      have hDivPos : 0 < (1 - r₀) / ((n : ℝ) + 2) := by positivity
      exact ⟨by linarith, by linarith⟩
    have hrSeqTend : Tendsto rSeq atTop (𝓝 1) := by
      have hEqR : rSeq = fun n : ℕ => 1 - (1 - r₀) * (1 / ((n + 1 : ℕ) + 1 : ℝ)) := by
        ext n; dsimp [rSeq]; push_cast; ring
      rw [hEqR]
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
        ((tendsto_const_nhds (x := 1 - r₀)).mul
          (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)))
    let Fint : ℝ → ℝ → F := fun r θ => (G r (p + θ • (y - p))) (y - p)
    have hFintCont : ContinuousOn (fun q : ℝ × ℝ => Fint q.1 q.2) (Icc r₀ 1 ×ˢ Icc 0 1) := by
      let path : ℝ × ℝ → ℝ × E := fun q => (q.1, p + q.2 • (y - p))
      have hPath : Continuous path :=
        continuous_fst.prodMk (continuous_const.add (continuous_snd.smul continuous_const))
      have hGpath : ContinuousOn (fun q : ℝ × ℝ => G q.1 (p + q.2 • (y - p)))
          (Icc r₀ 1 ×ˢ Icc 0 1) :=
        hGCont.comp hPath.continuousOn fun q hq => ⟨hq.1, mem_univ _⟩
      exact hGpath.clm_apply continuousOn_const
    have hFTC (n : ℕ) : V (rSeq n) y - V (rSeq n) p = ∫ θ in (0 : ℝ)..1, Fint (rSeq n) θ := by
      have hDerivθ : ∀ θ ∈ uIcc (0 : ℝ) 1,
          HasDerivAt (fun t => V (rSeq n) (p + t • (y - p))) (Fint (rSeq n) θ) θ := fun θ _ => by
        have hLine : HasDerivAt (fun t => p + t • (y - p)) (y - p) θ := by
          simpa using ((hasDerivAt_id θ).smul_const (y - p)).const_add p
        exact (hOpenDeriv (rSeq n) (hrSeqMem n) (p + θ • (y - p))).comp_hasDerivAt θ hLine
      have hContθ : ContinuousOn (Fint (rSeq n)) (uIcc (0 : ℝ) 1) :=
        hFintCont.comp (continuous_const.prodMk continuous_id).continuousOn
          fun θ hθ => ⟨Ico_subset_Icc_self (hrSeqMem n), uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1) ▸ hθ⟩
      have hInt := intervalIntegral.integral_eq_sub_of_hasDerivAt hDerivθ hContθ.intervalIntegrable
      simpa using hInt.symm
    obtain ⟨M_int, hMint⟩ :=
      (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hFintCont
    have hIntLim : Tendsto (fun n => ∫ θ in (0 : ℝ)..1, Fint (rSeq n) θ) atTop
        (𝓝 (∫ θ in (0 : ℝ)..1, Fint 1 θ)) := by
      refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
        (fun _ => M_int) ?_ ?_ ?_ ?_
      · exact Eventually.of_forall fun n => by
          rw [uIoc_of_le zero_le_one]
          exact ((hFintCont.comp (continuous_const.prodMk continuous_id).continuousOn
            fun θ hθ => ⟨Ico_subset_Icc_self (hrSeqMem n), hθ⟩).aestronglyMeasurable
              measurableSet_Icc).mono_measure (Measure.restrict_mono Ioc_subset_Icc_self le_rfl)
      · filter_upwards with n
        rw [uIoc_of_le zero_le_one]
        filter_upwards with θ hθ
        exact hMint ⟨rSeq n, θ⟩ ⟨Ico_subset_Icc_self (hrSeqMem n), Ioc_subset_Icc_self hθ⟩
      · exact intervalIntegrable_const
      · rw [uIoc_of_le zero_le_one]
        filter_upwards with θ hθ
        have hContR : ContinuousWithinAt (fun r => Fint r θ) (Icc r₀ 1) 1 :=
          (hFintCont.comp (continuous_id.prodMk continuous_const).continuousOn
            fun r hr => ⟨hr, Ioc_subset_Icc_self hθ⟩).continuousWithinAt (right_mem_Icc.mpr hr₀.le)
        exact hContR.tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          hrSeqTend (Eventually.of_forall fun n => Ico_subset_Icc_self (hrSeqMem n)))
    have hLHSLim : Tendsto (fun n => V (rSeq n) y - V (rSeq n) p) atTop
        (𝓝 (V 1 y - V 1 p)) := by
      have hContY : ContinuousWithinAt (fun r => V r y) (Icc r₀ 1) 1 :=
        (hVCont.comp (continuous_id.prodMk continuous_const).continuousOn
          fun r hr => ⟨hr, mem_univ y⟩).continuousWithinAt (right_mem_Icc.mpr hr₀.le)
      have hContP : ContinuousWithinAt (fun r => V r p) (Icc r₀ 1) 1 :=
        (hVCont.comp (continuous_id.prodMk continuous_const).continuousOn
          fun r hr => ⟨hr, mem_univ p⟩).continuousWithinAt (right_mem_Icc.mpr hr₀.le)
      exact (hContY.tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        hrSeqTend (Eventually.of_forall fun n => Ico_subset_Icc_self (hrSeqMem n)))).sub
        (hContP.tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          hrSeqTend (Eventually.of_forall fun n => Ico_subset_Icc_self (hrSeqMem n))))
    have hEqInt : V 1 y - V 1 p = ∫ θ in (0 : ℝ)..1, Fint 1 θ :=
      tendsto_nhds_unique hLHSLim (hIntLim.congr fun n => (hFTC n).symm)
    have hSubInt : V 1 y - V 1 p - (G 1 p) (y - p) =
        ∫ θ in (0 : ℝ)..1, (G 1 (p + θ • (y - p)) - G 1 p) (y - p) := by
      rw [hEqInt]
      have hConstInt : (G 1 p) (y - p) = ∫ _ in (0 : ℝ)..1, (G 1 p) (y - p) := by
        rw [intervalIntegral.integral_const, sub_zero, one_smul]
      rw [hConstInt, ← intervalIntegral.integral_sub]
      · refine intervalIntegral.integral_congr fun θ _ => ?_
        simp [Fint]
      · exact (hFintCont.comp (continuous_const.prodMk continuous_id).continuousOn
          fun θ hθ => ⟨right_mem_Icc.mpr hr₀.le, uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1) ▸ hθ⟩).intervalIntegrable
      · exact intervalIntegrable_const
    have hIntegrandLe : ∀ θ ∈ uIoc (0 : ℝ) 1,
        ‖(G 1 (p + θ • (y - p)) - G 1 p) (y - p)‖ ≤ (ε / 2) * ‖y - p‖ := by
      intro θ hθ
      rw [uIoc_of_le zero_le_one] at hθ
      have hDist : dist (p + θ • (y - p)) p < δ := by
        rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
          abs_of_nonneg hθ.1.le]
        rw [dist_eq_norm] at hy
        exact (mul_le_of_le_one_left (norm_nonneg _) hθ.2).trans_lt hy
      have hGdiff : ‖G 1 (p + θ • (y - p)) - G 1 p‖ ≤ ε / 2 := by
        simpa [dist_eq_norm] using (hBall hDist).le
      exact ((G 1 (p + θ • (y - p)) - G 1 p).le_opNorm (y - p)).trans
        (mul_le_mul_of_nonneg_right hGdiff (norm_nonneg _))
    have hRemLe := intervalIntegral.norm_integral_le_of_norm_le_const hIntegrandLe
    rw [← hSubInt] at hRemLe
    have hRemLe' : ‖V 1 y - V 1 p - (G 1 p) (y - p)‖ ≤ (ε / 2) * ‖y - p‖ := by
      simpa using hRemLe
    rw [Real.dist_eq, sub_zero,
      abs_of_nonneg (mul_nonneg (inv_nonneg.mpr hNormPos.le) (norm_nonneg _))]
    calc ‖y - p‖⁻¹ * ‖V 1 y - V 1 p - (G 1 p) (y - p)‖
        ≤ ‖y - p‖⁻¹ * ((ε / 2) * ‖y - p‖) := mul_le_mul_of_nonneg_left hRemLe' (by positivity)
      _ = ε / 2 := by field_simp [hNormPos.ne']
      _ < ε := half_lt_self hε

/-- Passing `r → 1⁻` through FTC shows that `p ↦ J.value (φ r p)` stays `ContDiff ℝ k`
on `Icc r₀ 1` with jointly continuous derivatives `≤ k`, exact chain-rule first derivative,
and a linear operator-norm bound depending only on `(k, D_φ)`. -/
theorem boundary_comp_contDiff_and_bound {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (k : ℕ) :
    ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
      {U : Set Cartesian} (_hU : IsOpen U) {g : Cartesian → F} (J : ClosedPatchJets U g k)
      {r₀ : ℝ} (_hr₀ : r₀ < 1) (φ : ℝ → E → Cartesian),
      (∀ r ∈ Ico r₀ 1, MapsTo (φ r) univ U) →
      (∀ r ∈ Icc r₀ 1, MapsTo (φ r) univ (closure U)) →
      (∀ r ∈ Icc r₀ 1, ContDiff ℝ (k : ℕ∞) (φ r)) →
      (∀ j ≤ k, ContinuousOn (fun q : ℝ × E => iteratedFDeriv ℝ j (φ q.1) q.2) (Icc r₀ 1 ×ˢ univ)) →
      (∀ r ∈ Icc r₀ 1, ContDiff ℝ (k : ℕ∞) (fun p => J.value (φ r p))) ∧
      (∀ j ≤ k, ContinuousOn (fun q : ℝ × E =>
          iteratedFDeriv ℝ j (fun p => J.value (φ q.1 p)) q.2) (Icc r₀ 1 ×ˢ univ)) ∧
      (∀ (D_φ M_J : ℝ), 0 ≤ D_φ → 0 ≤ M_J →
        (∀ r ∈ Icc r₀ 1, ∀ j : ℕ, 1 ≤ j → j ≤ k → ∀ p, ‖iteratedFDeriv ℝ j (φ r) p‖ ≤ D_φ) →
        (∀ j ≤ k, ∀ x ∈ closure U, ‖J.jet j x‖ ≤ M_J) →
        ∀ r ∈ Icc r₀ 1, ∀ j ≤ k, ∀ p,
          ‖iteratedFDeriv ℝ j (fun y => J.value (φ r y)) p‖ ≤ boundaryChainFactor k D_φ * M_J) := by
  induction k with
  | zero =>
    intro F _ _ _ U _hU g J r₀ _hr₀ φ _hOpen hClosed _hPhiDiff hPhiCont
    have hPhi0 : ContinuousOn (fun q : ℝ × E => φ q.1 q.2) (Icc r₀ 1 ×ˢ univ) := by
      have h0 := hPhiCont 0 le_rfl
      exact (continuousMultilinearCurryFin0 ℝ E Cartesian).continuous.comp_continuousOn h0 |>.congr
        fun q _ => by simp [iteratedFDeriv_zero_apply]
    have hValCont : ContinuousOn (fun q : ℝ × E => J.value (φ q.1 q.2)) (Icc r₀ 1 ×ˢ univ) :=
      (closedPatchJets_value_continuousOn J).comp hPhi0 fun q hq => hClosed q.1 hq.1 (mem_univ q.2)
    refine ⟨fun r hr => contDiff_zero.mpr ?_, fun j hj => ?_, ?_⟩
    · exact continuousOn_univ.mp (hValCont.comp (continuous_const.prodMk continuous_id).continuousOn
        fun p _ => ⟨hr, mem_univ p⟩)
    · obtain rfl : j = 0 := Nat.le_zero.mp hj
      have hEq : (fun q : ℝ × E => iteratedFDeriv ℝ 0 (fun p => J.value (φ q.1 p)) q.2) =
          fun q => (continuousMultilinearCurryFin0 ℝ E F).symm (J.value (φ q.1 q.2)) := by
        funext q; ext m; simp [iteratedFDeriv_zero_apply]
      rw [hEq]
      exact (continuousMultilinearCurryFin0 ℝ E F).symm.continuous.comp_continuousOn hValCont
    · intro D_φ M_J _hD _hM _hPhiBd hJBd r hr j hj p
      obtain rfl : j = 0 := Nat.le_zero.mp hj
      rw [norm_iteratedFDeriv_zero, boundaryChainFactor, one_mul, closedPatchJets_value_jet0,
        LinearIsometryEquiv.norm_map]
      exact hJBd 0 le_rfl (φ r p) (hClosed r hr (mem_univ p))
  | succ k ih =>
    intro F _ _ _ U hU g J r₀ hr₀ φ hOpen hClosed hPhiDiff hPhiCont
    let Jd := J.derivative
    have hPhiDiffK : ∀ r ∈ Icc r₀ 1, ContDiff ℝ (k : ℕ∞) (φ r) := fun r hr =>
      (hPhiDiff r hr).of_le (by exact_mod_cast Nat.le_succ k)
    have hPhiContK : ∀ j ≤ k, ContinuousOn (fun q : ℝ × E => iteratedFDeriv ℝ j (φ q.1) q.2)
        (Icc r₀ 1 ×ˢ univ) := fun j hj => hPhiCont j (hj.trans (Nat.le_succ k))
    obtain ⟨hJdDiff, hJdCont, hJdBound⟩ :=
      ih hU Jd hr₀ φ hOpen hClosed hPhiDiffK hPhiContK
    let compBilin : (Cartesian →L[ℝ] F) →L[ℝ] (E →L[ℝ] Cartesian) →L[ℝ] (E →L[ℝ] F) :=
      ContinuousLinearMap.compL ℝ E Cartesian F
    let A : ℝ → E → (Cartesian →L[ℝ] F) := fun r p => Jd.value (φ r p)
    let Dφ : ℝ → E → (E →L[ℝ] Cartesian) := fun r p => fderiv ℝ (φ r) p
    have hDφDiff : ∀ r ∈ Icc r₀ 1, ContDiff ℝ (k : ℕ∞) (Dφ r) := fun r hr =>
      (hPhiDiff r hr).fderiv_right (m := (k : ℕ∞)) (by norm_cast)
    have hDφCont : ∀ j ≤ k, ContinuousOn (fun q : ℝ × E => iteratedFDeriv ℝ j (Dφ q.1) q.2)
        (Icc r₀ 1 ×ˢ univ) := fun j hj => by
      have h1 := hPhiCont (j + 1) (Nat.succ_le_succ hj)
      have hEq : (fun q : ℝ × E => iteratedFDeriv ℝ j (Dφ q.1) q.2) =
          fun q => continuousMultilinearCurryRightEquiv' ℝ j E Cartesian
            (iteratedFDeriv ℝ (j + 1) (φ q.1) q.2) := by
        funext q; exact iteratedFDeriv_fderiv_eq j (φ q.1) q.2
      rw [hEq]
      exact (continuousMultilinearCurryRightEquiv' ℝ j E Cartesian).continuous.comp_continuousOn h1
    obtain ⟨hG_diff, hG_cont⟩ :=
      joint_continuous_iteratedFDeriv_bilinear k compBilin A Dφ hJdDiff hDφDiff hJdCont hDφCont
    let G : ℝ → E → (E →L[ℝ] F) := fun r p => compBilin (A r p) (Dφ r p)
    have hG_joint : ContinuousOn (fun q : ℝ × E => G q.1 q.2) (Icc r₀ 1 ×ˢ univ) := by
      have h0 := hG_cont 0 (Nat.zero_le k)
      have hEq : (fun q : ℝ × E => G q.1 q.2) =
          fun q => (continuousMultilinearCurryFin0 ℝ E (E →L[ℝ] F))
            (iteratedFDeriv ℝ 0 (fun p => compBilin (A q.1 p) (Dφ q.1 p)) q.2) := by
        funext q; simp [G, iteratedFDeriv_zero_apply]
      rw [hEq]
      exact (continuousMultilinearCurryFin0 ℝ E (E →L[ℝ] F)).continuous.comp_continuousOn h0
    have hPhi0 : ContinuousOn (fun q : ℝ × E => φ q.1 q.2) (Icc r₀ 1 ×ˢ univ) := by
      have h0 := hPhiCont 0 (Nat.zero_le _)
      exact (continuousMultilinearCurryFin0 ℝ E Cartesian).continuous.comp_continuousOn h0 |>.congr
        fun q _ => by simp [iteratedFDeriv_zero_apply]
    have hValCont : ContinuousOn (fun q : ℝ × E => J.value (φ q.1 q.2)) (Icc r₀ 1 ×ˢ univ) :=
      (closedPatchJets_value_continuousOn J).comp hPhi0 fun q hq => hClosed q.1 hq.1 (mem_univ q.2)
    have hOpenDeriv : ∀ r ∈ Ico r₀ 1, ∀ p : E,
        HasFDerivAt (fun z => J.value (φ r z)) (G r p) p := by
      intro r hr p
      have hφp : HasFDerivAt (φ r) (Dφ r p) p :=
        ((hPhiDiff r (Ico_subset_Icc_self hr)).differentiable (by norm_cast) p).hasFDerivAt
      have hMapU : MapsTo (φ r) univ U := hOpen r hr
      have hJdiff : HasFDerivAt g (fderivWithin ℝ g U (φ r p)) (φ r p) := by
        have hD := ((J.contDiffOn.of_le (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le k))).differentiableOn
          one_ne_zero (φ r p) (hMapU (mem_univ p))).differentiableAt (hU.mem_nhds (hMapU (mem_univ p)))
        exact hD.hasFDerivAt.congr_fderiv (fderivWithin_of_isOpen hU (hMapU (mem_univ p))).symm
      have hAeq : A r p = fderivWithin ℝ g U (φ r p) := by
        dsimp [A, Jd]
        exact J.derivative.value_eq (hMapU (mem_univ p))
      have hComp := (hJdiff.comp p hφp)
      rw [← hAeq] at hComp
      have hFunEq : (fun z => J.value (φ r z)) = g ∘ φ r := by
        funext z; exact J.value_eq (hMapU (mem_univ z))
      rw [hFunEq]
      exact hComp
    have hEndpointDeriv : ∀ p : E, HasFDerivAt (fun z => J.value (φ 1 z)) (G 1 p) p :=
      hasFDerivAt_boundary_endpoint hr₀ (fun r z => J.value (φ r z)) G hValCont hG_joint hOpenDeriv
    have hAllDeriv : ∀ r ∈ Icc r₀ 1, fderiv ℝ (fun z => J.value (φ r z)) = G r := by
      intro r hr
      funext p
      rcases eq_or_lt_of_le hr.2 with rfl | hlt
      · exact (hEndpointDeriv p).fderiv
      · exact (hOpenDeriv r ⟨hr.1, hlt⟩ p).fderiv
    have hDiffSucc : ∀ r ∈ Icc r₀ 1, ContDiff ℝ ((k + 1 : ℕ) : ℕ∞) (fun p => J.value (φ r p)) := by
      intro r hr
      have hCast : (((k + 1 : ℕ) : ℕ∞) : WithTop ℕ∞) = (((k : ℕ) : ℕ∞) : WithTop ℕ∞) + 1 := by
        simp [WithTop.coe_add]
      rw [hCast, contDiff_succ_iff_fderiv]
      refine ⟨fun p => ?_, ?_⟩
      · rcases eq_or_lt_of_le hr.2 with rfl | hlt
        · exact (hEndpointDeriv p).differentiableAt
        · exact (hOpenDeriv r ⟨hr.1, hlt⟩ p).differentiableAt
      · refine ⟨fun hEq => absurd hEq WithTop.coe_ne_top, ?_⟩
        rw [hAllDeriv r hr]
        exact hG_diff r hr
    refine ⟨hDiffSucc, fun j hj => ?_, ?_⟩
    · cases j with
      | zero =>
        have hEq : (fun q : ℝ × E => iteratedFDeriv ℝ 0 (fun p => J.value (φ q.1 p)) q.2) =
            fun q => (continuousMultilinearCurryFin0 ℝ E F).symm (J.value (φ q.1 q.2)) := by
          funext q; ext m; simp [iteratedFDeriv_zero_apply]
        rw [hEq]
        exact (continuousMultilinearCurryFin0 ℝ E F).symm.continuous.comp_continuousOn hValCont
      | succ m =>
        have hm : m ≤ k := Nat.le_of_succ_le_succ hj
        have hEq : EqOn (fun q : ℝ × E =>
              iteratedFDeriv ℝ (m + 1) (fun p => J.value (φ q.1 p)) q.2)
            (fun q => (continuousMultilinearCurryRightEquiv' ℝ m E F).symm
              (iteratedFDeriv ℝ m (G q.1) q.2)) (Icc r₀ 1 ×ˢ univ) := by
          intro q hq
          dsimp only
          rw [iteratedFDeriv_succ_eq_comp_right, Function.comp_apply, hAllDeriv q.1 hq.1]
        exact ((continuousMultilinearCurryRightEquiv' ℝ m E F).symm.continuous.comp_continuousOn
          (hG_cont m hm)).congr hEq
    · intro D_φ M_J hD hM hPhiBd hJBd r hr j hj p
      cases j with
      | zero =>
        rw [norm_iteratedFDeriv_zero, closedPatchJets_value_jet0, LinearIsometryEquiv.norm_map]
        have hJ0 := hJBd 0 (Nat.zero_le _) (φ r p) (hClosed r hr (mem_univ p))
        exact hJ0.trans (le_mul_of_one_le_left hM (one_le_boundaryChainFactor (k + 1) hD))
      | succ m =>
        have hm : m ≤ k := Nat.le_of_succ_le_succ hj
        rw [iteratedFDeriv_succ_eq_comp_right, Function.comp_apply,
          LinearIsometryEquiv.norm_map, hAllDeriv r hr]
        have hJBdK : ∀ i ≤ k, ∀ x ∈ closure U, ‖Jd.jet i x‖ ≤ M_J := by
          intro i hi x hx
          change ‖(continuousMultilinearCurryRightEquiv' ℝ i Cartesian F)
              (J.jet (i + 1) x)‖ ≤ M_J
          rw [LinearIsometryEquiv.norm_map]
          exact hJBd (i + 1) (Nat.succ_le_succ hi) x hx
        have hABd : ∀ i ≤ m, ‖iteratedFDeriv ℝ i (A r) p‖ ≤ boundaryChainFactor k D_φ * M_J :=
          fun i hi => hJdBound D_φ M_J hD hM (fun r' hr' l hl1 hlk p' =>
            hPhiBd r' hr' l hl1 (hlk.trans (Nat.le_succ k)) p') hJBdK r hr i (hi.trans hm) p
        have hBil := (ContinuousLinearMap.compL ℝ E Cartesian F).norm_iteratedFDerivWithin_le_of_bilinear_of_le_one
          ((hJdDiff r hr).contDiffOn) ((hDφDiff r hr).contDiffOn) uniqueDiffOn_univ
          (mem_univ p) (by exact_mod_cast hm) (ContinuousLinearMap.norm_compL_le ℝ E Cartesian F)
        simp only [iteratedFDerivWithin_univ] at hBil
        calc ‖iteratedFDeriv ℝ m (fun y => compBilin (A r y) (Dφ r y)) p‖
            ≤ ∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) *
                ‖iteratedFDeriv ℝ i (A r) p‖ * ‖iteratedFDeriv ℝ (m - i) (Dφ r) p‖ := hBil
          _ ≤ ∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) *
                (boundaryChainFactor k D_φ * M_J) * D_φ := by
              refine Finset.sum_le_sum fun i hi => ?_
              have him : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
              have hAi := hABd i him
              have hDi : ‖iteratedFDeriv ℝ (m - i) (Dφ r) p‖ ≤ D_φ := by
                rw [iteratedFDeriv_fderiv_eq, LinearIsometryEquiv.norm_map]
                exact hPhiBd r hr (m - i + 1) (Nat.succ_pos _) (by omega) p
              refine mul_le_mul (mul_le_mul_of_nonneg_left hAi (Nat.cast_nonneg _)) hDi
                (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg _)
                  (mul_nonneg (boundaryChainFactor_nonneg k hD) hM))
          _ = (∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) * boundaryChainFactor k D_φ * D_φ) * M_J := by
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun i _ => by ring
          _ ≤ (∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * boundaryChainFactor k D_φ * D_φ) * M_J := by
              refine mul_le_mul_of_nonneg_right ?_ hM
              calc ∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) * boundaryChainFactor k D_φ * D_φ
                  ≤ ∑ i ∈ Finset.range (m + 1), (k.choose i : ℝ) * boundaryChainFactor k D_φ * D_φ :=
                    Finset.sum_le_sum fun i _ =>
                      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
                        (Nat.cast_le.mpr (Nat.choose_le_choose i hm))
                        (boundaryChainFactor_nonneg k hD)) hD
                _ ≤ ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * boundaryChainFactor k D_φ * D_φ :=
                    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.succ_le_succ hm))
                      fun i _ _ => mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
                        (boundaryChainFactor_nonneg k hD)) hD
          _ ≤ boundaryChainFactor (k + 1) D_φ * M_J := by
              rw [boundaryChainFactor_succ]
              exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) hM

/-- First-order chain rule at the boundary `r = 1` for `k ≥ 1`. -/
theorem boundary_comp_hasFDerivAt_one {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {U : Set Cartesian} (hU : IsOpen U) {g : Cartesian → F} {k : ℕ}
    (J : ClosedPatchJets U g (k + 1)) {r₀ : ℝ} (hr₀ : r₀ < 1) (φ : ℝ → E → Cartesian)
    (hOpen : ∀ r ∈ Ico r₀ 1, MapsTo (φ r) univ U)
    (hClosed : ∀ r ∈ Icc r₀ 1, MapsTo (φ r) univ (closure U))
    (hPhiDiff : ∀ r ∈ Icc r₀ 1, ContDiff ℝ ((k + 1 : ℕ) : ℕ∞) (φ r))
    (hPhiCont : ∀ j ≤ k + 1,
      ContinuousOn (fun q : ℝ × E => iteratedFDeriv ℝ j (φ q.1) q.2) (Icc r₀ 1 ×ˢ univ))
    (p : E) :
    HasFDerivAt (fun z => J.value (φ 1 z))
      ((J.derivative.value (φ 1 p)).comp (fderiv ℝ (φ 1) p)) p := by
  have hPhi0 : ContinuousOn (fun q : ℝ × E => φ q.1 q.2) (Icc r₀ 1 ×ˢ univ) := by
    have h0 := hPhiCont 0 (Nat.zero_le _)
    exact (continuousMultilinearCurryFin0 ℝ E Cartesian).continuous.comp_continuousOn h0 |>.congr
      fun q _ => by simp [iteratedFDeriv_zero_apply]
  have hValCont : ContinuousOn (fun q : ℝ × E => J.value (φ q.1 q.2)) (Icc r₀ 1 ×ˢ univ) :=
    (closedPatchJets_value_continuousOn J).comp hPhi0 fun q hq => hClosed q.1 hq.1 (mem_univ q.2)
  have hDerCont : ContinuousOn (fun q : ℝ × E => J.derivative.value (φ q.1 q.2)) (Icc r₀ 1 ×ˢ univ) :=
    (closedPatchJets_value_continuousOn J.derivative).comp hPhi0
      fun q hq => hClosed q.1 hq.1 (mem_univ q.2)
  have hDφCont : ContinuousOn (fun q : ℝ × E => fderiv ℝ (φ q.1) q.2) (Icc r₀ 1 ×ˢ univ) := by
    have h1 := hPhiCont 1 (by omega)
    have hEq1 : (fun q : ℝ × E => fderiv ℝ (φ q.1) q.2) =
        fun q => continuousMultilinearCurryFin1 ℝ E Cartesian
          (iteratedFDeriv ℝ 1 (φ q.1) q.2) := by
      funext q
      refine ContinuousLinearMap.ext fun v => ?_
      change fderiv ℝ (φ q.1) q.2 v = (iteratedFDeriv ℝ 1 (φ q.1) q.2) (fun _ => v)
      rw [iteratedFDeriv_one_apply]
    rw [hEq1]
    exact (continuousMultilinearCurryFin1 ℝ E Cartesian).continuous.comp_continuousOn h1
  let G : ℝ → E → (E →L[ℝ] F) := fun r q =>
    (J.derivative.value (φ r q)).comp (fderiv ℝ (φ r) q)
  have hGCont : ContinuousOn (fun q : ℝ × E => G q.1 q.2) (Icc r₀ 1 ×ˢ univ) :=
    isBoundedBilinearMap_comp.continuous.comp_continuousOn (hDerCont.prodMk hDφCont)
  have hOpenDeriv : ∀ r ∈ Ico r₀ 1, ∀ q : E, HasFDerivAt (fun z => J.value (φ r z)) (G r q) q := by
    intro r hr q
    have hφq : HasFDerivAt (φ r) (fderiv ℝ (φ r) q) q :=
      ((hPhiDiff r (Ico_subset_Icc_self hr)).differentiable (by exact_mod_cast Nat.succ_ne_zero k) q).hasFDerivAt
    have hMapU : MapsTo (φ r) univ U := hOpen r hr
    have hJdiff : HasFDerivAt g (fderivWithin ℝ g U (φ r q)) (φ r q) := by
      have hD := ((J.contDiffOn.of_le (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le k))).differentiableOn
        one_ne_zero (φ r q) (hMapU (mem_univ q))).differentiableAt (hU.mem_nhds (hMapU (mem_univ q)))
      exact hD.hasFDerivAt.congr_fderiv (fderivWithin_of_isOpen hU (hMapU (mem_univ q))).symm
    have hAeq : J.derivative.value (φ r q) = fderivWithin ℝ g U (φ r q) :=
      J.derivative.value_eq (hMapU (mem_univ q))
    have hComp := hJdiff.comp q hφq
    rw [← hAeq] at hComp
    have hFunEq : (fun z => J.value (φ r z)) = g ∘ φ r := by
      funext z; exact J.value_eq (hMapU (mem_univ z))
    rw [hFunEq]
    exact hComp
  exact hasFDerivAt_boundary_endpoint hr₀ (fun r z => J.value (φ r z)) G hValCont hGCont hOpenDeriv p

end BoundaryChainRule

section WallRestriction

/-- Cylindrical radial-wall interpolation map `(r, (θ, z)) ↦ wallParam (r • h) θ z`. -/
def cylParam {L : ℝ} (h : AddCircle L → ℝ) (r : ℝ) (q : ℝ × ℝ) : Cartesian :=
  WithLp.toLp 2 ![r * liftCircle L h q.2 * Real.cos q.1,
    r * liftCircle L h q.2 * Real.sin q.1, q.2]

theorem cylParam_one {L : ℝ} (h : AddCircle L → ℝ) (q : ℝ × ℝ) :
    cylParam h 1 q = wallParam (liftCircle L h) q.1 q.2 := by
  ext i
  fin_cases i <;> simp [cylParam, wallParam]

theorem cylParam_mem_liftedTube {L : ℝ} {h : AddCircle L → ℝ}
    (hp : ∀ z, 0 < h z) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (q : ℝ × ℝ) :
    cylParam h r q ∈ liftedTube h := by
  change ‖(periodicProjection L (cylParam h r q)).1‖ < liftCircle L h q.2
  have hPos : 0 < liftCircle L h q.2 := hp (q.2 : AddCircle L)
  have hNormSq : ‖(periodicProjection L (cylParam h r q)).1‖ ^ 2 =
      (r * liftCircle L h q.2) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    change (r * liftCircle L h q.2 * Real.cos q.1) ^ 2 +
        (r * liftCircle L h q.2 * Real.sin q.1) ^ 2 = (r * liftCircle L h q.2) ^ 2
    have hId := Real.cos_sq_add_sin_sq q.1
    linear_combination (r * liftCircle L h q.2) ^ 2 * hId
  have hNorm : ‖(periodicProjection L (cylParam h r q)).1‖ = r * liftCircle L h q.2 := by
    apply (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg hr0 hPos.le)).mp
    exact hNormSq
  rw [hNorm]
  nlinarith

theorem cylParam_mem_liftedClosedTube {L : ℝ} {h : AddCircle L → ℝ}
    (hc : Continuous h) (hp : ∀ z, 0 < h z) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (q : ℝ × ℝ) :
    cylParam h r q ∈ closure (liftedTube h) := by
  let _ := hc
  rcases eq_or_lt_of_le hr1 with rfl | hlt
  · refine mem_closure_iff_seq_limit.mpr ⟨fun n => cylParam h (1 - 1 / ((n : ℝ) + 2)) q, ?_, ?_⟩
    · intro n
      refine cylParam_mem_liftedTube hp ?_ ?_ q
      · have : (1 : ℝ) / ((n : ℝ) + 2) ≤ 1 / 2 := by
          gcongr; linarith [Nat.cast_nonneg (α := ℝ) n]
        linarith
      · have : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
        linarith
    · have hContR : Continuous fun s : ℝ => cylParam h s q := by
        refine (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.continuous.comp ?_
        refine continuous_pi fun i => ?_
        fin_cases i <;> continuity
      have hTendR : Tendsto (fun n : ℕ => (1 : ℝ) - 1 / ((n : ℝ) + 2)) atTop (𝓝 1) := by
        have hEq : (fun n : ℕ => (1 : ℝ) - 1 / ((n : ℝ) + 2)) =
            fun n : ℕ => 1 - 1 / (((n + 1 : ℕ) : ℝ) + 1) := by
          ext n; push_cast; ring
        rw [hEq]
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
          (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1))
      exact (hContR.tendsto 1).comp hTendR
  · exact subset_closure (cylParam_mem_liftedTube hp hr0 hlt q)

private theorem cylParam_contDiff {L ν : ℝ} {m : ℕ}
    (h : HolderProfile L (m + 3) ν) (r : ℝ) :
    ContDiff ℝ ((m + 2 : ℕ) : ℕ∞) (cylParam h.val r) := by
  have hh : ContDiff ℝ ((m + 2 : ℕ) : ℕ∞) (liftCircle L h.val) :=
    h.property.1.of_le (Nat.cast_le.mpr (by omega))
  refine ContDiff.comp (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.contDiff ?_
  rw [contDiff_pi]
  intro i
  fin_cases i
  · exact ((contDiff_const.mul (hh.comp contDiff_snd)).mul (Real.contDiff_cos.comp contDiff_fst))
  · exact ((contDiff_const.mul (hh.comp contDiff_snd)).mul (Real.contDiff_sin.comp contDiff_fst))
  · exact contDiff_snd

private theorem cylParam_joint_continuous_derivs {L ν : ℝ} {m : ℕ}
    (h : HolderProfile L (m + 3) ν) {j : ℕ} (hj : j ≤ m + 2) :
    ContinuousOn (fun q : ℝ × (ℝ × ℝ) => iteratedFDeriv ℝ j (cylParam h.val q.1) q.2)
      (Icc (1 / 2 : ℝ) 1 ×ˢ univ) := by
  have hh : ContDiff ℝ ((m + 2 : ℕ) : ℕ∞) (liftCircle L h.val) :=
    h.property.1.of_le (Nat.cast_le.mpr (by omega))
  let φ0 : ℝ × ℝ → Cartesian := fun q =>
    WithLp.toLp 2 ![liftCircle L h.val q.2 * Real.cos q.1, liftCircle L h.val q.2 * Real.sin q.1, 0]
  have hφ0Diff : ContDiff ℝ ((m + 2 : ℕ) : ℕ∞) φ0 := by
    refine ContDiff.comp (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.contDiff ?_
    rw [contDiff_pi]
    intro i
    fin_cases i
    · exact (hh.comp contDiff_snd).mul (Real.contDiff_cos.comp contDiff_fst)
    · exact (hh.comp contDiff_snd).mul (Real.contDiff_sin.comp contDiff_fst)
    · exact contDiff_const
  let ψ1 : ℝ × ℝ → Cartesian := fun q => WithLp.toLp 2 ![0, 0, q.2]
  have hψ1Diff : ContDiff ℝ ((m + 2 : ℕ) : ℕ∞) ψ1 := by
    refine ContDiff.comp (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.contDiff ?_
    rw [contDiff_pi]
    intro i
    fin_cases i <;> [exact contDiff_const; exact contDiff_const; exact contDiff_snd]
  have hDecomp (r : ℝ) : cylParam h.val r = r • φ0 + ψ1 := by
    funext q
    ext i
    fin_cases i <;> simp [cylParam, φ0, ψ1, mul_assoc]
  have hAdd (r : ℝ) : iteratedFDeriv ℝ j (cylParam h.val r) =
      r • iteratedFDeriv ℝ j φ0 + iteratedFDeriv ℝ j ψ1 := by
    funext q
    let φr : ℝ × ℝ → Cartesian := fun y => r • φ0 y
    have hφrDiff : ContDiff ℝ ((m + 2 : ℕ) : ℕ∞) φr :=
      (contDiff_const (c := r)).smul hφ0Diff
    have hDecomp' : cylParam h.val r = φr + ψ1 := hDecomp r
    rw [hDecomp']
    rw [iteratedFDeriv_add (hφrDiff.of_le (by exact_mod_cast hj))
      (hψ1Diff.of_le (by exact_mod_cast hj))]
    have hSmul : iteratedFDeriv ℝ j φr = r • iteratedFDeriv ℝ j φ0 := by
      funext y
      exact iteratedFDeriv_const_smul_apply (a := r) (hφ0Diff.contDiffAt.of_le (by exact_mod_cast hj))
    rw [hSmul]
  have hCont0 : Continuous (iteratedFDeriv ℝ j φ0) :=
    hφ0Diff.continuous_iteratedFDeriv (by exact_mod_cast hj)
  have hCont1 : Continuous (iteratedFDeriv ℝ j ψ1) :=
    hψ1Diff.continuous_iteratedFDeriv (by exact_mod_cast hj)
  have hContFull : Continuous (fun q : ℝ × (ℝ × ℝ) =>
      q.1 • iteratedFDeriv ℝ j φ0 q.2 + iteratedFDeriv ℝ j ψ1 q.2) :=
    (continuous_fst.smul (hCont0.comp continuous_snd)).add (hCont1.comp continuous_snd)
  exact hContFull.continuousOn.congr fun q _ => congrFun (hAdd q.1) q.2

theorem wallParam_closedPatchJets_fderiv {L ν : ℝ} [Fact (0 < L)] {m : ℕ}
    (hν₀ : 0 ≤ ν) (hν₁ : ν ≤ 1) (h : HolderProfile L (m + 3) ν) :
    ∃ (J_dw : ClosedPatchJets (univ : Set (ℝ × ℝ))
        (fderiv ℝ (fun q : ℝ × ℝ => wallParam (liftCircle L h.val) q.1 q.2)) (m + 1))
      (B_dw : ℝ), 0 ≤ B_dw ∧ HolderBudget J_dw ν B_dw := by
  have hc1 : ContDiff ℝ 1 (liftCircle L h.val) :=
    h.property.1.of_le (by exact_mod_cast (show 1 ≤ m + 3 by omega))
  obtain ⟨J₀, J₁, _, B, hB_nn, hJ₀, hJ₁, _⟩ := holderProfile_jets_012 (k := m + 1) hν₀ hν₁ h
  let fstCLM : (ℝ × ℝ) →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ ℝ
  let sndCLM : (ℝ × ℝ) →L[ℝ] ℝ := ContinuousLinearMap.snd ℝ ℝ ℝ
  have hFst : ‖fstCLM‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun p => by
    rw [one_mul]; exact le_max_left _ _
  have hSnd : ‖sndCLM‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun p => by
    rw [one_mul]; exact le_max_right _ _
  let Jh := closedPatchJetsCompLinear isOpen_univ sndCLM (mapsTo_univ _ _) J₀
  let Jh₁ := closedPatchJetsCompLinear isOpen_univ sndCLM (mapsTo_univ _ _) J₁
  have hJh := holderBudget_closedPatchJetsCompLinear isOpen_univ sndCLM hSnd (mapsTo_univ _ _) hν₀ hJ₀
  have hJh₁ := holderBudget_closedPatchJetsCompLinear isOpen_univ sndCLM hSnd (mapsTo_univ _ _) hν₀ hJ₁
  obtain ⟨Jcos1, Bcos, hJcos1⟩ := exists_holderBudget_of_periodic_contDiffSucc
    (by positivity : 0 < 2 * Real.pi) hν₀ hν₁ (m + 1) (Real.contDiff_cos.of_le le_top)
    Real.cos_periodic
  obtain ⟨Jsin1, Bsin, hJsin1⟩ := exists_holderBudget_of_periodic_contDiffSucc
    (by positivity : 0 < 2 * Real.pi) hν₀ hν₁ (m + 1) (Real.contDiff_sin.of_le le_top)
    Real.sin_periodic
  let Jcos := closedPatchJetsCompLinear isOpen_univ fstCLM (mapsTo_univ _ _) Jcos1
  let Jsin := closedPatchJetsCompLinear isOpen_univ fstCLM (mapsTo_univ _ _) Jsin1
  have hJcos := holderBudget_closedPatchJetsCompLinear isOpen_univ fstCLM hFst (mapsTo_univ _ _) hν₀ hJcos1
  have hJsin := holderBudget_closedPatchJetsCompLinear isOpen_univ fstCLM hFst (mapsTo_univ _ _) hν₀ hJsin1
  let mulBilin : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := ContinuousLinearMap.mul ℝ ℝ
  have hMulNorm : ∀ a b : ℝ, ‖mulBilin a b‖ ≤ 1 * ‖a‖ * ‖b‖ := fun a b => by
    simp [mulBilin, Real.norm_eq_abs]
  obtain ⟨C_bil, hC_bil, hBil⟩ := exists_closedPatchJets_bilinear (E := ℝ × ℝ) (m + 1)
  obtain ⟨Jhs, hJhs⟩ := hBil mulBilin 1 zero_le_one hMulNorm convex_univ Jh Jsin hν₀ hν₁ hJh hJsin
  obtain ⟨Jhc, hJhc⟩ := hBil mulBilin 1 zero_le_one hMulNorm convex_univ Jh Jcos hν₀ hν₁ hJh hJcos
  obtain ⟨Jh1c, hJh1c⟩ := hBil mulBilin 1 zero_le_one hMulNorm convex_univ Jh₁ Jcos hν₀ hν₁ hJh₁ hJcos
  obtain ⟨Jh1s, hJh1s⟩ := hBil mulBilin 1 zero_le_one hMulNorm convex_univ Jh₁ Jsin hν₀ hν₁ hJh₁ hJsin
  let J00 := smulClosedPatchJets (-1 : ℝ) Jhs
  have hJ00 := holderBudget_smulClosedPatchJets (-1 : ℝ) hJhs
  let J1_const := closedPatchJetsConst (E := ℝ × ℝ) (1 : ℝ) (m + 1)
  have hJ1_const := holderBudget_closedPatchJetsConst (E := ℝ × ℝ) hν₀ (1 : ℝ) (m + 1)
  let e (i : Fin 3) : ℝ →L[ℝ] Cartesian :=
    (ContinuousLinearMap.id ℝ ℝ).smulRight (EuclideanSpace.single i 1)
  let basis (i : Fin 3) (d : (ℝ × ℝ) →L[ℝ] ℝ) : ℝ →L[ℝ] ((ℝ × ℝ) →L[ℝ] Cartesian) :=
    (ContinuousLinearMap.id ℝ ℝ).smulRight ((e i).comp d)
  have hBasisNorm (i : Fin 3) (d : (ℝ × ℝ) →L[ℝ] ℝ) (hd : ‖d‖ ≤ 1) : ‖basis i d‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun r => ?_
    change ‖r • (e i).comp d‖ ≤ 1 * ‖r‖
    rw [one_mul, norm_smul]
    have he : ‖e i‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun s => by
      change ‖s • EuclideanSpace.single i (1 : ℝ)‖ ≤ 1 * ‖s‖
      rw [one_mul, norm_smul, show ‖(EuclideanSpace.single i (1 : ℝ) : Cartesian)‖ = 1 by simp,
        mul_one]
    have hComp : ‖(e i).comp d‖ ≤ 1 :=
      (ContinuousLinearMap.opNorm_comp_le (e i) d).trans (mul_le_one₀ he (norm_nonneg _) hd)
    exact mul_le_of_le_one_right (norm_nonneg _) hComp
  let T00 := compLeftClosedPatchJets (basis 0 fstCLM) (fun r =>
    ((basis 0 fstCLM).le_opNorm r).trans (mul_le_of_le_one_left (norm_nonneg r)
      (hBasisNorm 0 fstCLM hFst))) J00
  let T01 := compLeftClosedPatchJets (basis 0 sndCLM) (fun r =>
    ((basis 0 sndCLM).le_opNorm r).trans (mul_le_of_le_one_left (norm_nonneg r)
      (hBasisNorm 0 sndCLM hSnd))) Jh1c
  let T10 := compLeftClosedPatchJets (basis 1 fstCLM) (fun r =>
    ((basis 1 fstCLM).le_opNorm r).trans (mul_le_of_le_one_left (norm_nonneg r)
      (hBasisNorm 1 fstCLM hFst))) Jhc
  let T11 := compLeftClosedPatchJets (basis 1 sndCLM) (fun r =>
    ((basis 1 sndCLM).le_opNorm r).trans (mul_le_of_le_one_left (norm_nonneg r)
      (hBasisNorm 1 sndCLM hSnd))) Jh1s
  let T21 := compLeftClosedPatchJets (basis 2 sndCLM) (fun r =>
    ((basis 2 sndCLM).le_opNorm r).trans (mul_le_of_le_one_left (norm_nonneg r)
      (hBasisNorm 2 sndCLM hSnd))) J1_const
  have hT00 := holderBudget_compLeftClosedPatchJets (basis 0 fstCLM) (hBasisNorm 0 fstCLM hFst) hJ00
  have hT01 := holderBudget_compLeftClosedPatchJets (basis 0 sndCLM) (hBasisNorm 0 sndCLM hSnd) hJh1c
  have hT10 := holderBudget_compLeftClosedPatchJets (basis 1 fstCLM) (hBasisNorm 1 fstCLM hFst) hJhc
  have hT11 := holderBudget_compLeftClosedPatchJets (basis 1 sndCLM) (hBasisNorm 1 sndCLM hSnd) hJh1s
  have hT21 := holderBudget_compLeftClosedPatchJets (basis 2 sndCLM) (hBasisNorm 2 sndCLM hSnd) hJ1_const
  let Ttot := addClosedPatchJets (addClosedPatchJets (addClosedPatchJets T00 T01)
    (addClosedPatchJets T10 T11)) T21
  have hTtot := holderBudget_addClosedPatchJets (holderBudget_addClosedPatchJets
    (holderBudget_addClosedPatchJets hT00 hT01) (holderBudget_addClosedPatchJets hT10 hT11)) hT21
  have hBtot_nn := holderBudget_nonneg hTtot
  let J_dw := Ttot.transfer (g := fderiv ℝ (fun q : ℝ × ℝ => wallParam (liftCircle L h.val) q.1 q.2))
      (fun q _ => by
    have hH : HasDerivAt (liftCircle L h.val) (deriv (liftCircle L h.val) q.2) q.2 :=
      (hc1.differentiable one_ne_zero q.2).hasDerivAt
    have h0 : HasFDerivAt (fun p : ℝ × ℝ => liftCircle L h.val p.2 * Real.cos p.1)
        ((-(liftCircle L h.val q.2 * Real.sin q.1)) • fstCLM +
          (deriv (liftCircle L h.val) q.2 * Real.cos q.1) • sndCLM) q :=
      ((hH.comp_hasFDerivAt q sndCLM.hasFDerivAt).mul
        ((Real.hasDerivAt_cos q.1).comp_hasFDerivAt q fstCLM.hasFDerivAt)).congr_fderiv (by
          refine ContinuousLinearMap.ext fun v => ?_
          simp [fstCLM, sndCLM, smul_eq_mul]
          ring)
    have h1 : HasFDerivAt (fun p : ℝ × ℝ => liftCircle L h.val p.2 * Real.sin p.1)
        ((liftCircle L h.val q.2 * Real.cos q.1) • fstCLM +
          (deriv (liftCircle L h.val) q.2 * Real.sin q.1) • sndCLM) q :=
      ((hH.comp_hasFDerivAt q sndCLM.hasFDerivAt).mul
        ((Real.hasDerivAt_sin q.1).comp_hasFDerivAt q fstCLM.hasFDerivAt)).congr_fderiv (by
          refine ContinuousLinearMap.ext fun v => ?_
          simp [fstCLM, sndCLM, smul_eq_mul]
          ring)
    have h2 : HasFDerivAt (fun p : ℝ × ℝ => p.2) sndCLM q := sndCLM.hasFDerivAt
    have hPi : HasFDerivAt
        (fun p : ℝ × ℝ => ![liftCircle L h.val p.2 * Real.cos p.1,
          liftCircle L h.val p.2 * Real.sin p.1, p.2])
        (ContinuousLinearMap.pi fun i : Fin 3 =>
          ![(-(liftCircle L h.val q.2 * Real.sin q.1)) • fstCLM +
              (deriv (liftCircle L h.val) q.2 * Real.cos q.1) • sndCLM,
            (liftCircle L h.val q.2 * Real.cos q.1) • fstCLM +
              (deriv (liftCircle L h.val) q.2 * Real.sin q.1) • sndCLM,
            sndCLM] i) q := by
      rw [hasFDerivAt_pi]
      intro i
      fin_cases i
      · simpa using h0
      · simpa using h1
      · simpa using h2
    have hFull := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.hasFDerivAt.comp q hPi
    have hFeq : ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm ∘
        fun p : ℝ × ℝ => ![liftCircle L h.val p.2 * Real.cos p.1,
          liftCircle L h.val p.2 * Real.sin p.1, p.2]) =
        fun p : ℝ × ℝ => wallParam (liftCircle L h.val) p.1 p.2 := by
      funext p; rfl
    rw [hFeq] at hFull
    rw [hFull.fderiv]
    refine ContinuousLinearMap.ext fun v => PiLp.ext fun i => ?_
    fin_cases i <;>
      simp [basis, e, fstCLM, sndCLM, mulBilin, Fin.isValue])
  obtain ⟨M, H, hB', hSum⟩ := hTtot
  exact ⟨J_dw, _, hBtot_nn,
    ⟨M, H, ⟨hB'.M_nonneg, hB'.H_nonneg, hB'.jet_le, hB'.increment_le⟩, hSum⟩⟩

/-- Core inductive wall restriction: for ANY `J : ClosedPatchJets (liftedTube h.val) g k` (`k ≤ m + 1`),
`q ↦ J.value (wallParam (liftCircle L h.val) q.1 q.2)` admits `ClosedPatchJets (univ : Set (ℝ × ℝ))`
with `HolderBudget` linear in the interior budget `B_J`. -/
theorem wallValueCompClosedPatchJets {L ν : ℝ} [Fact (0 < L)] {m : ℕ}
    (hν₀ : 0 ≤ ν) (hν₁ : ν ≤ 1) (h : HolderProfile L (m + 3) ν) (hp : ∀ z, 0 < h z) :
    ∀ k : ℕ, k ≤ m + 1 → ∃ C_wall ≥ 0,
      ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
        {g : Cartesian → F}
        (J : ClosedPatchJets (liftedTube h.val) g k) {B_J : ℝ},
        HolderBudget J ν B_J →
        ∃ Jw : ClosedPatchJets (univ : Set (ℝ × ℝ))
            (fun q : ℝ × ℝ => J.value (wallParam (liftCircle L h.val) q.1 q.2)) k,
          HolderBudget Jw ν (C_wall * B_J) := by
  have hc : Continuous h.val := continuous_coinduced_dom.mpr h.property.1.continuous
  obtain ⟨J_dw, B_dw, hBdw_nn, hJdw⟩ := wallParam_closedPatchJets_fderiv hν₀ hν₁ h
  have hDwBound : ∀ q : ℝ × ℝ,
      ‖fderiv ℝ (fun p : ℝ × ℝ => wallParam (liftCircle L h.val) p.1 p.2) q‖ ≤ B_dw := by
    intro q
    obtain ⟨M, H, hB, hSum⟩ := hJdw
    have hM0 : ‖J_dw.value q‖ ≤ M 0 := by
      rw [closedPatchJets_value_jet0, LinearIsometryEquiv.norm_map]
      exact hB.jet_le 0 (Nat.zero_le _) q (by simp)
    have hM0Sum : M 0 ≤ ∑ j ∈ Finset.range (m + 2), M j :=
      Finset.single_le_sum (fun j hj => hB.M_nonneg j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)))
        (Finset.mem_range.mpr (Nat.zero_lt_succ _))
    rw [J_dw.value_eq (mem_univ q)] at hM0
    linarith [hB.H_nonneg]
  have hWallLip : ∀ p q : ℝ × ℝ,
      ‖wallParam (liftCircle L h.val) p.1 p.2 - wallParam (liftCircle L h.val) q.1 q.2‖ ≤
        B_dw * dist p q := by
    intro p q
    have hDiff0 : ContDiff ℝ 1 (cylParam h.val 1) :=
      (cylParam_contDiff h 1).of_le (by norm_cast; omega)
    have hDiff : ContDiff ℝ 1 (fun r : ℝ × ℝ => wallParam (liftCircle L h.val) r.1 r.2) := by
      have hFun : (fun r : ℝ × ℝ => wallParam (liftCircle L h.val) r.1 r.2) = cylParam h.val 1 := by
        funext r; exact (cylParam_one h.val r).symm
      rw [hFun]
      exact hDiff0
    simpa [dist_eq_norm] using convex_univ.norm_image_sub_le_of_norm_fderivWithin_le
      (fun r _ => (hDiff.differentiable one_ne_zero r).differentiableWithinAt)
      (fun r _ => by rw [fderivWithin_univ]; exact hDwBound r) (mem_univ q) (mem_univ p)
  have hOpenPhi : ∀ r ∈ Ico (1 / 2 : ℝ) 1, MapsTo (cylParam h.val r) univ (liftedTube h.val) :=
    fun r hr _ _ => cylParam_mem_liftedTube hp (by linarith [hr.1]) hr.2 _
  have hClosedPhi : ∀ r ∈ Icc (1 / 2 : ℝ) 1,
      MapsTo (cylParam h.val r) univ (closure (liftedTube h.val)) :=
    fun r hr _ _ => cylParam_mem_liftedClosedTube hc hp (by linarith [hr.1]) hr.2 _
  have hWallMem (q : ℝ × ℝ) : wallParam (liftCircle L h.val) q.1 q.2 ∈ closure (liftedTube h.val) := by
    rw [← cylParam_one]
    exact cylParam_mem_liftedClosedTube hc hp zero_le_one le_rfl q
  intro k
  induction k with
  | zero =>
    intro _hk
    refine ⟨1 + B_dw ^ ν, by positivity, ?_⟩
    intro F _ _ _ g J B_J hJ
    have hB_nn : 0 ≤ B_J := holderBudget_nonneg hJ
    have hPhiDiff : ∀ r ∈ Icc (1 / 2 : ℝ) 1, ContDiff ℝ (0 : ℕ∞) (cylParam h.val r) :=
      fun r _ => (cylParam_contDiff h r).of_le (by exact_mod_cast Nat.zero_le _)
    have hPhiCont : ∀ j ≤ 0, ContinuousOn
        (fun q : ℝ × (ℝ × ℝ) => iteratedFDeriv ℝ j (cylParam h.val q.1) q.2)
        (Icc (1 / 2 : ℝ) 1 ×ˢ univ) := fun j hj => by
      obtain rfl : j = 0 := Nat.le_zero.mp hj
      exact cylParam_joint_continuous_derivs h (Nat.zero_le _)
    obtain ⟨hCompDiff, _, _⟩ := boundary_comp_contDiff_and_bound 0
      (isOpen_liftedTube hc) J (by norm_num : (1 / 2 : ℝ) < 1) (cylParam h.val)
      hOpenPhi hClosedPhi hPhiDiff hPhiCont
    have hWallEq : (fun q : ℝ × ℝ => J.value (cylParam h.val 1 q)) =
        fun q : ℝ × ℝ => J.value (wallParam (liftCircle L h.val) q.1 q.2) := by
      funext q; rw [cylParam_one]
    have hContWall : ContinuousOn
        (fun q : ℝ × ℝ => J.value (wallParam (liftCircle L h.val) q.1 q.2))
        (closure (univ : Set (ℝ × ℝ))) := by
      rw [← hWallEq]
      exact (hCompDiff 1 (right_mem_Icc.mpr (by norm_num))).continuous.continuousOn
    let Jw := closedPatchJetsZero isOpen_univ hContWall (fun _ _ => rfl)
    obtain ⟨M, H, hB, hSum⟩ := hJ
    have hM0_le : M 0 ≤ B_J := by
      have hS := Finset.single_le_sum (fun j hj => hB.M_nonneg j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)))
        (Finset.mem_range.mpr (Nat.zero_lt_succ _))
      linarith [hB.H_nonneg]
    have hH_le : H ≤ B_J := by
      have hS : 0 ≤ ∑ j ∈ Finset.range 1, M j :=
        Finset.sum_nonneg fun j hj => hB.M_nonneg j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
      linarith
    have hPtBd : ∀ q ∈ closure (univ : Set (ℝ × ℝ)),
        ‖J.value (wallParam (liftCircle L h.val) q.1 q.2)‖ ≤ B_J := fun q _ => by
      rw [closedPatchJets_value_jet0, LinearIsometryEquiv.norm_map]
      exact (hB.jet_le 0 le_rfl _ (hWallMem q)).trans hM0_le
    have hIncBd : ∀ p ∈ closure (univ : Set (ℝ × ℝ)), ∀ q ∈ closure (univ : Set (ℝ × ℝ)),
        p ≠ q → ‖J.value (wallParam (liftCircle L h.val) p.1 p.2) -
          J.value (wallParam (liftCircle L h.val) q.1 q.2)‖ ≤
          (B_dw ^ ν * B_J) * dist p q ^ ν := by
      intro p _ q _ _
      rw [closedPatchJets_value_jet0, closedPatchJets_value_jet0, ← map_sub,
        LinearIsometryEquiv.norm_map]
      by_cases hEq : wallParam (liftCircle L h.val) p.1 p.2 =
          wallParam (liftCircle L h.val) q.1 q.2
      · simp only [hEq, sub_self, norm_zero]
        exact mul_nonneg (mul_nonneg (Real.rpow_nonneg hBdw_nn _) hB_nn) (Real.rpow_nonneg dist_nonneg _)
      · have hInc := hB.increment_le _ (hWallMem p) _ (hWallMem q) hEq
        have hPow : dist (wallParam (liftCircle L h.val) p.1 p.2)
            (wallParam (liftCircle L h.val) q.1 q.2) ^ ν ≤ (B_dw * dist p q) ^ ν :=
          Real.rpow_le_rpow dist_nonneg (by simpa [dist_eq_norm] using hWallLip p q) hν₀
        rw [Real.mul_rpow hBdw_nn dist_nonneg] at hPow
        calc ‖J.jet 0 _ - J.jet 0 _‖ ≤ H * dist _ _ ^ ν := hInc
          _ ≤ B_J * (B_dw ^ ν * dist p q ^ ν) :=
              mul_le_mul hH_le hPow (Real.rpow_nonneg dist_nonneg _) hB_nn
          _ = B_dw ^ ν * B_J * dist p q ^ ν := by ring
    refine ⟨Jw, fun _ => B_J, B_dw ^ ν * B_J,
      holderBound_closedPatchJetsZero isOpen_univ hContWall (fun _ _ => rfl) hB_nn
        (mul_nonneg (Real.rpow_nonneg hBdw_nn _) hB_nn) hPtBd hIncBd, ?_⟩
    rw [Finset.sum_range_one]
    ring_nf; exact le_rfl
  | succ k ih =>
    intro hk
    obtain ⟨C_k, hCk_nn, hIH⟩ := ih (Nat.le_of_succ_le hk)
    obtain ⟨C_bil, hC_bil, hBil⟩ := exists_closedPatchJets_bilinear (E := ℝ × ℝ) k
    let C_next := 1 + C_bil * 1 * C_k * (4 * B_dw)
    refine ⟨C_next, by positivity, ?_⟩
    intro F _ _ _ g J B_J hJ
    have hB_nn : 0 ≤ B_J := holderBudget_nonneg hJ
    have hJder_bud : HolderBudget J.derivative ν B_J := by
      obtain ⟨M, H, hB, hSum⟩ := hJ
      refine ⟨fun j => M (j + 1), H, hB.derivative, ?_⟩
      rw [Finset.sum_range_succ'] at hSum
      linarith [hB.M_nonneg 0 (Nat.zero_le _)]
    obtain ⟨Jd, hJd⟩ := hIH J.derivative hJder_bud
    let J_dwk := closedPatchJetsOfLe J_dw (by omega : k ≤ m + 1)
    have hJ_dwk : HolderBudget J_dwk ν (4 * B_dw) :=
      holderBudget_ofLe_univ hν₀ hν₁ J_dw hJdw (by omega)
    let compBilin : (Cartesian →L[ℝ] F) →L[ℝ] ((ℝ × ℝ) →L[ℝ] Cartesian) →L[ℝ] ((ℝ × ℝ) →L[ℝ] F) :=
      ContinuousLinearMap.compL ℝ (ℝ × ℝ) Cartesian F
    have hCompNorm : ∀ A : Cartesian →L[ℝ] F, ∀ B : (ℝ × ℝ) →L[ℝ] Cartesian,
        ‖compBilin A B‖ ≤ 1 * ‖A‖ * ‖B‖ := fun A B => by
      rw [one_mul]; exact ContinuousLinearMap.opNorm_comp_le A B
    obtain ⟨JG, hJG⟩ := hBil compBilin 1 zero_le_one hCompNorm convex_univ Jd J_dwk hν₀ hν₁ hJd hJ_dwk
    have hPhiDiff : ∀ r ∈ Icc (1 / 2 : ℝ) 1, ContDiff ℝ ((k + 1 : ℕ) : ℕ∞) (cylParam h.val r) :=
      fun r _ => (cylParam_contDiff h r).of_le (by norm_cast; omega)
    have hPhiCont : ∀ j ≤ k + 1, ContinuousOn
        (fun q : ℝ × (ℝ × ℝ) => iteratedFDeriv ℝ j (cylParam h.val q.1) q.2)
        (Icc (1 / 2 : ℝ) 1 ×ˢ univ) := fun j hj =>
      cylParam_joint_continuous_derivs h (by omega)
    let wallVal : ℝ × ℝ → F := fun q => J.value (wallParam (liftCircle L h.val) q.1 q.2)
    have hDerivWall : ∀ q ∈ (univ : Set (ℝ × ℝ)),
        HasFDerivWithinAt wallVal
          (compBilin (J.derivative.value (wallParam (liftCircle L h.val) q.1 q.2))
            (fderiv ℝ (fun p : ℝ × ℝ => wallParam (liftCircle L h.val) p.1 p.2) q))
          univ q := by
      intro q _
      have hFD := boundary_comp_hasFDerivAt_one (isOpen_liftedTube hc) J (by norm_num : (1 / 2 : ℝ) < 1)
        (cylParam h.val) hOpenPhi hClosedPhi hPhiDiff hPhiCont q
      have hWallFunEq1 : (fun z => J.value (cylParam h.val 1 z)) = wallVal := by
        funext z; dsimp [wallVal]; rw [cylParam_one]
      have hWallFunEq2 : cylParam h.val 1 = fun p : ℝ × ℝ => wallParam (liftCircle L h.val) p.1 p.2 := by
        funext p; exact cylParam_one h.val p
      rw [hWallFunEq1, hWallFunEq2] at hFD
      exact hFD.hasFDerivWithinAt
    have hWallCont : ContinuousOn wallVal (closure (univ : Set (ℝ × ℝ))) := by
      obtain ⟨hCompDiff, _, _⟩ := boundary_comp_contDiff_and_bound (k + 1)
        (isOpen_liftedTube hc) J (by norm_num : (1 / 2 : ℝ) < 1) (cylParam h.val)
        hOpenPhi hClosedPhi hPhiDiff hPhiCont
      have hEq : (fun q => J.value (cylParam h.val 1 q)) = wallVal := by
        funext q; rw [cylParam_one]
      rw [← hEq]
      exact (hCompDiff 1 (right_mem_Icc.mpr (by norm_num))).continuous.continuousOn
    let Jres := closedPatchJetsOfFDeriv hWallCont (fun _ _ => rfl) hDerivWall JG
    obtain ⟨M, H, hB, hSum⟩ := hJ
    have hM0_le : M 0 ≤ B_J := by
      have hS := Finset.single_le_sum (fun j hj => hB.M_nonneg j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)))
        (Finset.mem_range.mpr (Nat.zero_lt_succ _))
      linarith [hB.H_nonneg]
    have hPtBd : ∀ q ∈ closure (univ : Set (ℝ × ℝ)), ‖wallVal q‖ ≤ B_J := fun q _ => by
      change ‖J.value (wallParam (liftCircle L h.val) q.1 q.2)‖ ≤ B_J
      rw [closedPatchJets_value_jet0, LinearIsometryEquiv.norm_map]
      exact (hB.jet_le 0 (Nat.zero_le _) _ (hWallMem q)).trans hM0_le
    obtain ⟨MG, HG, hBG, hSumG⟩ := hJG
    refine ⟨Jres, fun j => match j with | 0 => B_J | m + 1 => MG m, HG,
      holderBound_closedPatchJetsOfFDeriv hWallCont (fun _ _ => rfl)
        hDerivWall hBG hB_nn hPtBd, ?_⟩
    rw [Finset.sum_range_succ']
    dsimp only
    calc (∑ i ∈ Finset.range (k + 1), MG i) + B_J + HG
        = B_J + ((∑ i ∈ Finset.range (k + 1), MG i) + HG) := by ring
      _ ≤ B_J + C_bil * 1 * (C_k * B_J) * (4 * B_dw) := add_le_add le_rfl hSumG
      _ = C_next * B_J := by dsimp [C_next]; ring

/-- Restrict `HasClosedTubeHolder` jets of `liftField L g` on `liftedTube h.val`
to `ClosedPatchJets (univ : Set (ℝ × ℝ))` for `wallPullback L h.val g` with
`HolderBudget` bounded by `C_wall * B_J`. -/
theorem wallPullbackClosedPatchJets {L ν : ℝ} [Fact (0 < L)] {m : ℕ}
    (hν₀ : 0 ≤ ν) (hν₁ : ν ≤ 1) (h : HolderProfile L (m + 3) ν) (hp : ∀ z, 0 < h z) :
    ∀ k : ℕ, k ≤ m + 1 → ∃ C_wall ≥ 0,
      ∀ {g : PeriodicSpace L → Cartesian}
        (J : ClosedPatchJets (liftedTube h.val) (liftField L g) k),
        EqOn J.value (liftField L g) (liftedClosedTube h.val) →
        ∀ {B_J : ℝ}, HolderBudget J ν B_J →
        ∃ Jw : ClosedPatchJets (univ : Set (ℝ × ℝ)) (wallPullback L h.val g) k,
          HolderBudget Jw ν (C_wall * B_J) := by
  have hc : Continuous h.val := continuous_coinduced_dom.mpr h.property.1.continuous
  intro k hk
  obtain ⟨C_wall, hCw_nn, hCore⟩ := wallValueCompClosedPatchJets hν₀ hν₁ h hp k hk
  refine ⟨C_wall, hCw_nn, ?_⟩
  intro g J hValEq B_J hJ
  obtain ⟨Jw, hJw⟩ := hCore J hJ
  have hWallEq : EqOn (fun q : ℝ × ℝ => J.value (wallParam (liftCircle L h.val) q.1 q.2))
      (wallPullback L h.val g) univ := fun q _ => by
    have hMem : wallParam (liftCircle L h.val) q.1 q.2 ∈ liftedClosedTube h.val := by
      rw [liftedClosedTube_eq_closure hc hp, ← cylParam_one]
      exact cylParam_mem_liftedClosedTube hc hp zero_le_one le_rfl q
    exact hValEq hMem
  obtain ⟨M, H, hB, hSum⟩ := hJw
  exact ⟨Jw.transfer hWallEq, ⟨M, H, ⟨hB.M_nonneg, hB.H_nonneg, hB.jet_le, hB.increment_le⟩, hSum⟩⟩

end WallRestriction

end

end DropFormation.Manuscript.AppF.Lemma05BoundaryJets
