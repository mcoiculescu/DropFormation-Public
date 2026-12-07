import DropFormation.Manuscript.AppA.Lemma05NormalJetClosure
import DropFormation.Manuscript.AppA.Lemma05TangentialSolve
import DropFormation.Manuscript.AppA.Lemma05CapMixedSolve
import DropFormation.Manuscript.AppA.Lemma05CompactLinfty
import DropFormation.Manuscript.AppA.Lemma05Statement
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Smoothness upgrade for weak Stokes solutions on smooth graph charts

For a smooth graph chart `a : Transverse → ℝ` and smooth data `(f, Φ, d, b)`,
a `LocalWeakSolution` admits representatives that are `ContDiffOn ℝ (k + 2)` on
concentric sub-caps, sub-balls, and sub-patches. The proof combines:
1. Smooth dependence in `C(K, H)` and `L^∞` of cutoff tangential translations
   via the shifted cap mixed inverse (`Lemma05CapMixedSolve`, `Lemma05TangentialSolve`,
   `Lemma05CompactLinfty`), yielding square-integrable horizontal derivatives of all orders;
2. Iterative recovery of all normal velocity and pressure `L^2` derivatives
   (`Lemma05NormalJetClosure`, `Lemma05NormalMomentumOperators`,
   `Lemma05NormalMomentumPhysical`);
3. Half-box 3D Sobolev embedding `W^{m+3,2} ↪ C^m` via upward-shifted mollification
   and iterated 1D Fundamental Theorem of Calculus.
-/

namespace DropFormation.Manuscript.AppA.Lemma05SobolevToSmooth

open Filter Function MeasureTheory Metric Set TopologicalSpace
open DropFormation
open DropFormation.Manuscript.AppA.Lemma03LocalMollify
open DropFormation.Manuscript.AppA.Lemma03WeakClosure
open DropFormation.Manuscript.AppA.Lemma03WeakExtension
open DropFormation.Manuscript.AppA.Lemma03WeakCutoff
open DropFormation.Manuscript.AppA.Lemma03LocalizedDensity
open DropFormation.Manuscript.AppA.Lemma05NormalShear
open DropFormation.Manuscript.AppA.Lemma05NormalWeak
open DropFormation.Manuscript.AppA.Lemma05NormalMomentumAlgebra
open DropFormation.Manuscript.AppA.Lemma05NormalMomentumOperators
open DropFormation.Manuscript.AppA.Lemma05NormalMomentumPhysical
open DropFormation.Manuscript.AppA.Lemma05NormalJetClosure
open DropFormation.Manuscript.AppA.Lemma05CapHilbert
open DropFormation.Manuscript.AppA.Lemma05CapMixedSolve
open DropFormation.Manuscript.AppA.Lemma05MixedInverse
open DropFormation.Manuscript.AppA.Lemma05ShiftCoercivity
open DropFormation.Manuscript.AppA.Lemma05ShiftedWeakForm
open DropFormation.Manuscript.AppA.Lemma05TangentialSolve
open DropFormation.Manuscript.AppA.Lemma05CompactLinfty
open DropFormation.Manuscript.AppA.Lemma05Statement
open DropFormation.Manuscript.AppC.Lemma02Stress
open scoped BigOperators ContDiff Distributions ENNReal InnerProductSpace NNReal Topology

noncomputable section

/-! ## Section 1: Compact curry smoothness and `Lp` bilinear operators -/

section CompactCurryAndLp

private def curryEvalInner {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup H] [NormedSpace ℝ H] (K : Set Cartesian) [CompactSpace K]
    (F : C(K, E →L[ℝ] H)) : E →L[ℝ] C(K, H) :=
  LinearMap.mkContinuous
    ({ toFun := fun v =>
        ⟨fun y => F y v, (F.continuous.clm_apply continuous_const).comp continuous_id⟩
       map_add' := fun v w => by ext y; simp
       map_smul' := fun c v => by ext y; simp } : E →ₗ[ℝ] C(K, H))
    ‖F‖
    (fun v => by
      refine (ContinuousMap.norm_le _ (mul_nonneg (norm_nonneg F) (norm_nonneg v))).mpr ?_
      intro y
      exact ((F y).le_opNorm v).trans
        (mul_le_mul_of_nonneg_right (ContinuousMap.norm_coe_le_norm F y) (norm_nonneg v)))

private def boundedCurryEvalCLM {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup H] [NormedSpace ℝ H] (K : Set Cartesian) [CompactSpace K] :
    BoundedContinuousFunction K (E →L[ℝ] H) →L[ℝ] (E →L[ℝ] C(K, H)) :=
  LinearMap.mkContinuous
    ({ toFun := fun F => curryEvalInner (E := E) (H := H) K F.toContinuousMap
       map_add' := fun F₁ F₂ => by
         ext v y
         simp [curryEvalInner]
       map_smul' := fun c F => by
         ext v y
         simp [curryEvalInner] } :
      BoundedContinuousFunction K (E →L[ℝ] H) →ₗ[ℝ] (E →L[ℝ] C(K, H)))
    1
    (fun (F : BoundedContinuousFunction K (E →L[ℝ] H)) => by
      rw [one_mul]
      refine ContinuousLinearMap.opNorm_le_bound
        (curryEvalInner (E := E) (H := H) K F.toContinuousMap) (norm_nonneg F) fun v => ?_
      change ‖curryEvalInner (E := E) (H := H) K F.toContinuousMap v‖ ≤ ‖F‖ * ‖v‖
      refine (ContinuousMap.norm_le _ (mul_nonneg (norm_nonneg F) (norm_nonneg v))).mpr fun y => ?_
      change ‖(F y) v‖ ≤ ‖F‖ * ‖v‖
      exact ((F y).le_opNorm v).trans
        (mul_le_mul_of_nonneg_right (BoundedContinuousFunction.norm_coe_le_norm F y) (norm_nonneg v)))

private def curryEvalCLM {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup H] [NormedSpace ℝ H] (K : Set Cartesian) [CompactSpace K] :
    C(K, E →L[ℝ] H) →L[ℝ] (E →L[ℝ] C(K, H)) where
  toLinearMap :=
    { toFun := curryEvalInner (E := E) (H := H) K
      map_add' := fun F₁ F₂ => by
        ext v y
        simp [curryEvalInner]
      map_smul' := fun c F => by
        ext v y
        simp [curryEvalInner] }
  cont := by
    change Continuous (fun F : C(K, E →L[ℝ] H) =>
      boundedCurryEvalCLM K (ContinuousMap.equivBoundedOfCompact (↑K) (E →L[ℝ] H) F))
    exact (boundedCurryEvalCLM K).continuous.comp
      (ContinuousMap.isUniformInducing_equivBoundedOfCompact K (E →L[ℝ] H)).isInducing.continuous

@[simp]
private theorem curryEvalCLM_apply {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup H] [NormedSpace ℝ H] (K : Set Cartesian) [CompactSpace K]
    (F : C(K, E →L[ℝ] H)) (v : E) (y : K) :
    curryEvalCLM K F v y = F y v := rfl

private noncomputable def curryCompact {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup H] [NormedSpace ℝ H] (K : Set Cartesian) [CompactSpace K]
    (U : Set E) (G : E × Cartesian → H)
    (hG : ContinuousOn G (U ×ˢ univ)) : E → C(K, H) :=
  letI := Classical.decPred (· ∈ U)
  fun t =>
    if ht : t ∈ U then
      ⟨fun y : K => G (t, y.1),
        continuousOn_univ.mp (hG.comp (continuous_const.prodMk continuous_subtype_val).continuousOn
          fun _ _ => ⟨ht, mem_univ _⟩)⟩
    else 0

private theorem continuousOn_curryCompact {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup H] [NormedSpace ℝ H] (K : Set Cartesian) [CompactSpace K]
    {U : Set E} (G : E × Cartesian → H) (hG : ContinuousOn G (U ×ˢ univ)) :
    ContinuousOn (curryCompact K U G hG) U := by
  classical
  rw [continuousOn_iff_continuous_domRestrict]
  have hUncurry : Continuous (Function.uncurry fun (t : U) (y : K) =>
      (U.domRestrict (curryCompact K U G hG) t) y) := by
    have hEq : (Function.uncurry fun (t : U) (y : K) =>
        (U.domRestrict (curryCompact K U G hG) t) y) =
        fun p : U × K => G (p.1.1, p.2.1) := by
      funext ⟨t, y⟩
      change (curryCompact K U G hG t.1) y = G (t.1, y.1)
      dsimp only [curryCompact]
      rw [dite_eq_left t.2]
      rfl
    rw [hEq]
    exact hG.comp_continuous (continuous_subtype_val.prodMap continuous_subtype_val)
      fun p => ⟨p.1.2, mem_univ p.2.1⟩
  exact ContinuousMap.continuous_of_continuous_uncurry _ hUncurry

private theorem contDiffOn_curryCompact_nat {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (K : Set Cartesian) [CompactSpace K] {U : Set E} (hU : IsOpen U) :
    ∀ (n : ℕ) (H : Type) [NormedAddCommGroup H] [NormedSpace ℝ H]
      (G : E × Cartesian → H) (hG : ContDiffOn ℝ n G (U ×ˢ univ)),
      ContDiffOn ℝ n (curryCompact K U G hG.continuousOn) U := by
  intro n
  induction n with
  | zero =>
      intro H _ _ G hG
      exact contDiffOn_zero.mpr (continuousOn_curryCompact K G hG.continuousOn)
  | succ n ih =>
      intro H _ _ G hG
      classical
      have hOpenProd : IsOpen (U ×ˢ (univ : Set Cartesian)) := hU.prod isOpen_univ
      let G' : E × Cartesian → (E →L[ℝ] H) := fun p =>
        (fderiv ℝ G p).comp (ContinuousLinearMap.inl ℝ E Cartesian)
      have hG_fderiv : ContDiffOn ℝ n (fderiv ℝ G) (U ×ˢ univ) := by
        have hFdw := hG.fderivWithin hOpenProd.uniqueDiffOn (m := n) (by simp)
        refine hFdw.congr fun p hp => ?_
        exact (fderivWithin_of_isOpen (𝕜 := ℝ) (f := G) hOpenProd hp).symm
      have hInl : ContDiffOn ℝ n
          (fun _ : E × Cartesian => ContinuousLinearMap.inl ℝ E Cartesian) (U ×ˢ univ) :=
        contDiffOn_const
      have hG' : ContDiffOn ℝ n G' (U ×ˢ univ) :=
        hG_fderiv.clm_comp hInl
      let g := curryCompact K U G hG.continuousOn
      let g' : E → (E →L[ℝ] C(K, H)) := fun t => curryEvalCLM K (curryCompact K U G' hG'.continuousOn t)
      have hg' : ContDiffOn ℝ n g' U := by
        change ContDiffOn ℝ n ((curryEvalCLM K) ∘ curryCompact K U G' hG'.continuousOn) U
        exact (curryEvalCLM K).contDiff.comp_contDiffOn (ih (E →L[ℝ] H) G' hG')
      suffices hGoal : ContDiffOn ℝ ((n : WithTop ℕ∞) + 1) g U by
        simpa only [Nat.cast_add, Nat.cast_one] using hGoal
      rw [contDiffOn_succ_iff_hasFDerivWithinAt (n := (n : ℕ)) (by simp)]
      intro t₀ ht₀
      refine ⟨U, by rw [insert_eq_of_mem ht₀]; exact self_mem_nhdsWithin,
        fun h => absurd h (by simp), g', ?_, hg'⟩
      intro t ht
      have hFderiv : HasFDerivAt g (g' t) t := by
        rw [hasFDerivAt_iff_tendsto, Metric.tendsto_nhds]
        intro ε hε
        have hContG' : ContinuousOn (curryCompact K U G' hG'.continuousOn) U :=
          continuousOn_curryCompact K G' hG'.continuousOn
        obtain ⟨r, hr, hrU⟩ := Metric.isOpen_iff.mp hU t ht
        have hContAt : ContinuousAt (curryCompact K U G' hG'.continuousOn) t :=
          hContG'.continuousAt (hU.mem_nhds ht)
        obtain ⟨δ₁, hδ₁, hSmall⟩ := Metric.eventually_nhds_iff.mp
          (Metric.tendsto_nhds.mp hContAt (ε / 2) (half_pos hε))
        let δ := min r δ₁
        have hδ : 0 < δ := lt_min hr hδ₁
        refine Metric.eventually_nhds_iff.mpr ⟨δ, hδ, fun {s} hs => ?_⟩
        have hsU : s ∈ U := hrU (ball_subset_ball (min_le_left r δ₁) hs)
        have hDiff : ∀ y : K, ∀ u ∈ segment ℝ t s,
            DifferentiableAt ℝ (fun z => G (z, y.1) - G' (t, y.1) z) u := by
          intro y u hu
          have huB : u ∈ ball t δ := (convex_ball t δ).segment_subset (mem_ball_self hδ) hs hu
          have huU : (u, y.1) ∈ U ×ˢ (univ : Set Cartesian) :=
            ⟨hrU (ball_subset_ball (min_le_left r δ₁) huB), mem_univ _⟩
          have hGu : DifferentiableAt ℝ G (u, y.1) :=
            (hG.differentiableOn (by simp) _ huU).differentiableAt (hOpenProd.mem_nhds huU)
          have hSlice : DifferentiableAt ℝ (fun z => G (z, y.1)) u :=
            hGu.comp u (differentiableAt_id.prodMk (differentiableAt_const y.1))
          exact hSlice.sub (G' (t, y.1)).differentiableAt
        have hBound : ∀ y : K, ∀ u ∈ segment ℝ t s,
            ‖fderiv ℝ (fun z => G (z, y.1) - G' (t, y.1) z) u‖ ≤ ε / 2 := by
          intro y u hu
          have huB : u ∈ ball t δ := (convex_ball t δ).segment_subset (mem_ball_self hδ) hs hu
          have huU : u ∈ U := hrU (ball_subset_ball (min_le_left r δ₁) huB)
          have hu1 : dist u t < δ₁ := ball_subset_ball (min_le_right r δ₁) huB
          have hDist : dist (curryCompact K U G' hG'.continuousOn u)
              (curryCompact K U G' hG'.continuousOn t) < ε / 2 := hSmall hu1
          have hPoint : ‖G' (u, y.1) - G' (t, y.1)‖ < ε / 2 := by
            calc
              ‖G' (u, y.1) - G' (t, y.1)‖
                  = ‖(curryCompact K U G' hG'.continuousOn u) y -
                      (curryCompact K U G' hG'.continuousOn t) y‖ := by
                    dsimp only [curryCompact]
                    rw [dite_eq_left huU, dite_eq_left ht]
                    rfl
              _ ≤ dist (curryCompact K U G' hG'.continuousOn u)
                    (curryCompact K U G' hG'.continuousOn t) := by
                  rw [dist_eq_norm]
                  simpa only [ContinuousMap.coe_sub, Pi.sub_apply] using
                    ContinuousMap.norm_coe_le_norm
                      (curryCompact K U G' hG'.continuousOn u -
                        curryCompact K U G' hG'.continuousOn t) y
              _ < ε / 2 := hDist
          have hFdu : DifferentiableAt ℝ G (u, y.1) :=
            (hG.differentiableOn (by simp) _ ⟨huU, mem_univ _⟩).differentiableAt
              (hOpenProd.mem_nhds ⟨huU, mem_univ _⟩)
          have hFderivSub : fderiv ℝ (fun z => G (z, y.1) - G' (t, y.1) z) u =
              G' (u, y.1) - G' (t, y.1) := by
            have hInl : HasFDerivAt (fun z => (z, y.1)) (ContinuousLinearMap.inl ℝ E Cartesian) u :=
              (hasFDerivAt_id u).prodMk (hasFDerivAt_const y.1 u)
            have h1 := (hFdu.hasFDerivAt.comp u hInl).sub (G' (t, y.1)).hasFDerivAt
            exact h1.fderiv
          rw [hFderivSub]
          exact hPoint.le
        have hSubLe : ‖g s - g t - g' t (s - t)‖ ≤ (ε / 2) * ‖s - t‖ := by
          refine (ContinuousMap.norm_le _ (mul_nonneg (half_pos hε).le (norm_nonneg _))).mpr ?_
          intro y
          have hMVT := Convex.norm_image_sub_le_of_norm_fderiv_le (hDiff y) (hBound y)
            (convex_segment t s) (left_mem_segment ℝ t s) (right_mem_segment ℝ t s)
          have hEqVal : (g s - g t - g' t (s - t)) y =
              (G (s, y.1) - G' (t, y.1) s) - (G (t, y.1) - G' (t, y.1) t) := by
            change (g s) y - (g t) y - (g' t (s - t)) y = _
            have hgs : (g s) y = G (s, y.1) := by
              dsimp only [g, curryCompact]
              rw [dite_eq_left hsU]
              rfl
            have hgt : (g t) y = G (t, y.1) := by
              dsimp only [g, curryCompact]
              rw [dite_eq_left ht]
              rfl
            have hgt' : (g' t (s - t)) y = G' (t, y.1) (s - t) := by
              dsimp only [g', curryEvalCLM_apply, curryCompact]
              rw [dite_eq_left ht]
              rfl
            rw [hgs, hgt, hgt', map_sub]
            abel
          rw [hEqVal]
          exact hMVT
        rw [dist_zero_right, Real.norm_eq_abs, abs_mul, abs_inv, abs_norm, abs_norm]
        by_cases hst : s = t
        · subst hst; simp [hε]
        · have hPos : 0 < ‖s - t‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hst)
          calc
            ‖s - t‖⁻¹ * ‖g s - g t - g' t (s - t)‖ ≤ ‖s - t‖⁻¹ * ((ε / 2) * ‖s - t‖) :=
              mul_le_mul_of_nonneg_left hSubLe (inv_nonneg.mpr hPos.le)
            _ = ε / 2 := by rw [mul_left_comm, inv_mul_cancel₀ hPos.ne', mul_one]
            _ < ε := half_lt_self hε
      exact hFderiv.hasFDerivWithinAt

private theorem contDiffAt_curryCompact {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup H] [NormedSpace ℝ H] (K : Set Cartesian) [CompactSpace K]
    {U : Set E} (hU : IsOpen U) (G : E × Cartesian → H)
    (hG : ContDiffOn ℝ ∞ G (U ×ˢ univ)) {t₀ : E} (ht₀ : t₀ ∈ U) :
    ContDiffAt ℝ ∞ (curryCompact K U G hG.continuousOn) t₀ := by
  have hAll : ContDiffOn ℝ ∞ (curryCompact K U G hG.continuousOn) U :=
    contDiffOn_infty.mpr fun n =>
      contDiffOn_curryCompact_nat K hU n H G (hG.of_le (by simp))
  exact hAll.contDiffAt (hU.mem_nhds ht₀)

private theorem norm_lp_top_ae_le {F : Type} [NormedAddCommGroup F] {μ : Measure Cartesian}
    (f : Lp F ⊤ μ) : ∀ᵐ x ∂μ, ‖(f : Cartesian → F) x‖ ≤ ‖f‖ := by
  have hAe := ae_le_eLpNormEssSup (f := (f : Cartesian → F)) (μ := μ)
  have hEq : (eLpNormEssSup (f : Cartesian → F) μ).toReal = ‖f‖ := by
    rw [← eLpNorm_exponent_top, Lp.norm_def]
  have hNeTop : eLpNormEssSup (f : Cartesian → F) μ ≠ ⊤ := by
    rw [← eLpNorm_exponent_top]
    exact (Lp.memLp f).eLpNorm_ne_top
  filter_upwards [hAe] with x hx
  rw [← hEq, ← ENNReal.toReal_ofReal (norm_nonneg ((f : Cartesian → F) x)), ofReal_norm]
  exact ENNReal.toReal_mono hNeTop hx

private theorem memLp_top_smul_l2 {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {μ : Measure Cartesian} (a : Lp ℝ ⊤ μ) (u : Lp F 2 μ) :
    MemLp (fun x => (a : Cartesian → ℝ) x • (u : Cartesian → F) x) 2 μ :=
  (Lp.memLp u).smul (Lp.memLp a)

private def lpTopSmulL2Fun {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (μ : Measure Cartesian) (a : Lp ℝ ⊤ μ) (u : Lp F 2 μ) : Lp F 2 μ :=
  (memLp_top_smul_l2 a u).toLp (fun x => a x • u x)

private theorem lpTopSmulL2Fun_ae {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (μ : Measure Cartesian) (a : Lp ℝ ⊤ μ) (u : Lp F 2 μ) :
    ((lpTopSmulL2Fun μ a u : Lp F 2 μ) : Cartesian → F) =ᵐ[μ] fun x => a x • u x :=
  (memLp_top_smul_l2 a u).coeFn_toLp

private theorem lpTopSmulL2Fun_add_right {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (μ : Measure Cartesian) (a : Lp ℝ ⊤ μ) (u v : Lp F 2 μ) :
    lpTopSmulL2Fun μ a (u + v) = lpTopSmulL2Fun μ a u + lpTopSmulL2Fun μ a v := by
  ext1
  filter_upwards [lpTopSmulL2Fun_ae μ a (u + v),
    lpTopSmulL2Fun_ae μ a u, lpTopSmulL2Fun_ae μ a v,
    Lp.coeFn_add u v,
    Lp.coeFn_add (lpTopSmulL2Fun μ a u) (lpTopSmulL2Fun μ a v)] with x h1 h2 h3 h4 h5
  rw [h1, h5, Pi.add_apply, h2, h3, h4, Pi.add_apply, smul_add]

private theorem lpTopSmulL2Fun_smul_right {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (μ : Measure Cartesian) (a : Lp ℝ ⊤ μ) (c : ℝ) (u : Lp F 2 μ) :
    lpTopSmulL2Fun μ a (c • u) = c • lpTopSmulL2Fun μ a u := by
  ext1
  filter_upwards [lpTopSmulL2Fun_ae μ a (c • u),
    lpTopSmulL2Fun_ae μ a u, Lp.coeFn_smul c u,
    Lp.coeFn_smul c (lpTopSmulL2Fun μ a u)] with x h1 h2 h3 h4
  rw [h1, h4, Pi.smul_apply, h2, h3, Pi.smul_apply, smul_comm]

private theorem lpTopSmulL2Fun_add_left {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (μ : Measure Cartesian) (a b : Lp ℝ ⊤ μ) (u : Lp F 2 μ) :
    lpTopSmulL2Fun μ (a + b) u = lpTopSmulL2Fun μ a u + lpTopSmulL2Fun μ b u := by
  ext1
  filter_upwards [lpTopSmulL2Fun_ae μ (a + b) u,
    lpTopSmulL2Fun_ae μ a u, lpTopSmulL2Fun_ae μ b u,
    Lp.coeFn_add a b,
    Lp.coeFn_add (lpTopSmulL2Fun μ a u) (lpTopSmulL2Fun μ b u)] with x h1 h2 h3 h4 h5
  rw [h1, h5, Pi.add_apply, h2, h3, h4, Pi.add_apply, add_smul]

private theorem lpTopSmulL2Fun_smul_left {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (μ : Measure Cartesian) (c : ℝ) (a : Lp ℝ ⊤ μ) (u : Lp F 2 μ) :
    lpTopSmulL2Fun μ (c • a) u = c • lpTopSmulL2Fun μ a u := by
  ext1
  filter_upwards [lpTopSmulL2Fun_ae μ (c • a) u,
    lpTopSmulL2Fun_ae μ a u, Lp.coeFn_smul c a,
    Lp.coeFn_smul c (lpTopSmulL2Fun μ a u)] with x h1 h2 h3 h4
  rw [h1, h4, Pi.smul_apply, h2, h3, Pi.smul_apply, smul_assoc]

private def lpTopSmulL2Linear {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (μ : Measure Cartesian) (a : Lp ℝ ⊤ μ) : Lp F 2 μ →ₗ[ℝ] Lp F 2 μ where
  toFun := lpTopSmulL2Fun μ a
  map_add' := lpTopSmulL2Fun_add_right μ a
  map_smul' := lpTopSmulL2Fun_smul_right μ a

private def lpTopSmulL2 {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (μ : Measure Cartesian) : Lp ℝ ⊤ μ →L[ℝ] Lp F 2 μ →L[ℝ] Lp F 2 μ :=
  LinearMap.mkContinuous₂
    ({ toFun := lpTopSmulL2Linear μ
       map_add' := fun a b => LinearMap.ext (lpTopSmulL2Fun_add_left μ a b)
       map_smul' := fun c a => LinearMap.ext (lpTopSmulL2Fun_smul_left μ c a) } :
      Lp ℝ ⊤ μ →ₗ[ℝ] (Lp F 2 μ →ₗ[ℝ] Lp F 2 μ))
    1
    (fun a u => by
      rw [one_mul]
      apply Lp.norm_le_mul_norm_of_ae_le_mul
      filter_upwards [lpTopSmulL2Fun_ae μ a u, norm_lp_top_ae_le a] with x hx ha
      change ‖((lpTopSmulL2Fun μ a u : Lp F 2 μ) : Cartesian → F) x‖ ≤ ‖a‖ * ‖(u : Cartesian → F) x‖
      rw [hx, norm_smul]
      exact mul_le_mul_of_nonneg_right (by simpa only [Real.norm_eq_abs] using ha) (norm_nonneg _))

private theorem lpTopSmulL2_ae {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (μ : Measure Cartesian) (a : Lp ℝ ⊤ μ) (u : Lp F 2 μ) :
    ((lpTopSmulL2 μ a u : Lp F 2 μ) : Cartesian → F) =ᵐ[μ] fun x => a x • u x :=
  lpTopSmulL2Fun_ae μ a u

private theorem lpTopSmulL2_apply_norm_le {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (μ : Measure Cartesian) (a : Lp ℝ ⊤ μ) (u : Lp F 2 μ) :
    ‖lpTopSmulL2 (F := F) μ a u‖ ≤ ‖a‖ * ‖u‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [lpTopSmulL2_ae μ a u, norm_lp_top_ae_le a] with x hx ha
  rw [hx, norm_smul]
  exact mul_le_mul_of_nonneg_right (by simpa only [Real.norm_eq_abs] using ha) (norm_nonneg _)

private theorem memLp_comp_of_top {μ : Measure Cartesian}
    {A : Cartesian → Cartesian →L[ℝ] Cartesian} {G : Cartesian → Cartesian →L[ℝ] Cartesian}
    (hA : MemLp A ⊤ μ) (hG : MemLp G 2 μ) :
    MemLp (fun x => (G x).comp (A x)) 2 μ := by
  have hB : Continuous (fun p : (Cartesian →L[ℝ] Cartesian) × (Cartesian →L[ℝ] Cartesian) =>
      p.1.comp p.2) :=
    ((ContinuousLinearMap.compL ℝ Cartesian Cartesian Cartesian).continuous.comp
      continuous_fst).clm_apply continuous_snd
  have hMeas : AEStronglyMeasurable (fun x => (G x).comp (A x)) μ :=
    hB.comp_aestronglyMeasurable (hG.aestronglyMeasurable.prodMk hA.aestronglyMeasurable)
  let aLp := hA.toLp A
  refine hG.of_le_mul (c := ‖aLp‖) hMeas ?_
  filter_upwards [norm_lp_top_ae_le aLp, hA.coeFn_toLp] with x hx1 hx2
  have hAx : ‖A x‖ ≤ ‖aLp‖ := by rwa [← hx2]
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (by rw [mul_comm]; exact mul_le_mul_of_nonneg_right hAx (norm_nonneg _))

private def lpTopCompL2Fun (μ : Measure Cartesian) (A : Lp (Cartesian →L[ℝ] Cartesian) ⊤ μ)
    (G : Lp (Cartesian →L[ℝ] Cartesian) 2 μ) : Lp (Cartesian →L[ℝ] Cartesian) 2 μ :=
  (memLp_comp_of_top (Lp.memLp A) (Lp.memLp G)).toLp (fun x => (G x).comp (A x))

private theorem lpTopCompL2Fun_ae (μ : Measure Cartesian)
    (A : Lp (Cartesian →L[ℝ] Cartesian) ⊤ μ) (G : Lp (Cartesian →L[ℝ] Cartesian) 2 μ) :
    ((lpTopCompL2Fun μ A G : Lp (Cartesian →L[ℝ] Cartesian) 2 μ) :
        Cartesian → Cartesian →L[ℝ] Cartesian) =ᵐ[μ] fun x => (G x).comp (A x) :=
  (memLp_comp_of_top (Lp.memLp A) (Lp.memLp G)).coeFn_toLp

private theorem lpTopCompL2Fun_add_right (μ : Measure Cartesian)
    (A : Lp (Cartesian →L[ℝ] Cartesian) ⊤ μ) (G₁ G₂ : Lp (Cartesian →L[ℝ] Cartesian) 2 μ) :
    lpTopCompL2Fun μ A (G₁ + G₂) = lpTopCompL2Fun μ A G₁ + lpTopCompL2Fun μ A G₂ := by
  ext1
  filter_upwards [lpTopCompL2Fun_ae μ A (G₁ + G₂),
    lpTopCompL2Fun_ae μ A G₁, lpTopCompL2Fun_ae μ A G₂,
    Lp.coeFn_add G₁ G₂,
    Lp.coeFn_add (lpTopCompL2Fun μ A G₁) (lpTopCompL2Fun μ A G₂)] with x h1 h2 h3 h4 h5
  rw [h1, h5, Pi.add_apply, h2, h3, h4, Pi.add_apply, ContinuousLinearMap.add_comp]

private theorem lpTopCompL2Fun_smul_right (μ : Measure Cartesian)
    (A : Lp (Cartesian →L[ℝ] Cartesian) ⊤ μ) (c : ℝ) (G : Lp (Cartesian →L[ℝ] Cartesian) 2 μ) :
    lpTopCompL2Fun μ A (c • G) = c • lpTopCompL2Fun μ A G := by
  ext1
  filter_upwards [lpTopCompL2Fun_ae μ A (c • G),
    lpTopCompL2Fun_ae μ A G, Lp.coeFn_smul c G,
    Lp.coeFn_smul c (lpTopCompL2Fun μ A G)] with x h1 h2 h3 h4
  rw [h1, h4, Pi.smul_apply, h2, h3, Pi.smul_apply, ContinuousLinearMap.smul_comp]

private theorem lpTopCompL2Fun_add_left (μ : Measure Cartesian)
    (A B : Lp (Cartesian →L[ℝ] Cartesian) ⊤ μ) (G : Lp (Cartesian →L[ℝ] Cartesian) 2 μ) :
    lpTopCompL2Fun μ (A + B) G = lpTopCompL2Fun μ A G + lpTopCompL2Fun μ B G := by
  ext1
  filter_upwards [lpTopCompL2Fun_ae μ (A + B) G,
    lpTopCompL2Fun_ae μ A G, lpTopCompL2Fun_ae μ B G,
    Lp.coeFn_add A B,
    Lp.coeFn_add (lpTopCompL2Fun μ A G) (lpTopCompL2Fun μ B G)] with x h1 h2 h3 h4 h5
  rw [h1, h5, Pi.add_apply, h2, h3, h4, Pi.add_apply, ContinuousLinearMap.comp_add]

private theorem lpTopCompL2Fun_smul_left (μ : Measure Cartesian)
    (c : ℝ) (A : Lp (Cartesian →L[ℝ] Cartesian) ⊤ μ) (G : Lp (Cartesian →L[ℝ] Cartesian) 2 μ) :
    lpTopCompL2Fun μ (c • A) G = c • lpTopCompL2Fun μ A G := by
  ext1
  filter_upwards [lpTopCompL2Fun_ae μ (c • A) G,
    lpTopCompL2Fun_ae μ A G, Lp.coeFn_smul c A,
    Lp.coeFn_smul c (lpTopCompL2Fun μ A G)] with x h1 h2 h3 h4
  rw [h1, h4, Pi.smul_apply, h2, h3, Pi.smul_apply, ContinuousLinearMap.comp_smul]

private def lpTopCompL2Linear (μ : Measure Cartesian)
    (A : Lp (Cartesian →L[ℝ] Cartesian) ⊤ μ) :
    Lp (Cartesian →L[ℝ] Cartesian) 2 μ →ₗ[ℝ] Lp (Cartesian →L[ℝ] Cartesian) 2 μ where
  toFun := lpTopCompL2Fun μ A
  map_add' := lpTopCompL2Fun_add_right μ A
  map_smul' := lpTopCompL2Fun_smul_right μ A

private def lpTopCompL2 (μ : Measure Cartesian) :
    Lp (Cartesian →L[ℝ] Cartesian) ⊤ μ →L[ℝ]
      Lp (Cartesian →L[ℝ] Cartesian) 2 μ →L[ℝ] Lp (Cartesian →L[ℝ] Cartesian) 2 μ :=
  LinearMap.mkContinuous₂
    ({ toFun := lpTopCompL2Linear μ
       map_add' := fun A B => LinearMap.ext (lpTopCompL2Fun_add_left μ A B)
       map_smul' := fun c A => LinearMap.ext (lpTopCompL2Fun_smul_left μ c A) } :
      Lp (Cartesian →L[ℝ] Cartesian) ⊤ μ →ₗ[ℝ]
        (Lp (Cartesian →L[ℝ] Cartesian) 2 μ →ₗ[ℝ] Lp (Cartesian →L[ℝ] Cartesian) 2 μ))
    1
    (fun A G => by
      rw [one_mul]
      apply Lp.norm_le_mul_norm_of_ae_le_mul
      filter_upwards [lpTopCompL2Fun_ae μ A G, norm_lp_top_ae_le A] with x hx hA
      change ‖((lpTopCompL2Fun μ A G : Lp _ 2 μ) : Cartesian → _) x‖ ≤ ‖A‖ * ‖(G : Cartesian → _) x‖
      rw [hx]
      exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (by rw [mul_comm]; exact mul_le_mul_of_nonneg_right hA (norm_nonneg _)))

private theorem lpTopCompL2_ae (μ : Measure Cartesian) (A : Lp (Cartesian →L[ℝ] Cartesian) ⊤ μ)
    (G : Lp (Cartesian →L[ℝ] Cartesian) 2 μ) :
    ((lpTopCompL2 μ A G : Lp (Cartesian →L[ℝ] Cartesian) 2 μ) :
        Cartesian → Cartesian →L[ℝ] Cartesian) =ᵐ[μ] fun x => (G x).comp (A x) :=
  lpTopCompL2Fun_ae μ A G

private theorem lpTopCompL2_apply_norm_le (μ : Measure Cartesian)
    (A : Lp (Cartesian →L[ℝ] Cartesian) ⊤ μ) (G : Lp (Cartesian →L[ℝ] Cartesian) 2 μ) :
    ‖lpTopCompL2 μ A G‖ ≤ ‖A‖ * ‖G‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [lpTopCompL2_ae μ A G, norm_lp_top_ae_le A] with x hx hA
  rw [hx]
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (by rw [mul_comm]; exact mul_le_mul_of_nonneg_right hA (norm_nonneg _))

private def lpTopToL2Fun {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {Ω : Set Cartesian} (hΩ : Bornology.IsBounded Ω) (f : Lp F ⊤ (volume.restrict Ω)) :
    Lp F 2 (volume.restrict Ω) :=
  letI : IsFiniteMeasure (volume.restrict Ω) := isFiniteMeasure_restrict.mpr hΩ.measure_lt_top.ne
  ((Lp.memLp f).mono_exponent le_top).toLp (f : Cartesian → F)

private theorem lpTopToL2Fun_ae {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {Ω : Set Cartesian} (hΩ : Bornology.IsBounded Ω) (f : Lp F ⊤ (volume.restrict Ω)) :
    ((lpTopToL2Fun hΩ f : Lp F 2 (volume.restrict Ω)) : Cartesian → F) =ᵐ[volume.restrict Ω] f :=
  letI : IsFiniteMeasure (volume.restrict Ω) := isFiniteMeasure_restrict.mpr hΩ.measure_lt_top.ne
  ((Lp.memLp f).mono_exponent le_top).coeFn_toLp

private def lpTopToL2 {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {Ω : Set Cartesian} (hΩ : Bornology.IsBounded Ω) :
    Lp F ⊤ (volume.restrict Ω) →L[ℝ] Lp F 2 (volume.restrict Ω) :=
  LinearMap.mkContinuous
    ({ toFun := lpTopToL2Fun hΩ
       map_add' := fun f g => by
         ext1
         filter_upwards [lpTopToL2Fun_ae hΩ (f + g), lpTopToL2Fun_ae hΩ f, lpTopToL2Fun_ae hΩ g,
           Lp.coeFn_add f g, Lp.coeFn_add (lpTopToL2Fun hΩ f) (lpTopToL2Fun hΩ g)] with x h1 h2 h3 h4 h5
         rw [h1, h5, Pi.add_apply, h2, h3, h4, Pi.add_apply]
       map_smul' := fun c f => by
         ext1
         filter_upwards [lpTopToL2Fun_ae hΩ (c • f), lpTopToL2Fun_ae hΩ f,
           Lp.coeFn_smul c f, Lp.coeFn_smul c (lpTopToL2Fun hΩ f)] with x h1 h2 h3 h4
         simp only [RingHom.id_apply] at h4 ⊢
         rw [h1, h4, Pi.smul_apply, h2, h3, Pi.smul_apply] } :
      Lp F ⊤ (volume.restrict Ω) →ₗ[ℝ] Lp F 2 (volume.restrict Ω))
    (Real.sqrt (volume Ω).toReal)
    (fun f => by
      change ‖lpTopToL2Fun hΩ f‖ ≤ Real.sqrt (volume Ω).toReal * ‖f‖
      by_cases hZero : (volume.restrict Ω : Measure Cartesian) = 0
      · have hZeroU : volume Ω = 0 := by
          have := congrArg (fun m : Measure Cartesian => m univ) hZero
          simpa only [Measure.restrict_apply_univ, Measure.coe_zero, Pi.zero_apply] using this
        have hF0 : lpTopToL2Fun hΩ f = 0 := by
          ext1
          have hEmpty : ae (volume.restrict Ω) = ⊥ := by rw [hZero, ae_zero]
          change _ ∈ ae (volume.restrict Ω)
          rw [hEmpty]
          exact Filter.mem_bot
        rw [hF0, norm_zero, hZeroU, ENNReal.toReal_zero, Real.sqrt_zero, zero_mul]
      · dsimp only [lpTopToL2Fun]
        rw [Lp.norm_toLp]
        have hMono : eLpNorm (f : Cartesian → F) 2 (volume.restrict Ω) ≤
            eLpNorm (fun _ : Cartesian => ‖f‖) 2 (volume.restrict Ω) := by
          refine eLpNorm_mono_ae ?_
          filter_upwards [norm_lp_top_ae_le f] with x hx
          simpa only [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg f)] using hx
        have hConst : eLpNorm (fun _ : Cartesian => ‖f‖) 2 (volume.restrict Ω) =
            ENNReal.ofReal ‖f‖ * (volume Ω) ^ ((1 : ℝ) / 2) := by
          rw [eLpNorm_const ‖f‖ (by norm_num) hZero]
          simp only [Measure.restrict_apply_univ, ENNReal.toReal_ofNat]
          rw [Real.enorm_eq_ofReal_abs, abs_of_nonneg (norm_nonneg f), ofReal_norm]
        have hLe : (eLpNorm (f : Cartesian → F) 2 (volume.restrict Ω)).toReal ≤
            (ENNReal.ofReal ‖f‖ * (volume Ω) ^ ((1 : ℝ) / 2)).toReal :=
          ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
            (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hΩ.measure_lt_top.ne)) (hMono.trans_eq hConst)
        refine hLe.trans_eq ?_
        rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (norm_nonneg f), ← ENNReal.toReal_rpow,
          ← Real.sqrt_eq_rpow, mul_comm])

private theorem lpTopToL2_ae {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {Ω : Set Cartesian} (hΩ : Bornology.IsBounded Ω) (f : Lp F ⊤ (volume.restrict Ω)) :
    ((lpTopToL2 hΩ f : Lp F 2 (volume.restrict Ω)) : Cartesian → F) =ᵐ[volume.restrict Ω] f :=
  lpTopToL2Fun_ae hΩ f

end CompactCurryAndLp

/-! ## Section 2: Half-box 3D Sobolev embedding `W^{m+3,2} ↪ C^m` -/

section BoxSobolevEmbedding

private theorem hasFDerivWithinAt_of_tendstoUniformlyOn_convex {F : Type}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {K : Set Cartesian} (hK : Convex ℝ K)
    {f : ℕ → Cartesian → F} {f' : ℕ → Cartesian → (Cartesian →L[ℝ] F)}
    {g : Cartesian → F} {g' : Cartesian → (Cartesian →L[ℝ] F)}
    (hf : ∀ n, ∀ z ∈ K, HasFDerivAt (f n) (f' n z) z)
    (hLim : ∀ z ∈ K, Tendsto (fun n => f n z) atTop (𝓝 (g z)))
    (hf' : ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ z ∈ K, ‖f' n z - g' z‖ < ε)
    (hg' : ∀ x ∈ K, ∀ ε > 0, ∃ δ > 0, ∀ {y}, y ∈ K → dist y x < δ → ‖g' y - g' x‖ < ε) :
    ∀ x ∈ K, HasFDerivWithinAt g (g' x) K x := by
  intro x hx
  rw [hasFDerivWithinAt_iff_tendsto, Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  obtain ⟨δ, hδ, hCont⟩ := hg' x hx (ε / 4) (by positivity)
  refine ⟨δ, hδ, fun {y} hyK hyBall => ?_⟩
  obtain ⟨N, hUnif⟩ := hf' (ε / 4) (by positivity)
  rw [dist_zero_right, Real.norm_eq_abs, abs_mul, abs_inv, abs_norm, abs_norm]
  by_cases hyx : y = x
  · subst hyx
    simp [hε]
  · have hNormPos : 0 < ‖y - x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hyx)
    have hBoundN : ∀ n ≥ N, ‖f n y - f n x - f' n x (y - x)‖ ≤ (3 * ε / 4) * ‖y - x‖ := by
      intro n hn
      have hDiff : ∀ z ∈ segment ℝ x y,
          DifferentiableAt ℝ (fun w => f n w - f' n x w) z := fun z hz =>
        ((hf n z (hK.segment_subset hx hyK hz)).differentiableAt).sub (f' n x).differentiableAt
      have hDerLe : ∀ z ∈ segment ℝ x y,
          ‖fderiv ℝ (fun w => f n w - f' n x w) z‖ ≤ 3 * ε / 4 := by
        intro z hz
        have hzK : z ∈ K := hK.segment_subset hx hyK hz
        have hzBall : z ∈ ball x δ :=
          (convex_ball x δ).segment_subset (mem_ball_self hδ) (Metric.mem_ball.mpr hyBall) hz
        have hFdz : fderiv ℝ (fun w => f n w - f' n x w) z = f' n z - f' n x :=
          ((hf n z hzK).sub (f' n x).hasFDerivAt).fderiv
        rw [hFdz]
        have h1 : ‖f' n z - g' z‖ < ε / 4 := hUnif n hn z hzK
        have h3 : ‖g' x - f' n x‖ < ε / 4 := by
          simpa only [norm_sub_rev] using hUnif n hn x hx
        have h2' : ‖g' z - g' x‖ < ε / 4 := hCont hzK (Metric.mem_ball.mp hzBall)
        calc
          ‖f' n z - f' n x‖ = ‖(f' n z - g' z) + (g' z - g' x) + (g' x - f' n x)‖ := by
            congr 1; abel
          _ ≤ ‖f' n z - g' z‖ + ‖g' z - g' x‖ + ‖g' x - f' n x‖ :=
            (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
          _ ≤ ε / 4 + ε / 4 + ε / 4 := add_le_add (add_le_add h1.le h2'.le) h3.le
          _ = 3 * ε / 4 := by ring
      have hMVT := Convex.norm_image_sub_le_of_norm_fderiv_le hDiff hDerLe
        (convex_segment x y) (left_mem_segment ℝ x y) (right_mem_segment ℝ x y)
      have hId : f n y - f n x - f' n x (y - x) =
          (f n y - f' n x y) - (f n x - f' n x x) := by
        rw [map_sub]; abel
      exact hId ▸ hMVT
    have hTend : Tendsto (fun n => ‖f n y - f n x - f' n x (y - x)‖) atTop
        (𝓝 ‖g y - g x - g' x (y - x)‖) := by
      have hf'xy : Tendsto (fun n => f' n x (y - x)) atTop (𝓝 (g' x (y - x))) := by
        rw [Metric.tendsto_nhds]
        intro η hη
        obtain ⟨M, hM⟩ := hf' (η / (‖y - x‖ + 1)) (by positivity)
        refine eventually_atTop.mpr ⟨M, fun n hn => ?_⟩
        rw [dist_eq_norm, ← sub_apply]
        exact ((f' n x - g' x).le_opNorm (y - x)).trans_lt
          (lt_of_le_of_lt (mul_le_mul_of_nonneg_right (hM n hn x hx).le (norm_nonneg _))
            (by rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]; nlinarith [norm_nonneg (y - x)]))
      exact ((((hLim y hyK).sub (hLim x hx)).sub hf'xy).norm)
    have hLimLe : ‖g y - g x - g' x (y - x)‖ ≤ (3 * ε / 4) * ‖y - x‖ :=
      le_of_tendsto hTend (eventually_atTop.mpr ⟨N, hBoundN⟩)
    calc
      ‖y - x‖⁻¹ * ‖g y - g x - g' x (y - x)‖ ≤ ‖y - x‖⁻¹ * ((3 * ε / 4) * ‖y - x‖) :=
        mul_le_mul_of_nonneg_left hLimLe (inv_nonneg.mpr hNormPos.le)
      _ = 3 * ε / 4 := by rw [mul_left_comm, inv_mul_cancel₀ hNormPos.ne', mul_one]
      _ < ε := by linarith

private def UniformCauchyOn {F : Type} [NormedAddCommGroup F]
    (f : ℕ → Cartesian → F) (s : Set Cartesian) : Prop :=
  ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ k ≥ N, ∀ x ∈ s, ‖f n x - f k x‖ ≤ ε

private theorem tendstoUniformlyOn_of_uniformCauchy {F : Type} [NormedAddCommGroup F]
    [CompleteSpace F] {f : ℕ → Cartesian → F} {s : Set Cartesian}
    (hf : UniformCauchyOn f s) (hCont : ∀ n, ContinuousOn (f n) s) :
    ∃ g : Cartesian → F, TendstoUniformlyOn f g atTop s ∧ ContinuousOn g s := by
  let g : Cartesian → F := fun x => limUnder atTop (fun n => f n x)
  have hLim : ∀ x ∈ s, Tendsto (fun n => f n x) atTop (𝓝 (g x)) := by
    intro x hx
    refine CauchySeq.tendsto_limUnder (Metric.cauchySeq_iff.mpr fun ε hε => ?_)
    obtain ⟨N, hN⟩ := hf (ε / 2) (half_pos hε)
    exact ⟨N, fun m hm k hk => by
      rw [dist_eq_norm]
      exact (hN m hm k hk x hx).trans_lt (half_lt_self hε)⟩
  have hUnif : TendstoUniformlyOn f g atTop s := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := hf (ε / 2) (half_pos hε)
    refine eventually_atTop.mpr ⟨N, fun n hn x hx => ?_⟩
    have hTendNorm : Tendsto (fun k => ‖f n x - f k x‖) atTop (𝓝 ‖f n x - g x‖) :=
      (tendsto_const_nhds.sub (hLim x hx)).norm
    have hLe : ‖f n x - g x‖ ≤ ε / 2 :=
      le_of_tendsto hTendNorm (eventually_atTop.mpr ⟨N, fun k hk => hN n hn k hk x hx⟩)
    rw [dist_eq_norm, norm_sub_rev]
    exact hLe.trans_lt (half_lt_self hε)
  refine ⟨g, hUnif, hUnif.continuousOn (Frequently.of_forall hCont)⟩

private theorem norm_curryLeft_le {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {n : ℕ}
    (T : ContinuousMultilinearMap ℝ (fun _ : Fin (n + 1) => E) F) :
    ‖T.curryLeft‖ ≤ ‖T‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg T) fun x => ?_
  refine ContinuousMultilinearMap.opNorm_le_bound (mul_nonneg (norm_nonneg T) (norm_nonneg x))
    fun v => ?_
  change ‖T (Fin.cons x v)‖ ≤ (‖T‖ * ‖x‖) * ∏ j : Fin n, ‖v j‖
  refine (T.le_opNorm (Fin.cons x v)).trans_eq ?_
  rw [Fin.prod_univ_succ, mul_assoc]
  rfl

private theorem contDiffOn_of_uniformCauchy_iteratedFDeriv {K : Set Cartesian} (hK : Convex ℝ K)
    (m : ℕ) {v : ℕ → Cartesian → ℝ} (hv : ∀ n, ContDiff ℝ ∞ (v n))
    (hCauchy : ∀ q ≤ m, UniformCauchyOn (fun n x => iteratedFDeriv ℝ q (v n) x) K) :
    ∃ v_sm : Cartesian → ℝ, ContDiffOn ℝ m v_sm K ∧ TendstoUniformlyOn v v_sm atTop K := by
  classical
  have hLim : ∀ q ≤ m, ∃ J : Cartesian → (Cartesian [×q]→L[ℝ] ℝ),
      TendstoUniformlyOn (fun n x => iteratedFDeriv ℝ q (v n) x) J atTop K ∧
      ContinuousOn J K := by
    intro q hq
    exact tendstoUniformlyOn_of_uniformCauchy (hCauchy q hq) fun n =>
      ((hv n).continuous_iteratedFDeriv (by simp)).continuousOn
  let J : ∀ q : ℕ, Cartesian → (Cartesian [×q]→L[ℝ] ℝ) := fun q =>
    if hq : q ≤ m then (hLim q hq).choose else 0
  have hJ_unif : ∀ q (hq : q ≤ m),
      TendstoUniformlyOn (fun n x => iteratedFDeriv ℝ q (v n) x) (J q) atTop K := by
    intro q hq
    dsimp only [J]
    rw [dite_eq_left hq]
    exact (hLim q hq).choose_spec.1
  have hJ_cont : ∀ q (hq : q ≤ m), ContinuousOn (J q) K := by
    intro q hq
    dsimp only [J]
    rw [dite_eq_left hq]
    exact (hLim q hq).choose_spec.2
  let p : Cartesian → FormalMultilinearSeries ℝ Cartesian ℝ := fun x q => J q x
  let v_sm : Cartesian → ℝ := fun x => (J 0 x).curry0
  have hTaylor : HasFTaylorSeriesUpToOn m v_sm p K := by
    refine ⟨fun _ _ => rfl, fun q hq => ?_, fun q hq => ?_⟩
    · have hqm : q < m := Nat.cast_lt.mp hq
      have hCurryUnif : ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ z ∈ K,
          ‖(iteratedFDeriv ℝ (q + 1) (v n) z).curryLeft - (p z (q + 1)).curryLeft‖ < ε := by
        intro ε hε
        obtain ⟨N, hN⟩ := (Metric.tendstoUniformlyOn_iff.mp (hJ_unif (q + 1) hqm) ε hε).exists_forall_of_atTop
        refine ⟨N, fun n hn z hz => ?_⟩
        have hDist := hN n hn z hz
        rw [dist_eq_norm, norm_sub_rev] at hDist
        have hSub : (iteratedFDeriv ℝ (q + 1) (v n) z).curryLeft - (p z (q + 1)).curryLeft =
            (iteratedFDeriv ℝ (q + 1) (v n) z - p z (q + 1)).curryLeft := by
          ext u w; rfl
        rw [hSub]
        exact (norm_curryLeft_le _).trans_lt hDist
      have hCurryCont : ∀ x ∈ K, ∀ ε > 0, ∃ δ > 0, ∀ {y}, y ∈ K → dist y x < δ →
          ‖(p y (q + 1)).curryLeft - (p x (q + 1)).curryLeft‖ < ε := by
        intro x hx ε hε
        obtain ⟨δ, hδ, hBall⟩ := Metric.continuousOn_iff.mp (hJ_cont (q + 1) hqm) x hx ε hε
        refine ⟨δ, hδ, fun {y} hy hDist => ?_⟩
        have hD := hBall y hy hDist
        rw [dist_eq_norm] at hD
        have hSub : (p y (q + 1)).curryLeft - (p x (q + 1)).curryLeft =
            (p y (q + 1) - p x (q + 1)).curryLeft := by
          ext u w; rfl
        rw [hSub]
        exact (norm_curryLeft_le _).trans_lt hD
      refine hasFDerivWithinAt_of_tendstoUniformlyOn_convex hK
        (f := fun n x => iteratedFDeriv ℝ q (v n) x)
        (f' := fun n x => (iteratedFDeriv ℝ (q + 1) (v n) x).curryLeft)
        ?_ ?_ hCurryUnif hCurryCont
      · intro n z _
        have hDiff : DifferentiableAt ℝ (iteratedFDeriv ℝ q (v n)) z :=
          (hv n).differentiable_iteratedFDeriv (WithTop.coe_lt_coe.mpr (WithTop.coe_lt_top q)) z
        have hEq : fderiv ℝ (iteratedFDeriv ℝ q (v n)) z =
            (iteratedFDeriv ℝ (q + 1) (v n) z).curryLeft := by
          rw [fderiv_iteratedFDeriv]
          ext u w
          rfl
        rw [← hEq]
        exact hDiff.hasFDerivAt
      · intro z hz
        exact (hJ_unif q (by omega)).tendsto_at hz
    · have hqm : q ≤ m := by exact_mod_cast hq
      exact hJ_cont q hqm
  have hv_sm_cd : ContDiffOn ℝ m v_sm K := by
    intro x hx m' hm'
    refine ⟨K, by rw [insert_eq_of_mem hx]; exact self_mem_nhdsWithin, p, ?_⟩
    exact hTaylor.of_le (WithTop.coe_le_coe.mpr hm')
  have hv_unif : TendstoUniformlyOn v v_sm atTop K := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp (hJ_unif 0 (Nat.zero_le m)) ε hε] with n hn x hx
    have hDist := hn x hx
    rw [dist_eq_norm] at hDist ⊢
    have hSub : v_sm x - v n x = (J 0 x - iteratedFDeriv ℝ 0 (v n) x) 0 := by
      dsimp only [v_sm]
      rw [ContinuousMultilinearMap.curry0_apply, sub_apply]
      congr 1
    rw [hSub, Real.norm_eq_abs]
    have hOp := (J 0 x - iteratedFDeriv ℝ 0 (v n) x).le_opNorm (0 : Fin 0 → Cartesian)
    rw [Fin.prod_univ_zero, mul_one, Real.norm_eq_abs] at hOp
    exact hOp.trans_lt hDist
  exact ⟨v_sm, hv_sm_cd, hv_unif⟩

private theorem contDiff_coordDeriv (i : Fin 3) {g : Cartesian → ℝ} (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (coordinateDerivative i g) :=
  contDiff_coefficientDerivative i hg

private def classicalDerivWord : List (Fin 3) → (Cartesian → ℝ) → (Cartesian → ℝ)
  | [], g => g
  | i :: w, g => classicalDerivWord w (coordinateDerivative i g)

private theorem contDiff_classicalDerivWord : ∀ (w : List (Fin 3)) {g : Cartesian → ℝ},
    ContDiff ℝ ∞ g → ContDiff ℝ ∞ (classicalDerivWord w g)
  | [], _, hg => hg
  | i :: w, _, hg => contDiff_classicalDerivWord w (contDiff_coordDeriv i hg)

private theorem iteratedFDeriv_basis_eq_classicalDerivWord :
    ∀ (q : ℕ) {g : Cartesian → ℝ}, ContDiff ℝ ∞ g → ∀ (x : Cartesian) (α : Fin q → Fin 3),
      ∃ w : List (Fin 3), w.length = q ∧
        iteratedFDeriv ℝ q g x (fun j => axis (α j)) = classicalDerivWord w g x
  | 0, g, _, x, _ => ⟨[], rfl, by simp [classicalDerivWord]⟩
  | q + 1, g, hg, x, α => by
      have hSucc := iteratedFDeriv_succ_apply_right (𝕜 := ℝ) (f := g) (n := q) (x := x)
        (fun j => axis (α j))
      let e := axis (α (Fin.last q))
      let ev := ContinuousLinearMap.apply ℝ ℝ e
      have hComm := congrArg (fun M : Cartesian [×q]→L[ℝ] ℝ =>
          M (fun j : Fin q => axis (α j.castSucc)))
        (ev.iteratedFDeriv_comp_left (f := fderiv ℝ g) (x := x) (n := ∞)
          (hg.fderiv_right (by simp)).contDiffAt (by simp)).symm
      have hEqCD : (ev ∘ fderiv ℝ g) = coordinateDerivative (α (Fin.last q)) g := rfl
      rw [hEqCD] at hComm
      have hFull : iteratedFDeriv ℝ (q + 1) g x (fun j => axis (α j)) =
          iteratedFDeriv ℝ q (coordinateDerivative (α (Fin.last q)) g) x
            (fun j : Fin q => axis (α j.castSucc)) := by
        rw [hSucc]
        exact hComm
      obtain ⟨w, hwLen, hwEq⟩ := iteratedFDeriv_basis_eq_classicalDerivWord q
        (contDiff_coordDeriv (α (Fin.last q)) hg) x (fun j => α j.castSucc)
      refine ⟨α (Fin.last q) :: w, by simp [hwLen], ?_⟩
      simpa only [classicalDerivWord] using hFull.trans hwEq

private theorem cartesian_eq_sum_axis (v : Cartesian) :
    v = ∑ i : Fin 3, (v i) • axis i := by
  ext j
  fin_cases j <;> simp [axis, Fin.sum_univ_three]

private theorem multilinear_norm_le_of_basis_bound :
    ∀ (q : ℕ) (T : Cartesian [×q]→L[ℝ] ℝ) {M : ℝ}, 0 ≤ M →
      (∀ α : Fin q → Fin 3, |T (fun j => axis (α j))| ≤ M) →
      ‖T‖ ≤ (3 : ℝ) ^ q * M
  | 0, T, M, hM, hB => by
      rw [pow_zero, one_mul]
      refine ContinuousMultilinearMap.opNorm_le_bound hM fun v => ?_
      rw [Fin.prod_univ_zero, mul_one]
      have hEq : v = fun j => axis (Fin.elim0 j) := by
        ext j
        exact Fin.elim0 j
      simpa only [Real.norm_eq_abs, hEq] using hB Fin.elim0
  | q + 1, T, M, hM, hB => by
      refine ContinuousMultilinearMap.opNorm_le_bound
        (mul_nonneg (pow_nonneg (by norm_num) _) hM) fun v => ?_
      let curry := continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (q + 1) => Cartesian) ℝ T
      have hDecomp : T v = ∑ i : Fin 3, (v 0 i) * (curry (axis i)) (Fin.tail v) := by
        have h1 : T v = curry (v 0) (Fin.tail v) := congrArg T (Fin.cons_self_tail v).symm
        calc
          T v = curry (v 0) (Fin.tail v) := h1
          _ = curry (∑ i : Fin 3, (v 0 i) • axis i) (Fin.tail v) := by
            rw [← cartesian_eq_sum_axis (v 0)]
          _ = ∑ i : Fin 3, (v 0 i) * (curry (axis i)) (Fin.tail v) := by
            rw [map_sum, sum_apply]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [map_smul, smul_apply, smul_eq_mul]
      have hSlice (i : Fin 3) : ‖curry (axis i)‖ ≤ (3 : ℝ) ^ q * M := by
        refine multilinear_norm_le_of_basis_bound q (curry (axis i)) hM fun α => ?_
        change |T (Fin.cons (axis i) (fun j => axis (α j)))| ≤ M
        let α' : Fin (q + 1) → Fin 3 := Fin.cons i α
        have hCons : Fin.cons (axis i) (fun j => axis (α j)) = fun j => axis (α' j) := by
          ext j
          refine Fin.cases rfl (fun _ => rfl) j
        rw [hCons]
        exact hB α'
      have hTail (i : Fin 3) : |(curry (axis i)) (Fin.tail v)| ≤
          ((3 : ℝ) ^ q * M) * ∏ j : Fin q, ‖Fin.tail v j‖ := by
        simpa only [Real.norm_eq_abs] using
          (curry (axis i)).le_opNorm (Fin.tail v) |>.trans
            (mul_le_mul_of_nonneg_right (hSlice i)
              (Finset.prod_nonneg fun _ _ => norm_nonneg _))
      have hCoord (i : Fin 3) : |v 0 i| ≤ ‖v 0‖ := PiLp.norm_apply_le (v 0) i
      calc
        ‖T v‖ = |∑ i : Fin 3, (v 0 i) * (curry (axis i)) (Fin.tail v)| := by
          rw [Real.norm_eq_abs, hDecomp]
        _ ≤ ∑ i : Fin 3, |(v 0 i) * (curry (axis i)) (Fin.tail v)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _i : Fin 3, ‖v 0‖ * (((3 : ℝ) ^ q * M) * ∏ j : Fin q, ‖Fin.tail v j‖) := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [abs_mul]
          exact mul_le_mul (hCoord i) (hTail i) (abs_nonneg _) (norm_nonneg _)
        _ = 3 * (‖v 0‖ * (((3 : ℝ) ^ q * M) * ∏ j : Fin q, ‖Fin.tail v j‖)) := by
          simp [Finset.sum_const]
        _ = (3 : ℝ) ^ (q + 1) * M * ∏ j : Fin (q + 1), ‖v j‖ := by
          rw [Fin.prod_univ_succ, pow_succ']
          simp only [Fin.tail]
          ring

private theorem norm_iteratedFDeriv_le_of_classical_bound (q : ℕ) {g : Cartesian → ℝ}
    (hg : ContDiff ℝ ∞ g) (x : Cartesian) {M : ℝ} (hM : 0 ≤ M)
    (hB : ∀ w : List (Fin 3), w.length = q → |classicalDerivWord w g x| ≤ M) :
    ‖iteratedFDeriv ℝ q g x‖ ≤ (3 : ℝ) ^ q * M := by
  refine multilinear_norm_le_of_basis_bound q (iteratedFDeriv ℝ q g x) hM fun α => ?_
  obtain ⟨w, hwLen, hwEq⟩ := iteratedFDeriv_basis_eq_classicalDerivWord q hg x α
  rw [hwEq]
  exact hB w hwLen

private def boxSet (a b : Fin 3 → ℝ) : Set Cartesian :=
  {x : Cartesian | x 0 ∈ Ioo (a 0) (b 0) ∧ x 1 ∈ Ioo (a 1) (b 1) ∧ x 2 ∈ Ioo (a 2) (b 2)}

private theorem isOpen_boxSet (a b : Fin 3 → ℝ) : IsOpen (boxSet a b) :=
  ((isOpen_Ioo.preimage (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 0)).inter
    ((isOpen_Ioo.preimage (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 1)).inter
      (isOpen_Ioo.preimage (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 2))))

private theorem convex_boxSet (a b : Fin 3 → ℝ) : Convex ℝ (boxSet a b) := by
  intro x hx y hy c d hc hd hcd
  refine ⟨?_, ?_, ?_⟩
  · exact (convex_Ioo (a 0) (b 0)) hx.1 hy.1 hc hd hcd
  · exact (convex_Ioo (a 1) (b 1)) hx.2.1 hy.2.1 hc hd hcd
  · exact (convex_Ioo (a 2) (b 2)) hx.2.2 hy.2.2 hc hd hcd

private theorem isBounded_boxSet (a b : Fin 3 → ℝ) : Bornology.IsBounded (boxSet a b) := by
  let R : ℝ := ∑ i : Fin 3, max |a i| |b i| + 1
  refine isBounded_iff_forall_norm_le.mpr ⟨R, fun x hx => ?_⟩
  have h0 : |x 0| ≤ max |a 0| |b 0| := abs_le.mpr ⟨by linarith [hx.1.1, neg_abs_le (a 0), le_max_left |a 0| |b 0|],
    by linarith [hx.1.2, le_abs_self (b 0), le_max_right |a 0| |b 0|]⟩
  have h1 : |x 1| ≤ max |a 1| |b 1| := abs_le.mpr ⟨by linarith [hx.2.1.1, neg_abs_le (a 1), le_max_left |a 1| |b 1|],
    by linarith [hx.2.1.2, le_abs_self (b 1), le_max_right |a 1| |b 1|]⟩
  have h2 : |x 2| ≤ max |a 2| |b 2| := abs_le.mpr ⟨by linarith [hx.2.2.1, neg_abs_le (a 2), le_max_left |a 2| |b 2|],
    by linarith [hx.2.2.2, le_abs_self (b 2), le_max_right |a 2| |b 2|]⟩
  have hNormAxis (i : Fin 3) : ‖axis i‖ = 1 := by
    rw [EuclideanSpace.norm_eq]
    fin_cases i <;> simp [axis]
  calc
    ‖x‖ = ‖∑ i : Fin 3, (x i) • axis i‖ := by rw [← cartesian_eq_sum_axis x]
    _ ≤ ∑ i : Fin 3, ‖(x i) • axis i‖ := norm_sum_le _ _
    _ = |x 0| + |x 1| + |x 2| := by
      simp [norm_smul, hNormAxis, Fin.sum_univ_three, add_assoc]
    _ ≤ R := by simp [R, Fin.sum_univ_three]; linarith

private theorem closure_boxSet_subset (a b : Fin 3 → ℝ) :
    closure (boxSet a b) ⊆
      {x : Cartesian | x 0 ∈ Icc (a 0) (b 0) ∧ x 1 ∈ Icc (a 1) (b 1) ∧ x 2 ∈ Icc (a 2) (b 2)} := by
  refine closure_minimal (fun x hx => ⟨Ioo_subset_Icc_self hx.1, Ioo_subset_Icc_self hx.2.1,
    Ioo_subset_Icc_self hx.2.2⟩) ?_
  exact (isClosed_Icc.preimage (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 0)).inter
    ((isClosed_Icc.preimage (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 1)).inter
      (isClosed_Icc.preimage (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 2)))

private theorem oneD_ftc_abs_le {α β : ℝ} (hαβ : α < β) {h : ℝ → ℝ} (hh : ContDiff ℝ 1 h)
    {x₀ : ℝ} (hx₀ : x₀ ∈ Icc α β) :
    |h x₀| ≤ (β - α)⁻¹ * (∫ y in α..β, |h y|) + ∫ t in α..β, |deriv h t| := by
  have hDiff : ∀ t, HasDerivAt h (deriv h t) t := fun t => (hh.differentiable (by simp) t).hasDerivAt
  have hContD : Continuous (deriv h) := by
    have hEq : deriv h = fun t => fderiv ℝ h t 1 := funext fun t =>
      ((hh.differentiable (by simp) t).hasFDerivAt.hasDerivAt).deriv.symm
    rw [hEq]
    exact (hh.continuous_fderiv (by simp)).clm_apply continuous_const
  have hIntD : IntervalIntegrable (fun t => |deriv h t|) volume α β :=
    hContD.abs.intervalIntegrable α β
  have hPoint : ∀ y ∈ Icc α β, |h x₀| ≤ |h y| + ∫ t in α..β, |deriv h t| := by
    intro y hy
    have hFtc : ∫ t in y..x₀, deriv h t = h x₀ - h y :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hDiff t)
        (hContD.intervalIntegrable y x₀)
    have hAbsDiff : |h x₀ - h y| ≤ ∫ t in min y x₀..max y x₀, |deriv h t| := by
      have hNorm := intervalIntegral.norm_integral_le_abs_integral_norm
        (a := y) (b := x₀) (f := deriv h) (μ := volume)
      rw [hFtc, Real.norm_eq_abs] at hNorm
      have hNonneg : 0 ≤ ∫ t in min y x₀..max y x₀, |deriv h t| :=
        intervalIntegral.integral_nonneg min_le_max fun _ _ => abs_nonneg _
      have hSymm : |(∫ t in y..x₀, |deriv h t|)| = ∫ t in min y x₀..max y x₀, |deriv h t| := by
        rcases le_total y x₀ with hyx₀ | hyx₀
        · have hNonneg' : 0 ≤ ∫ t in y..x₀, |deriv h t| :=
            intervalIntegral.integral_nonneg hyx₀ fun _ _ => abs_nonneg _
          rw [min_eq_left hyx₀, max_eq_right hyx₀, abs_of_nonneg hNonneg']
        · have hNonneg' : 0 ≤ ∫ t in x₀..y, |deriv h t| :=
            intervalIntegral.integral_nonneg hyx₀ fun _ _ => abs_nonneg _
          rw [min_eq_right hyx₀, max_eq_left hyx₀, intervalIntegral.integral_symm, abs_neg,
            abs_of_nonneg hNonneg']
      simpa only [Real.norm_eq_abs, hSymm] using hNorm
    have hMono : ∫ t in min y x₀..max y x₀, |deriv h t| ≤ ∫ t in α..β, |deriv h t| :=
      intervalIntegral.integral_mono_interval (le_min hy.1 hx₀.1) min_le_max
        (max_le hy.2 hx₀.2) (ae_of_all _ fun _ => abs_nonneg _) hIntD
    calc
      |h x₀| = |(h x₀ - h y) + h y| := by congr 1; ring
      _ ≤ |h x₀ - h y| + |h y| := abs_add_le _ _
      _ ≤ (∫ t in α..β, |deriv h t|) + |h y| := add_le_add (hAbsDiff.trans hMono) le_rfl
      _ = |h y| + ∫ t in α..β, |deriv h t| := add_comm _ _
  have hInt : ∫ _y in α..β, |h x₀| ≤ ∫ y in α..β, (|h y| + ∫ t in α..β, |deriv h t|) :=
    intervalIntegral.integral_mono_on hαβ.le ((continuous_const (y := |h x₀|)).intervalIntegrable α β)
      ((hh.continuous.abs.intervalIntegrable α β).add
        ((continuous_const (y := ∫ t in α..β, |deriv h t|)).intervalIntegrable α β))
      fun y hy => hPoint y hy
  rw [intervalIntegral.integral_const, smul_eq_mul,
    intervalIntegral.integral_add (hh.continuous.abs.intervalIntegrable α β)
      ((continuous_const (y := ∫ t in α..β, |deriv h t|)).intervalIntegrable α β),
    intervalIntegral.integral_const, smul_eq_mul] at hInt
  have hL : 0 < β - α := sub_pos.mpr hαβ
  have hDiv := mul_le_mul_of_nonneg_left hInt (inv_pos.mpr hL).le
  rw [← mul_assoc, inv_mul_cancel₀ hL.ne', one_mul, mul_add, ← mul_assoc,
    inv_mul_cancel₀ hL.ne', one_mul] at hDiv
  exact hDiv

private theorem continuous_cartesian {α : Type*} [TopologicalSpace α] {f0 f1 f2 : α → ℝ}
    (h0 : Continuous f0) (h1 : Continuous f1) (h2 : Continuous f2) :
    Continuous fun x => !₂[f0 x, f1 x, f2 x] := by
  let L := (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).symm.toContinuousLinearMap
  have hEq : (fun x => !₂[f0 x, f1 x, f2 x]) =
      fun x => L (fun i : Fin 3 => ![f0 x, f1 x, f2 x] i) := by
    funext x; ext i; fin_cases i <;> rfl
  rw [hEq]
  refine L.continuous.comp (continuous_pi fun i => ?_)
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

private def lpHomeomorph : Cartesian ≃ₜ (Fin 3 → ℝ) where
  toEquiv := WithLp.equiv 2 (Fin 3 → ℝ)
  continuous_toFun := continuous_pi fun i => PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i
  continuous_invFun := (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).symm.toContinuousLinearMap.continuous

private def boxMeasureEquiv : Cartesian ≃ᵐ ℝ × (ℝ × ℝ) :=
  lpHomeomorph.toMeasurableEquiv.trans
    ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).trans
      ((MeasurableEquiv.refl ℝ).prodCongr MeasurableEquiv.finTwoArrow))

private theorem boxMeasureEquiv_apply (x : Cartesian) :
    boxMeasureEquiv x = (x 0, (x 1, x 2)) :=
  rfl

private theorem boxMeasureEquiv_symm_apply (t₀ t₁ t₂ : ℝ) :
    boxMeasureEquiv.symm (t₀, (t₁, t₂)) = !₂[t₀, t₁, t₂] := by
  refine boxMeasureEquiv.injective ?_
  rw [MeasurableEquiv.apply_symm_apply, boxMeasureEquiv_apply]
  rfl

private theorem measurePreserving_boxMeasureEquiv :
    MeasurePreserving boxMeasureEquiv volume (volume.prod (volume.prod volume)) := by
  have h1 : MeasurePreserving lpHomeomorph.toMeasurableEquiv volume volume :=
    PiLp.volume_preserving_ofLp (Fin 3)
  have h2 : MeasurePreserving (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0) volume volume :=
    volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 0
  have h3 : MeasurePreserving
      ((MeasurableEquiv.refl ℝ).prodCongr MeasurableEquiv.finTwoArrow)
      (volume.prod volume) (volume.prod (volume.prod volume)) :=
    (MeasurePreserving.id volume).prod (volume_preserving_finTwoArrow ℝ)
  exact h3.comp (h2.comp h1)

private theorem boxMeasureEquiv_preimage (a b : Fin 3 → ℝ) :
    boxMeasureEquiv ⁻¹' (Ioo (a 0) (b 0) ×ˢ (Ioo (a 1) (b 1) ×ˢ Ioo (a 2) (b 2))) =
      boxSet a b := by
  ext x
  simp [boxMeasureEquiv_apply, boxSet, mem_prod, mem_Ioo, and_assoc]

private theorem tripleIntervalIntegral_eq_setIntegral_boxSet (a b : Fin 3 → ℝ)
    (hab : ∀ i, a i < b i) {F : Cartesian → ℝ} (hF : Continuous F) :
    (∫ t₀ in a 0..b 0, ∫ t₁ in a 1..b 1, ∫ t₂ in a 2..b 2, F !₂[t₀, t₁, t₂]) =
      ∫ z in boxSet a b, F z := by
  have hIntOn : IntegrableOn F (boxSet a b) volume :=
    (hF.continuousOn.integrableOn_compact (isBounded_boxSet a b).isCompact_closure).mono_set
      subset_closure
  let S := Ioo (a 0) (b 0) ×ˢ (Ioo (a 1) (b 1) ×ˢ Ioo (a 2) (b 2))
  have hMP := measurePreserving_boxMeasureEquiv.restrict_preimage_emb
    boxMeasureEquiv.measurableEmbedding S
  rw [boxMeasureEquiv_preimage] at hMP
  have hIntS : Integrable (fun p : ℝ × (ℝ × ℝ) => F (boxMeasureEquiv.symm p))
      ((volume.prod (volume.prod volume)).restrict S) := by
    have hComp : IntegrableOn (fun z => F (boxMeasureEquiv.symm (boxMeasureEquiv z)))
        (boxSet a b) volume := by
      simpa only [MeasurableEquiv.symm_apply_apply] using hIntOn
    exact (hMP.integrable_comp_emb boxMeasureEquiv.measurableEmbedding).mp hComp
  have hEq : ∫ z in boxSet a b, F z =
      ∫ p in S, F (boxMeasureEquiv.symm p) ∂(volume.prod (volume.prod volume)) := by
    have hComp : ∫ z in boxSet a b, F z =
        ∫ z in boxSet a b, F (boxMeasureEquiv.symm (boxMeasureEquiv z)) := by
      simp
    rw [hComp]
    exact hMP.integral_comp boxMeasureEquiv.measurableEmbedding
      (fun p => F (boxMeasureEquiv.symm p))
  rw [hEq]
  dsimp only [S] at hIntS ⊢
  rw [← Measure.prod_restrict, ← Measure.prod_restrict] at hIntS ⊢
  rw [integral_prod _ hIntS]
  have hIooIoc (α β : ℝ) : volume.restrict (Ioo α β) = volume.restrict (Ioc α β) :=
    Measure.restrict_congr_set Ioo_ae_eq_Ioc
  simp only [hIooIoc]
  rw [← intervalIntegral.integral_of_le (hab 0).le]
  symm
  refine intervalIntegral.integral_congr fun t₀ _ => ?_
  have hContQ : Continuous (fun q : ℝ × ℝ => F (boxMeasureEquiv.symm (t₀, q))) := by
    have hComp : (fun q : ℝ × ℝ => F (boxMeasureEquiv.symm (t₀, q))) =
        fun q => F !₂[t₀, q.1, q.2] := funext fun q => congrArg F (boxMeasureEquiv_symm_apply t₀ q.1 q.2)
    rw [hComp]
    exact hF.comp (continuous_cartesian continuous_const continuous_fst continuous_snd)
  have hInt2 : Integrable (fun q : ℝ × ℝ => F (boxMeasureEquiv.symm (t₀, q)))
      ((volume.restrict (Ioc (a 1) (b 1))).prod (volume.restrict (Ioc (a 2) (b 2)))) := by
    rw [Measure.prod_restrict]
    exact (hContQ.continuousOn.integrableOn_compact
      (isCompact_Icc.prod isCompact_Icc)).mono_set (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  rw [integral_prod _ hInt2, ← intervalIntegral.integral_of_le (hab 1).le]
  refine intervalIntegral.integral_congr fun t₁ _ => ?_
  rw [← intervalIntegral.integral_of_le (hab 2).le]
  refine intervalIntegral.integral_congr fun t₂ _ => ?_
  rw [boxMeasureEquiv_symm_apply]

private def wordSubsets3 : List (List (Fin 3)) :=
  [[], [2], [1], [1, 2], [0], [0, 2], [0, 1], [0, 1, 2]]

private theorem wordSubsets3_length_le : ∀ w ∈ wordSubsets3, w.length ≤ 3 := by
  intro w hw
  simp only [wordSubsets3, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private noncomputable def boxSobolevConst (a b : Fin 3 → ℝ) : ℝ :=
  (max 1 (b 0 - a 0)⁻¹ * max 1 (b 1 - a 1)⁻¹ * max 1 (b 2 - a 2)⁻¹) *
    Real.sqrt (volume (boxSet a b)).toReal

private theorem boxSobolevConst_nonneg (a b : Fin 3 → ℝ) : 0 ≤ boxSobolevConst a b := by
  unfold boxSobolevConst
  exact mul_nonneg
    (mul_nonneg (mul_nonneg (le_trans zero_le_one (le_max_left _ _))
      (le_trans zero_le_one (le_max_left _ _))) (le_trans zero_le_one (le_max_left _ _)))
    (Real.sqrt_nonneg _)

private theorem deriv_slice0 {g : Cartesian → ℝ} (hg : ContDiff ℝ 1 g) (x₁ x₂ t : ℝ) :
    deriv (fun s => g !₂[s, x₁, x₂]) t = coordinateDerivative 0 g !₂[t, x₁, x₂] := by
  have hCurve : HasFDerivAt (fun s : ℝ => !₂[s, x₁, x₂])
      ((ContinuousLinearMap.id ℝ ℝ).smulRight (axis 0)) t := by
    have hEq : (fun s : ℝ => !₂[s, x₁, x₂]) = fun s => !₂[0, x₁, x₂] + s • axis 0 := by
      ext s i; fin_cases i <;> simp [axis]
    rw [hEq]
    exact ((hasFDerivAt_id t).smul_const (axis 0)).const_add !₂[0, x₁, x₂]
  have hRes := ((hg.differentiable (by simp) _).hasFDerivAt.comp t hCurve).hasDerivAt.deriv
  simp only [Function.comp_def, ContinuousLinearMap.comp_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.id_apply, one_smul] at hRes
  exact hRes

private theorem deriv_slice1 {g : Cartesian → ℝ} (hg : ContDiff ℝ 1 g) (x₀ x₂ t : ℝ) :
    deriv (fun s => g !₂[x₀, s, x₂]) t = coordinateDerivative 1 g !₂[x₀, t, x₂] := by
  have hCurve : HasFDerivAt (fun s : ℝ => !₂[x₀, s, x₂])
      ((ContinuousLinearMap.id ℝ ℝ).smulRight (axis 1)) t := by
    have hEq : (fun s : ℝ => !₂[x₀, s, x₂]) = fun s => !₂[x₀, 0, x₂] + s • axis 1 := by
      ext s i; fin_cases i <;> simp [axis]
    rw [hEq]
    exact ((hasFDerivAt_id t).smul_const (axis 1)).const_add !₂[x₀, 0, x₂]
  have hRes := ((hg.differentiable (by simp) _).hasFDerivAt.comp t hCurve).hasDerivAt.deriv
  simp only [Function.comp_def, ContinuousLinearMap.comp_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.id_apply, one_smul] at hRes
  exact hRes

private theorem deriv_slice2 {g : Cartesian → ℝ} (hg : ContDiff ℝ 1 g) (x₀ x₁ t : ℝ) :
    deriv (fun s => g !₂[x₀, x₁, s]) t = coordinateDerivative 2 g !₂[x₀, x₁, t] := by
  have hCurve : HasFDerivAt (fun s : ℝ => !₂[x₀, x₁, s])
      ((ContinuousLinearMap.id ℝ ℝ).smulRight (axis 2)) t := by
    have hEq : (fun s : ℝ => !₂[x₀, x₁, s]) = fun s => !₂[x₀, x₁, 0] + s • axis 2 := by
      ext s i; fin_cases i <;> simp [axis]
    rw [hEq]
    exact ((hasFDerivAt_id t).smul_const (axis 2)).const_add !₂[x₀, x₁, 0]
  have hRes := ((hg.differentiable (by simp) _).hasFDerivAt.comp t hCurve).hasDerivAt.deriv
  simp only [Function.comp_def, ContinuousLinearMap.comp_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.id_apply, one_smul] at hRes
  exact hRes

private theorem continuous_slice0 {g : Cartesian → ℝ} (hg : Continuous g) (x₁ x₂ : ℝ) :
    Continuous (fun s => g !₂[s, x₁, x₂]) :=
  hg.comp (continuous_cartesian continuous_id continuous_const continuous_const)

private theorem continuous_slice1 {g : Cartesian → ℝ} (hg : Continuous g) (x₀ x₂ : ℝ) :
    Continuous (fun s => g !₂[x₀, s, x₂]) :=
  hg.comp (continuous_cartesian continuous_const continuous_id continuous_const)

private theorem continuous_slice2 {g : Cartesian → ℝ} (hg : Continuous g) (x₀ x₁ : ℝ) :
    Continuous (fun s => g !₂[x₀, x₁, s]) :=
  hg.comp (continuous_cartesian continuous_const continuous_const continuous_id)

private theorem contDiff_slice0 {g : Cartesian → ℝ} (hg : ContDiff ℝ ∞ g) (x₁ x₂ : ℝ) :
    ContDiff ℝ 1 (fun s => g !₂[s, x₁, x₂]) := by
  refine (hg.of_le (by simp)).comp ?_
  have hEq : (fun s : ℝ => !₂[s, x₁, x₂]) = fun s : ℝ => !₂[0, x₁, x₂] + s • axis 0 := by
    ext s i
    fin_cases i <;> simp [axis]
  rw [hEq]
  exact contDiff_const.add (contDiff_id.smul contDiff_const)

private theorem contDiff_slice1 {g : Cartesian → ℝ} (hg : ContDiff ℝ ∞ g) (x₀ x₂ : ℝ) :
    ContDiff ℝ 1 (fun s => g !₂[x₀, s, x₂]) := by
  refine (hg.of_le (by simp)).comp ?_
  have hEq : (fun s : ℝ => !₂[x₀, s, x₂]) = fun s : ℝ => !₂[x₀, 0, x₂] + s • axis 1 := by
    ext s i
    fin_cases i <;> simp [axis]
  rw [hEq]
  exact contDiff_const.add (contDiff_id.smul contDiff_const)

private theorem contDiff_slice2 {g : Cartesian → ℝ} (hg : ContDiff ℝ ∞ g) (x₀ x₁ : ℝ) :
    ContDiff ℝ 1 (fun s => g !₂[x₀, x₁, s]) := by
  refine (hg.of_le (by simp)).comp ?_
  have hEq : (fun s : ℝ => !₂[x₀, x₁, s]) = fun s : ℝ => !₂[x₀, x₁, 0] + s • axis 2 := by
    ext s i
    fin_cases i <;> simp [axis]
  rw [hEq]
  exact contDiff_const.add (contDiff_id.smul contDiff_const)

private theorem box_abs_le_tripleIntegrals (a b : Fin 3 → ℝ) (hab : ∀ i, a i < b i)
    {g : Cartesian → ℝ} (hg : ContDiff ℝ ∞ g) {x : Cartesian} (hx : x ∈ closure (boxSet a b)) :
    |g x| ≤ (max 1 (b 0 - a 0)⁻¹ * max 1 (b 1 - a 1)⁻¹ * max 1 (b 2 - a 2)⁻¹) *
      (wordSubsets3.map fun w => ∫ t₀ in a 0..b 0, ∫ t₁ in a 1..b 1, ∫ t₂ in a 2..b 2,
        |classicalDerivWord w g !₂[t₀, t₁, t₂]|).sum := by
  have hxBox := closure_boxSet_subset a b hx
  let M0 := max 1 (b 0 - a 0)⁻¹
  let M1 := max 1 (b 1 - a 1)⁻¹
  let M2 := max 1 (b 2 - a 2)⁻¹
  have hM0 : 0 ≤ M0 := le_trans zero_le_one (le_max_left _ _)
  have hM1 : 0 ≤ M1 := le_trans zero_le_one (le_max_left _ _)
  have hM2 : 0 ≤ M2 := le_trans zero_le_one (le_max_left _ _)
  have step2 : ∀ {f : Cartesian → ℝ}, ContDiff ℝ ∞ f → ∀ t₀ t₁ : ℝ,
      |f !₂[t₀, t₁, x 2]| ≤ M2 * ∫ t₂ in a 2..b 2,
        (|f !₂[t₀, t₁, t₂]| + |coordinateDerivative 2 f !₂[t₀, t₁, t₂]|) := by
    intro f hf t₀ t₁
    have h1 := oneD_ftc_abs_le (hab 2) (contDiff_slice2 hf t₀ t₁) hxBox.2.2
    simp only [deriv_slice2 (hf.of_le (by simp))] at h1
    have hI1 : IntervalIntegrable (fun t₂ => |f !₂[t₀, t₁, t₂]|) volume (a 2) (b 2) :=
      (continuous_slice2 hf.continuous t₀ t₁).abs.intervalIntegrable _ _
    have hI2 : IntervalIntegrable (fun t₂ => |coordinateDerivative 2 f !₂[t₀, t₁, t₂]|)
        volume (a 2) (b 2) :=
      (continuous_slice2 (contDiff_coordDeriv 2 hf).continuous t₀ t₁).abs.intervalIntegrable _ _
    have hNn1 : 0 ≤ ∫ t₂ in a 2..b 2, |f !₂[t₀, t₁, t₂]| :=
      intervalIntegral.integral_nonneg (hab 2).le fun _ _ => abs_nonneg _
    have hNn2 : 0 ≤ ∫ t₂ in a 2..b 2, |coordinateDerivative 2 f !₂[t₀, t₁, t₂]| :=
      intervalIntegral.integral_nonneg (hab 2).le fun _ _ => abs_nonneg _
    rw [intervalIntegral.integral_add hI1 hI2, mul_add]
    exact h1.trans (add_le_add (mul_le_mul_of_nonneg_right (le_max_right _ _) hNn1)
      (by simpa only [one_mul] using mul_le_mul_of_nonneg_right (le_max_left 1 (b 2 - a 2)⁻¹) hNn2))
  have step1 : ∀ {f : Cartesian → ℝ}, ContDiff ℝ ∞ f → ∀ t₀ : ℝ,
      |f !₂[t₀, x 1, x 2]| ≤ M1 * M2 * ∫ t₁ in a 1..b 1, ∫ t₂ in a 2..b 2,
        (|f !₂[t₀, t₁, t₂]| + |coordinateDerivative 2 f !₂[t₀, t₁, t₂]| +
          (|coordinateDerivative 1 f !₂[t₀, t₁, t₂]| +
            |coordinateDerivative 2 (coordinateDerivative 1 f) !₂[t₀, t₁, t₂]|)) := by
    intro f hf t₀
    have h1 := oneD_ftc_abs_le (hab 1) (contDiff_slice1 hf t₀ (x 2)) hxBox.2.1
    simp only [deriv_slice1 (hf.of_le (by simp))] at h1
    let F0 (t₁ : ℝ) := ∫ t₂ in a 2..b 2, (|f !₂[t₀, t₁, t₂]| + |coordinateDerivative 2 f !₂[t₀, t₁, t₂]|)
    let F1 (t₁ : ℝ) := ∫ t₂ in a 2..b 2, (|coordinateDerivative 1 f !₂[t₀, t₁, t₂]| +
      |coordinateDerivative 2 (coordinateDerivative 1 f) !₂[t₀, t₁, t₂]|)
    have hCont2 : ∀ {h : Cartesian → ℝ}, Continuous h →
        Continuous (fun t₁ => ∫ t₂ in a 2..b 2, |h !₂[t₀, t₁, t₂]|) := fun {h} hh => by
      have hJoint : Continuous (fun p : ℝ × ℝ => |h !₂[t₀, p.1, p.2]|) :=
        (hh.comp (continuous_cartesian continuous_const continuous_fst continuous_snd)).abs
      exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hJoint _ _
    have hContF0 : Continuous F0 := by
      have hEq : F0 = fun t₁ => (∫ t₂ in a 2..b 2, |f !₂[t₀, t₁, t₂]|) +
          (∫ t₂ in a 2..b 2, |coordinateDerivative 2 f !₂[t₀, t₁, t₂]|) := by
        funext t₁
        exact intervalIntegral.integral_add
          ((continuous_slice2 hf.continuous t₀ t₁).abs.intervalIntegrable _ _)
          ((continuous_slice2 (contDiff_coordDeriv 2 hf).continuous t₀ t₁).abs.intervalIntegrable _ _)
      rw [hEq]
      exact (hCont2 hf.continuous).add (hCont2 (contDiff_coordDeriv 2 hf).continuous)
    have hContF1 : Continuous F1 := by
      have hEq : F1 = fun t₁ => (∫ t₂ in a 2..b 2, |coordinateDerivative 1 f !₂[t₀, t₁, t₂]|) +
          (∫ t₂ in a 2..b 2, |coordinateDerivative 2 (coordinateDerivative 1 f) !₂[t₀, t₁, t₂]|) := by
        funext t₁
        exact intervalIntegral.integral_add
          ((continuous_slice2 (contDiff_coordDeriv 1 hf).continuous t₀ t₁).abs.intervalIntegrable _ _)
          ((continuous_slice2 (contDiff_coordDeriv 2 (contDiff_coordDeriv 1 hf)).continuous t₀ t₁).abs.intervalIntegrable _ _)
      rw [hEq]
      exact (hCont2 (contDiff_coordDeriv 1 hf).continuous).add
        (hCont2 (contDiff_coordDeriv 2 (contDiff_coordDeriv 1 hf)).continuous)
    have hB0 : ∫ t₁ in a 1..b 1, |f !₂[t₀, t₁, x 2]| ≤ ∫ t₁ in a 1..b 1, M2 * F0 t₁ :=
      intervalIntegral.integral_mono_on (hab 1).le
        ((continuous_slice1 hf.continuous t₀ (x 2)).abs.intervalIntegrable _ _)
        (continuous_const.mul hContF0 |>.intervalIntegrable _ _)
        fun t₁ _ => step2 hf t₀ t₁
    have hB1 : ∫ t₁ in a 1..b 1, |coordinateDerivative 1 f !₂[t₀, t₁, x 2]| ≤
        ∫ t₁ in a 1..b 1, M2 * F1 t₁ :=
      intervalIntegral.integral_mono_on (hab 1).le
        ((continuous_slice1 (contDiff_coordDeriv 1 hf).continuous t₀ (x 2)).abs.intervalIntegrable _ _)
        (continuous_const.mul hContF1 |>.intervalIntegrable _ _)
        fun t₁ _ => step2 (contDiff_coordDeriv 1 hf) t₀ t₁
    rw [intervalIntegral.integral_const_mul] at hB0 hB1
    have hSum : (b 1 - a 1)⁻¹ * (∫ t₁ in a 1..b 1, |f !₂[t₀, t₁, x 2]|) +
        ∫ t₁ in a 1..b 1, |coordinateDerivative 1 f !₂[t₀, t₁, x 2]| ≤
        M1 * (M2 * ∫ t₁ in a 1..b 1, F0 t₁) + M1 * (M2 * ∫ t₁ in a 1..b 1, F1 t₁) := by
      have hNn0 : 0 ≤ M2 * ∫ t₁ in a 1..b 1, F0 t₁ := mul_nonneg hM2
        (intervalIntegral.integral_nonneg (hab 1).le fun t₁ _ =>
          intervalIntegral.integral_nonneg (hab 2).le fun _ _ => add_nonneg (abs_nonneg _) (abs_nonneg _))
      have hNn1 : 0 ≤ M2 * ∫ t₁ in a 1..b 1, F1 t₁ := mul_nonneg hM2
        (intervalIntegral.integral_nonneg (hab 1).le fun t₁ _ =>
          intervalIntegral.integral_nonneg (hab 2).le fun _ _ => add_nonneg (abs_nonneg _) (abs_nonneg _))
      refine add_le_add ?_ ?_
      · exact (mul_le_mul_of_nonneg_left hB0 (inv_pos.mpr (sub_pos.mpr (hab 1))).le).trans
          (mul_le_mul_of_nonneg_right (le_max_right _ _) hNn0)
      · exact hB1.trans (by simpa only [one_mul] using
          mul_le_mul_of_nonneg_right (le_max_left 1 (b 1 - a 1)⁻¹) hNn1)
    have hFin : M1 * (M2 * ∫ t₁ in a 1..b 1, F0 t₁) + M1 * (M2 * ∫ t₁ in a 1..b 1, F1 t₁) =
        M1 * M2 * ∫ t₁ in a 1..b 1, ∫ t₂ in a 2..b 2,
          (|f !₂[t₀, t₁, t₂]| + |coordinateDerivative 2 f !₂[t₀, t₁, t₂]| +
            (|coordinateDerivative 1 f !₂[t₀, t₁, t₂]| +
              |coordinateDerivative 2 (coordinateDerivative 1 f) !₂[t₀, t₁, t₂]|)) := by
      rw [← mul_add, ← mul_add, ← mul_assoc,
        ← intervalIntegral.integral_add (hContF0.intervalIntegrable _ _) (hContF1.intervalIntegrable _ _)]
      congr 1
      refine intervalIntegral.integral_congr fun t₁ _ => ?_
      exact (intervalIntegral.integral_add
        (((continuous_slice2 hf.continuous t₀ t₁).abs.intervalIntegrable _ _).add
          ((continuous_slice2 (contDiff_coordDeriv 2 hf).continuous t₀ t₁).abs.intervalIntegrable _ _))
        (((continuous_slice2 (contDiff_coordDeriv 1 hf).continuous t₀ t₁).abs.intervalIntegrable _ _).add
          ((continuous_slice2 (contDiff_coordDeriv 2 (contDiff_coordDeriv 1 hf)).continuous t₀ t₁).abs.intervalIntegrable _ _))).symm
    exact h1.trans (hSum.trans_eq hFin)
  have hXeq : !₂[x 0, x 1, x 2] = x := by
    ext i; fin_cases i <;> rfl
  have h0 := oneD_ftc_abs_le (hab 0) (contDiff_slice0 hg (x 1) (x 2)) hxBox.1
  simp only [deriv_slice0 (hg.of_le (by simp))] at h0
  rw [hXeq] at h0
  have hContTriple : ∀ {h : Cartesian → ℝ}, Continuous h →
      Continuous (fun t₀ => ∫ t₁ in a 1..b 1, ∫ t₂ in a 2..b 2, |h !₂[t₀, t₁, t₂]|) := fun {h} hh => by
    have hJoint12 : Continuous (fun q : ℝ × ℝ => ∫ t₂ in a 2..b 2, |h !₂[q.1, q.2, t₂]|) := by
      have hJ : Continuous (fun p : (ℝ × ℝ) × ℝ => |h !₂[p.1.1, p.1.2, p.2]|) :=
        (hh.comp (continuous_cartesian (continuous_fst.comp continuous_fst)
          (continuous_snd.comp continuous_fst) continuous_snd)).abs
      exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hJ _ _
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hJoint12 _ _
  have hIntW : ∀ w : List (Fin 3),
      IntervalIntegrable (fun t₀ => ∫ t₁ in a 1..b 1, ∫ t₂ in a 2..b 2,
        |classicalDerivWord w g !₂[t₀, t₁, t₂]|) volume (a 0) (b 0) := fun w =>
    (hContTriple (contDiff_classicalDerivWord w hg).continuous).intervalIntegrable _ _
  have hSplit1 : ∀ t₀ : ℝ,
      (∫ t₁ in a 1..b 1, ∫ t₂ in a 2..b 2,
        (|g !₂[t₀, t₁, t₂]| + |coordinateDerivative 2 g !₂[t₀, t₁, t₂]| +
          (|coordinateDerivative 1 g !₂[t₀, t₁, t₂]| +
            |coordinateDerivative 2 (coordinateDerivative 1 g) !₂[t₀, t₁, t₂]|))) =
      (∫ t₁ in a 1..b 1, ∫ t₂ in a 2..b 2, |classicalDerivWord [] g !₂[t₀, t₁, t₂]|) +
      (∫ t₁ in a 1..b 1, ∫ t₂ in a 2..b 2, |classicalDerivWord [2] g !₂[t₀, t₁, t₂]|) +
      (∫ t₁ in a 1..b 1, ∫ t₂ in a 2..b 2, |classicalDerivWord [1] g !₂[t₀, t₁, t₂]|) +
      (∫ t₁ in a 1..b 1, ∫ t₂ in a 2..b 2, |classicalDerivWord [1, 2] g !₂[t₀, t₁, t₂]|) := by
    intro t₀
    have hI2 (w : List (Fin 3)) (t₁ : ℝ) :
        IntervalIntegrable (fun t₂ => |classicalDerivWord w g !₂[t₀, t₁, t₂]|) volume (a 2) (b 2) :=
      (continuous_slice2 (contDiff_classicalDerivWord w hg).continuous t₀ t₁).abs.intervalIntegrable _ _
    have hI1 (w : List (Fin 3)) :
        IntervalIntegrable (fun t₁ => ∫ t₂ in a 2..b 2, |classicalDerivWord w g !₂[t₀, t₁, t₂]|)
          volume (a 1) (b 1) := by
      have hJ : Continuous (fun p : ℝ × ℝ => |classicalDerivWord w g !₂[t₀, p.1, p.2]|) :=
        ((contDiff_classicalDerivWord w hg).continuous.comp
          (continuous_cartesian continuous_const continuous_fst continuous_snd)).abs
      exact (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hJ _ _).intervalIntegrable _ _
    have hInner : ∀ t₁ : ℝ,
        (∫ t₂ in a 2..b 2, (|g !₂[t₀, t₁, t₂]| + |coordinateDerivative 2 g !₂[t₀, t₁, t₂]| +
          (|coordinateDerivative 1 g !₂[t₀, t₁, t₂]| +
            |coordinateDerivative 2 (coordinateDerivative 1 g) !₂[t₀, t₁, t₂]|))) =
        (∫ t₂ in a 2..b 2, |classicalDerivWord [] g !₂[t₀, t₁, t₂]|) +
        (∫ t₂ in a 2..b 2, |classicalDerivWord [2] g !₂[t₀, t₁, t₂]|) +
        (∫ t₂ in a 2..b 2, |classicalDerivWord [1] g !₂[t₀, t₁, t₂]|) +
        (∫ t₂ in a 2..b 2, |classicalDerivWord [1, 2] g !₂[t₀, t₁, t₂]|) := by
      intro t₁
      change (∫ t₂ in a 2..b 2,
          (|classicalDerivWord [] g !₂[t₀, t₁, t₂]| + |classicalDerivWord [2] g !₂[t₀, t₁, t₂]|) +
          (|classicalDerivWord [1] g !₂[t₀, t₁, t₂]| + |classicalDerivWord [1, 2] g !₂[t₀, t₁, t₂]|)) = _
      rw [intervalIntegral.integral_add ((hI2 [] t₁).add (hI2 [2] t₁)) ((hI2 [1] t₁).add (hI2 [1, 2] t₁)),
        intervalIntegral.integral_add (hI2 [] t₁) (hI2 [2] t₁),
        intervalIntegral.integral_add (hI2 [1] t₁) (hI2 [1, 2] t₁), add_assoc]
      ring
    simp_rw [hInner]
    rw [intervalIntegral.integral_add (((hI1 []).add (hI1 [2])).add (hI1 [1])) (hI1 [1, 2]),
      intervalIntegral.integral_add ((hI1 []).add (hI1 [2])) (hI1 [1]),
      intervalIntegral.integral_add (hI1 []) (hI1 [2])]
  have hSplit2 : ∀ t₀ : ℝ,
      (∫ t₁ in a 1..b 1, ∫ t₂ in a 2..b 2,
        (|coordinateDerivative 0 g !₂[t₀, t₁, t₂]| + |coordinateDerivative 2 (coordinateDerivative 0 g) !₂[t₀, t₁, t₂]| +
          (|coordinateDerivative 1 (coordinateDerivative 0 g) !₂[t₀, t₁, t₂]| +
            |coordinateDerivative 2 (coordinateDerivative 1 (coordinateDerivative 0 g)) !₂[t₀, t₁, t₂]|))) =
      (∫ t₁ in a 1..b 1, ∫ t₂ in a 2..b 2, |classicalDerivWord [0] g !₂[t₀, t₁, t₂]|) +
      (∫ t₁ in a 1..b 1, ∫ t₂ in a 2..b 2, |classicalDerivWord [0, 2] g !₂[t₀, t₁, t₂]|) +
      (∫ t₁ in a 1..b 1, ∫ t₂ in a 2..b 2, |classicalDerivWord [0, 1] g !₂[t₀, t₁, t₂]|) +
      (∫ t₁ in a 1..b 1, ∫ t₂ in a 2..b 2, |classicalDerivWord [0, 1, 2] g !₂[t₀, t₁, t₂]|) := by
    intro t₀
    have hI2 (w : List (Fin 3)) (t₁ : ℝ) :
        IntervalIntegrable (fun t₂ => |classicalDerivWord w g !₂[t₀, t₁, t₂]|) volume (a 2) (b 2) :=
      (continuous_slice2 (contDiff_classicalDerivWord w hg).continuous t₀ t₁).abs.intervalIntegrable _ _
    have hI1 (w : List (Fin 3)) :
        IntervalIntegrable (fun t₁ => ∫ t₂ in a 2..b 2, |classicalDerivWord w g !₂[t₀, t₁, t₂]|)
          volume (a 1) (b 1) := by
      have hJ : Continuous (fun p : ℝ × ℝ => |classicalDerivWord w g !₂[t₀, p.1, p.2]|) :=
        ((contDiff_classicalDerivWord w hg).continuous.comp
          (continuous_cartesian continuous_const continuous_fst continuous_snd)).abs
      exact (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hJ _ _).intervalIntegrable _ _
    have hInner : ∀ t₁ : ℝ,
        (∫ t₂ in a 2..b 2, (|coordinateDerivative 0 g !₂[t₀, t₁, t₂]| +
          |coordinateDerivative 2 (coordinateDerivative 0 g) !₂[t₀, t₁, t₂]| +
          (|coordinateDerivative 1 (coordinateDerivative 0 g) !₂[t₀, t₁, t₂]| +
            |coordinateDerivative 2 (coordinateDerivative 1 (coordinateDerivative 0 g)) !₂[t₀, t₁, t₂]|))) =
        (∫ t₂ in a 2..b 2, |classicalDerivWord [0] g !₂[t₀, t₁, t₂]|) +
        (∫ t₂ in a 2..b 2, |classicalDerivWord [0, 2] g !₂[t₀, t₁, t₂]|) +
        (∫ t₂ in a 2..b 2, |classicalDerivWord [0, 1] g !₂[t₀, t₁, t₂]|) +
        (∫ t₂ in a 2..b 2, |classicalDerivWord [0, 1, 2] g !₂[t₀, t₁, t₂]|) := by
      intro t₁
      change (∫ t₂ in a 2..b 2,
          (|classicalDerivWord [0] g !₂[t₀, t₁, t₂]| + |classicalDerivWord [0, 2] g !₂[t₀, t₁, t₂]|) +
          (|classicalDerivWord [0, 1] g !₂[t₀, t₁, t₂]| + |classicalDerivWord [0, 1, 2] g !₂[t₀, t₁, t₂]|)) = _
      rw [intervalIntegral.integral_add ((hI2 [0] t₁).add (hI2 [0, 2] t₁)) ((hI2 [0, 1] t₁).add (hI2 [0, 1, 2] t₁)),
        intervalIntegral.integral_add (hI2 [0] t₁) (hI2 [0, 2] t₁),
        intervalIntegral.integral_add (hI2 [0, 1] t₁) (hI2 [0, 1, 2] t₁), add_assoc]
      ring
    simp_rw [hInner]
    rw [intervalIntegral.integral_add (((hI1 [0]).add (hI1 [0, 2])).add (hI1 [0, 1])) (hI1 [0, 1, 2]),
      intervalIntegral.integral_add ((hI1 [0]).add (hI1 [0, 2])) (hI1 [0, 1]),
      intervalIntegral.integral_add (hI1 [0]) (hI1 [0, 2])]
  let T (w : List (Fin 3)) : ℝ :=
    ∫ t₀ in a 0..b 0, ∫ t₁ in a 1..b 1, ∫ t₂ in a 2..b 2, |classicalDerivWord w g !₂[t₀, t₁, t₂]|
  have hB0 : ∫ t₀ in a 0..b 0, |g !₂[t₀, x 1, x 2]| ≤
      M1 * M2 * (T [] + T [2] + T [1] + T [1, 2]) := by
    have hMono := intervalIntegral.integral_mono_on (hab 0).le
      ((continuous_slice0 hg.continuous (x 1) (x 2)).abs.intervalIntegrable (μ := volume) (a 0) (b 0))
      ((continuous_const.mul (((hContTriple (contDiff_classicalDerivWord [] hg).continuous).add
        (hContTriple (contDiff_classicalDerivWord [2] hg).continuous)).add
        (hContTriple (contDiff_classicalDerivWord [1] hg).continuous) |>.add
        (hContTriple (contDiff_classicalDerivWord [1, 2] hg).continuous))).intervalIntegrable
        (μ := volume) (a 0) (b 0))
      fun t₀ _ => by
        have := step1 hg t₀
        rwa [hSplit1 t₀] at this
    simp only [Pi.mul_apply, Pi.add_apply] at hMono
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add (((hIntW []).add (hIntW [2])).add (hIntW [1])) (hIntW [1, 2]),
      intervalIntegral.integral_add ((hIntW []).add (hIntW [2])) (hIntW [1]),
      intervalIntegral.integral_add (hIntW []) (hIntW [2])] at hMono
    exact hMono
  have hB1 : ∫ t₀ in a 0..b 0, |coordinateDerivative 0 g !₂[t₀, x 1, x 2]| ≤
      M1 * M2 * (T [0] + T [0, 2] + T [0, 1] + T [0, 1, 2]) := by
    have hMono := intervalIntegral.integral_mono_on (hab 0).le
      ((continuous_slice0 (contDiff_coordDeriv 0 hg).continuous (x 1) (x 2)).abs.intervalIntegrable
        (μ := volume) (a 0) (b 0))
      ((continuous_const.mul (((hContTriple (contDiff_classicalDerivWord [0] hg).continuous).add
        (hContTriple (contDiff_classicalDerivWord [0, 2] hg).continuous)).add
        (hContTriple (contDiff_classicalDerivWord [0, 1] hg).continuous) |>.add
        (hContTriple (contDiff_classicalDerivWord [0, 1, 2] hg).continuous))).intervalIntegrable
        (μ := volume) (a 0) (b 0))
      fun t₀ _ => by
        have := step1 (contDiff_coordDeriv 0 hg) t₀
        rwa [hSplit2 t₀] at this
    simp only [Pi.mul_apply, Pi.add_apply] at hMono
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add (((hIntW [0]).add (hIntW [0, 2])).add (hIntW [0, 1])) (hIntW [0, 1, 2]),
      intervalIntegral.integral_add ((hIntW [0]).add (hIntW [0, 2])) (hIntW [0, 1]),
      intervalIntegral.integral_add (hIntW [0]) (hIntW [0, 2])] at hMono
    exact hMono
  have hTnn (w : List (Fin 3)) : 0 ≤ T w :=
    intervalIntegral.integral_nonneg (hab 0).le fun t₀ _ =>
      intervalIntegral.integral_nonneg (hab 1).le fun t₁ _ =>
        intervalIntegral.integral_nonneg (hab 2).le fun _ _ => abs_nonneg _
  have h1Nn : 0 ≤ M1 * M2 * (T [] + T [2] + T [1] + T [1, 2]) :=
    mul_nonneg (mul_nonneg hM1 hM2) (by linarith [hTnn [], hTnn [2], hTnn [1], hTnn [1, 2]])
  have h2Nn : 0 ≤ M1 * M2 * (T [0] + T [0, 2] + T [0, 1] + T [0, 1, 2]) :=
    mul_nonneg (mul_nonneg hM1 hM2) (by linarith [hTnn [0], hTnn [0, 2], hTnn [0, 1], hTnn [0, 1, 2]])
  calc
    |g x| ≤ (b 0 - a 0)⁻¹ * (∫ t₀ in a 0..b 0, |g !₂[t₀, x 1, x 2]|) +
        ∫ t₀ in a 0..b 0, |coordinateDerivative 0 g !₂[t₀, x 1, x 2]| := h0
    _ ≤ M0 * (M1 * M2 * (T [] + T [2] + T [1] + T [1, 2])) +
        M0 * (M1 * M2 * (T [0] + T [0, 2] + T [0, 1] + T [0, 1, 2])) :=
      add_le_add ((mul_le_mul_of_nonneg_left hB0 (inv_pos.mpr (sub_pos.mpr (hab 0))).le).trans
          (mul_le_mul_of_nonneg_right (le_max_right _ _) h1Nn))
        (hB1.trans (by simpa only [one_mul] using
          mul_le_mul_of_nonneg_right (le_max_left 1 (b 0 - a 0)⁻¹) h2Nn))
    _ = M0 * M1 * M2 *
        (wordSubsets3.map fun w => ∫ t₀ in a 0..b 0, ∫ t₁ in a 1..b 1, ∫ t₂ in a 2..b 2,
          |classicalDerivWord w g !₂[t₀, t₁, t₂]|).sum := by
      simp only [wordSubsets3, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      change _ = M0 * M1 * M2 * (T [] + (T [2] + (T [1] + (T [1, 2] + (T [0] + (T [0, 2] + (T [0, 1] + T [0, 1, 2])))))))
      ring

private theorem setIntegral_abs_le_sqrt_mul_eLpNorm {Q : Set Cartesian}
    (hQb : Bornology.IsBounded Q) {F : Cartesian → ℝ}
    (hF : MemLp F 2 (volume.restrict Q)) :
    (∫ z in Q, |F z|) ≤ Real.sqrt (volume Q).toReal * (eLpNorm F 2 (volume.restrict Q)).toReal := by
  let : IsFiniteMeasure (volume.restrict Q) := isFiniteMeasure_restrict.mpr hQb.measure_lt_top.ne
  let oneLp : Lp ℝ 2 (volume.restrict Q) :=
    (memLp_const (1 : ℝ)).toLp (fun _ => (1 : ℝ))
  let absLp : Lp ℝ 2 (volume.restrict Q) :=
    hF.norm.toLp (fun z => ‖F z‖)
  have hInner : (∫ z in Q, |F z|) = ⟪oneLp, absLp⟫_ℝ := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [(memLp_const (1 : ℝ)).coeFn_toLp, hF.norm.coeFn_toLp] with z hz1 hz2
    rw [hz1, hz2, Real.norm_eq_abs, RCLike.inner_apply', RCLike.conj_to_real, one_mul]
  have hOneNorm : ‖oneLp‖ = Real.sqrt (volume Q).toReal := by
    dsimp only [oneLp]
    rw [Lp.norm_toLp]
    by_cases hZero : (volume.restrict Q : Measure Cartesian) = 0
    · have hZeroU : volume Q = 0 := by
        have := congrArg (fun m : Measure Cartesian => m univ) hZero
        simpa only [Measure.restrict_apply_univ, Measure.coe_zero, Pi.zero_apply] using this
      rw [hZero, eLpNorm_measure_zero, ENNReal.toReal_zero, hZeroU, ENNReal.toReal_zero, Real.sqrt_zero]
    · rw [eLpNorm_const (1 : ℝ) (by norm_num) hZero]
      simp only [Measure.restrict_apply_univ, Real.enorm_eq_ofReal_abs, abs_one, ENNReal.ofReal_one,
        one_mul, ENNReal.toReal_ofNat, ← ENNReal.toReal_rpow, ← Real.sqrt_eq_rpow]
  have hAbsNorm : ‖absLp‖ = (eLpNorm F 2 (volume.restrict Q)).toReal := by
    dsimp only [absLp]
    rw [Lp.norm_toLp, eLpNorm_norm]
  calc
    (∫ z in Q, |F z|) ≤ |⟪oneLp, absLp⟫_ℝ| := by rw [hInner]; exact le_abs_self _
    _ ≤ ‖oneLp‖ * ‖absLp‖ := abs_real_inner_le_norm oneLp absLp
    _ = Real.sqrt (volume Q).toReal * (eLpNorm F 2 (volume.restrict Q)).toReal := by
      rw [hOneNorm, hAbsNorm]

private theorem box_Linfty_le_sum_L2 (a b : Fin 3 → ℝ) (hab : ∀ i, a i < b i)
    {g : Cartesian → ℝ} (hg : ContDiff ℝ ∞ g) {x : Cartesian} (hx : x ∈ closure (boxSet a b)) :
    |g x| ≤ boxSobolevConst a b *
      (wordSubsets3.map fun w =>
        (eLpNorm (classicalDerivWord w g) 2 (volume.restrict (boxSet a b))).toReal).sum := by
  have h1 := box_abs_le_tripleIntegrals a b hab hg hx
  have hTerm (w : List (Fin 3)) :
      (∫ t₀ in a 0..b 0, ∫ t₁ in a 1..b 1, ∫ t₂ in a 2..b 2, |classicalDerivWord w g !₂[t₀, t₁, t₂]|) ≤
        Real.sqrt (volume (boxSet a b)).toReal *
          (eLpNorm (classicalDerivWord w g) 2 (volume.restrict (boxSet a b))).toReal := by
    have hCw := (contDiff_classicalDerivWord w hg).continuous
    rw [tripleIntervalIntegral_eq_setIntegral_boxSet a b hab hCw.abs]
    have hMem : MemLp (classicalDerivWord w g) 2 (volume.restrict (boxSet a b)) := by
      let : IsFiniteMeasure (volume.restrict (boxSet a b)) :=
        isFiniteMeasure_restrict.mpr (isBounded_boxSet a b).measure_lt_top.ne
      obtain ⟨C, hC⟩ := (isBounded_boxSet a b).isCompact_closure.bddAbove_image hCw.norm.continuousOn
      exact (memLp_top_of_bound hCw.aestronglyMeasurable C
        ((ae_restrict_mem (isOpen_boxSet a b).measurableSet).mono fun z hz =>
          hC (mem_image_of_mem _ (subset_closure hz)))).mono_exponent le_top
    exact setIntegral_abs_le_sqrt_mul_eLpNorm (isBounded_boxSet a b) hMem
  have hSum :
      (wordSubsets3.map fun w => ∫ t₀ in a 0..b 0, ∫ t₁ in a 1..b 1, ∫ t₂ in a 2..b 2,
        |classicalDerivWord w g !₂[t₀, t₁, t₂]|).sum ≤
      Real.sqrt (volume (boxSet a b)).toReal *
        (wordSubsets3.map fun w =>
          (eLpNorm (classicalDerivWord w g) 2 (volume.restrict (boxSet a b))).toReal).sum := by
    simp only [wordSubsets3, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    have h0 := hTerm []
    have h1 := hTerm [2]
    have h2 := hTerm [1]
    have h3 := hTerm [1, 2]
    have h4 := hTerm [0]
    have h5 := hTerm [0, 2]
    have h6 := hTerm [0, 1]
    have h7 := hTerm [0, 1, 2]
    linarith
  have hM : 0 ≤ max 1 (b 0 - a 0)⁻¹ * max 1 (b 1 - a 1)⁻¹ * max 1 (b 2 - a 2)⁻¹ :=
    mul_nonneg (mul_nonneg (le_trans zero_le_one (le_max_left _ _))
      (le_trans zero_le_one (le_max_left _ _))) (le_trans zero_le_one (le_max_left _ _))
  refine h1.trans ((mul_le_mul_of_nonneg_left hSum hM).trans_eq ?_)
  dsimp only [boxSobolevConst]
  ring

private noncomputable def bumpKernel {ε : ℝ} (hε : 0 < ε) : Cartesian → ℝ :=
  (⟨ε / 2, ε, half_pos hε, half_lt_self hε⟩ : ContDiffBump (0 : Cartesian)).normed volume

private theorem bumpKernel_contDiff {ε : ℝ} (hε : 0 < ε) : ContDiff ℝ ∞ (bumpKernel hε) :=
  ContDiffBump.contDiff_normed _

private theorem bumpKernel_hasCompactSupport {ε : ℝ} (hε : 0 < ε) :
    HasCompactSupport (bumpKernel hε) :=
  ContDiffBump.hasCompactSupport_normed _

private theorem bumpKernel_nonneg {ε : ℝ} (hε : 0 < ε) (x : Cartesian) :
    0 ≤ bumpKernel hε x :=
  ContDiffBump.nonneg_normed _ x

private theorem bumpKernel_integral {ε : ℝ} (hε : 0 < ε) :
    ∫ x, bumpKernel hε x = 1 :=
  ContDiffBump.integral_normed _

private theorem bumpKernel_tsupport {ε : ℝ} (hε : 0 < ε) :
    tsupport (bumpKernel hε) ⊆ closedBall 0 ε := by
  rw [bumpKernel, ContDiffBump.tsupport_normed_eq]

private noncomputable def upwardMollify (Q₁ : Set Cartesian) (v : Cartesian → ℝ)
    {ε : ℝ} (hε : 0 < ε) (z : Cartesian) : ℝ :=
  mollify volume (bumpKernel hε) (Q₁.indicator v) (z + (2 * ε) • axis 2)

private theorem upwardMollify_contDiff {Q₁ : Set Cartesian} (hQ₁ : IsOpen Q₁)
    {v : Cartesian → ℝ} (hv : MemLp v 2 (volume.restrict Q₁)) {ε : ℝ} (hε : 0 < ε) :
    ContDiff ℝ ∞ (upwardMollify Q₁ v hε) := by
  have hInd : MemLp (Q₁.indicator v) 2 volume :=
    (memLp_indicator_iff_restrict hQ₁.measurableSet).mpr hv
  have hMol := contDiff_mollify volume (bumpKernel_contDiff hε)
    (bumpKernel_hasCompactSupport hε) (hInd.locallyIntegrable (by norm_num))
  exact hMol.comp (contDiff_id.add contDiff_const)

private theorem upwardMollify_sub {Q₁ : Set Cartesian} (hQ₁ : IsOpen Q₁)
    {u v : Cartesian → ℝ} (hu : MemLp u 2 (volume.restrict Q₁))
    (hv : MemLp v 2 (volume.restrict Q₁)) {ε : ℝ} (hε : 0 < ε) (z : Cartesian) :
    upwardMollify Q₁ u hε z - upwardMollify Q₁ v hε z =
      upwardMollify Q₁ (fun y => u y - v y) hε z := by
  have hU : Integrable (fun y => bumpKernel hε (z + (2 * ε) • axis 2 - y) * Q₁.indicator u y)
      volume := by
    have hIndU : MemLp (Q₁.indicator u) 2 volume :=
      (memLp_indicator_iff_restrict hQ₁.measurableSet).mpr hu
    have hK : MemLp (fun y => bumpKernel hε (z + (2 * ε) • axis 2 - y)) 2 volume :=
      ((bumpKernel_contDiff hε).continuous.comp (continuous_const.sub continuous_id)).memLp_of_hasCompactSupport
        ((bumpKernel_hasCompactSupport hε).comp_homeomorph (Homeomorph.subLeft (z + (2 * ε) • axis 2)))
    exact (hK.integrable_mul hIndU).congr (ae_of_all _ fun _ => rfl)
  have hV : Integrable (fun y => bumpKernel hε (z + (2 * ε) • axis 2 - y) * Q₁.indicator v y)
      volume := by
    have hIndV : MemLp (Q₁.indicator v) 2 volume :=
      (memLp_indicator_iff_restrict hQ₁.measurableSet).mpr hv
    have hK : MemLp (fun y => bumpKernel hε (z + (2 * ε) • axis 2 - y)) 2 volume :=
      ((bumpKernel_contDiff hε).continuous.comp (continuous_const.sub continuous_id)).memLp_of_hasCompactSupport
        ((bumpKernel_hasCompactSupport hε).comp_homeomorph (Homeomorph.subLeft (z + (2 * ε) • axis 2)))
    exact (hK.integrable_mul hIndV).congr (ae_of_all _ fun _ => rfl)
  unfold upwardMollify mollify
  have hI : ∀ f : Cartesian → ℝ,
      (∫ y, bumpKernel hε (z + (2 * ε) • axis 2 - y) • Q₁.indicator f y) =
        ∫ y, bumpKernel hε (z + (2 * ε) • axis 2 - y) * Q₁.indicator f y := by
    intro f; simp only [smul_eq_mul]
  rw [hI u, hI v, hI (fun y => u y - v y), ← integral_sub hU hV]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  by_cases hy : y ∈ Q₁ <;> simp [indicator, hy, mul_sub]

private theorem classicalDerivWord_congr_open {O : Set Cartesian} (hO : IsOpen O) :
    ∀ (w : List (Fin 3)) {f g : Cartesian → ℝ},
      (∀ z ∈ O, f z = g z) → ∀ z ∈ O, classicalDerivWord w f z = classicalDerivWord w g z
  | [], _, _, hfg, z, hz => hfg z hz
  | i :: w, f, g, hfg, z, hz => by
      refine classicalDerivWord_congr_open hO w (fun y hy => ?_) z hz
      have hEv : f =ᶠ[𝓝 y] g := Filter.eventually_of_mem (hO.mem_nhds hy) hfg
      change fderiv ℝ f y (axis i) = fderiv ℝ g y (axis i)
      rw [hEv.fderiv_eq]

private theorem weakDirectionalDerivative_of_coordinateDerivative {Q₁ : Set Cartesian}
    (hQ₁ : IsOpen Q₁) (i : Fin 3) {f d : Cartesian → ℝ}
    (hf : MemLp f 2 (volume.restrict Q₁)) (hd : MemLp d 2 (volume.restrict Q₁))
    (hEq : coordinateDerivative i (regular (W := ⟨Q₁, hQ₁⟩) f) = regular (W := ⟨Q₁, hQ₁⟩) d) :
    WeakDirectionalDerivative volume Q₁ (axis i) f d := by
  intro ψ hψ hψc hψs
  let φ : ScalarTest ⟨Q₁, hQ₁⟩ := ⟨ψ, hψ, hψc, hψs⟩
  have hApp := congrArg (fun T : TestFunctional ⟨Q₁, hQ₁⟩ => T φ) hEq
  rw [coordinateDerivative_apply, regular_apply (W := ⟨Q₁, hQ₁⟩) hf,
    regular_apply (W := ⟨Q₁, hQ₁⟩) hd] at hApp
  change -(∫ x in Q₁, fderiv ℝ ψ x (axis i) • f x) = ∫ x in Q₁, ψ x • d x at hApp
  change (∫ x in Q₁, fderiv ℝ ψ x (axis i) • f x) = -(∫ x in Q₁, ψ x • d x)
  linarith

private theorem upwardMollify_classicalDerivWord {Q₁ : Set Cartesian} (hQ₁ : IsOpen Q₁)
    {O : Set Cartesian} (hO : IsOpen O) {ε : ℝ} (hε : 0 < ε)
    (hSafe : ∀ z ∈ O, closedBall (z + (2 * ε) • axis 2) ε ⊆ Q₁) :
    ∀ (w : List (Fin 3)) (m_max : ℕ) (hw : w.length ≤ m_max),
      ∀ {v₀ : Cartesian → ℝ}, MemLp v₀ 2 (volume.restrict Q₁) →
      ∀ (rep : ∀ u : List (Fin 3), u.length ≤ m_max → Cartesian → ℝ),
      (∀ u (hu : u.length ≤ m_max), MemLp (rep u hu) 2 (volume.restrict Q₁)) →
      rep [] (Nat.zero_le m_max) = v₀ →
      (∀ u (hu : u.length ≤ m_max),
        coordinateDerivatives u (regular (W := ⟨Q₁, hQ₁⟩) v₀) =
          regular (W := ⟨Q₁, hQ₁⟩) (rep u hu)) →
      ∀ z ∈ O, classicalDerivWord w (upwardMollify Q₁ v₀ hε) z = upwardMollify Q₁ (rep w hw) hε z
  | [], m_max, hw, v₀, _, rep, _, hRepNil, _, z, hz => by
      have hSub : hw = Nat.zero_le m_max := rfl
      rw [classicalDerivWord, hRepNil]
  | i :: w, m_max, hw, v₀, hv₀, rep, hRepMem, _, hRepEq, z, hz => by
      have hOneLe : ([i] : List (Fin 3)).length ≤ m_max := by
        simpa only [List.length_cons, List.length_nil, zero_add] using
          Nat.le_trans (by simp) hw
      let v₁ := rep [i] hOneLe
      have hv₁ : MemLp v₁ 2 (volume.restrict Q₁) := hRepMem [i] hOneLe
      have hCd1 : Lemma05NormalJetClosure.coordinateDerivative i (regular (W := ⟨Q₁, hQ₁⟩) v₀) =
          regular (W := ⟨Q₁, hQ₁⟩) v₁ := by
        simpa only [coordinateDerivatives, LinearMap.comp_apply, LinearMap.id_apply] using
          hRepEq [i] hOneLe
      have hWeak1 : WeakDirectionalDerivative volume Q₁ (axis i) v₀ v₁ :=
        weakDirectionalDerivative_of_coordinateDerivative hQ₁ i hv₀ hv₁ hCd1
      have hStepO : ∀ y ∈ O,
          coordinateDerivative i (upwardMollify Q₁ v₀ hε) y = upwardMollify Q₁ v₁ hε y := by
        intro y hy
        have hIndF : MemLp (Q₁.indicator v₀) 2 volume :=
          (memLp_indicator_iff_restrict hQ₁.measurableSet).mpr hv₀
        have hFderiv := fderiv_mollify_apply volume (Ω := Q₁) (d := Q₁.indicator v₁)
          (x := y + (2 * ε) • axis 2) (e := axis i) (a := ε) (bumpKernel_contDiff hε)
          (bumpKernel_hasCompactSupport hε) (hIndF.locallyIntegrable (by norm_num))
          (bumpKernel_tsupport hε) (hSafe y hy) ?_
        · change fderiv ℝ (fun t => mollify volume (bumpKernel hε) (Q₁.indicator v₀)
            (t + (2 * ε) • axis 2)) y (axis i) = _
          rw [fderiv_comp_add_right]
          exact hFderiv
        · intro ψ hψ hψc hψs
          have hL : (∫ t in Q₁, fderiv ℝ ψ t (axis i) • Q₁.indicator v₀ t) =
              ∫ t in Q₁, fderiv ℝ ψ t (axis i) • v₀ t :=
            setIntegral_congr_fun hQ₁.measurableSet fun t ht => by simp [indicator_of_mem ht]
          have hR : (∫ t in Q₁, ψ t • Q₁.indicator v₁ t) =
              ∫ t in Q₁, ψ t • v₁ t :=
            setIntegral_congr_fun hQ₁.measurableSet fun t ht => by simp [indicator_of_mem ht]
          rw [hL, hR]
          exact hWeak1 ψ hψ hψc hψs
      have hCongr := classicalDerivWord_congr_open hO w hStepO z hz
      have hw' : w.length ≤ m_max - 1 := Nat.le_sub_of_add_le (by simpa [List.length_cons] using hw)
      let rep' : ∀ u : List (Fin 3), u.length ≤ m_max - 1 → Cartesian → ℝ := fun u hu =>
        rep (i :: u) (by simp only [List.length_cons]; exact Nat.add_le_of_le_sub (Nat.one_le_of_lt (Nat.lt_of_lt_of_le (Nat.zero_lt_succ _) hw)) hu)
      have hIH := upwardMollify_classicalDerivWord hQ₁ hO hε hSafe w (m_max - 1) hw' hv₁ rep'
        (fun u hu => hRepMem (i :: u) _) rfl
        (fun u hu => by
          dsimp only [rep']
          rw [← hRepEq (i :: u) _, coordinateDerivatives, LinearMap.comp_apply, hCd1])
        z hz
      exact hCongr.trans hIH

private theorem tendsto_upwardMollify_L2 {Q₀ Q₁ : Set Cartesian} (hQ₀ : IsOpen Q₀)
    (hQ₁ : IsOpen Q₁) (hSub : Q₀ ⊆ Q₁) {f : Cartesian → ℝ}
    (hf : MemLp f 2 (volume.restrict Q₁)) {ε : ℕ → ℝ} (hεPos : ∀ n, 0 < ε n)
    (hεLim : Tendsto ε atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm (fun z => upwardMollify Q₁ f (hεPos n) z - f z) 2 (volume.restrict Q₀))
      atTop (𝓝 0) := by
  let F : Cartesian → ℝ := Q₁.indicator f
  have hF : MemLp F 2 volume := (memLp_indicator_iff_restrict hQ₁.measurableSet).mpr hf
  have hEq (n : ℕ) : eLpNorm (fun z => upwardMollify Q₁ f (hεPos n) z - f z) 2 (volume.restrict Q₀) =
      eLpNorm (fun z => mollify volume (bumpKernel (hεPos n)) F (z + (2 * ε n) • axis 2) - F z)
        2 (volume.restrict Q₀) := by
    refine eLpNorm_congr_ae ?_
    refine (ae_restrict_iff' hQ₀.measurableSet).mpr (Eventually.of_forall fun z hz => ?_)
    simp only [F, upwardMollify, indicator_of_mem (hSub hz)]
  let g (n : ℕ) (z : Cartesian) : ℝ := mollify volume (bumpKernel (hεPos n)) F z - F z
  let A (n : ℕ) (z : Cartesian) : ℝ := g n (z + (2 * ε n) • axis 2)
  let B (n : ℕ) (z : Cartesian) : ℝ := F (z + (2 * ε n) • axis 2) - F z
  have hG (n : ℕ) : AEStronglyMeasurable (g n) volume :=
    (contDiff_mollify volume (bumpKernel_contDiff (hεPos n))
      (bumpKernel_hasCompactSupport (hεPos n)) (hF.locallyIntegrable (by norm_num))).continuous.aestronglyMeasurable.sub
      hF.aestronglyMeasurable
  have hALim : Tendsto (fun n => eLpNorm (A n) 2 volume) atTop (𝓝 0) := by
    have hANorm (n : ℕ) : eLpNorm (A n) 2 volume = eLpNorm (g n) 2 volume := by
      change eLpNorm (g n ∘ fun z => z + (2 * ε n) • axis 2) 2 volume = eLpNorm (g n) 2 volume
      exact eLpNorm_comp_measurePreserving (hG n) (measurePreserving_add_right volume ((2 * ε n) • axis 2))
    simp_rw [hANorm]
    exact Lemma03MollifierConvergence.tendsto_eLpNorm_mollify_sub volume
      (K := fun n => bumpKernel (hεPos n)) hF
      (fun n => (bumpKernel_contDiff (hεPos n)).continuous)
      (fun n => bumpKernel_hasCompactSupport (hεPos n))
      (fun n t => bumpKernel_nonneg (hεPos n) t)
      (fun n => bumpKernel_integral (hεPos n)) (by
        rw [tendsto_smallSets_iff]
        intro s hs
        obtain ⟨r, hrPos, hrSub⟩ := Metric.mem_nhds_iff.mp hs
        filter_upwards [(Metric.tendsto_nhds.mp hεLim) r hrPos] with n hn
        intro x hx
        refine hrSub ?_
        have hxT := bumpKernel_tsupport (hεPos n) (subset_tsupport _ hx)
        rw [mem_closedBall_zero_iff] at hxT
        rw [mem_ball_zero_iff]
        rw [Real.dist_eq, sub_zero, abs_of_pos (hεPos n)] at hn
        exact hxT.trans_lt hn)
  have hBLim : Tendsto (fun n => eLpNorm (B n) 2 volume) atTop (𝓝 0) := by
    have hShiftLim : Tendsto (fun n => (2 * ε n) • axis 2) atTop (𝓝 (0 : Cartesian)) := by
      have h0 : ((2 : ℝ) * (0 : ℝ)) • axis 2 = (0 : Cartesian) := by simp
      simpa only [h0] using
        (((tendsto_const_nhds (x := (2 : ℝ))).mul hεLim).smul (tendsto_const_nhds (x := axis 2)))
    exact (Lemma03Translation.tendsto_eLpNorm_translate_sub volume (by simp) hF).comp hShiftLim
  have hBound (n : ℕ) :
      eLpNorm (fun z => mollify volume (bumpKernel (hεPos n)) F (z + (2 * ε n) • axis 2) - F z)
        2 (volume.restrict Q₀) ≤ eLpNorm (A n) 2 volume + eLpNorm (B n) 2 volume := by
    have hSplit :
        (fun z => mollify volume (bumpKernel (hεPos n)) F (z + (2 * ε n) • axis 2) - F z) =
          fun z => A n z + B n z := by
      funext z; dsimp only [A, B, g]; ring
    rw [hSplit]
    have hMA : AEStronglyMeasurable (A n) (volume.restrict Q₀) :=
      ((hG n).comp_quasiMeasurePreserving
        (measurePreserving_add_right volume ((2 * ε n) • axis 2)).quasiMeasurePreserving).restrict
    have hMB : AEStronglyMeasurable (B n) (volume.restrict Q₀) :=
      ((hF.comp_measurePreserving
        (measurePreserving_add_right volume ((2 * ε n) • axis 2))).sub hF).aestronglyMeasurable.restrict
    refine (eLpNorm_add_le hMA hMB (by norm_num)).trans ?_
    exact add_le_add (eLpNorm_mono_measure _ Measure.restrict_le_self)
      (eLpNorm_mono_measure _ Measure.restrict_le_self)
  simp_rw [hEq]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa only [add_zero] using hALim.add hBLim)
    (Eventually.of_forall fun _ => bot_le)
    (Eventually.of_forall hBound)

private theorem classicalDerivWord_sub : ∀ (w : List (Fin 3)) {f g : Cartesian → ℝ},
    ContDiff ℝ ∞ f → ContDiff ℝ ∞ g → ∀ z,
      classicalDerivWord w (fun x => f x - g x) z =
        classicalDerivWord w f z - classicalDerivWord w g z
  | [], _, _, _, _, _ => rfl
  | i :: w, f, g, hf, hg, z => by
      have hCd : (coordinateDerivative i (fun x => f x - g x)) =
          fun x => coordinateDerivative i f x - coordinateDerivative i g x := by
        funext x
        have hSubFun : (fun y => f y - g y) = f - g := rfl
        change fderiv ℝ (fun y => f y - g y) x (axis i) =
          fderiv ℝ f x (axis i) - fderiv ℝ g x (axis i)
        rw [hSubFun, fderiv_sub (hf.differentiable (by simp) x) (hg.differentiable (by simp) x),
          sub_apply]
      change classicalDerivWord w (coordinateDerivative i (fun x => f x - g x)) z =
        classicalDerivWord w (coordinateDerivative i f) z -
          classicalDerivWord w (coordinateDerivative i g) z
      rw [hCd]
      exact classicalDerivWord_sub w (contDiff_coordDeriv i hf) (contDiff_coordDeriv i hg) z

private theorem classicalDerivWord_append : ∀ (u w : List (Fin 3)) (g : Cartesian → ℝ),
    classicalDerivWord (u ++ w) g = classicalDerivWord w (classicalDerivWord u g)
  | [], _, _ => rfl
  | i :: u, w, g => by
      simpa only [List.cons_append, classicalDerivWord] using
        classicalDerivWord_append u w (coordinateDerivative i g)

private def wordsOfLen : ℕ → List (List (Fin 3))
  | 0 => [[]]
  | q + 1 => (wordsOfLen q).flatMap fun w => [0 :: w, 1 :: w, 2 :: w]

private theorem mem_wordsOfLen : ∀ (q : ℕ) (w : List (Fin 3)),
    w.length = q → w ∈ wordsOfLen q
  | 0, [], _ => by simp [wordsOfLen]
  | 0, _ :: _, h => by simp at h
  | q + 1, [], h => by simp at h
  | q + 1, i :: w, h => by
      have hw : w.length = q := by
        simp only [List.length_cons, Nat.add_right_cancel_iff] at h
        exact h
      rw [wordsOfLen, List.mem_flatMap]
      refine ⟨w, mem_wordsOfLen q w hw, ?_⟩
      fin_cases i <;> simp

private theorem wordsOfLen_length : ∀ (q : ℕ) (u : List (Fin 3)),
    u ∈ wordsOfLen q → u.length = q
  | 0, u, hu => by simp [wordsOfLen] at hu; simp [hu]
  | q + 1, u, hu => by
      rw [wordsOfLen, List.mem_flatMap] at hu
      obtain ⟨u₀, hu₀, hIn₀⟩ := hu
      have hLen := wordsOfLen_length q u₀ hu₀
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hIn₀
      rcases hIn₀ with rfl | rfl | rfl <;> simp [hLen]

private theorem boxSet_add_shift_closedBall_subset {a₀ b₀ a₁ b₁ : Fin 3 → ℝ}
    (h0Lo : a₁ 0 < a₀ 0) (h0Hi : b₀ 0 < b₁ 0)
    (h1Lo : a₁ 1 < a₀ 1) (h1Hi : b₀ 1 < b₁ 1)
    (h2Lo : a₁ 2 ≤ a₀ 2) (h2Hi : b₀ 2 < b₁ 2)
    {ε : ℝ} (hεPos : 0 < ε)
    (hε0 : ε ≤ (min (a₀ 0 - a₁ 0) (b₁ 0 - b₀ 0)) / 2)
    (hε1 : ε ≤ (min (a₀ 1 - a₁ 1) (b₁ 1 - b₀ 1)) / 2)
    (hε2 : 3 * ε ≤ (b₁ 2 - b₀ 2) / 2) :
    ∀ z ∈ boxSet a₀ b₀, closedBall (z + (2 * ε) • axis 2) ε ⊆ boxSet a₁ b₁ := by
  intro z hz y hy
  rw [mem_closedBall] at hy
  have hCoord (i : Fin 3) : |y i - (z + (2 * ε) • axis 2) i| ≤ ε :=
    (PiLp.norm_apply_le (y - (z + (2 * ε) • axis 2)) i).trans hy
  have h0 : |y 0 - z 0| ≤ ε := by
    have := hCoord 0
    simpa [axis, PiLp.single_apply] using this
  have h1 : |y 1 - z 1| ≤ ε := by
    have := hCoord 1
    simpa [axis, PiLp.single_apply] using this
  have h2 : |y 2 - (z 2 + 2 * ε)| ≤ ε := by
    have := hCoord 2
    simpa [axis, PiLp.single_apply] using this
  obtain ⟨hLo0, hHi0⟩ := abs_sub_le_iff.mp h0
  obtain ⟨hLo1, hHi1⟩ := abs_sub_le_iff.mp h1
  obtain ⟨hLo2, hHi2⟩ := abs_sub_le_iff.mp h2
  have hD0Lo : 0 < a₀ 0 - a₁ 0 := sub_pos.mpr h0Lo
  have hD0Hi : 0 < b₁ 0 - b₀ 0 := sub_pos.mpr h0Hi
  have hD1Lo : 0 < a₀ 1 - a₁ 1 := sub_pos.mpr h1Lo
  have hD1Hi : 0 < b₁ 1 - b₀ 1 := sub_pos.mpr h1Hi
  have hD2Hi : 0 < b₁ 2 - b₀ 2 := sub_pos.mpr h2Hi
  have h0L' : ε < a₀ 0 - a₁ 0 :=
    hε0.trans_lt ((div_lt_self (lt_min hD0Lo hD0Hi) (by norm_num)).trans_le (min_le_left _ _))
  have h0H' : ε < b₁ 0 - b₀ 0 :=
    hε0.trans_lt ((div_lt_self (lt_min hD0Lo hD0Hi) (by norm_num)).trans_le (min_le_right _ _))
  have h1L' : ε < a₀ 1 - a₁ 1 :=
    hε1.trans_lt ((div_lt_self (lt_min hD1Lo hD1Hi) (by norm_num)).trans_le (min_le_left _ _))
  have h1H' : ε < b₁ 1 - b₀ 1 :=
    hε1.trans_lt ((div_lt_self (lt_min hD1Lo hD1Hi) (by norm_num)).trans_le (min_le_right _ _))
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · linarith [hz.1.1]
  · linarith [hz.1.2]
  · linarith [hz.2.1.1]
  · linarith [hz.2.1.2]
  · linarith [hz.2.2.1]
  · linarith [hz.2.2.2]

private theorem contDiffOn_of_mixedL2_box (m : ℕ) (a₀ b₀ a₁ b₁ : Fin 3 → ℝ)
    (hab₀ : ∀ i, a₀ i < b₀ i)
    (h0Lo : a₁ 0 < a₀ 0) (h0Hi : b₀ 0 < b₁ 0)
    (h1Lo : a₁ 1 < a₀ 1) (h1Hi : b₀ 1 < b₁ 1)
    (h2Lo : a₁ 2 ≤ a₀ 2) (h2Hi : b₀ 2 < b₁ 2)
    {v₀ : Cartesian → ℝ} (hv₀ : MemLp v₀ 2 (volume.restrict (boxSet a₁ b₁)))
    (rep : ∀ w : List (Fin 3), w.length ≤ m + 3 → Cartesian → ℝ)
    (hRepMem : ∀ w (hw : w.length ≤ m + 3), MemLp (rep w hw) 2 (volume.restrict (boxSet a₁ b₁)))
    (hRepNil : rep [] (Nat.zero_le (m + 3)) = v₀)
    (hRepEq : ∀ w (hw : w.length ≤ m + 3),
      coordinateDerivatives w (regular (W := ⟨boxSet a₁ b₁, isOpen_boxSet a₁ b₁⟩) v₀) =
        regular (W := ⟨boxSet a₁ b₁, isOpen_boxSet a₁ b₁⟩) (rep w hw)) :
    ∃ v_sm : Cartesian → ℝ,
      ContDiffOn ℝ m v_sm (closure (boxSet a₀ b₀)) ∧
      ∀ᵐ z ∂(volume.restrict (boxSet a₀ b₀)), v₀ z = v_sm z := by
  let Q₀ := boxSet a₀ b₀
  let Q₁ := boxSet a₁ b₁
  have hQ₀ : IsOpen Q₀ := isOpen_boxSet a₀ b₀
  have hQ₁ : IsOpen Q₁ := isOpen_boxSet a₁ b₁
  have hSub : Q₀ ⊆ Q₁ := by
    intro z hz
    exact ⟨⟨h0Lo.trans hz.1.1, hz.1.2.trans h0Hi⟩,
      ⟨h1Lo.trans hz.2.1.1, hz.2.1.2.trans h1Hi⟩,
      ⟨h2Lo.trans_lt hz.2.2.1, hz.2.2.2.trans h2Hi⟩⟩
  let δ₀ : ℝ :=
    min ((min (a₀ 0 - a₁ 0) (b₁ 0 - b₀ 0)) / 2)
      (min ((min (a₀ 1 - a₁ 1) (b₁ 1 - b₀ 1)) / 2) ((b₁ 2 - b₀ 2) / 6))
  have hδ₀Pos : 0 < δ₀ := by
    refine lt_min ?_ (lt_min ?_ ?_)
    · exact half_pos (lt_min (sub_pos.mpr h0Lo) (sub_pos.mpr h0Hi))
    · exact half_pos (lt_min (sub_pos.mpr h1Lo) (sub_pos.mpr h1Hi))
    · exact div_pos (sub_pos.mpr h2Hi) (by norm_num)
  let ε : ℕ → ℝ := fun n => δ₀ / ((n + 1 : ℕ) : ℝ)
  have hεPos (n : ℕ) : 0 < ε n := div_pos hδ₀Pos (by positivity)
  have hεLim : Tendsto ε atTop (𝓝 0) := by
    have hDen : Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ℝ)) atTop atTop :=
      (tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 1)
    exact tendsto_const_nhds.div_atTop hDen
  have hSafe (n : ℕ) : ∀ z ∈ Q₀, closedBall (z + (2 * ε n) • axis 2) (ε n) ⊆ Q₁ := by
    have hLe : ε n ≤ δ₀ := div_le_self hδ₀Pos.le (by simp)
    exact boxSet_add_shift_closedBall_subset h0Lo h0Hi h1Lo h1Hi h2Lo h2Hi (hεPos n)
      (hLe.trans (min_le_left _ _))
      (hLe.trans ((min_le_right _ _).trans (min_le_left _ _)))
      (by linarith [hLe.trans ((min_le_right _ _).trans (min_le_right _ _))])
  let v : ℕ → Cartesian → ℝ := fun n => upwardMollify Q₁ v₀ (hεPos n)
  have hvCD (n : ℕ) : ContDiff ℝ ∞ (v n) := upwardMollify_contDiff hQ₁ hv₀ (hεPos n)
  have hWordLim (w : List (Fin 3)) (hw : w.length ≤ m + 3) :
      Tendsto (fun n => (eLpNorm (fun z => upwardMollify Q₁ (rep w hw) (hεPos n) z - rep w hw z)
        2 (volume.restrict Q₀)).toReal) atTop (𝓝 0) := by
    have hL2 := tendsto_upwardMollify_L2 hQ₀ hQ₁ hSub (hRepMem w hw) hεPos hεLim
    have hL2' : Tendsto (ENNReal.toReal ∘
        fun n => eLpNorm (fun z => upwardMollify Q₁ (rep w hw) (hεPos n) z - rep w hw z)
          2 (volume.restrict Q₀)) atTop (𝓝 0) := by
      simpa only [ENNReal.toReal_zero] using (ENNReal.tendsto_toReal (by simp)).comp hL2
    exact hL2'
  have hCauchy : ∀ q ≤ m, UniformCauchyOn (fun n x => iteratedFDeriv ℝ q (v n) x)
      (closure (boxSet a₀ b₀)) := by
    intro q hq η hη
    let C0 : ℝ := (3 : ℝ) ^ q * boxSobolevConst a₀ b₀
    have hC0 : 0 ≤ C0 := mul_nonneg (pow_nonneg (by norm_num) _) (boxSobolevConst_nonneg a₀ b₀)
    let η' : ℝ := η / (16 * (C0 + 1))
    have hη' : 0 < η' := div_pos hη (by positivity)
    have hPair : ∀ (u w' : List (Fin 3)), (hu : u.length = q) → (hw' : w' ∈ wordSubsets3) →
        ∃ N : ℕ, ∀ n ≥ N,
          (eLpNorm (fun z => upwardMollify Q₁
            (rep (u ++ w') (by rw [List.length_append, hu]; linarith [wordSubsets3_length_le w' hw']))
            (hεPos n) z -
            rep (u ++ w') (by rw [List.length_append, hu]; linarith [wordSubsets3_length_le w' hw']) z)
            2 (volume.restrict Q₀)).toReal ≤ η' := by
      intro u w' hu hw'
      have hLen : (u ++ w').length ≤ m + 3 := by
        rw [List.length_append, hu]; linarith [wordSubsets3_length_le w' hw']
      obtain ⟨N, hN⟩ := eventually_atTop.mp ((Metric.tendsto_nhds.mp (hWordLim (u ++ w') hLen)) η' hη')
      refine ⟨N, fun n hn => ?_⟩
      have hDist := hN n hn
      rw [Real.dist_eq, sub_zero, abs_of_nonneg ENNReal.toReal_nonneg] at hDist
      exact hDist.le
    let pairs : List (List (Fin 3) × List (Fin 3)) :=
      (wordsOfLen q).flatMap fun u => wordSubsets3.map fun w' => (u, w')
    have hAllPairs : ∀ L : List (List (Fin 3) × List (Fin 3)),
        (∀ p ∈ L, p.1.length = q ∧ p.2 ∈ wordSubsets3) →
        ∃ N : ℕ, ∀ p ∈ L, ∀ (hp1 : p.1.length = q) (hp2 : p.2 ∈ wordSubsets3), ∀ n ≥ N,
          (eLpNorm (fun z => upwardMollify Q₁
            (rep (p.1 ++ p.2) (by rw [List.length_append, hp1]; linarith [wordSubsets3_length_le p.2 hp2]))
            (hεPos n) z -
            rep (p.1 ++ p.2) (by rw [List.length_append, hp1]; linarith [wordSubsets3_length_le p.2 hp2]) z)
            2 (volume.restrict Q₀)).toReal ≤ η' := by
      intro L
      induction L with
      | nil => intro _; exact ⟨0, fun _ hp => by simp at hp⟩
      | cons a L ih =>
          intro hMem
          obtain ⟨ha1, ha2⟩ := hMem a (by simp)
          obtain ⟨Na, hNa⟩ := hPair a.1 a.2 ha1 ha2
          obtain ⟨NL, hNL⟩ := ih fun p hp => hMem p (by simp [hp])
          refine ⟨max Na NL, fun p hp hp1 hp2 n hn => ?_⟩
          rcases List.mem_cons.mp hp with rfl | hpL
          · exact hNa n (le_trans (le_max_left _ _) hn)
          · exact hNL p hpL hp1 hp2 n (le_trans (le_max_right _ _) hn)
    have hPairsMem : ∀ p ∈ pairs, p.1.length = q ∧ p.2 ∈ wordSubsets3 := by
      intro p hp
      rw [List.mem_flatMap] at hp
      obtain ⟨u, hu, hIn⟩ := hp
      rw [List.mem_map] at hIn
      obtain ⟨w', hw', rfl⟩ := hIn
      exact ⟨wordsOfLen_length q u hu, hw'⟩
    obtain ⟨N, hN⟩ := hAllPairs pairs hPairsMem
    refine ⟨N, fun n hn k hk x hx => ?_⟩
    have hFderivSub : iteratedFDeriv ℝ q (v n) x - iteratedFDeriv ℝ q (v k) x =
        iteratedFDeriv ℝ q (fun z => v n z - v k z) x := by
      have hFun : (fun z => v n z - v k z) = v n - v k := rfl
      rw [hFun]
      have hvn : ContDiff ℝ q (v n) := (hvCD n).of_le (WithTop.coe_le_coe.mpr le_top)
      have hvk : ContDiff ℝ q (v k) := (hvCD k).of_le (WithTop.coe_le_coe.mpr le_top)
      exact congrFun (iteratedFDeriv_sub hvn hvk).symm x
    rw [hFderivSub]
    refine (norm_iteratedFDeriv_le_of_classical_bound q
      ((hvCD n).sub (hvCD k)) x
      (M := boxSobolevConst a₀ b₀ * (16 * η'))
      (mul_nonneg (boxSobolevConst_nonneg a₀ b₀) (mul_nonneg (by norm_num) hη'.le))
      fun u hu => ?_).trans ?_
    · have hLinU := box_Linfty_le_sum_L2 a₀ b₀ hab₀
        (contDiff_classicalDerivWord u ((hvCD n).sub (hvCD k))) hx
      refine hLinU.trans (mul_le_mul_of_nonneg_left ?_ (boxSobolevConst_nonneg a₀ b₀))
      have hTerm (w' : List (Fin 3)) (hw' : w' ∈ wordSubsets3) :
          (eLpNorm (classicalDerivWord w' (classicalDerivWord u (fun z => v n z - v k z)))
            2 (volume.restrict Q₀)).toReal ≤ 2 * η' := by
        let w := u ++ w'
        have hwLen : w.length ≤ m + 3 := by
          rw [List.length_append, hu]; linarith [wordSubsets3_length_le w' hw']
        let R := rep w hwLen
        have hEqAE : ∀ z ∈ Q₀,
            classicalDerivWord w' (classicalDerivWord u (fun z => v n z - v k z)) z =
              (upwardMollify Q₁ R (hεPos n) z - R z) -
                (upwardMollify Q₁ R (hεPos k) z - R z) := by
          intro z hz
          have h1 : classicalDerivWord w' (classicalDerivWord u (fun z => v n z - v k z)) z =
              classicalDerivWord w (v n) z - classicalDerivWord w (v k) z := by
            rw [← classicalDerivWord_append]
            exact classicalDerivWord_sub w (hvCD n) (hvCD k) z
          have hnMol := upwardMollify_classicalDerivWord hQ₁ hQ₀ (hεPos n) (hSafe n)
            w (m + 3) hwLen hv₀ rep hRepMem hRepNil hRepEq z hz
          have hkMol := upwardMollify_classicalDerivWord hQ₁ hQ₀ (hεPos k) (hSafe k)
            w (m + 3) hwLen hv₀ rep hRepMem hRepNil hRepEq z hz
          rw [h1, hnMol, hkMol]
          ring
        have hCongr :
            eLpNorm (classicalDerivWord w' (classicalDerivWord u (fun z => v n z - v k z)))
              2 (volume.restrict Q₀) =
            eLpNorm (fun z => (upwardMollify Q₁ R (hεPos n) z - R z) -
              (upwardMollify Q₁ R (hεPos k) z - R z)) 2 (volume.restrict Q₀) := by
          refine eLpNorm_congr_ae ?_
          exact (ae_restrict_iff' hQ₀.measurableSet).mpr (Eventually.of_forall hEqAE)
        rw [hCongr]
        have hMemMol (j : ℕ) : MemLp (upwardMollify Q₁ R (hεPos j)) 2 (volume.restrict Q₀) := by
          let : IsFiniteMeasure (volume.restrict Q₀) :=
            isFiniteMeasure_restrict.mpr (isBounded_boxSet a₀ b₀).measure_lt_top.ne
          have hCj := (upwardMollify_contDiff hQ₁ (hRepMem w hwLen) (hεPos j)).continuous
          obtain ⟨C, hC⟩ := (isBounded_boxSet a₀ b₀).isCompact_closure.bddAbove_image hCj.norm.continuousOn
          exact (memLp_top_of_bound hCj.aestronglyMeasurable C
            ((ae_restrict_mem hQ₀.measurableSet).mono fun z hz =>
              hC (mem_image_of_mem _ (subset_closure hz)))).mono_exponent le_top
        have hMemR : MemLp R 2 (volume.restrict Q₀) :=
          (hRepMem w hwLen).mono_measure (Measure.restrict_mono hSub le_rfl)
        have hMn : MemLp (fun z => upwardMollify Q₁ R (hεPos n) z - R z) 2 (volume.restrict Q₀) :=
          (hMemMol n).sub hMemR
        have hMk : MemLp (fun z => upwardMollify Q₁ R (hεPos k) z - R z) 2 (volume.restrict Q₀) :=
          (hMemMol k).sub hMemR
        have hSubEq :
            (fun z => (upwardMollify Q₁ R (hεPos n) z - R z) - (upwardMollify Q₁ R (hεPos k) z - R z)) =
              (fun z => upwardMollify Q₁ R (hεPos n) z - R z) -
                (fun z => upwardMollify Q₁ R (hεPos k) z - R z) := rfl
        have hSubE := eLpNorm_sub_le (p := (2 : ℝ≥0∞)) hMn.aestronglyMeasurable
          hMk.aestronglyMeasurable (by norm_num)
        rw [← hSubEq] at hSubE
        have hTopN : eLpNorm (fun z => upwardMollify Q₁ R (hεPos n) z - R z) 2 (volume.restrict Q₀) ≠ ⊤ :=
          hMn.eLpNorm_lt_top.ne
        have hTopK : eLpNorm (fun z => upwardMollify Q₁ R (hεPos k) z - R z) 2 (volume.restrict Q₀) ≠ ⊤ :=
          hMk.eLpNorm_lt_top.ne
        have hToReal : (eLpNorm (fun z => (upwardMollify Q₁ R (hεPos n) z - R z) -
              (upwardMollify Q₁ R (hεPos k) z - R z)) 2 (volume.restrict Q₀)).toReal ≤
            (eLpNorm (fun z => upwardMollify Q₁ R (hεPos n) z - R z) 2 (volume.restrict Q₀)).toReal +
            (eLpNorm (fun z => upwardMollify Q₁ R (hεPos k) z - R z) 2 (volume.restrict Q₀)).toReal := by
          simpa only [ENNReal.toReal_add hTopN hTopK] using
            ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hTopN, hTopK⟩) hSubE
        have hpMem : (u, w') ∈ pairs := by
          rw [List.mem_flatMap]
          refine ⟨u, mem_wordsOfLen q u hu, List.mem_map.mpr ⟨w', hw', rfl⟩⟩
        have hnLe := hN (u, w') hpMem hu hw' n hn
        have hkLe := hN (u, w') hpMem hu hw' k hk
        linarith
      have hSumLe : (wordSubsets3.map fun w' =>
          (eLpNorm (classicalDerivWord w' (classicalDerivWord u (fun z => v n z - v k z)))
            2 (volume.restrict Q₀)).toReal).sum ≤ 16 * η' := by
        have hLen : (wordSubsets3.map fun _ => 2 * η').sum = 16 * η' := by
          simp [wordSubsets3]; ring
        rw [← hLen]
        refine List.sum_le_sum fun w' hw' => ?_
        exact hTerm w' hw'
      exact hSumLe
    · rw [← mul_assoc]
      change C0 * (16 * η') ≤ η
      have hPosD : (0 : ℝ) < 16 * (C0 + 1) := by positivity
      calc
        C0 * (16 * (η / (16 * (C0 + 1)))) = (C0 / (C0 + 1)) * η := by
          field_simp [hPosD.ne']
        _ ≤ 1 * η := mul_le_mul_of_nonneg_right ((div_le_one (by linarith)).mpr (by linarith)) hη.le
        _ = η := one_mul η
  obtain ⟨v_sm, hv_sm_cd, hv_unif⟩ :=
    contDiffOn_of_uniformCauchy_iteratedFDeriv (convex_boxSet a₀ b₀).closure m hvCD hCauchy
  refine ⟨v_sm, hv_sm_cd, ?_⟩
  have hv₀Q₀ : MemLp v₀ 2 (volume.restrict Q₀) := hv₀.mono_measure (Measure.restrict_mono hSub le_rfl)
  have hvSmQ₀ : MemLp v_sm 2 (volume.restrict Q₀) := by
    let : IsFiniteMeasure (volume.restrict Q₀) :=
      isFiniteMeasure_restrict.mpr (isBounded_boxSet a₀ b₀).measure_lt_top.ne
    obtain ⟨C, hC⟩ := (isBounded_boxSet a₀ b₀).isCompact_closure.bddAbove_image
      hv_sm_cd.continuousOn.norm
    exact (memLp_top_of_bound (hv_sm_cd.continuousOn.mono subset_closure |>.aestronglyMeasurable hQ₀.measurableSet) C
      ((ae_restrict_mem hQ₀.measurableSet).mono fun z hz =>
        hC (mem_image_of_mem _ (subset_closure hz)))).mono_exponent le_top
  have hDiffLim1 : Tendsto (fun n => eLpNorm (fun z => v n z - v₀ z) 2 (volume.restrict Q₀))
      atTop (𝓝 0) := tendsto_upwardMollify_L2 hQ₀ hQ₁ hSub hv₀ hεPos hεLim
  have hDiffLim2 : Tendsto (fun n => eLpNorm (fun z => v n z - v_sm z) 2 (volume.restrict Q₀))
      atTop (𝓝 0) := by
    let : IsFiniteMeasure (volume.restrict Q₀) :=
      isFiniteMeasure_restrict.mpr (isBounded_boxSet a₀ b₀).measure_lt_top.ne
    rw [ENNReal.tendsto_nhds_zero]
    intro δ hδ
    let MVol := (volume Q₀) ^ (1 / 2 : ℝ)
    have hVolTop : volume Q₀ ≠ ⊤ := (isBounded_boxSet a₀ b₀).measure_lt_top.ne
    have hMVolTop : MVol ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by norm_num) hVolTop
    obtain ⟨εr, hεrPos, hεrMul⟩ : ∃ εr : ℝ, 0 < εr ∧ ENNReal.ofReal εr * MVol ≤ δ := by
      rcases eq_or_ne MVol 0 with hM0 | hM0
      · exact ⟨1, one_pos, by rw [hM0, mul_zero]; exact bot_le⟩
      · let δ₁ : ℝ≥0∞ := min δ 1
        have hδ₁Pos : 0 < δ₁ := lt_min hδ one_pos
        have hδ₁Top : δ₁ ≠ ⊤ := (min_le_right δ 1 |>.trans_lt (by norm_num)).ne
        have hδ₁Real : 0 < δ₁.toReal := ENNReal.toReal_pos hδ₁Pos.ne' hδ₁Top
        have hMReal : 0 < MVol.toReal := ENNReal.toReal_pos hM0 hMVolTop
        refine ⟨δ₁.toReal / (2 * MVol.toReal), by positivity, ?_⟩
        calc
          ENNReal.ofReal (δ₁.toReal / (2 * MVol.toReal)) * MVol
              = ENNReal.ofReal (δ₁.toReal / (2 * MVol.toReal)) * ENNReal.ofReal MVol.toReal := by
                rw [ENNReal.ofReal_toReal hMVolTop]
          _ = ENNReal.ofReal ((δ₁.toReal / (2 * MVol.toReal)) * MVol.toReal) :=
                (ENNReal.ofReal_mul (by positivity)).symm
          _ = ENNReal.ofReal (δ₁.toReal / 2) := by
                have hEqR : (δ₁.toReal / (2 * MVol.toReal)) * MVol.toReal = δ₁.toReal / 2 := by
                  field_simp [hMReal.ne']
                rw [hEqR]
          _ ≤ ENNReal.ofReal δ₁.toReal := ENNReal.ofReal_le_ofReal (half_le_self hδ₁Real.le)
          _ = δ₁ := ENNReal.ofReal_toReal hδ₁Top
          _ ≤ δ := min_le_left δ 1
    obtain ⟨N, hN⟩ := eventually_atTop.mp
      ((Metric.tendstoUniformlyOn_iff.mp hv_unif) εr hεrPos)
    refine eventually_atTop.mpr ⟨N, fun n hn => ?_⟩
    have hAE : ∀ᵐ z ∂(volume.restrict Q₀), ‖v n z - v_sm z‖ ≤ εr := by
      refine (ae_restrict_mem hQ₀.measurableSet).mono fun z hz => ?_
      have hD := hN n hn z (subset_closure hz)
      rw [dist_comm, Real.dist_eq] at hD
      exact hD.le
    have hLe := eLpNorm_le_of_ae_bound (p := (2 : ℝ≥0∞)) hAE
    have hLe' : eLpNorm (fun z => v n z - v_sm z) 2 (volume.restrict Q₀) ≤
        ENNReal.ofReal εr * MVol := by
      simpa only [MVol, Measure.restrict_apply_univ, ENNReal.toReal_ofNat, one_div, mul_comm] using hLe
    exact hLe'.trans hεrMul
  have hZero : eLpNorm (fun z => v₀ z - v_sm z) 2 (volume.restrict Q₀) = 0 := by
    refine le_antisymm ?_ bot_le
    have hLe (n : ℕ) : eLpNorm (fun z => v₀ z - v_sm z) 2 (volume.restrict Q₀) ≤
        eLpNorm (fun z => v₀ z - v n z) 2 (volume.restrict Q₀) +
          eLpNorm (fun z => v n z - v_sm z) 2 (volume.restrict Q₀) := by
      have hSplit : (fun z => v₀ z - v_sm z) = fun z => (v₀ z - v n z) + (v n z - v_sm z) := by
        funext z; ring
      rw [hSplit]
      have hM1 : MemLp (fun z => v₀ z - v n z) 2 (volume.restrict Q₀) := by
        let : IsFiniteMeasure (volume.restrict Q₀) :=
          isFiniteMeasure_restrict.mpr (isBounded_boxSet a₀ b₀).measure_lt_top.ne
        have hCn := (hvCD n).continuous
        obtain ⟨C, hC⟩ := (isBounded_boxSet a₀ b₀).isCompact_closure.bddAbove_image hCn.norm.continuousOn
        have hVn : MemLp (v n) 2 (volume.restrict Q₀) :=
          (memLp_top_of_bound hCn.aestronglyMeasurable C
            ((ae_restrict_mem hQ₀.measurableSet).mono fun z hz =>
              hC (mem_image_of_mem _ (subset_closure hz)))).mono_exponent le_top
        exact hv₀Q₀.sub hVn
      have hM2 : MemLp (fun z => v n z - v_sm z) 2 (volume.restrict Q₀) := by
        let : IsFiniteMeasure (volume.restrict Q₀) :=
          isFiniteMeasure_restrict.mpr (isBounded_boxSet a₀ b₀).measure_lt_top.ne
        have hCn := (hvCD n).continuous
        obtain ⟨C, hC⟩ := (isBounded_boxSet a₀ b₀).isCompact_closure.bddAbove_image hCn.norm.continuousOn
        have hVn : MemLp (v n) 2 (volume.restrict Q₀) :=
          (memLp_top_of_bound hCn.aestronglyMeasurable C
            ((ae_restrict_mem hQ₀.measurableSet).mono fun z hz =>
              hC (mem_image_of_mem _ (subset_closure hz)))).mono_exponent le_top
        exact hVn.sub hvSmQ₀
      exact eLpNorm_add_le hM1.aestronglyMeasurable hM2.aestronglyMeasurable (by norm_num)
    have hL1' : Tendsto (fun n => eLpNorm (fun z => v₀ z - v n z) 2 (volume.restrict Q₀))
        atTop (𝓝 0) := by
      have hCongr (n : ℕ) : eLpNorm (fun z => v₀ z - v n z) 2 (volume.restrict Q₀) =
          eLpNorm (fun z => v n z - v₀ z) 2 (volume.restrict Q₀) := by
        have hEqNeg : (fun z => v₀ z - v n z) = -(fun z => v n z - v₀ z) := by
          funext z; simp [neg_sub]
        rw [hEqNeg, eLpNorm_neg]
      simp_rw [hCongr]
      exact hDiffLim1
    refine ge_of_tendsto (by simpa only [add_zero] using hL1'.add hDiffLim2) ?_
    exact Eventually.of_forall hLe
  have hAE0 := (eLpNorm_eq_zero_iff (hv₀Q₀.sub hvSmQ₀).aestronglyMeasurable (by norm_num)).mp hZero
  exact hAE0.mono fun z hz => sub_eq_zero.mp hz

end BoxSobolevEmbedding

end

/-!
## Section 3: Rigid Chart Normalization, Wall FTC Absorption, Tangential Diffeomorphism,
and Cutoff Weak Extension
-/

section Section3

open Filter MeasureTheory Set Metric TopologicalSpace
open scoped ContDiff ENNReal NNReal InnerProductSpace

noncomputable section

private abbrev Tensor := Cartesian →L[ℝ] Cartesian

private theorem horizontal_statement_eq (y : Cartesian) :
    Lemma05Statement.horizontal y = Lemma05NormalShear.horizontal y := by
  ext i
  fin_cases i <;> rfl

private theorem norm_horizontal_le (y : Cartesian) :
    ‖Lemma05NormalShear.horizontal y‖ ≤ ‖y‖ := by
  rw [PiLp.norm_eq_of_L2, PiLp.norm_eq_of_L2]
  refine Real.sqrt_le_sqrt ?_
  simp only [Real.norm_eq_abs, sq_abs, Fin.sum_univ_two, Fin.sum_univ_three]
  have h0 : Lemma05NormalShear.horizontal y 0 = y 0 := rfl
  have h1 : Lemma05NormalShear.horizontal y 1 = y 1 := rfl
  rw [h0, h1]
  linarith only [sq_nonneg (y 2)]

private theorem contDiff_cutoff_smul {G F : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {U : Set G} (hU : IsOpen U) {g : G → F}
    (hg : ContDiffOn ℝ ∞ g U) {χ : G → ℝ} (hχ : ContDiff ℝ ∞ χ) (hSub : tsupport χ ⊆ U) :
    ContDiff ℝ ∞ (fun x => χ x • g x) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x ∈ U
  · exact hχ.contDiffAt.smul (hg.contDiffAt (hU.mem_nhds hx))
  · have hNot : x ∉ tsupport χ := fun hmem => hx (hSub hmem)
    have hZero : χ =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp hNot
    refine (contDiffAt_const (c := (0 : F))).congr_of_eventuallyEq ?_
    exact hZero.mono fun y hy => by simp [hy]

private theorem tsupport_comp_homeo {G F E : Type*} [TopologicalSpace G]
    [TopologicalSpace F] [Zero E] (e : G ≃ₜ F) (φ : F → E) :
    tsupport (φ ∘ e) = e ⁻¹' tsupport φ := by
  simp only [tsupport, Function.support_comp_eq_preimage, e.preimage_closure]

private theorem hasCompactSupport_comp_homeo {G F E : Type*} [TopologicalSpace G]
    [TopologicalSpace F] [Zero E] (e : G ≃ₜ F) {φ : F → E} (hφ : HasCompactSupport φ) :
    HasCompactSupport (φ ∘ e) := by
  change IsCompact (tsupport (φ ∘ e))
  rw [tsupport_comp_homeo e φ]
  exact e.isCompact_preimage.mpr hφ

private theorem hasFDerivAt_comp_affineIsometry {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (c : Cartesian) (e : Cartesian ≃ₗᵢ[ℝ] Cartesian) {φ : Cartesian → F}
    {x : Cartesian} (hφ : DifferentiableAt ℝ φ (e (x - c))) :
    HasFDerivAt (fun y => φ (e (y - c)))
      ((fderiv ℝ φ (e (x - c))).comp (e : Cartesian →L[ℝ] Cartesian)) x := by
  let eL : Cartesian →L[ℝ] Cartesian := e.toContinuousLinearEquiv.toContinuousLinearMap
  have hAffEq : (fun y : Cartesian => e (y - c)) = fun y => eL y - e c := by
    ext y i
    simp [eL]
  have hAff : HasFDerivAt (fun y : Cartesian => e (y - c)) eL x := by
    rw [hAffEq]
    exact eL.hasFDerivAt.sub_const (e c)
  exact hφ.hasFDerivAt.comp x hAff

namespace RigidNormalization

open AppC.Lemma02Stress Lemma03LocalMollify Lemma05NormalShear

def chartToPhys (c : Cartesian) (e : Cartesian ≃ₗᵢ[ℝ] Cartesian) (y : Cartesian) : Cartesian :=
  c + e.symm y

def physToChart (c : Cartesian) (e : Cartesian ≃ₗᵢ[ℝ] Cartesian) (x : Cartesian) : Cartesian :=
  e (x - c)

@[simp] theorem physToChart_chartToPhys (c : Cartesian) (e : Cartesian ≃ₗᵢ[ℝ] Cartesian)
    (y : Cartesian) : physToChart c e (chartToPhys c e y) = y := by
  simp [physToChart, chartToPhys]

@[simp] theorem chartToPhys_physToChart (c : Cartesian) (e : Cartesian ≃ₗᵢ[ℝ] Cartesian)
    (x : Cartesian) : chartToPhys c e (physToChart c e x) = x := by
  simp [physToChart, chartToPhys]

def chartToPhysHomeo (c : Cartesian) (e : Cartesian ≃ₗᵢ[ℝ] Cartesian) : Cartesian ≃ₜ Cartesian where
  toFun := chartToPhys c e
  invFun := physToChart c e
  left_inv := physToChart_chartToPhys c e
  right_inv := chartToPhys_physToChart c e
  continuous_toFun := continuous_const.add e.symm.continuous
  continuous_invFun := e.continuous.comp (continuous_id.sub continuous_const)

theorem measurePreserving_chartToPhys (c : Cartesian) (e : Cartesian ≃ₗᵢ[ℝ] Cartesian) :
    MeasurePreserving (chartToPhys c e) volume volume :=
  (measurePreserving_add_left volume c).comp e.symm.measurePreserving

theorem contDiff_chartToPhys (c : Cartesian) (e : Cartesian ≃ₗᵢ[ℝ] Cartesian) :
    ContDiff ℝ ∞ (chartToPhys c e) :=
  contDiff_const.add e.symm.toContinuousLinearEquiv.toContinuousLinearMap.contDiff

theorem contDiff_physToChart (c : Cartesian) (e : Cartesian ≃ₗᵢ[ℝ] Cartesian) :
    ContDiff ℝ ∞ (physToChart c e) :=
  e.toContinuousLinearEquiv.toContinuousLinearMap.contDiff.comp (contDiff_id.sub contDiff_const)

def conjCLM (e : Cartesian ≃ₗᵢ[ℝ] Cartesian) (A : Tensor) : Tensor :=
  (e : Cartesian →L[ℝ] Cartesian).comp (A.comp (e.symm : Cartesian →L[ℝ] Cartesian))

@[simp] theorem conjCLM_apply (e : Cartesian ≃ₗᵢ[ℝ] Cartesian) (A : Tensor) (v : Cartesian) :
    conjCLM e A v = e (A (e.symm v)) := rfl

theorem conjCLM_add (e : Cartesian ≃ₗᵢ[ℝ] Cartesian) (A B : Tensor) :
    conjCLM e (A + B) = conjCLM e A + conjCLM e B := by
  ext v; simp [conjCLM]

theorem conjCLM_smul (e : Cartesian ≃ₗᵢ[ℝ] Cartesian) (r : ℝ) (A : Tensor) :
    conjCLM e (r • A) = r • conjCLM e A := by
  ext v; simp [conjCLM]

@[simp] theorem conjCLM_id (e : Cartesian ≃ₗᵢ[ℝ] Cartesian) :
    conjCLM e (ContinuousLinearMap.id ℝ Cartesian) = ContinuousLinearMap.id ℝ Cartesian := by
  ext v; simp [conjCLM]

theorem conjCLM_adjoint (e : Cartesian ≃ₗᵢ[ℝ] Cartesian) (A : Tensor) :
    ContinuousLinearMap.adjoint (conjCLM e A) = conjCLM e (ContinuousLinearMap.adjoint A) := by
  refine ContinuousLinearMap.ext fun y => ext_inner_left ℝ fun x => ?_
  have hL : ⟪conjCLM e A x, y⟫_ℝ = ⟪A (e.symm x), e.symm y⟫_ℝ := by
    simpa only [conjCLM_apply, e.apply_symm_apply] using e.inner_map_map (A (e.symm x)) (e.symm y)
  have hR : ⟪x, conjCLM e (ContinuousLinearMap.adjoint A) y⟫_ℝ =
      ⟪e.symm x, ContinuousLinearMap.adjoint A (e.symm y)⟫_ℝ := by
    simpa only [conjCLM_apply, e.apply_symm_apply] using
      e.inner_map_map (e.symm x) (ContinuousLinearMap.adjoint A (e.symm y))
  rw [ContinuousLinearMap.adjoint_inner_right, hL, hR, ContinuousLinearMap.adjoint_inner_right]

theorem strain_conj (e : Cartesian ≃ₗᵢ[ℝ] Cartesian) (A : Tensor) :
    strain (conjCLM e A) = conjCLM e (strain A) := by
  simp only [strain, conjCLM_adjoint, conjCLM_add, conjCLM_smul]

theorem stress_conj (e : Cartesian ≃ₗᵢ[ℝ] Cartesian) (η p : ℝ) (A : Tensor) :
    stress η p (conjCLM e A) = conjCLM e (stress η p A) := by
  simp only [stress, strain_conj, conjCLM_add, conjCLM_smul, conjCLM_id]

private theorem cartesian_basis_expand (v : Cartesian) :
    v = ∑ j : Fin 3, ⟪v, EuclideanSpace.single j (1 : ℝ)⟫_ℝ • EuclideanSpace.single j (1 : ℝ) := by
  ext k
  simp [EuclideanSpace.inner_single_right, PiLp.single_apply, Fin.sum_univ_three]
  fin_cases k <;> simp

private theorem inner_isometry_basis_sum (e : Cartesian ≃ₗᵢ[ℝ] Cartesian) (z w : Cartesian) :
    (∑ i : Fin 3, ⟪e.symm (EuclideanSpace.single i 1), z⟫_ℝ *
        ⟪e.symm (EuclideanSpace.single i 1), w⟫_ℝ) = ⟪z, w⟫_ℝ := by
  have hTerm (i : Fin 3) (v : Cartesian) :
      ⟪e.symm (EuclideanSpace.single i (1 : ℝ)), v⟫_ℝ = (e v) i := by
    have h1 : ⟪e.symm (EuclideanSpace.single i (1 : ℝ)), v⟫_ℝ =
        ⟪EuclideanSpace.single i (1 : ℝ), e v⟫_ℝ :=
      (e.inner_map_map (e.symm (EuclideanSpace.single i 1)) v).symm.trans (by simp)
    rw [h1, EuclideanSpace.inner_single_left]
    simp
  simp_rw [hTerm]
  rw [← e.inner_map_map z w, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Real.inner_apply, mul_comm]

theorem frobeniusPairing_conj (e : Cartesian ≃ₗᵢ[ℝ] Cartesian) (S B : Tensor) :
    frobeniusPairing (conjCLM e S) (conjCLM e B) = frobeniusPairing S B := by
  have hEq (D E : Tensor) :
      frobeniusPairing D E =
        ∑ i : Fin 3, ⟪D (EuclideanSpace.single i 1), E (EuclideanSpace.single i 1)⟫_ℝ := rfl
  rw [hEq, hEq]
  let u := fun i : Fin 3 => e.symm (EuclideanSpace.single i (1 : ℝ))
  have hStep (i : Fin 3) :
      ⟪conjCLM e S (EuclideanSpace.single i 1), conjCLM e B (EuclideanSpace.single i 1)⟫_ℝ =
        ⟪S (u i), B (u i)⟫_ℝ := e.inner_map_map (S (u i)) (B (u i))
  simp_rw [hStep]
  have hExpand (i : Fin 3) :
      ⟪S (u i), B (u i)⟫_ℝ =
        ∑ j : Fin 3, ∑ k : Fin 3,
          (⟪u i, EuclideanSpace.single j 1⟫_ℝ * ⟪u i, EuclideanSpace.single k 1⟫_ℝ) *
            ⟪S (EuclideanSpace.single j 1), B (EuclideanSpace.single k 1)⟫_ℝ := by
    nth_rw 1 [cartesian_basis_expand (u i)]
    rw [map_sum, sum_inner]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, inner_smul_left]
    nth_rw 2 [cartesian_basis_expand (u i)]
    rw [map_sum, inner_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_smul, real_inner_smul_right]
    simp only [starRingEnd_apply, star_trivial]
    ring
  simp_rw [hExpand]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm]
  have hInner (k : Fin 3) :
      (∑ i : Fin 3,
          ⟪u i, EuclideanSpace.single j 1⟫_ℝ * ⟪u i, EuclideanSpace.single k 1⟫_ℝ *
            ⟪S (EuclideanSpace.single j 1), B (EuclideanSpace.single k 1)⟫_ℝ) =
        ⟪EuclideanSpace.single j (1 : ℝ), EuclideanSpace.single k 1⟫_ℝ *
          ⟪S (EuclideanSpace.single j 1), B (EuclideanSpace.single k 1)⟫_ℝ := by
    rw [← Finset.sum_mul, inner_isometry_basis_sum e]
  simp_rw [hInner, EuclideanSpace.inner_single_left]
  rw [Finset.sum_eq_single j]
  · simp
  · intro k _ hkj
    simp [Ne.symm hkj]
  · simp

theorem frobeniusPairing_id_left (A : Tensor) :
    frobeniusPairing (ContinuousLinearMap.id ℝ Cartesian) A = divergenceOf A := by
  have h := stress_pairing (1 : ℝ) (0 : Tensor) A
  have hS : stress 1 1 (0 : Tensor) = -(ContinuousLinearMap.id ℝ Cartesian) := by
    ext v; simp [stress, strain]
  have hNeg : frobeniusPairing (-(ContinuousLinearMap.id ℝ Cartesian)) A =
      -(frobeniusPairing (ContinuousLinearMap.id ℝ Cartesian) A) := by
    have hEq : frobeniusPairing (-(ContinuousLinearMap.id ℝ Cartesian)) A =
        ∑ j : Fin 3, ⟪-(EuclideanSpace.single j (1 : ℝ)), A (EuclideanSpace.single j 1)⟫_ℝ := rfl
    have hEq2 : frobeniusPairing (ContinuousLinearMap.id ℝ Cartesian) A =
        ∑ j : Fin 3, ⟪EuclideanSpace.single j (1 : ℝ), A (EuclideanSpace.single j 1)⟫_ℝ := rfl
    rw [hEq, hEq2, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => inner_neg_left _ _
  have hZ : strain (0 : Tensor) = 0 := by ext v; simp [strain]
  have hZ2 : frobeniusPairing (0 : Tensor) A = 0 := by
    have hEq : frobeniusPairing (0 : Tensor) A =
        ∑ j : Fin 3, ⟪(0 : Cartesian), A (EuclideanSpace.single j 1)⟫_ℝ := rfl
    rw [hEq]
    simp
  rw [hS, hNeg, hZ, hZ2, mul_zero, zero_sub, one_mul] at h
  exact neg_inj.mp h

theorem frobeniusPairing_add_left (S T A : Tensor) :
    frobeniusPairing (S + T) A = frobeniusPairing S A + frobeniusPairing T A := by
  simp only [frobeniusPairing, add_apply, inner_add_left, Finset.sum_add_distrib]

theorem frobeniusPairing_sub_left (S T A : Tensor) :
    frobeniusPairing (S - T) A = frobeniusPairing S A - frobeniusPairing T A := by
  simp only [frobeniusPairing, sub_apply, inner_sub_left, Finset.sum_sub_distrib]

theorem frobeniusPairing_smul_left (c : ℝ) (S A : Tensor) :
    frobeniusPairing (c • S) A = c * frobeniusPairing S A := by
  simp only [frobeniusPairing, smul_apply, real_inner_smul_left, Finset.mul_sum]

theorem frobeniusPairing_add_right (S A B : Tensor) :
    frobeniusPairing S (A + B) = frobeniusPairing S A + frobeniusPairing S B := by
  simp only [frobeniusPairing, add_apply, inner_add_right, Finset.sum_add_distrib]

theorem frobeniusPairing_smul_right (c : ℝ) (S A : Tensor) :
    frobeniusPairing S (c • A) = c * frobeniusPairing S A := by
  simp only [frobeniusPairing, smul_apply, real_inner_smul_right, Finset.mul_sum]

theorem frobeniusPairing_stress (η p : ℝ) (A B : Tensor) :
    frobeniusPairing (stress η p A) B =
      2 * η * frobeniusPairing (strain A) B - p * divergenceOf B := by
  rw [stress, frobeniusPairing_add_left, frobeniusPairing_smul_left, frobeniusPairing_smul_left,
    frobeniusPairing_id_left]
  ring

theorem abs_frobeniusPairing_le (S A : Tensor) :
    |frobeniusPairing S A| ≤ 3 * ‖S‖ * ‖A‖ := by
  have hEq : frobeniusPairing S A =
      ∑ j : Fin 3, ⟪S (EuclideanSpace.single j 1), A (EuclideanSpace.single j 1)⟫_ℝ := rfl
  rw [hEq]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hTerm (j : Fin 3) :
      |⟪S (EuclideanSpace.single j 1), A (EuclideanSpace.single j 1)⟫_ℝ| ≤ ‖S‖ * ‖A‖ := by
    have hUnit : ‖(EuclideanSpace.single j (1 : ℝ) : Cartesian)‖ = 1 := by
      simp [PiLp.norm_single]
    calc
      |⟪S (EuclideanSpace.single j 1), A (EuclideanSpace.single j 1)⟫_ℝ| ≤
          ‖S (EuclideanSpace.single j 1)‖ * ‖A (EuclideanSpace.single j 1)‖ := abs_real_inner_le_norm _ _
      _ ≤ (‖S‖ * 1) * (‖A‖ * 1) := by
          gcongr
          · exact (S.le_opNorm _).trans_eq (by rw [hUnit])
          · exact (A.le_opNorm _).trans_eq (by rw [hUnit])
      _ = ‖S‖ * ‖A‖ := by ring
  calc
    (∑ j : Fin 3, |⟪S (EuclideanSpace.single j 1), A (EuclideanSpace.single j 1)⟫_ℝ|) ≤
        ∑ _j : Fin 3, ‖S‖ * ‖A‖ := Finset.sum_le_sum fun j _ => hTerm j
    _ = 3 * ‖S‖ * ‖A‖ := by simp [mul_assoc]

theorem frobeniusPairing_smulRight_proj_two (v : Cartesian) (B : Tensor) :
    frobeniusPairing ((EuclideanSpace.proj (2 : Fin 3)).smulRight v) B =
      ⟪v, B (EuclideanSpace.single 2 1)⟫_ℝ := by
  have hEq : frobeniusPairing ((EuclideanSpace.proj (2 : Fin 3)).smulRight v) B =
      ∑ j : Fin 3, ⟪((EuclideanSpace.single j (1 : ℝ)) 2) • v,
        B (EuclideanSpace.single j 1)⟫_ℝ := rfl
  rw [hEq, Finset.sum_eq_single (2 : Fin 3)]
  · simp
  · intro j _ hj
    have hj' : (2 : Fin 3) ≠ j := Ne.symm hj
    simp [hj']
  · simp

theorem divergenceOf_conj (e : Cartesian ≃ₗᵢ[ℝ] Cartesian) (A : Tensor) :
    divergenceOf (conjCLM e A) = divergenceOf A := by
  rw [← frobeniusPairing_id_left, ← conjCLM_id e, frobeniusPairing_conj, frobeniusPairing_id_left]

private theorem memLp_conjCLM {μ : Measure Cartesian} {A : Cartesian → Tensor}
    {e : Cartesian ≃ₗᵢ[ℝ] Cartesian} (hA : MemLp A 2 μ) :
    MemLp (fun x => conjCLM e (A x)) 2 μ := by
  let L : Tensor →L[ℝ] Tensor :=
    (ContinuousLinearMap.compL ℝ Cartesian Cartesian Cartesian
      (e : Cartesian →L[ℝ] Cartesian)).comp
      ((ContinuousLinearMap.compL ℝ Cartesian Cartesian Cartesian).flip
        (e.symm : Cartesian →L[ℝ] Cartesian))
  exact L.comp_memLp' hA

theorem localWeakSolution_rigidPullback {η : ℝ} {Q T : Set Cartesian}
    (c : Cartesian) (e : Cartesian ≃ₗᵢ[ℝ] Cartesian)
    {wall : (Cartesian → Cartesian) → (Cartesian → Cartesian) → ℝ}
    {wallNorm : (Cartesian → Cartesian) → (Cartesian → Cartesian) → ℝ}
    {u : Cartesian → Cartesian} {G : Cartesian → Tensor} {p : Cartesian → ℝ}
    {f : Cartesian → Cartesian} {Φ : Cartesian → Tensor} {d : Cartesian → ℝ}
    {b : Cartesian → Cartesian}
    (hSol : Lemma05Statement.LocalWeakSolution η Q T wall u G p f Φ d b)
    (hWall : ∀ ψ : Cartesian → Cartesian, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      tsupport ψ ⊆ physToChart c e '' T →
      wall b (fun x => e.symm (ψ (physToChart c e x))) =
        wallNorm (fun y => e (b (chartToPhys c e y))) ψ) :
    Lemma05Statement.LocalWeakSolution η (physToChart c e '' Q) (physToChart c e '' T) wallNorm
      (fun y => e (u (chartToPhys c e y)))
      (fun y => conjCLM e (G (chartToPhys c e y)))
      (fun y => p (chartToPhys c e y))
      (fun y => e (f (chartToPhys c e y)))
      (fun y => conjCLM e (Φ (chartToPhys c e y)))
      (fun y => d (chartToPhys c e y))
      (fun y => e (b (chartToPhys c e y))) := by
  let mp := measurePreserving_chartToPhys c e
  let emb : MeasurableEmbedding (chartToPhys c e) :=
    (chartToPhysHomeo c e).toMeasurableEquiv.measurableEmbedding
  have hPreQ : chartToPhys c e ⁻¹' Q = physToChart c e '' Q := by
    ext y
    constructor
    · intro hy; exact ⟨chartToPhys c e y, hy, by simp⟩
    · rintro ⟨x, hx, rfl⟩; simpa using hx
  have mpQ : MeasurePreserving (chartToPhys c e)
      (volume.restrict (physToChart c e '' Q)) (volume.restrict Q) := by
    simpa only [hPreQ] using mp.restrict_preimage_emb emb Q
  let eL : Cartesian →L[ℝ] Cartesian := e.toContinuousLinearEquiv.toContinuousLinearMap
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact eL.comp_memLp' (hSol.velocity_memLp.comp_measurePreserving mpQ)
  · exact memLp_conjCLM (hSol.gradient_memLp.comp_measurePreserving mpQ)
  · exact hSol.pressure_memLp.comp_measurePreserving mpQ
  · intro v φ hφ hφc hφQ
    let φ_phys : Cartesian → ℝ := fun x => φ (physToChart c e x)
    have hφ_phys : ContDiff ℝ ∞ φ_phys := hφ.comp (contDiff_physToChart c e)
    have hφ_phys_c : HasCompactSupport φ_phys :=
      hasCompactSupport_comp_homeo (chartToPhysHomeo c e).symm hφc
    have hφ_phys_Q : tsupport φ_phys ⊆ Q := by
      change tsupport (φ ∘ ⇑(chartToPhysHomeo c e).symm) ⊆ Q
      rw [tsupport_comp_homeo (chartToPhysHomeo c e).symm]
      intro x hx
      rcases hφQ hx with ⟨q, hq, hEq⟩
      change physToChart c e x ∈ tsupport φ at hx
      have hSub : chartToPhys c e (physToChart c e q) = chartToPhys c e (physToChart c e x) :=
        congrArg (chartToPhys c e) hEq
      simp only [chartToPhys_physToChart] at hSub
      rw [← hSub]
      exact hq
    have hW := hSol.weakGradient (e.symm v) φ_phys hφ_phys hφ_phys_c hφ_phys_Q
    have hD_mem : MemLp (fun x => fderiv ℝ φ_phys x (e.symm v)) 2 (volume.restrict Q) :=
      ((hφ_phys.continuous_fderiv (by simp)).clm_apply continuous_const).memLp_of_hasCompactSupport
        (hφ_phys_c.fderiv_apply ℝ (e.symm v))
    have hT_mem : MemLp φ_phys 2 (volume.restrict Q) :=
      hφ_phys.continuous.memLp_of_hasCompactSupport hφ_phys_c
    have hIntL : Integrable (fun x => fderiv ℝ φ_phys x (e.symm v) • u x) (volume.restrict Q) :=
      memLp_one_iff_integrable.mp (hSol.velocity_memLp.smul hD_mem)
    have hIntR : Integrable (fun x => φ_phys x • G x (e.symm v)) (volume.restrict Q) :=
      memLp_one_iff_integrable.mp (((ContinuousLinearMap.apply ℝ Cartesian (e.symm v)).comp_memLp'
        hSol.gradient_memLp).smul hT_mem)
    have hE := congrArg eL hW
    rw [← eL.integral_comp_comm hIntL, map_neg, ← eL.integral_comp_comm hIntR] at hE
    have hChain (x : Cartesian) : fderiv ℝ φ_phys x (e.symm v) = fderiv ℝ φ (physToChart c e x) v := by
      have hD := hasFDerivAt_comp_affineIsometry c e
        ((hφ.differentiable (by simp)) (physToChart c e x))
      have hEqFun : φ_phys = fun y => φ (e (y - c)) := rfl
      rw [hEqFun, hD.fderiv]
      simp [physToChart]
    have hLHS : (∫ x in Q, eL (fderiv ℝ φ_phys x (e.symm v) • u x)) =
        ∫ y in physToChart c e '' Q, fderiv ℝ φ y v • e (u (chartToPhys c e y)) := by
      rw [← mpQ.integral_comp emb (fun x => eL (fderiv ℝ φ_phys x (e.symm v) • u x))]
      refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      simp only [map_smul, hChain, physToChart_chartToPhys, eL]
      rfl
    have hRHS : (∫ x in Q, eL (φ_phys x • G x (e.symm v))) =
        ∫ y in physToChart c e '' Q, φ y • conjCLM e (G (chartToPhys c e y)) v := by
      rw [← mpQ.integral_comp emb (fun x => eL (φ_phys x • G x (e.symm v)))]
      refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      simp only [map_smul, φ_phys, physToChart_chartToPhys, conjCLM_apply, eL]
      rfl
    rw [hLHS, hRHS] at hE
    exact hE
  · have hDiv := mpQ.quasiMeasurePreserving.ae hSol.divergence
    refine hDiv.mono fun y hy => ?_
    simpa only [divergenceOf_conj] using hy
  · intro ψ hψ hψc hψT
    let ψ_phys : Cartesian → Cartesian := fun x => e.symm (ψ (physToChart c e x))
    have hψ_phys : ContDiff ℝ ∞ ψ_phys :=
      e.symm.toContinuousLinearEquiv.toContinuousLinearMap.contDiff.comp
        (hψ.comp (contDiff_physToChart c e))
    have hψ_phys_c : HasCompactSupport ψ_phys :=
      (hasCompactSupport_comp_homeo (chartToPhysHomeo c e).symm hψc).comp_left (map_zero e.symm)
    have hψ_phys_T : tsupport ψ_phys ⊆ T := by
      have hSub : tsupport ψ_phys ⊆ (chartToPhysHomeo c e).symm ⁻¹' tsupport ψ := by
        rw [← tsupport_comp_homeo (chartToPhysHomeo c e).symm]
        exact closure_mono fun x hx => by
          simp only [Function.mem_support, ne_eq, ψ_phys] at hx ⊢
          intro hzero
          have hzero' : ψ (physToChart c e x) = 0 := hzero
          rw [hzero', map_zero] at hx
          exact hx rfl
      intro x hx
      have hx' : physToChart c e x ∈ tsupport ψ := hSub hx
      rcases hψT hx' with ⟨t, ht, hEq⟩
      have hSubt := congrArg (chartToPhys c e) hEq
      simp only [chartToPhys_physToChart] at hSubt
      rw [← hSubt]
      exact ht
    have hMom := hSol.momentum ψ_phys hψ_phys hψ_phys_c hψ_phys_T
    have hDerivPhys (x : Cartesian) :
        fderiv ℝ ψ_phys x =
          (e.symm : Cartesian →L[ℝ] Cartesian).comp
            ((fderiv ℝ ψ (physToChart c e x)).comp (e : Cartesian →L[ℝ] Cartesian)) := by
      have h1 := hasFDerivAt_comp_affineIsometry c e
        ((hψ.differentiable (by simp)) (physToChart c e x))
      have h2 := e.symm.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.comp x h1
      exact h2.fderiv
    have hConjDeriv (y : Cartesian) :
        conjCLM e (fderiv ℝ ψ_phys (chartToPhys c e y)) = fderiv ℝ ψ y := by
      ext v
      rw [conjCLM_apply, hDerivPhys]
      simp [physToChart_chartToPhys]
    have hLHS : (∫ y in physToChart c e '' Q,
          frobeniusPairing (stress η (p (chartToPhys c e y))
            (conjCLM e (G (chartToPhys c e y))) +
            conjCLM e (Φ (chartToPhys c e y))) (fderiv ℝ ψ y)) =
        ∫ x in Q, frobeniusPairing (stress η (p x) (G x) + Φ x) (fderiv ℝ ψ_phys x) := by
      rw [← mpQ.integral_comp emb
        (fun x => frobeniusPairing (stress η (p x) (G x) + Φ x) (fderiv ℝ ψ_phys x))]
      refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      dsimp only
      rw [stress_conj, ← conjCLM_add, ← hConjDeriv y, frobeniusPairing_conj]
    have hRHS : (∫ y in physToChart c e '' Q, ⟪e (f (chartToPhys c e y)), ψ y⟫_ℝ) =
        ∫ x in Q, ⟪f x, ψ_phys x⟫_ℝ := by
      rw [← mpQ.integral_comp emb (fun x => ⟪f x, ψ_phys x⟫_ℝ)]
      refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      have hInn : ⟪e (f (chartToPhys c e y)), ψ y⟫_ℝ =
          ⟪f (chartToPhys c e y), e.symm (ψ y)⟫_ℝ := by
        simpa only [e.apply_symm_apply] using
          e.inner_map_map (f (chartToPhys c e y)) (e.symm (ψ y))
      simpa only [ψ_phys, physToChart_chartToPhys] using hInn
    rw [hLHS, hRHS, hMom, hWall ψ hψ hψc hψT]

def canonicalGraphPoint (a : Transverse → ℝ) (w : Transverse) : Cartesian :=
  WithLp.toLp 2 ![w 0, w 1, a w]

def canonicalWallPatch (a : Transverse → ℝ) (R : ℝ) : Set Transverse :=
  {w : Transverse | w ∈ ball 0 R ∧ canonicalGraphPoint a w ∈ ball 0 R}

def canonicalAreaDensity (a : Transverse → ℝ) (w : Transverse) : ℝ :=
  Real.sqrt (1 + ‖fderiv ℝ a w‖ ^ 2)

def canonicalWallPairing (a : Transverse → ℝ) (R : ℝ) (b ψ : Cartesian → Cartesian) : ℝ :=
  ∫ w in canonicalWallPatch a R,
    ⟪b (canonicalGraphPoint a w), ψ (canonicalGraphPoint a w)⟫_ℝ * canonicalAreaDensity a w

theorem localWeakSolution_boundaryChart_normalize {η : ℝ} {U : Set Cartesian} {c : Cartesian}
    {R : ℝ} {j : ℕ} {β K : ℝ} (χ : Lemma05Statement.BoundaryChart U c R j β K)
    {u : Cartesian → Cartesian} {G : Cartesian → Tensor} {p : Cartesian → ℝ}
    {f : Cartesian → Cartesian} {Φ : Cartesian → Tensor} {d : Cartesian → ℝ}
    {b : Cartesian → Cartesian}
    (hSol : Lemma05Statement.LocalWeakSolution η (U ∩ ball c R) (ball c R) χ.wallPairing
      u G p f Φ d b) :
    Lemma05Statement.LocalWeakSolution η
      {y : Cartesian | y ∈ ball 0 R ∧ χ.a (Lemma05NormalShear.horizontal y) < y 2}
      (ball 0 R) (canonicalWallPairing χ.a R)
      (fun y => χ.e (u (chartToPhys c χ.e y)))
      (fun y => conjCLM χ.e (G (chartToPhys c χ.e y)))
      (fun y => p (chartToPhys c χ.e y))
      (fun y => χ.e (f (chartToPhys c χ.e y)))
      (fun y => conjCLM χ.e (Φ (chartToPhys c χ.e y)))
      (fun y => d (chartToPhys c χ.e y))
      (fun y => χ.e (b (chartToPhys c χ.e y))) := by
  have hQ : physToChart c χ.e '' (U ∩ ball c R) =
      {y : Cartesian | y ∈ ball 0 R ∧ χ.a (Lemma05NormalShear.horizontal y) < y 2} := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      rw [χ.domain] at hx
      rcases hx with ⟨hxBall, hxGraph⟩
      refine ⟨?_, ?_⟩
      · rw [mem_ball, dist_zero_right, physToChart, LinearIsometryEquiv.norm_map, ← dist_eq_norm]
        exact mem_ball.mp hxBall
      · simpa only [physToChart, horizontal_statement_eq] using hxGraph
    · rintro ⟨hyBall, hyGraph⟩
      refine ⟨chartToPhys c χ.e y, ?_, physToChart_chartToPhys c χ.e y⟩
      rw [χ.domain]
      refine ⟨?_, ?_⟩
      · rw [mem_ball, dist_eq_norm, chartToPhys, add_sub_cancel_left,
          LinearIsometryEquiv.norm_map]
        simpa only [mem_ball, dist_zero_right] using hyBall
      · simpa only [chartToPhys, add_sub_cancel_left, χ.e.apply_symm_apply,
          horizontal_statement_eq] using hyGraph
  have hT : physToChart c χ.e '' ball c R = ball 0 R := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      rw [mem_ball, dist_zero_right, physToChart, LinearIsometryEquiv.norm_map, ← dist_eq_norm]
      exact mem_ball.mp hx
    · intro hy
      refine ⟨chartToPhys c χ.e y, ?_, physToChart_chartToPhys c χ.e y⟩
      rw [mem_ball, dist_eq_norm, chartToPhys, add_sub_cancel_left, LinearIsometryEquiv.norm_map]
      simpa only [mem_ball, dist_zero_right] using hy
  have hRaw := localWeakSolution_rigidPullback c χ.e hSol (wallNorm := canonicalWallPairing χ.a R) ?_
  · rw [hQ, hT] at hRaw
    exact hRaw
  · intro ψ _ _ _
    simp only [Lemma05Statement.BoundaryChart.wallPairing, canonicalWallPairing]
    have hPatch : χ.wallPatch = canonicalWallPatch χ.a R := by
      ext w
      simp only [Lemma05Statement.BoundaryChart.wallPatch, canonicalWallPatch, Set.mem_ofPred_eq,
        Lemma05Statement.BoundaryChart.graphPoint, canonicalGraphPoint, mem_ball, dist_eq_norm,
        add_sub_cancel_left, LinearIsometryEquiv.norm_map, sub_zero]
    rw [hPatch]
    refine integral_congr_ae (Eventually.of_forall fun w => ?_)
    have hGP : χ.graphPoint w = chartToPhys c χ.e (canonicalGraphPoint χ.a w) := rfl
    have hP2C : physToChart c χ.e (χ.graphPoint w) = canonicalGraphPoint χ.a w := by
      rw [hGP, physToChart_chartToPhys]
    have hInn : ⟪b (χ.graphPoint w), χ.e.symm (ψ (physToChart c χ.e (χ.graphPoint w)))⟫_ℝ =
        ⟪χ.e (b (chartToPhys c χ.e (canonicalGraphPoint χ.a w))), ψ (canonicalGraphPoint χ.a w)⟫_ℝ := by
      rw [hP2C, hGP]
      simpa only [χ.e.apply_symm_apply] using
        (χ.e.inner_map_map (b (chartToPhys c χ.e (canonicalGraphPoint χ.a w)))
          (χ.e.symm (ψ (canonicalGraphPoint χ.a w)))).symm
    have hDen : χ.areaDensity w = canonicalAreaDensity χ.a w := rfl
    change ⟪b (χ.graphPoint w), χ.e.symm (ψ (physToChart c χ.e (χ.graphPoint w)))⟫_ℝ *
        χ.areaDensity w =
      ⟪χ.e (b (chartToPhys c χ.e (canonicalGraphPoint χ.a w))), ψ (canonicalGraphPoint χ.a w)⟫_ℝ *
        canonicalAreaDensity χ.a w
    rw [hInn, hDen]

end RigidNormalization

namespace WallFTCAbsorption

open Lemma03WeakExtension Lemma05NormalShear RigidNormalization AppC.Lemma02Stress

def withThird (w : Transverse) (s : ℝ) : Cartesian :=
  WithLp.toLp 2 ![w 0, w 1, s]

@[simp] theorem horizontal_withThird (w : Transverse) (s : ℝ) :
    Lemma05NormalShear.horizontal (withThird w s) = w := by
  ext i
  fin_cases i <;> rfl

@[simp] theorem withThird_third (w : Transverse) (s : ℝ) :
    withThird w s 2 = s := rfl

@[simp] theorem withThird_horizontal (z : Cartesian) :
    withThird (Lemma05NormalShear.horizontal z) (z 2) = z := by
  ext i
  fin_cases i <;> rfl

theorem shear_withThird (a : Transverse → ℝ) (w : Transverse) (s : ℝ) :
    shear a (withThird w s) = withThird w (a w + s) := by
  rw [shear, horizontal_withThird]
  ext i
  fin_cases i <;> simp [axis, withThird, add_comm]

theorem unshear_withThird (a : Transverse → ℝ) (w : Transverse) (s : ℝ) :
    unshear a (withThird w s) = withThird w (s - a w) := by
  rw [unshear, horizontal_withThird]
  ext i
  fin_cases i <;> simp [axis, withThird]

theorem withThird_zero_eq_canonicalGraphPoint (a : Transverse → ℝ) (w : Transverse) :
    shear a (withThird w 0) = canonicalGraphPoint a w := by
  rw [shear_withThird, add_zero]
  rfl

theorem contDiff_withThird_of_transverse :
    ContDiff ℝ ∞ (fun w : Transverse => withThird w 0) := by
  have h0 : ContDiff ℝ ∞ (fun w : Transverse => w 0) :=
    (EuclideanSpace.proj (0 : Fin 2) : Transverse →L[ℝ] ℝ).contDiff
  have h1 : ContDiff ℝ ∞ (fun w : Transverse => w 1) :=
    (EuclideanSpace.proj (1 : Fin 2) : Transverse →L[ℝ] ℝ).contDiff
  have hMap : (fun w : Transverse => withThird w 0) =
      fun w => w 0 • EuclideanSpace.single 0 (1 : ℝ) +
        w 1 • EuclideanSpace.single 1 (1 : ℝ) := by
    ext w i
    fin_cases i <;> simp [withThird]
  rw [hMap]
  exact (h0.smul contDiff_const).add (h1.smul contDiff_const)

theorem dist_withThird_sq (w₀ : Transverse) (s₀ : ℝ) (w : Transverse) (s : ℝ) :
    dist (withThird w s) (withThird w₀ s₀) ^ 2 = dist w w₀ ^ 2 + (s - s₀) ^ 2 := by
  simp only [dist_eq_norm, PiLp.norm_eq_of_L2, Real.norm_eq_abs, sq_abs]
  rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  simp only [Fin.sum_univ_three, Fin.sum_univ_two, PiLp.sub_apply, withThird_third]
  rfl

theorem hasDerivAt_shear_withThird (a : Transverse → ℝ) (w : Transverse) (s : ℝ) :
    HasDerivAt (fun t => shear a (withThird w t)) (EuclideanSpace.single 2 (1 : ℝ)) s := by
  have hEq : (fun t : ℝ => shear a (withThird w t)) =
      fun t => canonicalGraphPoint a w + t • EuclideanSpace.single 2 (1 : ℝ) := by
    ext t i
    rw [shear_withThird]
    fin_cases i <;> simp [withThird, canonicalGraphPoint]
  rw [hEq]
  simpa using ((hasDerivAt_id s).smul_const (EuclideanSpace.single (2 : Fin 3) (1 : ℝ))).const_add
    (canonicalGraphPoint a w)

def cartesianEquivProd : Cartesian ≃ᵐ Transverse × ℝ :=
  let m1 : Cartesian ≃ᵐ (Fin 3 → ℝ) :=
    { toFun := WithLp.ofLp
      invFun := WithLp.toLp 2
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      measurable_toFun := (PiLp.volume_preserving_ofLp (Fin 3)).measurable
      measurable_invFun := (PiLp.volume_preserving_toLp (Fin 3)).measurable }
  let m2 : (Fin 3 → ℝ) ≃ᵐ ℝ × (Fin 2 → ℝ) :=
    MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 2
  let m3 : ℝ × (Fin 2 → ℝ) ≃ᵐ (Fin 2 → ℝ) × ℝ := MeasurableEquiv.prodComm
  let m4 : (Fin 2 → ℝ) × ℝ ≃ᵐ Transverse × ℝ :=
    { toFun := Prod.map (WithLp.toLp 2) id
      invFun := Prod.map WithLp.ofLp id
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      measurable_toFun := (PiLp.volume_preserving_toLp (Fin 2)).measurable.prodMap measurable_id
      measurable_invFun := (PiLp.volume_preserving_ofLp (Fin 2)).measurable.prodMap measurable_id }
  (m1.trans m2).trans (m3.trans m4)

@[simp] theorem cartesianEquivProd_apply (z : Cartesian) :
    cartesianEquivProd z = (Lemma05NormalShear.horizontal z, z 2) := by
  ext i
  · fin_cases i <;> rfl
  · rfl

@[simp] theorem cartesianEquivProd_symm_apply (p : Transverse × ℝ) :
    cartesianEquivProd.symm p = withThird p.1 p.2 := by
  ext i
  fin_cases i <;> rfl

theorem measurePreserving_cartesianEquivProd :
    MeasurePreserving cartesianEquivProd volume (volume.prod volume) := by
  have h1 : MeasurePreserving WithLp.ofLp (volume : Measure Cartesian)
      (volume : Measure (Fin 3 → ℝ)) := PiLp.volume_preserving_ofLp (Fin 3)
  have h2 : MeasurePreserving (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 2)
      (volume : Measure (Fin 3 → ℝ)) (volume.prod volume) :=
    volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 2
  have h3 : MeasurePreserving (Prod.swap : ℝ × (Fin 2 → ℝ) → (Fin 2 → ℝ) × ℝ)
      (volume.prod volume) (volume.prod volume) :=
    ⟨measurable_swap, Measure.prod_swap⟩
  have h4 : MeasurePreserving (Prod.map (WithLp.toLp (2 : ℝ≥0∞) : (Fin 2 → ℝ) → Transverse) id)
      (volume.prod volume) (volume.prod volume) :=
    (PiLp.volume_preserving_toLp (Fin 2)).prod (@MeasurePreserving.id ℝ _ volume)
  exact (h4.comp h3).comp (h2.comp h1)

theorem norm_sq_transverseCLM (L : Transverse →L[ℝ] ℝ) :
    ‖L‖ ^ 2 = (L (EuclideanSpace.single 0 1)) ^ 2 + (L (EuclideanSpace.single 1 1)) ^ 2 := by
  let e0 : Transverse := EuclideanSpace.single 0 1
  let e1 : Transverse := EuclideanSpace.single 1 1
  let c0 := L e0
  let c1 := L e1
  let r := Real.sqrt (c0 ^ 2 + c1 ^ 2)
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hExp (x : Transverse) : x = x 0 • e0 + x 1 • e1 := by
    ext i
    fin_cases i <;> simp [e0, e1]
  have hEval (x : Transverse) : L x = x 0 * c0 + x 1 * c1 := by
    conv_lhs => rw [hExp x, map_add, map_smul, map_smul]
    simp [c0, c1, smul_eq_mul]
  have hUpper : ‖L‖ ≤ r := by
    refine ContinuousLinearMap.opNorm_le_bound L hr0 fun x => ?_
    rw [hEval x, Real.norm_eq_abs]
    have hSq : (x 0 * c0 + x 1 * c1) ^ 2 ≤ (‖x‖ * r) ^ 2 := by
      have hx : ‖x‖ ^ 2 = (x 0) ^ 2 + (x 1) ^ 2 := by
        rw [PiLp.norm_eq_of_L2, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
        simp [Fin.sum_univ_two]
      rw [mul_pow, hx, Real.sq_sqrt (by positivity)]
      nlinarith only [sq_nonneg (x 0 * c1 - x 1 * c0)]
    have hPair := abs_le_of_sq_le_sq' hSq (mul_nonneg (norm_nonneg x) hr0)
    exact abs_le.mpr ⟨by linarith [hPair.1], by linarith [hPair.2]⟩
  have hLower : r ≤ ‖L‖ := by
    by_cases hrPos : r = 0
    · rw [hrPos]; exact norm_nonneg L
    · have hrGt : 0 < r := lt_of_le_of_ne hr0 (Ne.symm hrPos)
      let v : Transverse := c0 • e0 + c1 • e1
      have hv0 : v 0 = c0 := by simp [v, e0, e1]
      have hv1 : v 1 = c1 := by simp [v, e0, e1]
      have hvNorm : ‖v‖ = r := by
        rw [PiLp.norm_eq_of_L2]
        simp [Fin.sum_univ_two, hv0, hv1, r]
      have hLv : L v = r ^ 2 := by
        rw [hEval v, hv0, hv1, Real.sq_sqrt (by positivity)]
        ring
      have hBound : r ^ 2 ≤ ‖L‖ * r := by
        rw [← hLv, ← hvNorm]
        exact (le_abs_self _).trans (L.le_opNorm v)
      exact le_of_mul_le_mul_right (by nlinarith only [hBound]) hrGt
  have hNormEq : ‖L‖ = r := le_antisymm hUpper hLower
  rw [hNormEq]
  exact Real.sq_sqrt (by positivity)

theorem contDiff_canonicalAreaDensity {a : Transverse → ℝ} (ha : ContDiff ℝ ∞ a) :
    ContDiff ℝ ∞ (canonicalAreaDensity a) := by
  have hExpr : canonicalAreaDensity a = fun w =>
      Real.sqrt (1 + (fderiv ℝ a w (EuclideanSpace.single 0 1)) ^ 2 +
        (fderiv ℝ a w (EuclideanSpace.single 1 1)) ^ 2) := by
    ext w
    rw [canonicalAreaDensity, norm_sq_transverseCLM]
    ring_nf
  rw [hExpr]
  have hD : ContDiff ℝ ∞ (fderiv ℝ a) := ha.fderiv_right (by simp)
  have h0 : ContDiff ℝ ∞ (fun w => fderiv ℝ a w (EuclideanSpace.single 0 1)) :=
    hD.clm_apply contDiff_const
  have h1 : ContDiff ℝ ∞ (fun w => fderiv ℝ a w (EuclideanSpace.single 1 1)) :=
    hD.clm_apply contDiff_const
  refine ContDiff.sqrt ((contDiff_const.add (h0.pow 2)).add (h1.pow 2)) fun w => ?_
  exact ne_of_gt (by positivity)

structure WallFTCData (a : Transverse → ℝ) (R : ℝ) (z₀ : Cartesian) (R_cap : ℝ)
    (b : Cartesian → Cartesian) where
  Φ_b : Cartesian → Tensor
  f_b : Cartesian → Cartesian
  contDiff_Φ : ContDiff ℝ ∞ Φ_b
  contDiff_f : ContDiff ℝ ∞ f_b
  compact_Φ : HasCompactSupport Φ_b
  compact_f : HasCompactSupport f_b
  eq_wall : ∀ ψ : Cartesian → Cartesian, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
    tsupport ψ ⊆ shear a '' ball z₀ (R_cap / 2) →
    canonicalWallPairing a R b ψ =
      ∫ y in shear a '' (ball z₀ R_cap ∩ {z | 0 < z 2}),
        (frobeniusPairing (Φ_b y) (fderiv ℝ ψ y) - ⟪f_b y, ψ y⟫_ℝ)

theorem exists_wallFTCData {a : Transverse → ℝ} (ha : ContDiff ℝ ∞ a)
    {R : ℝ} {z₀ : Cartesian} (hz₀2 : z₀ 2 = 0) {R_cap : ℝ} (hRcap : 0 < R_cap)
    (hCapBall : shear a '' closedBall z₀ R_cap ⊆ ball 0 R)
    {b : Cartesian → Cartesian} (hb : ContDiffOn ℝ ∞ b (ball 0 R)) :
    Nonempty (WallFTCData a R z₀ R_cap b) := by
  let w₀ : Transverse := Lemma05NormalShear.horizontal z₀
  have hz₀_eq : z₀ = withThird w₀ 0 := by
    ext i
    fin_cases i <;> simp [w₀, Lemma05NormalShear.horizontal, withThird, hz₀2]
  obtain ⟨η_z, hη_cd, hη_c, hη_supp, hη_one⟩ := exists_cutoff
    (isCompact_singleton : IsCompact ({0} : Set ℝ)) isOpen_Ioo
    (Set.singleton_subset_iff.mpr ⟨by linarith, by linarith⟩ : ({0} : Set ℝ) ⊆ Ioo (-R_cap / 2) (R_cap / 2))
  obtain ⟨Bw, hBw_cd, hBw_c, hBw_supp, hBw_one⟩ := exists_cutoff
    (isCompact_closedBall w₀ (R_cap / 2)) isOpen_ball
    (closedBall_subset_ball (by linarith) : closedBall w₀ (R_cap / 2) ⊆ ball w₀ (3 * R_cap / 5))
  have hη0 : η_z 0 = 1 := (hη_one 0 rfl).self_of_nhds
  have hηEnd : η_z (R_cap / 2) = 0 := by
    by_contra hne
    have hMem : R_cap / 2 ∈ tsupport η_z := subset_tsupport _ (Function.mem_support.mpr hne)
    have hI : R_cap / 2 ∈ Ioo (-R_cap / 2) (R_cap / 2) := hη_supp hMem
    linarith [hI.2]
  have hGraphSub : ∀ w ∈ ball w₀ (3 * R_cap / 5), canonicalGraphPoint a w ∈ ball 0 R := by
    intro w hw
    have hDist : dist (withThird w 0) z₀ < R_cap := by
      rw [hz₀_eq]
      have hSq : dist (withThird w 0) (withThird w₀ 0) ^ 2 < R_cap ^ 2 := by
        rw [dist_withThird_sq, sub_self, zero_pow two_ne_zero, add_zero]
        have hlt : dist w w₀ < 3 * R_cap / 5 := mem_ball.mp hw
        nlinarith only [hlt, dist_nonneg (x := w) (y := w₀), hRcap]
      have hPos : dist (withThird w 0) (withThird w₀ 0) < R_cap := by
        nlinarith only [hSq, hRcap, dist_nonneg (x := withThird w 0) (y := withThird w₀ 0)]
      exact hPos
    refine hCapBall ⟨withThird w 0, hDist.le, ?_⟩
    exact withThird_zero_eq_canonicalGraphPoint a w
  let g_b : Transverse → Cartesian := fun w =>
    (Bw w * canonicalAreaDensity a w) • b (canonicalGraphPoint a w)
  have hg_cd : ContDiff ℝ ∞ g_b := by
    have hGraphCD : ContDiff ℝ ∞ (canonicalGraphPoint a) := by
      have hEq : canonicalGraphPoint a = fun w => shear a (withThird w 0) :=
        funext fun w => (withThird_zero_eq_canonicalGraphPoint a w).symm
      rw [hEq]
      exact (contDiff_shear ha).comp contDiff_withThird_of_transverse
    have hb_comp : ContDiffOn ℝ ∞ (fun w => b (canonicalGraphPoint a w)) (ball w₀ (3 * R_cap / 5)) :=
      hb.comp hGraphCD.contDiffOn hGraphSub
    refine contDiff_cutoff_smul isOpen_ball hb_comp
      (hBw_cd.mul (contDiff_canonicalAreaDensity ha)) ?_
    refine Subset.trans ?_ hBw_supp
    exact closure_mono fun w hw => by
      simp only [Function.mem_support, ne_eq, mul_eq_zero, not_or] at hw
      exact hw.1
  have hg_supp : tsupport g_b ⊆ tsupport Bw := by
    refine closure_mono fun w hw => ?_
    simp only [g_b, Function.mem_support, ne_eq, smul_eq_zero, mul_eq_zero, not_or] at hw
    exact hw.1.1
  have hg_c : HasCompactSupport g_b :=
    HasCompactSupport.of_support_subset_isCompact hBw_c (Subset.trans (subset_tsupport _) hg_supp)
  let Φ_b : Cartesian → Tensor := fun y =>
    (-η_z ((unshear a y) 2)) •
      ((EuclideanSpace.proj (2 : Fin 3)).smulRight (g_b (Lemma05NormalShear.horizontal y)))
  let f_b : Cartesian → Cartesian := fun y =>
    (deriv η_z ((unshear a y) 2)) • g_b (Lemma05NormalShear.horizontal y)
  have hηDeriv_cd : ContDiff ℝ ∞ (deriv η_z) := by
    have hEq : deriv η_z = fun s => fderiv ℝ η_z s 1 := funext fun s => rfl
    rw [hEq]
    exact (hη_cd.fderiv_right (by simp)).clm_apply contDiff_const
  have hUnshear2_cd : ContDiff ℝ ∞ (fun y : Cartesian => (unshear a y) 2) :=
    (EuclideanSpace.proj (2 : Fin 3) : Cartesian →L[ℝ] ℝ).contDiff.comp (contDiff_unshear ha)
  have hΦ_cd : ContDiff ℝ ∞ Φ_b := by
    have h1 : ContDiff ℝ ∞ (fun y => -η_z ((unshear a y) 2)) :=
      (hη_cd.comp hUnshear2_cd).neg
    have h2 : ContDiff ℝ ∞ (fun y =>
        ((EuclideanSpace.proj (2 : Fin 3) : Cartesian →L[ℝ] ℝ).smulRight
          (g_b (Lemma05NormalShear.horizontal y)))) :=
      (ContinuousLinearMap.smulRightL ℝ Cartesian Cartesian (EuclideanSpace.proj 2)).contDiff.comp
        (hg_cd.comp Lemma05NormalShear.horizontal.contDiff)
    exact h1.smul h2
  have hf_cd : ContDiff ℝ ∞ f_b :=
    (hηDeriv_cd.comp hUnshear2_cd).smul (hg_cd.comp Lemma05NormalShear.horizontal.contDiff)
  let K_prod : Set (Transverse × ℝ) := tsupport Bw ×ˢ tsupport η_z
  have hK_comp : IsCompact K_prod := hBw_c.prod hη_c
  let K_cart : Set Cartesian :=
    (fun p : Transverse × ℝ => shear a (withThird p.1 p.2)) '' K_prod
  have hWithThirdCont : Continuous (fun p : Transverse × ℝ => withThird p.1 p.2) := by
    have hEq : (fun p : Transverse × ℝ => withThird p.1 p.2) =
        fun p => withThird p.1 0 + p.2 • EuclideanSpace.single 2 (1 : ℝ) := by
      ext p i
      fin_cases i <;> simp [withThird]
    rw [hEq]
    exact (contDiff_withThird_of_transverse.continuous.comp continuous_fst).add
      (continuous_snd.smul continuous_const)
  have hK_cart_comp : IsCompact K_cart :=
    hK_comp.image ((contDiff_shear ha).continuous.comp hWithThirdCont)
  have hHorizShear (z : Cartesian) :
      Lemma05NormalShear.horizontal (shear a z) = Lemma05NormalShear.horizontal z := by
    ext i
    fin_cases i <;> simp [Lemma05NormalShear.horizontal, shear, axis]
  have hHorizUnshear (y : Cartesian) :
      Lemma05NormalShear.horizontal (unshear a y) = Lemma05NormalShear.horizontal y := by
    ext i
    fin_cases i <;> simp [Lemma05NormalShear.horizontal, unshear, axis]
  have hReconstruct (y : Cartesian) :
      shear a (withThird (Lemma05NormalShear.horizontal y) ((unshear a y) 2)) = y := by
    rw [← hHorizUnshear y, withThird_horizontal, shear_unshear]
  have hNotMemProd (y : Cartesian) (hy : y ∉ K_cart) :
      Lemma05NormalShear.horizontal y ∉ tsupport Bw ∨ (unshear a y) 2 ∉ tsupport η_z := by
    by_contra hBoth
    rw [not_or, not_not, not_not] at hBoth
    exact hy ⟨(Lemma05NormalShear.horizontal y, (unshear a y) 2), hBoth, hReconstruct y⟩
  have hDerivZeroAt {g : ℝ → ℝ} {s : ℝ} (hs : s ∉ tsupport g) : deriv g s = 0 := by
    have hZero : g =ᶠ[𝓝 s] 0 := notMem_tsupport_iff_eventuallyEq.mp hs
    exact hZero.deriv_eq.trans (by simp)
  have hΦ_c : HasCompactSupport Φ_b := by
    refine HasCompactSupport.of_support_subset_isCompact hK_cart_comp fun y hy => ?_
    by_contra hyNot
    rcases hNotMemProd y hyNot with h1 | h2
    · have hg0 : g_b (Lemma05NormalShear.horizontal y) = 0 := by
        by_contra hne
        exact h1 (hg_supp (subset_tsupport _ (Function.mem_support.mpr hne)))
      have hZero : Φ_b y = 0 := by
        refine ContinuousLinearMap.ext fun v => ?_
        dsimp only [Φ_b]
        rw [smul_apply, ContinuousLinearMap.smulRight_apply, hg0, smul_zero, smul_zero]
        rfl
      exact hy hZero
    · have hη0' : η_z ((unshear a y) 2) = 0 :=
        image_eq_zero_of_notMem_tsupport h2
      have hZero : Φ_b y = 0 := by
        refine ContinuousLinearMap.ext fun v => ?_
        dsimp only [Φ_b]
        rw [smul_apply, hη0', neg_zero, zero_smul]
        rfl
      exact hy hZero
  have hf_c : HasCompactSupport f_b := by
    refine HasCompactSupport.of_support_subset_isCompact hK_cart_comp fun y hy => ?_
    by_contra hyNot
    rcases hNotMemProd y hyNot with h1 | h2
    · have hg0 : g_b (Lemma05NormalShear.horizontal y) = 0 := by
        by_contra hne
        exact h1 (hg_supp (subset_tsupport _ (Function.mem_support.mpr hne)))
      have hZero : f_b y = 0 := by
        dsimp only [f_b]
        rw [hg0, smul_zero]
      exact hy hZero
    · have hd0 : deriv η_z ((unshear a y) 2) = 0 := hDerivZeroAt h2
      have hZero : f_b y = 0 := by
        dsimp only [f_b]
        rw [hd0, zero_smul]
      exact hy hZero
  refine ⟨⟨Φ_b, f_b, hΦ_cd, hf_cd, hΦ_c, hf_c, ?_⟩⟩
  intro ψ hψ hψc hψS
  let U_cap : Set Cartesian := ball z₀ R_cap ∩ {z | 0 < z 2}
  let H : Transverse × ℝ → ℝ := fun p =>
    -(deriv η_z p.2 * ⟪g_b p.1, ψ (shear a (withThird p.1 p.2))⟫_ℝ +
      η_z p.2 * ⟪g_b p.1, fderiv ℝ ψ (shear a (withThird p.1 p.2)) (EuclideanSpace.single 2 1)⟫_ℝ)
  have hH_cont : Continuous H := by
    have hComp : Continuous (fun p : Transverse × ℝ => shear a (withThird p.1 p.2)) :=
      (contDiff_shear ha).continuous.comp hWithThirdCont
    have h1 : Continuous (fun p : Transverse × ℝ =>
        deriv η_z p.2 * ⟪g_b p.1, ψ (shear a (withThird p.1 p.2))⟫_ℝ) :=
      (hηDeriv_cd.continuous.comp continuous_snd).mul
        ((hg_cd.continuous.comp continuous_fst).inner (hψ.continuous.comp hComp))
    have h2 : Continuous (fun p : Transverse × ℝ =>
        η_z p.2 * ⟪g_b p.1,
          fderiv ℝ ψ (shear a (withThird p.1 p.2)) (EuclideanSpace.single 2 1)⟫_ℝ) :=
      (hη_cd.continuous.comp continuous_snd).mul
        ((hg_cd.continuous.comp continuous_fst).inner
          (((hψ.continuous_fderiv (by simp)).comp hComp).clm_apply continuous_const))
    exact (h1.add h2).neg
  have hH_supp : Function.support H ⊆ K_prod := by
    intro p hp
    by_contra hpNot
    have hOr : p.1 ∉ tsupport Bw ∨ p.2 ∉ tsupport η_z := by
      by_contra hBoth
      rw [not_or, not_not, not_not] at hBoth
      exact hpNot hBoth
    rcases hOr with h1 | h2
    · have hg0 : g_b p.1 = 0 := by
        by_contra hne
        exact h1 (hg_supp (subset_tsupport _ (Function.mem_support.mpr hne)))
      simp [H, hg0] at hp
    · have hη0' : η_z p.2 = 0 := image_eq_zero_of_notMem_tsupport h2
      have hd0 : deriv η_z p.2 = 0 := hDerivZeroAt h2
      simp [H, hη0', hd0] at hp
  have hH_c : HasCompactSupport H :=
    HasCompactSupport.of_support_subset_isCompact hK_comp hH_supp
  have hH_int : Integrable H volume := hH_cont.integrable_of_hasCompactSupport hH_c
  have hIndEq : (univ ×ˢ Ioc 0 (R_cap / 2)).indicator H =
      (cartesianEquivProd '' U_cap).indicator H := by
    ext p
    by_cases hp1 : p ∈ univ ×ˢ Ioc 0 (R_cap / 2)
    · by_cases hp2 : p ∈ cartesianEquivProd '' U_cap
      · rw [indicator_of_mem hp1, indicator_of_mem hp2]
      · rw [indicator_of_mem hp1, indicator_of_notMem hp2]
        by_contra hne
        have hpK : p ∈ K_prod := hH_supp (Function.mem_support.mpr hne)
        have hwDist : dist p.1 w₀ < 3 * R_cap / 5 := mem_ball.mp (hBw_supp hpK.1)
        have hsI : p.2 ∈ Ioo (-R_cap / 2) (R_cap / 2) := hη_supp hpK.2
        have hDistCap : dist (withThird p.1 p.2) z₀ < R_cap := by
          rw [hz₀_eq]
          have hSq : dist (withThird p.1 p.2) (withThird w₀ 0) ^ 2 < R_cap ^ 2 := by
            rw [dist_withThird_sq, sub_zero]
            have hp2Pos : 0 < p.2 := hp1.2.1
            have hp2Lt : p.2 < R_cap / 2 := hsI.2
            nlinarith only [hwDist, dist_nonneg (x := p.1) (y := w₀), hp2Pos, hp2Lt, hRcap]
          nlinarith only [hSq, hRcap, dist_nonneg (x := withThird p.1 p.2) (y := withThird w₀ 0)]
        have hInU : withThird p.1 p.2 ∈ U_cap := ⟨hDistCap, hp1.2.1⟩
        exact hp2 ⟨withThird p.1 p.2, hInU, by
          ext <;> simp [cartesianEquivProd_apply]⟩
    · by_cases hp2 : p ∈ cartesianEquivProd '' U_cap
      · rw [indicator_of_notMem hp1, indicator_of_mem hp2]
        rcases hp2 with ⟨z, hz, rfl⟩
        by_contra hne
        have hpK := hH_supp (Function.mem_support.mpr (Ne.symm hne))
        have hsI : (cartesianEquivProd z).2 ∈ Ioo (-R_cap / 2) (R_cap / 2) := hη_supp hpK.2
        simp only [cartesianEquivProd_apply] at hsI hp1
        exact hp1 ⟨trivial, hz.2, hsI.2.le⟩
      · rw [indicator_of_notMem hp1, indicator_of_notMem hp2]
  have hSetEq : (∫ p in univ ×ˢ Ioc 0 (R_cap / 2), H p) =
      ∫ p in cartesianEquivProd '' U_cap, H p := by
    have hU1 : MeasurableSet ((univ : Set Transverse) ×ˢ Ioc (0 : ℝ) (R_cap / 2)) :=
      MeasurableSet.univ.prod measurableSet_Ioc
    have hU2 : MeasurableSet (cartesianEquivProd '' U_cap) :=
      cartesianEquivProd.measurableEmbedding.measurableSet_image.mpr
        (isOpen_ball.inter
          (isOpen_lt continuous_const
            (EuclideanSpace.proj (2 : Fin 3) : Cartesian →L[ℝ] ℝ).continuous)).measurableSet
    rw [← integral_indicator hU1, hIndEq, integral_indicator hU2]
  have hLHS : (∫ p in univ ×ˢ Ioc 0 (R_cap / 2), H p) = canonicalWallPairing a R b ψ := by
    have hMeasEq : (volume : Measure (Transverse × ℝ)).restrict (univ ×ˢ Ioc 0 (R_cap / 2)) =
        volume.prod (volume.restrict (Ioc 0 (R_cap / 2))) := by
      rw [Measure.volume_eq_prod (α := Transverse) (β := ℝ),
        ← Measure.prod_restrict (univ : Set Transverse) (Ioc (0 : ℝ) (R_cap / 2)),
        Measure.restrict_univ]
    have hIntProd : Integrable H (volume.prod (volume.restrict (Ioc 0 (R_cap / 2)))) := by
      rw [← hMeasEq]
      exact hH_int.restrict
    have hSlice : (∫ p in univ ×ˢ Ioc 0 (R_cap / 2), H p) =
        ∫ w : Transverse, ∫ s in Ioc 0 (R_cap / 2), H (w, s) := by
      rw [hMeasEq]
      exact MeasureTheory.integral_prod H hIntProd
    rw [hSlice]
    have hFTC (w : Transverse) :
        (∫ s in Ioc 0 (R_cap / 2), H (w, s)) = ⟪g_b w, ψ (canonicalGraphPoint a w)⟫_ℝ := by
      have hInt : IntervalIntegrable (fun s => H (w, s)) volume 0 (R_cap / 2) :=
        (hH_cont.comp (continuous_const.prodMk continuous_id)).intervalIntegrable 0 (R_cap / 2)
      let F : ℝ → ℝ := fun s => -(η_z s * ⟪g_b w, ψ (shear a (withThird w s))⟫_ℝ)
      have hDeriv (s : ℝ) (_ : s ∈ uIcc 0 (R_cap / 2)) : HasDerivAt F (H (w, s)) s := by
        have hηD : HasDerivAt η_z (deriv η_z s) s :=
          ((hη_cd.differentiable (by simp)) s).hasDerivAt
        have hPsiD : HasDerivAt (fun t => ψ (shear a (withThird w t)))
            (fderiv ℝ ψ (shear a (withThird w s)) (EuclideanSpace.single 2 1)) s :=
          (((hψ.differentiable (by simp)) _).hasFDerivAt.comp_hasDerivAt s
            (hasDerivAt_shear_withThird a w s))
        have hInnD : HasDerivAt (fun t => ⟪g_b w, ψ (shear a (withThird w t))⟫_ℝ)
            ⟪g_b w, fderiv ℝ ψ (shear a (withThird w s)) (EuclideanSpace.single 2 1)⟫_ℝ s := by
          simpa only [inner_zero_left, add_zero] using
            (hasDerivAt_const s (g_b w)).inner ℝ hPsiD
        have hMulD : HasDerivAt (fun t => η_z t * ⟪g_b w, ψ (shear a (withThird w t))⟫_ℝ)
            (deriv η_z s * ⟪g_b w, ψ (shear a (withThird w s))⟫_ℝ +
              η_z s * ⟪g_b w, fderiv ℝ ψ (shear a (withThird w s)) (EuclideanSpace.single 2 1)⟫_ℝ) s := by
          simpa only [add_comm] using hηD.fun_mul hInnD
        exact hMulD.fun_neg
      rw [← intervalIntegral.integral_of_le (by linarith : (0 : ℝ) ≤ R_cap / 2),
        intervalIntegral.integral_eq_sub_of_hasDerivAt hDeriv hInt]
      simp [F, hηEnd, hη0, withThird_zero_eq_canonicalGraphPoint]
    simp_rw [hFTC]
    have hGraphCont : Continuous (canonicalGraphPoint a) := by
      have hEq : canonicalGraphPoint a = fun w => shear a (withThird w 0) :=
        funext fun w => (withThird_zero_eq_canonicalGraphPoint a w).symm
      rw [hEq]
      exact (contDiff_shear ha).continuous.comp contDiff_withThird_of_transverse.continuous
    have hPatchMeas : MeasurableSet (canonicalWallPatch a R) :=
      (isOpen_ball.inter (isOpen_ball.preimage hGraphCont)).measurableSet
    rw [canonicalWallPairing, ← integral_indicator hPatchMeas]
    refine integral_congr_ae (Eventually.of_forall fun w => ?_)
    by_cases hw : w ∈ ball w₀ (R_cap / 2)
    · have hwPatch : w ∈ canonicalWallPatch a R := by
        have hDist : dist (withThird w 0) z₀ ≤ R_cap := by
          rw [hz₀_eq]
          have hSq : dist (withThird w 0) (withThird w₀ 0) ^ 2 < (R_cap / 2) ^ 2 := by
            rw [dist_withThird_sq, sub_self, zero_pow two_ne_zero, add_zero]
            exact sq_lt_sq' (by linarith [dist_nonneg (x := w) (y := w₀), mem_ball.mp hw])
              (mem_ball.mp hw)
          nlinarith only [hSq, hRcap, dist_nonneg (x := withThird w 0) (y := withThird w₀ 0)]
        have hGMem : canonicalGraphPoint a w ∈ ball 0 R :=
          hCapBall ⟨withThird w 0, hDist, withThird_zero_eq_canonicalGraphPoint a w⟩
        have hwNorm : ‖w‖ < R := by
          have hLe : ‖Lemma05NormalShear.horizontal (canonicalGraphPoint a w)‖ ≤
              ‖canonicalGraphPoint a w‖ :=
            norm_horizontal_le _
          have hEq : Lemma05NormalShear.horizontal (canonicalGraphPoint a w) = w := by
            ext i; fin_cases i <;> rfl
          rw [hEq] at hLe
          exact hLe.trans_lt (mem_ball_zero_iff.mp hGMem)
        exact ⟨mem_ball_zero_iff.mpr hwNorm, hGMem⟩
      have hBw1 : Bw w = 1 := (hBw_one w (ball_subset_closedBall hw)).self_of_nhds
      rw [indicator_of_mem hwPatch]
      simp only [g_b, hBw1, one_mul, real_inner_smul_left]
      ring
    · have hOut : canonicalGraphPoint a w ∉ shear a '' ball z₀ (R_cap / 2) := by
        rintro ⟨z, hz, hEq⟩
        have hZ : withThird w 0 = z := by
          have := congrArg (unshear a) ((withThird_zero_eq_canonicalGraphPoint a w).trans hEq.symm)
          simpa only [unshear_shear] using this
        rw [← hZ, hz₀_eq] at hz
        have hwIn : w ∈ ball w₀ (R_cap / 2) := by
          rw [mem_ball, dist_eq_norm]
          have hNorm : ‖w - w₀‖ ≤ ‖withThird w 0 - withThird w₀ 0‖ := by
            rw [PiLp.norm_eq_of_L2, PiLp.norm_eq_of_L2]
            refine Real.sqrt_le_sqrt ?_
            simp only [Real.norm_eq_abs, sq_abs, Fin.sum_univ_two, Fin.sum_univ_three,
              PiLp.sub_apply]
            have h0 : (withThird w 0).ofLp 0 - (withThird w₀ 0).ofLp 0 = w.ofLp 0 - w₀.ofLp 0 := rfl
            have h1 : (withThird w 0).ofLp 1 - (withThird w₀ 0).ofLp 1 = w.ofLp 1 - w₀.ofLp 1 := rfl
            rw [h0, h1]
            linarith only [sq_nonneg ((withThird w 0).ofLp 2 - (withThird w₀ 0).ofLp 2)]
          rw [mem_ball, dist_eq_norm] at hz
          exact hNorm.trans_lt hz
        exact hw hwIn
      have hNotSupp : canonicalGraphPoint a w ∉ tsupport ψ := fun hm => hOut (hψS hm)
      have hPsi0 : ψ (canonicalGraphPoint a w) = 0 := image_eq_zero_of_notMem_tsupport hNotSupp
      by_cases hwPatch : w ∈ canonicalWallPatch a R
      · simp [indicator_of_mem hwPatch, hPsi0]
      · simp [indicator_of_notMem hwPatch, hPsi0]
  have hRHS : (∫ p in cartesianEquivProd '' U_cap, H p) =
      ∫ y in shear a '' U_cap, (frobeniusPairing (Φ_b y) (fderiv ℝ ψ y) - ⟪f_b y, ψ y⟫_ℝ) := by
    have hPre : cartesianEquivProd ⁻¹' (cartesianEquivProd '' U_cap) = U_cap :=
      cartesianEquivProd.injective.preimage_image U_cap
    have mpProd := measurePreserving_cartesianEquivProd.restrict_preimage_emb
      cartesianEquivProd.measurableEmbedding (cartesianEquivProd '' U_cap)
    rw [hPre] at mpProd
    have h1 : (∫ p in cartesianEquivProd '' U_cap, H p) =
        ∫ z in U_cap, H (cartesianEquivProd z) := by
      rw [Measure.volume_eq_prod]
      exact (mpProd.integral_comp cartesianEquivProd.measurableEmbedding H).symm
    have hShearEmb : MeasurableEmbedding (shear a) :=
      (shearHomeomorph ha).toMeasurableEquiv.measurableEmbedding
    have hPreShear : shear a ⁻¹' (shear a '' U_cap) = U_cap :=
      (shearHomeomorph ha).injective.preimage_image U_cap
    have mpShear : MeasurePreserving (shear a) (volume.restrict U_cap)
        (volume.restrict (shear a '' U_cap)) := by
      simpa only [hPreShear] using (measurePreserving_shear ha).restrict_preimage_emb hShearEmb
        (shear a '' U_cap)
    have h2 : (∫ y in shear a '' U_cap,
          (frobeniusPairing (Φ_b y) (fderiv ℝ ψ y) - ⟪f_b y, ψ y⟫_ℝ)) =
        ∫ z in U_cap,
          (frobeniusPairing (Φ_b (shear a z)) (fderiv ℝ ψ (shear a z)) -
            ⟪f_b (shear a z), ψ (shear a z)⟫_ℝ) :=
      (mpShear.integral_comp hShearEmb
        (fun y => frobeniusPairing (Φ_b y) (fderiv ℝ ψ y) - ⟪f_b y, ψ y⟫_ℝ)).symm
    rw [h1, h2]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    simp only [cartesianEquivProd_apply, H, Φ_b, f_b, hHorizShear, unshear_shear,
      withThird_horizontal]
    rw [frobeniusPairing_smul_left, frobeniusPairing_smulRight_proj_two, real_inner_smul_left]
    dsimp only [g_b]
    simp only [real_inner_smul_left]
    ring
  exact hLHS.symm.trans (hSetEq.trans hRHS)

end WallFTCAbsorption

namespace TangentialDiffeo

open Lemma03WeakExtension Lemma05NormalShear WallFTCAbsorption

def horizVecL : Transverse →L[ℝ] Cartesian :=
  ContinuousLinearMap.smulRight (EuclideanSpace.proj (0 : Fin 2) : Transverse →L[ℝ] ℝ)
      (EuclideanSpace.single 0 (1 : ℝ)) +
    ContinuousLinearMap.smulRight (EuclideanSpace.proj (1 : Fin 2) : Transverse →L[ℝ] ℝ)
      (EuclideanSpace.single 1 (1 : ℝ))

@[simp] theorem horizVecL_apply_zero (t : Transverse) : horizVecL t 0 = t 0 := by
  simp [horizVecL]

@[simp] theorem horizVecL_apply_one (t : Transverse) : horizVecL t 1 = t 1 := by
  simp [horizVecL]

@[simp] theorem horizVecL_apply_two (t : Transverse) : horizVecL t 2 = 0 := by
  simp [horizVecL]

@[simp] theorem horizVecL_zero : horizVecL 0 = 0 := map_zero horizVecL

@[simp] theorem horizontal_horizVecL (t : Transverse) :
    Lemma05NormalShear.horizontal (horizVecL t) = t := by
  ext i
  fin_cases i
  · exact horizVecL_apply_zero t
  · exact horizVecL_apply_one t

theorem norm_horizVecL (t : Transverse) : ‖horizVecL t‖ = ‖t‖ := by
  rw [PiLp.norm_eq_of_L2, PiLp.norm_eq_of_L2]
  congr 1
  simp only [Real.norm_eq_abs, sq_abs, Fin.sum_univ_three, Fin.sum_univ_two,
    horizVecL_apply_zero, horizVecL_apply_one, horizVecL_apply_two, zero_pow two_ne_zero, add_zero]

theorem det_id_add_smulRight (φ : Cartesian →L[ℝ] ℝ) (v : Cartesian) :
    (ContinuousLinearMap.id ℝ Cartesian + φ.smulRight v).det = 1 + φ v := by
  let B := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  let f : Cartesian →ₗ[ℝ] Cartesian :=
    (ContinuousLinearMap.id ℝ Cartesian + φ.smulRight v : Tensor)
  have hDet : (ContinuousLinearMap.id ℝ Cartesian + φ.smulRight v).det =
      (LinearMap.toMatrix B B f).det := by
    change LinearMap.det f = _
    exact (LinearMap.det_toMatrix B f).symm
  let u : Fin 3 → ℝ := fun i => v i
  let w : Fin 3 → ℝ := fun j => φ (B j)
  have hMat : LinearMap.toMatrix B B f =
      1 + Matrix.replicateCol Unit u * Matrix.replicateRow Unit w := by
    ext i j
    rw [LinearMap.toMatrix_apply, Matrix.add_apply, Matrix.one_apply, Matrix.mul_apply,
      Fintype.sum_unique]
    simp only [f, ContinuousLinearMap.coe_coe,
      OrthonormalBasis.coe_toBasis_repr_apply, OrthonormalBasis.coe_toBasis,
      EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply, Matrix.replicateCol_apply,
      Matrix.replicateRow_apply, B, u, w]
    by_cases hij : i = j
    · subst hij
      simp [mul_comm]
    · simp [hij, mul_comm]
  rw [hDet, hMat, Matrix.det_one_add_replicateCol_mul_replicateRow]
  have hDot : w ⬝ᵥ u = φ v := by
    have hv : v = ∑ j : Fin 3, u j • B j := by
      ext i
      simp [B, u, EuclideanSpace.basisFun_apply, PiLp.single_apply, Fin.sum_univ_three]
      fin_cases i <;> simp
    conv_rhs => rw [hv, map_sum]
    simp only [dotProduct, map_smul, smul_eq_mul, w, mul_comm]
  rw [hDot]

def flatShift (ζ : Cartesian → ℝ) (t : Transverse) (z : Cartesian) : Cartesian :=
  z + ζ z • horizVecL t

def flatShiftDeriv (ζ : Cartesian → ℝ) (t : Transverse) (z : Cartesian) : Tensor :=
  ContinuousLinearMap.id ℝ Cartesian + (fderiv ℝ ζ z).smulRight (horizVecL t)

def flatShiftDet (ζ : Cartesian → ℝ) (t : Transverse) (z : Cartesian) : ℝ :=
  1 + fderiv ℝ ζ z (horizVecL t)

def flatShiftInvLin (ζ : Cartesian → ℝ) (t : Transverse) (z : Cartesian) : Tensor :=
  ContinuousLinearMap.id ℝ Cartesian -
    (flatShiftDet ζ t z)⁻¹ • ((fderiv ℝ ζ z).smulRight (horizVecL t))

@[simp] theorem flatShift_zero (ζ : Cartesian → ℝ) (z : Cartesian) :
    flatShift ζ 0 z = z := by
  simp [flatShift]

@[simp] theorem flatShiftDeriv_zero (ζ : Cartesian → ℝ) (z : Cartesian) :
    flatShiftDeriv ζ 0 z = ContinuousLinearMap.id ℝ Cartesian := by
  ext v
  simp [flatShiftDeriv]

@[simp] theorem flatShiftDet_zero (ζ : Cartesian → ℝ) (z : Cartesian) :
    flatShiftDet ζ 0 z = 1 := by
  simp [flatShiftDet]

@[simp] theorem flatShiftInvLin_zero (ζ : Cartesian → ℝ) (z : Cartesian) :
    flatShiftInvLin ζ 0 z = ContinuousLinearMap.id ℝ Cartesian := by
  ext v
  simp [flatShiftInvLin]

@[simp] theorem flatShift_third (ζ : Cartesian → ℝ) (t : Transverse) (z : Cartesian) :
    (flatShift ζ t z) 2 = z 2 := by
  simp [flatShift]

theorem flatShift_eq_of_notMem_tsupport {ζ : Cartesian → ℝ} {t : Transverse} {z : Cartesian}
    (hz : z ∉ tsupport ζ) : flatShift ζ t z = z := by
  simp [flatShift, image_eq_zero_of_notMem_tsupport hz]

theorem flatShift_eq_add_of_nhds {ζ : Cartesian → ℝ} {t : Transverse} {z : Cartesian}
    (hz : ζ z = 1) : flatShift ζ t z = z + horizVecL t := by
  simp [flatShift, hz]

theorem contDiff_flatShift {ζ : Cartesian → ℝ} (hζ : ContDiff ℝ ∞ ζ) :
    ContDiff ℝ ∞ (fun p : Transverse × Cartesian => flatShift ζ p.1 p.2) :=
  contDiff_snd.add ((hζ.comp contDiff_snd).smul (horizVecL.contDiff.comp contDiff_fst))

theorem contDiff_flatShiftDeriv {ζ : Cartesian → ℝ} (hζ : ContDiff ℝ ∞ ζ) :
    ContDiff ℝ ∞ (fun p : Transverse × Cartesian => flatShiftDeriv ζ p.1 p.2) := by
  let B : (Cartesian →L[ℝ] ℝ) →L[ℝ] Cartesian →L[ℝ] Tensor :=
    ContinuousLinearMap.smulRightL ℝ Cartesian Cartesian
  have hD : ContDiff ℝ ∞ (fun p : Transverse × Cartesian => fderiv ℝ ζ p.2) :=
    (hζ.fderiv_right (by simp)).comp contDiff_snd
  have hRank : ContDiff ℝ ∞ (fun p : Transverse × Cartesian =>
      (fderiv ℝ ζ p.2).smulRight (horizVecL p.1)) := by
    have hEq : (fun p : Transverse × Cartesian => (fderiv ℝ ζ p.2).smulRight (horizVecL p.1)) =
        fun p => B (fderiv ℝ ζ p.2) (horizVecL p.1) := rfl
    rw [hEq]
    exact (B.contDiff.comp hD).clm_apply (horizVecL.contDiff.comp contDiff_fst)
  exact contDiff_const.add hRank

theorem contDiff_flatShiftDet {ζ : Cartesian → ℝ} (hζ : ContDiff ℝ ∞ ζ) :
    ContDiff ℝ ∞ (fun p : Transverse × Cartesian => flatShiftDet ζ p.1 p.2) :=
  contDiff_const.add
    (((hζ.fderiv_right (by simp)).comp contDiff_snd).clm_apply
      (horizVecL.contDiff.comp contDiff_fst))

theorem contDiffOn_flatShiftInvLin {ζ : Cartesian → ℝ} (hζ : ContDiff ℝ ∞ ζ)
    {s : Set (Transverse × Cartesian)}
    (hs : ∀ p ∈ s, flatShiftDet ζ p.1 p.2 ≠ 0) :
    ContDiffOn ℝ ∞ (fun p : Transverse × Cartesian => flatShiftInvLin ζ p.1 p.2) s := by
  let B : (Cartesian →L[ℝ] ℝ) →L[ℝ] Cartesian →L[ℝ] Tensor :=
    ContinuousLinearMap.smulRightL ℝ Cartesian Cartesian
  have hD : ContDiff ℝ ∞ (fun p : Transverse × Cartesian => fderiv ℝ ζ p.2) :=
    (hζ.fderiv_right (by simp)).comp contDiff_snd
  have hRank : ContDiff ℝ ∞ (fun p : Transverse × Cartesian =>
      (fderiv ℝ ζ p.2).smulRight (horizVecL p.1)) := by
    have hEq : (fun p : Transverse × Cartesian => (fderiv ℝ ζ p.2).smulRight (horizVecL p.1)) =
        fun p => B (fderiv ℝ ζ p.2) (horizVecL p.1) := rfl
    rw [hEq]
    exact (B.contDiff.comp hD).clm_apply (horizVecL.contDiff.comp contDiff_fst)
  have hInv : ContDiffOn ℝ ∞ (fun p : Transverse × Cartesian => (flatShiftDet ζ p.1 p.2)⁻¹) s :=
    (contDiff_flatShiftDet hζ).contDiffOn.inv hs
  exact contDiff_const.contDiffOn.sub (hInv.smul hRank.contDiffOn)

theorem hasFDerivAt_flatShift {ζ : Cartesian → ℝ} (hζ : ContDiff ℝ ∞ ζ)
    (t : Transverse) (z : Cartesian) :
    HasFDerivAt (flatShift ζ t) (flatShiftDeriv ζ t z) z := by
  have hZ : HasFDerivAt ζ (fderiv ℝ ζ z) z := (hζ.differentiable (by simp) z).hasFDerivAt
  have hSum : HasFDerivAt (fun y => id y + ζ y • horizVecL t) (flatShiftDeriv ζ t z) z := by
    simpa only [flatShiftDeriv] using (hasFDerivAt_id z).fun_add (hZ.smul_const (horizVecL t))
  exact hSum.congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)

theorem flatShiftDet_eq_det (ζ : Cartesian → ℝ) (t : Transverse) (z : Cartesian) :
    (flatShiftDeriv ζ t z).det = flatShiftDet ζ t z :=
  det_id_add_smulRight (fderiv ℝ ζ z) (horizVecL t)

theorem flatShiftDeriv_comp_flatShiftInvLin {ζ : Cartesian → ℝ} {t : Transverse} {z : Cartesian}
    (hDet : flatShiftDet ζ t z ≠ 0) :
    (flatShiftDeriv ζ t z).comp (flatShiftInvLin ζ t z) = ContinuousLinearMap.id ℝ Cartesian := by
  ext v i
  simp only [flatShiftDeriv, flatShiftInvLin, ContinuousLinearMap.comp_apply,
    add_apply, sub_apply, ContinuousLinearMap.id_apply,
    smul_apply, ContinuousLinearMap.smulRight_apply, map_sub, map_smul,
    smul_eq_mul, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply]
  change _ = v i
  have hEq : flatShiftDet ζ t z = 1 + (fderiv ℝ ζ z) (horizVecL t) := rfl
  field_simp [hDet]
  rw [hEq]
  ring

theorem flatShiftInvLin_comp_flatShiftDeriv {ζ : Cartesian → ℝ} {t : Transverse} {z : Cartesian}
    (hDet : flatShiftDet ζ t z ≠ 0) :
    (flatShiftInvLin ζ t z).comp (flatShiftDeriv ζ t z) = ContinuousLinearMap.id ℝ Cartesian := by
  ext v i
  simp only [flatShiftDeriv, flatShiftInvLin, ContinuousLinearMap.comp_apply,
    add_apply, sub_apply, ContinuousLinearMap.id_apply,
    smul_apply, ContinuousLinearMap.smulRight_apply, map_add, map_smul,
    smul_eq_mul, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply]
  change _ = v i
  have hEq : flatShiftDet ζ t z = 1 + (fderiv ℝ ζ z) (horizVecL t) := rfl
  field_simp [hDet]
  rw [hEq]
  ring

theorem exists_fderiv_bound_of_hasCompactSupport {ζ : Cartesian → ℝ}
    (hζ_cd : ContDiff ℝ ∞ ζ) (hζ_c : HasCompactSupport ζ) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ z, ‖fderiv ℝ ζ z‖ ≤ M := by
  have hCont : Continuous (fun z : Cartesian => ‖fderiv ℝ ζ z‖) :=
    (hζ_cd.continuous_fderiv (by simp)).norm
  have hBdd : BddAbove ((fun z : Cartesian => ‖fderiv ℝ ζ z‖) '' tsupport ζ) :=
    (hζ_c.image hCont).bddAbove
  refine ⟨max 1 (sSup ((fun z : Cartesian => ‖fderiv ℝ ζ z‖) '' tsupport ζ)), le_max_left _ _, ?_⟩
  intro z
  by_cases hz : z ∈ tsupport ζ
  · exact (le_csSup hBdd ⟨z, hz, rfl⟩).trans (le_max_right _ _)
  · have hZero : ζ =ᶠ[𝓝 z] 0 := notMem_tsupport_iff_eventuallyEq.mp hz
    have hDeriv : fderiv ℝ ζ z = 0 := by
      simpa using hZero.fderiv_eq
    rw [hDeriv, norm_zero]
    exact le_trans zero_le_one (le_max_left _ _)

theorem flatShiftDet_bounds {ζ : Cartesian → ℝ} {M : ℝ}
    (hM : ∀ z, ‖fderiv ℝ ζ z‖ ≤ M) {t : Transverse} (ht : M * ‖t‖ < 1 / 2) (z : Cartesian) :
    1 / 2 < flatShiftDet ζ t z ∧ flatShiftDet ζ t z < 3 / 2 := by
  have hNorm : |fderiv ℝ ζ z (horizVecL t)| ≤ M * ‖t‖ := by
    calc
      |fderiv ℝ ζ z (horizVecL t)| ≤ ‖fderiv ℝ ζ z‖ * ‖horizVecL t‖ :=
        (fderiv ℝ ζ z).le_opNorm _
      _ ≤ M * ‖t‖ := by
          rw [norm_horizVecL]
          exact mul_le_mul_of_nonneg_right (hM z) (norm_nonneg t)
  have hAbs := abs_lt.mp (hNorm.trans_lt ht)
  constructor <;> dsimp only [flatShiftDet] <;> linarith

theorem contracting_flatShift {ζ : Cartesian → ℝ} (hζ_cd : ContDiff ℝ ∞ ζ) {M : ℝ}
    (hM : ∀ z, ‖fderiv ℝ ζ z‖ ≤ M) {t : Transverse} (ht : M * ‖t‖ ≤ 1 / 2) (w : Cartesian) :
    ContractingWith (1 / 2 : ℝ≥0) (fun z => w - ζ z • horizVecL t) := by
  refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun z₁ z₂ => ?_⟩
  let g : Cartesian → Cartesian := fun z => ζ z • horizVecL t
  have hg_diff (z : Cartesian) : DifferentiableAt ℝ g z :=
    ((hζ_cd.differentiable (by simp) z).smul_const (horizVecL t))
  have hg_bound (z : Cartesian) : ‖fderiv ℝ g z‖ ≤ 1 / 2 := by
    have hF : fderiv ℝ g z = (fderiv ℝ ζ z).smulRight (horizVecL t) :=
      ((hζ_cd.differentiable (by simp) z).hasFDerivAt.smul_const (horizVecL t)).fderiv
    rw [hF]
    have hSmulLe : ‖(fderiv ℝ ζ z).smulRight (horizVecL t)‖ ≤ ‖fderiv ℝ ζ z‖ * ‖horizVecL t‖ := by
      refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (norm_nonneg _) (norm_nonneg _))
        fun v => ?_
      rw [ContinuousLinearMap.smulRight_apply, norm_smul, Real.norm_eq_abs]
      exact (mul_le_mul_of_nonneg_right ((fderiv ℝ ζ z).le_opNorm v) (norm_nonneg _)).trans_eq
        (by ring)
    calc
      ‖(fderiv ℝ ζ z).smulRight (horizVecL t)‖ ≤ ‖fderiv ℝ ζ z‖ * ‖horizVecL t‖ := hSmulLe
      _ ≤ M * ‖t‖ := by
          rw [norm_horizVecL]
          exact mul_le_mul_of_nonneg_right (hM z) (norm_nonneg t)
      _ ≤ 1 / 2 := ht
  have hMVT := convex_univ.norm_image_sub_le_of_norm_fderiv_le
    (fun z _ => hg_diff z) (fun z _ => hg_bound z) trivial trivial (x := z₂) (y := z₁)
  have hDiffEq : (w - ζ z₁ • horizVecL t) - (w - ζ z₂ • horizVecL t) = -(g z₁ - g z₂) := by
    dsimp only [g]
    abel
  rw [dist_eq_norm, hDiffEq, norm_neg]
  simpa [dist_eq_norm] using hMVT

def flatInvShift {ζ : Cartesian → ℝ} (hζ_cd : ContDiff ℝ ∞ ζ) {M : ℝ}
    (hM : ∀ z, ‖fderiv ℝ ζ z‖ ≤ M) {t : Transverse} (ht : M * ‖t‖ ≤ 1 / 2) (w : Cartesian) :
    Cartesian :=
  (contracting_flatShift hζ_cd hM ht w).fixedPoint _

theorem flatShift_flatInvShift {ζ : Cartesian → ℝ} (hζ_cd : ContDiff ℝ ∞ ζ) {M : ℝ}
    (hM : ∀ z, ‖fderiv ℝ ζ z‖ ≤ M) {t : Transverse} (ht : M * ‖t‖ ≤ 1 / 2) (w : Cartesian) :
    flatShift ζ t (flatInvShift hζ_cd hM ht w) = w := by
  have hFix := (contracting_flatShift hζ_cd hM ht w).fixedPoint_isFixedPt
  change w - ζ (flatInvShift hζ_cd hM ht w) • horizVecL t = flatInvShift hζ_cd hM ht w at hFix
  rw [flatShift]
  calc
    flatInvShift hζ_cd hM ht w + ζ (flatInvShift hζ_cd hM ht w) • horizVecL t =
        (w - ζ (flatInvShift hζ_cd hM ht w) • horizVecL t) +
          ζ (flatInvShift hζ_cd hM ht w) • horizVecL t := by
        nth_rw 1 [← hFix]
    _ = w := sub_add_cancel _ _

theorem flatInvShift_flatShift {ζ : Cartesian → ℝ} (hζ_cd : ContDiff ℝ ∞ ζ) {M : ℝ}
    (hM : ∀ z, ‖fderiv ℝ ζ z‖ ≤ M) {t : Transverse} (ht : M * ‖t‖ ≤ 1 / 2) (z : Cartesian) :
    flatInvShift hζ_cd hM ht (flatShift ζ t z) = z := by
  refine ((contracting_flatShift hζ_cd hM ht (flatShift ζ t z)).fixedPoint_unique ?_).symm
  change flatShift ζ t z - ζ z • horizVecL t = z
  simp [flatShift]

theorem lipschitz_flatInvShift {ζ : Cartesian → ℝ} (hζ_cd : ContDiff ℝ ∞ ζ) {M : ℝ}
    (hM : ∀ z, ‖fderiv ℝ ζ z‖ ≤ M) {t : Transverse} (ht : M * ‖t‖ ≤ 1 / 2) :
    LipschitzWith 2 (flatInvShift hζ_cd hM ht) := by
  refine LipschitzWith.of_dist_le_mul fun w₁ w₂ => ?_
  let z₁ := flatInvShift hζ_cd hM ht w₁
  let z₂ := flatInvShift hζ_cd hM ht w₂
  have hFix₁ : w₁ - ζ z₁ • horizVecL t = z₁ :=
    (contracting_flatShift hζ_cd hM ht w₁).fixedPoint_isFixedPt
  have hFix₂ : w₂ - ζ z₂ • horizVecL t = z₂ :=
    (contracting_flatShift hζ_cd hM ht w₂).fixedPoint_isFixedPt
  have hLip := (contracting_flatShift hζ_cd hM ht w₁).2.dist_le_mul z₁ z₂
  have hEst : dist z₁ z₂ ≤ dist w₁ w₂ + (1 / 2 : ℝ) * dist z₁ z₂ := by
    calc
      dist z₁ z₂ = dist (w₁ - ζ z₁ • horizVecL t) (w₂ - ζ z₂ • horizVecL t) := by
        rw [hFix₁, hFix₂]
      _ ≤ dist (w₁ - ζ z₁ • horizVecL t) (w₁ - ζ z₂ • horizVecL t) +
          dist (w₁ - ζ z₂ • horizVecL t) (w₂ - ζ z₂ • horizVecL t) := dist_triangle _ _ _
      _ ≤ (1 / 2 : ℝ) * dist z₁ z₂ + dist w₁ w₂ := by
          gcongr
          · simpa using hLip
          · simp [dist_eq_norm, sub_eq_add_neg]
      _ = dist w₁ w₂ + (1 / 2 : ℝ) * dist z₁ z₂ := add_comm _ _
  change dist z₁ z₂ ≤ 2 * dist w₁ w₂
  linarith

def flatShiftHomeo {ζ : Cartesian → ℝ} (hζ_cd : ContDiff ℝ ∞ ζ) {M : ℝ}
    (hM : ∀ z, ‖fderiv ℝ ζ z‖ ≤ M) {t : Transverse} (ht : M * ‖t‖ < 1 / 2) :
    Cartesian ≃ₜ Cartesian where
  toFun := flatShift ζ t
  invFun := flatInvShift hζ_cd hM ht.le
  left_inv := flatInvShift_flatShift hζ_cd hM ht.le
  right_inv := flatShift_flatInvShift hζ_cd hM ht.le
  continuous_toFun := (contDiff_flatShift hζ_cd).continuous.comp (continuous_const.prodMk continuous_id)
  continuous_invFun := (lipschitz_flatInvShift hζ_cd hM ht.le).continuous

def flatShiftEquivLin {ζ : Cartesian → ℝ} {M : ℝ} (hM : ∀ z, ‖fderiv ℝ ζ z‖ ≤ M)
    {t : Transverse} (ht : M * ‖t‖ < 1 / 2) (z : Cartesian) : Cartesian ≃L[ℝ] Cartesian :=
  have hDet : flatShiftDet ζ t z ≠ 0 :=
    ne_of_gt (lt_trans (by norm_num) (flatShiftDet_bounds hM ht z).1)
  ContinuousLinearEquiv.equivOfInverse
    (flatShiftDeriv ζ t z) (flatShiftInvLin ζ t z)
    (fun v => by simpa using congrArg (fun L : Tensor => L v) (flatShiftInvLin_comp_flatShiftDeriv hDet))
    (fun v => by simpa using congrArg (fun L : Tensor => L v) (flatShiftDeriv_comp_flatShiftInvLin hDet))

theorem contDiff_flatInvShift {ζ : Cartesian → ℝ} (hζ_cd : ContDiff ℝ ∞ ζ) {M : ℝ}
    (hM : ∀ z, ‖fderiv ℝ ζ z‖ ≤ M) {t : Transverse} (ht : M * ‖t‖ < 1 / 2) :
    ContDiff ℝ ∞ (flatInvShift hζ_cd hM ht.le) := by
  let H := flatShiftHomeo hζ_cd hM ht
  have hF : ∀ z, HasFDerivAt H (flatShiftEquivLin hM ht z : Tensor) z :=
    fun z => hasFDerivAt_flatShift hζ_cd t z
  have hC : ContDiff ℝ ∞ (H : Cartesian → Cartesian) :=
    (contDiff_flatShift hζ_cd).comp (contDiff_const.prodMk contDiff_id)
  exact H.contDiff_symm hF hC

def physShift (a : Transverse → ℝ) (ζ : Cartesian → ℝ) (t : Transverse) (y : Cartesian) :
    Cartesian :=
  shear a (flatShift ζ t (unshear a y))

def physShiftDeriv {a : Transverse → ℝ} (ζ : Cartesian → ℝ) (t : Transverse) (y : Cartesian) :
    Tensor :=
  (fderiv ℝ (shear a) (flatShift ζ t (unshear a y))).comp
    ((flatShiftDeriv ζ t (unshear a y)).comp (fderiv ℝ (unshear a) y))

def physShiftInvLin (a : Transverse → ℝ) (ζ : Cartesian → ℝ) (t : Transverse) (y : Cartesian) :
    Tensor :=
  (fderiv ℝ (shear a) (unshear a y)).comp
    ((flatShiftInvLin ζ t (unshear a y)).comp (fderiv ℝ (unshear a) (physShift a ζ t y)))

def physShiftDet (a : Transverse → ℝ) (ζ : Cartesian → ℝ) (t : Transverse) (y : Cartesian) : ℝ :=
  flatShiftDet ζ t (unshear a y)

@[simp] theorem physShift_zero (a : Transverse → ℝ) (ζ : Cartesian → ℝ) (y : Cartesian) :
    physShift a ζ 0 y = y := by
  simp [physShift, shear_unshear]

@[simp] theorem physShiftDet_zero (a : Transverse → ℝ) (ζ : Cartesian → ℝ) (y : Cartesian) :
    physShiftDet a ζ 0 y = 1 := by
  simp [physShiftDet]

theorem fderiv_shear_comp_unshear {a : Transverse → ℝ} (ha : ContDiff ℝ ∞ a) (y : Cartesian) :
    (fderiv ℝ (shear a) (unshear a y)).comp (fderiv ℝ (unshear a) y) =
      ContinuousLinearMap.id ℝ Cartesian := by
  have h1 : HasFDerivAt (shear a) (fderiv ℝ (shear a) (unshear a y)) (unshear a y) :=
    ((contDiff_shear ha).differentiable (by simp) _).hasFDerivAt
  have h2 : HasFDerivAt (unshear a) (fderiv ℝ (unshear a) y) y :=
    ((contDiff_unshear ha).differentiable (by simp) _).hasFDerivAt
  have hComp : HasFDerivAt (fun x => shear a (unshear a x))
      ((fderiv ℝ (shear a) (unshear a y)).comp (fderiv ℝ (unshear a) y)) y := h1.comp y h2
  have hId : (fun x => shear a (unshear a x)) = id := funext (shear_unshear a)
  rw [hId] at hComp
  exact hComp.unique (hasFDerivAt_id y)

theorem fderiv_unshear_comp_shear {a : Transverse → ℝ} (ha : ContDiff ℝ ∞ a) (z : Cartesian) :
    (fderiv ℝ (unshear a) (shear a z)).comp (fderiv ℝ (shear a) z) =
      ContinuousLinearMap.id ℝ Cartesian := by
  have h1 : HasFDerivAt (unshear a) (fderiv ℝ (unshear a) (shear a z)) (shear a z) :=
    ((contDiff_unshear ha).differentiable (by simp) _).hasFDerivAt
  have h2 : HasFDerivAt (shear a) (fderiv ℝ (shear a) z) z :=
    ((contDiff_shear ha).differentiable (by simp) _).hasFDerivAt
  have hComp : HasFDerivAt (fun x => unshear a (shear a x))
      ((fderiv ℝ (unshear a) (shear a z)).comp (fderiv ℝ (shear a) z)) z := h1.comp z h2
  have hId : (fun x => unshear a (shear a x)) = id := funext (unshear_shear a)
  rw [hId] at hComp
  exact hComp.unique (hasFDerivAt_id z)

@[simp] theorem physShiftInvLin_zero {a : Transverse → ℝ} (ha : ContDiff ℝ ∞ a)
    (ζ : Cartesian → ℝ) (y : Cartesian) :
    physShiftInvLin a ζ 0 y = ContinuousLinearMap.id ℝ Cartesian := by
  simp only [physShiftInvLin, flatShiftInvLin_zero, physShift_zero, ContinuousLinearMap.id_comp]
  exact fderiv_shear_comp_unshear ha y

theorem physShiftDeriv_comp_invLin {a : Transverse → ℝ} (ha : ContDiff ℝ ∞ a) {ζ : Cartesian → ℝ}
    {t : Transverse} {y : Cartesian} (hDet : physShiftDet a ζ t y ≠ 0) :
    (physShiftDeriv ζ t y (a := a)).comp (physShiftInvLin a ζ t y) =
      ContinuousLinearMap.id ℝ Cartesian := by
  dsimp only [physShiftDeriv, physShiftInvLin, physShift]
  calc
    (fderiv ℝ (shear a) (flatShift ζ t (unshear a y))).comp
        (((flatShiftDeriv ζ t (unshear a y)).comp (fderiv ℝ (unshear a) y)).comp
          ((fderiv ℝ (shear a) (unshear a y)).comp
            ((flatShiftInvLin ζ t (unshear a y)).comp
              (fderiv ℝ (unshear a) (shear a (flatShift ζ t (unshear a y))))))) =
        (fderiv ℝ (shear a) (flatShift ζ t (unshear a y))).comp
          ((flatShiftDeriv ζ t (unshear a y)).comp
            (((fderiv ℝ (unshear a) y).comp (fderiv ℝ (shear a) (unshear a y))).comp
              ((flatShiftInvLin ζ t (unshear a y)).comp
                (fderiv ℝ (unshear a) (shear a (flatShift ζ t (unshear a y))))))) := by
        simp only [ContinuousLinearMap.comp_assoc]
    _ = (fderiv ℝ (shear a) (flatShift ζ t (unshear a y))).comp
          ((flatShiftDeriv ζ t (unshear a y)).comp
            ((flatShiftInvLin ζ t (unshear a y)).comp
              (fderiv ℝ (unshear a) (shear a (flatShift ζ t (unshear a y)))))) := by
        have hId : (fderiv ℝ (unshear a) y).comp (fderiv ℝ (shear a) (unshear a y)) =
            ContinuousLinearMap.id ℝ Cartesian := by
          simpa [shear_unshear] using fderiv_unshear_comp_shear ha (unshear a y)
        rw [hId, ContinuousLinearMap.id_comp]
    _ = (fderiv ℝ (shear a) (flatShift ζ t (unshear a y))).comp
          (((flatShiftDeriv ζ t (unshear a y)).comp (flatShiftInvLin ζ t (unshear a y))).comp
            (fderiv ℝ (unshear a) (shear a (flatShift ζ t (unshear a y))))) := by
        simp only [ContinuousLinearMap.comp_assoc]
    _ = (fderiv ℝ (shear a) (flatShift ζ t (unshear a y))).comp
          (fderiv ℝ (unshear a) (shear a (flatShift ζ t (unshear a y)))) := by
        rw [flatShiftDeriv_comp_flatShiftInvLin hDet, ContinuousLinearMap.id_comp]
    _ = ContinuousLinearMap.id ℝ Cartesian := by
        simpa [unshear_shear] using fderiv_shear_comp_unshear ha (shear a (flatShift ζ t (unshear a y)))

theorem physShiftInvLin_comp_deriv {a : Transverse → ℝ} (ha : ContDiff ℝ ∞ a) {ζ : Cartesian → ℝ}
    {t : Transverse} {y : Cartesian} (hDet : physShiftDet a ζ t y ≠ 0) :
    (physShiftInvLin a ζ t y).comp (physShiftDeriv (a := a) ζ t y) =
      ContinuousLinearMap.id ℝ Cartesian := by
  dsimp only [physShiftInvLin, physShiftDeriv, physShift]
  calc
    (fderiv ℝ (shear a) (unshear a y)).comp
        (((flatShiftInvLin ζ t (unshear a y)).comp
          (fderiv ℝ (unshear a) (shear a (flatShift ζ t (unshear a y))))).comp
          ((fderiv ℝ (shear a) (flatShift ζ t (unshear a y))).comp
            ((flatShiftDeriv ζ t (unshear a y)).comp (fderiv ℝ (unshear a) y)))) =
        (fderiv ℝ (shear a) (unshear a y)).comp
          ((flatShiftInvLin ζ t (unshear a y)).comp
            (((fderiv ℝ (unshear a) (shear a (flatShift ζ t (unshear a y)))).comp
              (fderiv ℝ (shear a) (flatShift ζ t (unshear a y)))).comp
              ((flatShiftDeriv ζ t (unshear a y)).comp (fderiv ℝ (unshear a) y)))) := by
        simp only [ContinuousLinearMap.comp_assoc]
    _ = (fderiv ℝ (shear a) (unshear a y)).comp
          (((flatShiftInvLin ζ t (unshear a y)).comp (flatShiftDeriv ζ t (unshear a y))).comp
            (fderiv ℝ (unshear a) y)) := by
        rw [fderiv_unshear_comp_shear ha, ContinuousLinearMap.id_comp, ContinuousLinearMap.comp_assoc]
    _ = ContinuousLinearMap.id ℝ Cartesian := by
        rw [flatShiftInvLin_comp_flatShiftDeriv hDet, ContinuousLinearMap.id_comp]
        exact fderiv_shear_comp_unshear ha y

theorem contDiff_physShift {a : Transverse → ℝ} (ha : ContDiff ℝ ∞ a)
    {ζ : Cartesian → ℝ} (hζ : ContDiff ℝ ∞ ζ) :
    ContDiff ℝ ∞ (fun p : Transverse × Cartesian => physShift a ζ p.1 p.2) :=
  (contDiff_shear ha).comp ((contDiff_flatShift hζ).comp
    (contDiff_fst.prodMk ((contDiff_unshear ha).comp contDiff_snd)))

theorem contDiff_physShiftDet {a : Transverse → ℝ} (ha : ContDiff ℝ ∞ a)
    {ζ : Cartesian → ℝ} (hζ : ContDiff ℝ ∞ ζ) :
    ContDiff ℝ ∞ (fun p : Transverse × Cartesian => physShiftDet a ζ p.1 p.2) :=
  (contDiff_flatShiftDet hζ).comp (contDiff_fst.prodMk ((contDiff_unshear ha).comp contDiff_snd))

theorem physShiftInvLin_eq_sub {a : Transverse → ℝ} (ζ : Cartesian → ℝ) (t : Transverse)
    (y : Cartesian) :
    physShiftInvLin a ζ t y =
      (fderiv ℝ (shear a) (unshear a y)).comp (fderiv ℝ (unshear a) (physShift a ζ t y)) -
        (physShiftDet a ζ t y)⁻¹ •
          ((fderiv ℝ (shear a) (unshear a y)).comp
            (((fderiv ℝ ζ (unshear a y)).smulRight (horizVecL t)).comp
              (fderiv ℝ (unshear a) (physShift a ζ t y)))) := by
  ext v
  simp [physShiftInvLin, flatShiftInvLin, physShiftDet]

theorem contDiffOn_physShiftInvLin {a : Transverse → ℝ} (ha : ContDiff ℝ ∞ a)
    {ζ : Cartesian → ℝ} (hζ : ContDiff ℝ ∞ ζ) {s : Set (Transverse × Cartesian)}
    (hs : ∀ p ∈ s, physShiftDet a ζ p.1 p.2 ≠ 0) :
    ContDiffOn ℝ ∞ (fun p : Transverse × Cartesian => physShiftInvLin a ζ p.1 p.2) s := by
  have hEq : (fun p : Transverse × Cartesian => physShiftInvLin a ζ p.1 p.2) =
      fun p =>
        (fderiv ℝ (shear a) (unshear a p.2)).comp
            (fderiv ℝ (unshear a) (physShift a ζ p.1 p.2)) -
          (physShiftDet a ζ p.1 p.2)⁻¹ •
            ((fderiv ℝ (shear a) (unshear a p.2)).comp
              (((fderiv ℝ ζ (unshear a p.2)).smulRight (horizVecL p.1)).comp
                (fderiv ℝ (unshear a) (physShift a ζ p.1 p.2)))) :=
    funext fun p => physShiftInvLin_eq_sub ζ p.1 p.2
  rw [hEq]
  have hS1 : ContDiff ℝ ∞ (fun p : Transverse × Cartesian =>
      fderiv ℝ (shear a) (unshear a p.2)) :=
    ((contDiff_shear ha).fderiv_right (by simp)).comp ((contDiff_unshear ha).comp contDiff_snd)
  let B : (Cartesian →L[ℝ] ℝ) →L[ℝ] Cartesian →L[ℝ] Tensor :=
    ContinuousLinearMap.smulRightL ℝ Cartesian Cartesian
  have hD : ContDiff ℝ ∞ (fun p : Transverse × Cartesian => fderiv ℝ ζ (unshear a p.2)) :=
    (hζ.fderiv_right (by simp)).comp ((contDiff_unshear ha).comp contDiff_snd)
  have hRank : ContDiff ℝ ∞ (fun p : Transverse × Cartesian =>
      (fderiv ℝ ζ (unshear a p.2)).smulRight (horizVecL p.1)) := by
    have hEqR : (fun p : Transverse × Cartesian =>
        (fderiv ℝ ζ (unshear a p.2)).smulRight (horizVecL p.1)) =
        fun p => B (fderiv ℝ ζ (unshear a p.2)) (horizVecL p.1) := rfl
    rw [hEqR]
    exact (B.contDiff.comp hD).clm_apply (horizVecL.contDiff.comp contDiff_fst)
  have hS3 : ContDiff ℝ ∞ (fun p : Transverse × Cartesian =>
      fderiv ℝ (unshear a) (physShift a ζ p.1 p.2)) :=
    ((contDiff_unshear ha).fderiv_right (by simp)).comp (contDiff_physShift ha hζ)
  have hT1 : ContDiff ℝ ∞ (fun p : Transverse × Cartesian =>
      (fderiv ℝ (shear a) (unshear a p.2)).comp (fderiv ℝ (unshear a) (physShift a ζ p.1 p.2))) :=
    hS1.clm_comp hS3
  have hT2 : ContDiff ℝ ∞ (fun p : Transverse × Cartesian =>
      (fderiv ℝ (shear a) (unshear a p.2)).comp
        (((fderiv ℝ ζ (unshear a p.2)).smulRight (horizVecL p.1)).comp
          (fderiv ℝ (unshear a) (physShift a ζ p.1 p.2)))) :=
    hS1.clm_comp (hRank.clm_comp hS3)
  have hInv : ContDiffOn ℝ ∞ (fun p : Transverse × Cartesian => (physShiftDet a ζ p.1 p.2)⁻¹) s :=
    (contDiff_physShiftDet ha hζ).contDiffOn.inv hs
  exact hT1.contDiffOn.sub (hInv.smul hT2.contDiffOn)

def physShiftHomeo {a : Transverse → ℝ} (ha : ContDiff ℝ ∞ a) {ζ : Cartesian → ℝ}
    (hζ_cd : ContDiff ℝ ∞ ζ) {M : ℝ} (hM : ∀ z, ‖fderiv ℝ ζ z‖ ≤ M)
    {t : Transverse} (ht : M * ‖t‖ < 1 / 2) : Cartesian ≃ₜ Cartesian :=
  ((shearHomeomorph ha).symm.trans (flatShiftHomeo hζ_cd hM ht)).trans (shearHomeomorph ha)

theorem physShiftHomeo_apply {a : Transverse → ℝ} (ha : ContDiff ℝ ∞ a) {ζ : Cartesian → ℝ}
    (hζ_cd : ContDiff ℝ ∞ ζ) {M : ℝ} (hM : ∀ z, ‖fderiv ℝ ζ z‖ ≤ M)
    {t : Transverse} (ht : M * ‖t‖ < 1 / 2) (y : Cartesian) :
    physShiftHomeo ha hζ_cd hM ht y = physShift a ζ t y := rfl

theorem hasFDerivAt_physShift {a : Transverse → ℝ} (ha : ContDiff ℝ ∞ a)
    {ζ : Cartesian → ℝ} (hζ : ContDiff ℝ ∞ ζ) (t : Transverse) (y : Cartesian) :
    HasFDerivAt (physShift a ζ t) (physShiftDeriv (a := a) ζ t y) y := by
  have h1 := ((contDiff_shear ha).differentiable (by simp) (flatShift ζ t (unshear a y))).hasFDerivAt
  have h2 := hasFDerivAt_flatShift hζ t (unshear a y)
  have h3 := ((contDiff_unshear ha).differentiable (by simp) y).hasFDerivAt
  exact h1.comp y (h2.comp y h3)

theorem contDiff_physShiftHomeo_symm {a : Transverse → ℝ} (ha : ContDiff ℝ ∞ a)
    {ζ : Cartesian → ℝ} (hζ_cd : ContDiff ℝ ∞ ζ) {M : ℝ} (hM : ∀ z, ‖fderiv ℝ ζ z‖ ≤ M)
    {t : Transverse} (ht : M * ‖t‖ < 1 / 2) :
    ContDiff ℝ ∞ (physShiftHomeo ha hζ_cd hM ht).symm := by
  have hEq : ((physShiftHomeo ha hζ_cd hM ht).symm : Cartesian → Cartesian) =
      fun x => shear a (flatInvShift hζ_cd hM ht.le (unshear a x)) := rfl
  rw [hEq]
  exact (contDiff_shear ha).comp
    ((contDiff_flatInvShift hζ_cd hM ht).comp (contDiff_unshear ha))

theorem hasFDerivAt_physShiftHomeo_symm {a : Transverse → ℝ} (ha : ContDiff ℝ ∞ a)
    {ζ : Cartesian → ℝ} (hζ_cd : ContDiff ℝ ∞ ζ) {M : ℝ} (hM : ∀ z, ‖fderiv ℝ ζ z‖ ≤ M)
    {t : Transverse} (ht : M * ‖t‖ < 1 / 2) (y : Cartesian) :
    HasFDerivAt (physShiftHomeo ha hζ_cd hM ht).symm
      (physShiftInvLin a ζ t y) (physShift a ζ t y) := by
  let H := physShiftHomeo ha hζ_cd hM ht
  have hSymmDiff : DifferentiableAt ℝ H.symm (H y) :=
    (contDiff_physShiftHomeo_symm ha hζ_cd hM ht).differentiable (by simp) (H y)
  have hComp : HasFDerivAt (fun w => H.symm (H w))
      ((fderiv ℝ H.symm (H y)).comp (physShiftDeriv (a := a) ζ t y)) y :=
    hSymmDiff.hasFDerivAt.comp y (hasFDerivAt_physShift ha hζ_cd t y)
  have hIdFun : (fun w => H.symm (H w)) = id := funext H.left_inv
  rw [hIdFun] at hComp
  have hLeft := hComp.unique (hasFDerivAt_id y)
  have hDet : physShiftDet a ζ t y ≠ 0 :=
    ne_of_gt (lt_trans (by norm_num) (flatShiftDet_bounds hM ht (unshear a y)).1)
  have hFDerivEq : fderiv ℝ H.symm (H y) = physShiftInvLin a ζ t y := by
    calc
      fderiv ℝ H.symm (H y) =
          (fderiv ℝ H.symm (H y)).comp (ContinuousLinearMap.id ℝ Cartesian) :=
        (ContinuousLinearMap.comp_id _).symm
      _ = (fderiv ℝ H.symm (H y)).comp
            ((physShiftDeriv (a := a) ζ t y).comp (physShiftInvLin a ζ t y)) := by
        rw [physShiftDeriv_comp_invLin ha hDet]
      _ = ((fderiv ℝ H.symm (H y)).comp (physShiftDeriv (a := a) ζ t y)).comp
            (physShiftInvLin a ζ t y) := (ContinuousLinearMap.comp_assoc _ _ _).symm
      _ = physShiftInvLin a ζ t y := by
        rw [hLeft, ContinuousLinearMap.id_comp]
  rw [← hFDerivEq]
  exact hSymmDiff.hasFDerivAt

theorem flatShift_image_subset_self {ζ : Cartesian → ℝ} (hζ_cd : ContDiff ℝ ∞ ζ)
    {M : ℝ} (hM : ∀ z, ‖fderiv ℝ ζ z‖ ≤ M) {t : Transverse} (ht : M * ‖t‖ < 1 / 2)
    {z₀ : Cartesian} {r : ℝ} (hSupp : tsupport ζ ⊆ ball z₀ r) :
    flatShift ζ t '' ball z₀ r = ball z₀ r := by
  have hMap (z : Cartesian) : z ∈ ball z₀ r ↔ flatShift ζ t z ∈ ball z₀ r := by
    by_cases hz : z ∈ ball z₀ r
    · constructor
      · intro _
        by_contra hOut
        have hNotSupp : flatShift ζ t z ∉ tsupport ζ := fun hm => hOut (hSupp hm)
        let H := flatShiftHomeo hζ_cd hM ht
        have hFix : flatShift ζ t (flatShift ζ t z) = flatShift ζ t z :=
          flatShift_eq_of_notMem_tsupport hNotSupp
        have hInj : flatShift ζ t z = z := H.injective hFix
        rw [← hInj] at hz
        exact hOut hz
      · intro _; exact hz
    · have hNotSupp : z ∉ tsupport ζ := fun hm => hz (hSupp hm)
      rw [flatShift_eq_of_notMem_tsupport hNotSupp]
  ext w
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact (hMap z).mp hz
  · intro hw
    let H := flatShiftHomeo hζ_cd hM ht
    refine ⟨H.symm w, ?_, H.apply_symm_apply w⟩
    refine (hMap (H.symm w)).mpr ?_
    change flatShift ζ t (flatInvShift hζ_cd hM ht.le w) ∈ ball z₀ r
    rw [flatShift_flatInvShift]
    exact hw

theorem integral_shearCap_comp_physShift {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {a : Transverse → ℝ} (ha : ContDiff ℝ ∞ a) {ζ : Cartesian → ℝ} (hζ_cd : ContDiff ℝ ∞ ζ)
    {M : ℝ} (hM : ∀ z, ‖fderiv ℝ ζ z‖ ≤ M) {t : Transverse} (ht : M * ‖t‖ < 1 / 2)
    {U_core : Set Cartesian} (hUm : MeasurableSet U_core)
    (hShiftEq : flatShift ζ t '' U_core = U_core) (g : Cartesian → F) :
    (∫ x in shear a '' U_core, g x) =
      ∫ y in shear a '' U_core, physShiftDet a ζ t y • g (physShift a ζ t y) := by
  have hShearEmb : MeasurableEmbedding (shear a) :=
    (shearHomeomorph ha).toMeasurableEquiv.measurableEmbedding
  have hPreShear : shear a ⁻¹' (shear a '' U_core) = U_core :=
    (shearHomeomorph ha).injective.preimage_image U_core
  have mpShear : MeasurePreserving (shear a) (volume.restrict U_core)
      (volume.restrict (shear a '' U_core)) := by
    simpa only [hPreShear] using (measurePreserving_shear ha).restrict_preimage_emb hShearEmb
      (shear a '' U_core)
  have h1 : (∫ x in shear a '' U_core, g x) = ∫ w in U_core, g (shear a w) :=
    (mpShear.integral_comp hShearEmb g).symm
  have h2 : (∫ w in U_core, g (shear a w)) =
      ∫ z in U_core, flatShiftDet ζ t z • g (shear a (flatShift ζ t z)) := by
    have hImg := MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul volume hUm
      (fun z _ => (hasFDerivAt_flatShift hζ_cd t z).hasFDerivWithinAt)
      ((flatShiftHomeo hζ_cd hM ht).injective.injOn)
      (fun w => g (shear a w))
    rw [hShiftEq] at hImg
    rw [hImg]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    dsimp only
    have hPos : 0 < flatShiftDet ζ t z :=
      lt_trans (by norm_num) (flatShiftDet_bounds hM ht z).1
    rw [flatShiftDet_eq_det, abs_of_pos hPos]
  have h3 : (∫ y in shear a '' U_core, physShiftDet a ζ t y • g (physShift a ζ t y)) =
      ∫ z in U_core, flatShiftDet ζ t z • g (shear a (flatShift ζ t z)) := by
    rw [← mpShear.integral_comp hShearEmb
      (fun y => physShiftDet a ζ t y • g (physShift a ζ t y))]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    simp only [physShiftDet, physShift, unshear_shear]
  exact h1.trans (h2.trans h3.symm)

theorem eLpNorm_comp_physShift_le {F : Type*} [NormedAddCommGroup F]
    {a : Transverse → ℝ} (ha : ContDiff ℝ ∞ a) {ζ : Cartesian → ℝ} (hζ_cd : ContDiff ℝ ∞ ζ)
    {M : ℝ} (hM : ∀ z, ‖fderiv ℝ ζ z‖ ≤ M) {t : Transverse} (ht : M * ‖t‖ < 1 / 2)
    {U_core : Set Cartesian} (hUm : MeasurableSet U_core)
    (hShiftEq : flatShift ζ t '' U_core = U_core) (g : Cartesian → F) :
    eLpNorm (fun y => g (physShift a ζ t y)) 2 (volume.restrict (shear a '' U_core)) ≤
      ENNReal.ofReal (Real.sqrt 2) * eLpNorm g 2 (volume.restrict (shear a '' U_core)) := by
  let Ω := shear a '' U_core
  have hShearEmb : MeasurableEmbedding (shear a) :=
    (shearHomeomorph ha).toMeasurableEquiv.measurableEmbedding
  have hPreShear : shear a ⁻¹' Ω = U_core :=
    (shearHomeomorph ha).injective.preimage_image U_core
  have mpShear : MeasurePreserving (shear a) (volume.restrict U_core) (volume.restrict Ω) := by
    simpa only [hPreShear] using (measurePreserving_shear ha).restrict_preimage_emb hShearEmb Ω
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num),
    eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num), ENNReal.toReal_ofNat]
  have hL : (∫⁻ y in Ω, ‖g (physShift a ζ t y)‖ₑ ^ (2 : ℝ)) =
      ∫⁻ z in U_core, ‖g (shear a (flatShift ζ t z))‖ₑ ^ (2 : ℝ) := by
    rw [← mpShear.lintegral_comp_emb hShearEmb (fun y => ‖g (physShift a ζ t y)‖ₑ ^ (2 : ℝ))]
    refine lintegral_congr_ae (Eventually.of_forall fun z => ?_)
    simp [physShift, unshear_shear]
  have hR : (∫⁻ x in Ω, ‖g x‖ₑ ^ (2 : ℝ)) =
      ∫⁻ z in U_core, ENNReal.ofReal (flatShiftDet ζ t z) * ‖g (shear a (flatShift ζ t z))‖ₑ ^ (2 : ℝ) := by
    have hShearL : (∫⁻ x in Ω, ‖g x‖ₑ ^ (2 : ℝ)) = ∫⁻ w in U_core, ‖g (shear a w)‖ₑ ^ (2 : ℝ) :=
      (mpShear.lintegral_comp_emb hShearEmb (fun x => ‖g x‖ₑ ^ (2 : ℝ))).symm
    have hCov := MeasureTheory.lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hUm
      (fun z _ => (hasFDerivAt_flatShift hζ_cd t z).hasFDerivWithinAt)
      ((flatShiftHomeo hζ_cd hM ht).injective.injOn)
      (fun w => ‖g (shear a w)‖ₑ ^ (2 : ℝ))
    rw [hShiftEq] at hCov
    rw [hShearL, hCov]
    refine lintegral_congr_ae (Eventually.of_forall fun z => ?_)
    dsimp only
    have hPos : 0 < flatShiftDet ζ t z :=
      lt_trans (by norm_num) (flatShiftDet_bounds hM ht z).1
    rw [flatShiftDet_eq_det, abs_of_pos hPos]
  have hMul : (∫⁻ z in U_core, ‖g (shear a (flatShift ζ t z))‖ₑ ^ (2 : ℝ)) ≤
      ENNReal.ofReal 2 * (∫⁻ x in Ω, ‖g x‖ₑ ^ (2 : ℝ)) := by
    rw [hR, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun z => ?_
    rw [← mul_assoc, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
    have hBound : 1 ≤ 2 * flatShiftDet ζ t z := by
      linarith [(flatShiftDet_bounds hM ht z).1]
    calc
      ‖g (shear a (flatShift ζ t z))‖ₑ ^ (2 : ℝ) =
          1 * ‖g (shear a (flatShift ζ t z))‖ₑ ^ (2 : ℝ) := (one_mul _).symm
      _ ≤ ENNReal.ofReal (2 * flatShiftDet ζ t z) *
          ‖g (shear a (flatShift ζ t z))‖ₑ ^ (2 : ℝ) := by
          gcongr
          simpa using ENNReal.ofReal_le_ofReal hBound
  rw [hL]
  calc
    (∫⁻ z in U_core, ‖g (shear a (flatShift ζ t z))‖ₑ ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) ≤
        (ENNReal.ofReal 2 * ∫⁻ x in Ω, ‖g x‖ₑ ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) :=
      ENNReal.rpow_le_rpow hMul (by norm_num)
    _ = ENNReal.ofReal 2 ^ (1 / (2 : ℝ)) *
        (∫⁻ x in Ω, ‖g x‖ₑ ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) :=
      ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)
    _ = ENNReal.ofReal (Real.sqrt 2) *
        (∫⁻ x in Ω, ‖g x‖ₑ ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) := by
      rw [Real.sqrt_eq_rpow, ENNReal.ofReal_rpow_of_pos (by norm_num)]

theorem eLpNorm_comp_physShift_symm_le {F : Type*} [NormedAddCommGroup F]
    {a : Transverse → ℝ} (ha : ContDiff ℝ ∞ a) {ζ : Cartesian → ℝ} (hζ_cd : ContDiff ℝ ∞ ζ)
    {M : ℝ} (hM : ∀ z, ‖fderiv ℝ ζ z‖ ≤ M) {t : Transverse} (ht : M * ‖t‖ < 1 / 2)
    {U_core : Set Cartesian} (hUm : MeasurableSet U_core)
    (hShiftEq : flatShift ζ t '' U_core = U_core) (g : Cartesian → F) :
    eLpNorm (fun x => g ((physShiftHomeo ha hζ_cd hM ht).symm x)) 2
        (volume.restrict (shear a '' U_core)) ≤
      ENNReal.ofReal (Real.sqrt (3 / 2)) * eLpNorm g 2 (volume.restrict (shear a '' U_core)) := by
  let Ω := shear a '' U_core
  let H := physShiftHomeo ha hζ_cd hM ht
  have hShearEmb : MeasurableEmbedding (shear a) :=
    (shearHomeomorph ha).toMeasurableEquiv.measurableEmbedding
  have hPreShear : shear a ⁻¹' Ω = U_core :=
    (shearHomeomorph ha).injective.preimage_image U_core
  have mpShear : MeasurePreserving (shear a) (volume.restrict U_core) (volume.restrict Ω) := by
    simpa only [hPreShear] using (measurePreserving_shear ha).restrict_preimage_emb hShearEmb Ω
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num),
    eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num), ENNReal.toReal_ofNat]
  have hL : (∫⁻ x in Ω, ‖g (H.symm x)‖ₑ ^ (2 : ℝ)) =
      ∫⁻ z in U_core, ENNReal.ofReal (flatShiftDet ζ t z) * ‖g (shear a z)‖ₑ ^ (2 : ℝ) := by
    have hShearL : (∫⁻ x in Ω, ‖g (H.symm x)‖ₑ ^ (2 : ℝ)) =
        ∫⁻ w in U_core, ‖g (H.symm (shear a w))‖ₑ ^ (2 : ℝ) :=
      (mpShear.lintegral_comp_emb hShearEmb (fun x => ‖g (H.symm x)‖ₑ ^ (2 : ℝ))).symm
    have hCov := MeasureTheory.lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hUm
      (fun z _ => (hasFDerivAt_flatShift hζ_cd t z).hasFDerivWithinAt)
      ((flatShiftHomeo hζ_cd hM ht).injective.injOn)
      (fun w => ‖g (H.symm (shear a w))‖ₑ ^ (2 : ℝ))
    rw [hShiftEq] at hCov
    rw [hShearL, hCov]
    refine lintegral_congr_ae (Eventually.of_forall fun z => ?_)
    dsimp only
    have hPos : 0 < flatShiftDet ζ t z :=
      lt_trans (by norm_num) (flatShiftDet_bounds hM ht z).1
    have hH : H (shear a z) = shear a (flatShift ζ t z) := by
      simp [H, physShiftHomeo_apply, physShift, unshear_shear]
    have hInv : H.symm (shear a (flatShift ζ t z)) = shear a z := by
      rw [← hH]
      exact H.symm_apply_apply (shear a z)
    rw [flatShiftDet_eq_det, abs_of_pos hPos, hInv]
  have hR : (∫⁻ x in Ω, ‖g x‖ₑ ^ (2 : ℝ)) = ∫⁻ z in U_core, ‖g (shear a z)‖ₑ ^ (2 : ℝ) :=
    (mpShear.lintegral_comp_emb hShearEmb (fun x => ‖g x‖ₑ ^ (2 : ℝ))).symm
  have hMul : (∫⁻ x in Ω, ‖g (H.symm x)‖ₑ ^ (2 : ℝ)) ≤
      ENNReal.ofReal (3 / 2) * (∫⁻ x in Ω, ‖g x‖ₑ ^ (2 : ℝ)) := by
    rw [hL, hR, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun z => ?_
    exact mul_le_mul_of_nonneg_right
      (ENNReal.ofReal_le_ofReal (flatShiftDet_bounds hM ht z).2.le) (by positivity)
  calc
    (∫⁻ x in Ω, ‖g (H.symm x)‖ₑ ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) ≤
        (ENNReal.ofReal (3 / 2) * ∫⁻ x in Ω, ‖g x‖ₑ ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) :=
      ENNReal.rpow_le_rpow hMul (by norm_num)
    _ = ENNReal.ofReal (3 / 2) ^ (1 / (2 : ℝ)) *
        (∫⁻ x in Ω, ‖g x‖ₑ ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) :=
      ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)
    _ = ENNReal.ofReal (Real.sqrt (3 / 2)) *
        (∫⁻ x in Ω, ‖g x‖ₑ ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) := by
      rw [Real.sqrt_eq_rpow, ENNReal.ofReal_rpow_of_pos (by norm_num)]

theorem quasiMeasurePreserving_physShift
    {a : Transverse → ℝ} (ha : ContDiff ℝ ∞ a) {ζ : Cartesian → ℝ} (hζ_cd : ContDiff ℝ ∞ ζ)
    {M : ℝ} (hM : ∀ z, ‖fderiv ℝ ζ z‖ ≤ M) {t : Transverse} (ht : M * ‖t‖ < 1 / 2)
    {U_core : Set Cartesian} (hUm : MeasurableSet U_core)
    (hShiftEq : flatShift ζ t '' U_core = U_core) :
    Measure.QuasiMeasurePreserving (physShift a ζ t)
      (volume.restrict (shear a '' U_core)) (volume.restrict (shear a '' U_core)) := by
  let Ω := shear a '' U_core
  let H := physShiftHomeo ha hζ_cd hM ht
  refine ⟨H.continuous.measurable, Measure.AbsolutelyContinuous.mk fun s hs hs0 => ?_⟩
  let g : Cartesian → ℝ := s.indicator fun _ => 1
  have hgZero : ∀ᵐ x ∂volume.restrict Ω, g x = 0 := by
    rw [ae_iff]
    refine measure_mono_null (fun x hx => ?_) hs0
    by_contra hxs
    exact hx (by simp [g, hxs])
  have hNorm0 : eLpNorm g 2 (volume.restrict Ω) = 0 :=
    (eLpNorm_congr_ae hgZero).trans eLpNorm_zero
  have hLe := eLpNorm_comp_physShift_le ha hζ_cd hM ht hUm hShiftEq g
  rw [hNorm0, mul_zero, nonpos_iff_eq_zero] at hLe
  have hMeas : AEStronglyMeasurable (fun y => g (physShift a ζ t y)) (volume.restrict Ω) :=
    (stronglyMeasurable_const.indicator hs |>.comp_measurable H.continuous.measurable).aestronglyMeasurable
  have hAE0 := (eLpNorm_eq_zero_iff hMeas (by norm_num)).mp hLe
  change (Measure.map H (volume.restrict Ω)) s = 0
  rw [Measure.map_apply H.continuous.measurable hs]
  refine measure_mono_null (fun y hy => ?_) (ae_iff.mp hAE0)
  change ¬g (physShift a ζ t y) = 0
  change physShift a ζ t y ∈ s at hy
  dsimp only [g]
  rw [indicator_of_mem hy]
  exact one_ne_zero

theorem quasiMeasurePreserving_physShift_symm
    {a : Transverse → ℝ} (ha : ContDiff ℝ ∞ a) {ζ : Cartesian → ℝ} (hζ_cd : ContDiff ℝ ∞ ζ)
    {M : ℝ} (hM : ∀ z, ‖fderiv ℝ ζ z‖ ≤ M) {t : Transverse} (ht : M * ‖t‖ < 1 / 2)
    {U_core : Set Cartesian} (hUm : MeasurableSet U_core)
    (hShiftEq : flatShift ζ t '' U_core = U_core) :
    Measure.QuasiMeasurePreserving (physShiftHomeo ha hζ_cd hM ht).symm
      (volume.restrict (shear a '' U_core)) (volume.restrict (shear a '' U_core)) := by
  let Ω := shear a '' U_core
  let H := physShiftHomeo ha hζ_cd hM ht
  refine ⟨H.symm.continuous.measurable, Measure.AbsolutelyContinuous.mk fun s hs hs0 => ?_⟩
  let g : Cartesian → ℝ := s.indicator fun _ => 1
  have hgZero : ∀ᵐ x ∂volume.restrict Ω, g x = 0 := by
    rw [ae_iff]
    refine measure_mono_null (fun x hx => ?_) hs0
    by_contra hxs
    exact hx (by simp [g, hxs])
  have hNorm0 : eLpNorm g 2 (volume.restrict Ω) = 0 :=
    (eLpNorm_congr_ae hgZero).trans eLpNorm_zero
  have hLe := eLpNorm_comp_physShift_symm_le ha hζ_cd hM ht hUm hShiftEq g
  rw [hNorm0, mul_zero, nonpos_iff_eq_zero] at hLe
  have hMeas : AEStronglyMeasurable (fun x => g (H.symm x)) (volume.restrict Ω) :=
    (stronglyMeasurable_const.indicator hs |>.comp_measurable H.symm.continuous.measurable).aestronglyMeasurable
  have hAE0 := (eLpNorm_eq_zero_iff hMeas (by norm_num)).mp hLe
  rw [Measure.map_apply H.symm.continuous.measurable hs]
  refine measure_mono_null (fun x hx => ?_) (ae_iff.mp hAE0)
  change ¬g (H.symm x) = 0
  change H.symm x ∈ s at hx
  dsimp only [g]
  rw [indicator_of_mem hx]
  exact one_ne_zero

theorem memLp_comp_physShift {F : Type*} [NormedAddCommGroup F]
    {a : Transverse → ℝ} (ha : ContDiff ℝ ∞ a) {ζ : Cartesian → ℝ} (hζ_cd : ContDiff ℝ ∞ ζ)
    {M : ℝ} (hM : ∀ z, ‖fderiv ℝ ζ z‖ ≤ M) {t : Transverse} (ht : M * ‖t‖ < 1 / 2)
    {U_core : Set Cartesian} (hUm : MeasurableSet U_core)
    (hShiftEq : flatShift ζ t '' U_core = U_core) {g : Cartesian → F}
    (hg : MemLp g 2 (volume.restrict (shear a '' U_core))) :
    MemLp (fun y => g (physShift a ζ t y)) 2 (volume.restrict (shear a '' U_core)) :=
  ⟨hg.aestronglyMeasurable.comp_quasiMeasurePreserving
      (quasiMeasurePreserving_physShift ha hζ_cd hM ht hUm hShiftEq),
    (eLpNorm_comp_physShift_le ha hζ_cd hM ht hUm hShiftEq g).trans_lt
      (ENNReal.mul_lt_top ENNReal.coe_lt_top hg.eLpNorm_lt_top)⟩

theorem memLp_comp_physShift_symm {F : Type*} [NormedAddCommGroup F]
    {a : Transverse → ℝ} (ha : ContDiff ℝ ∞ a) {ζ : Cartesian → ℝ} (hζ_cd : ContDiff ℝ ∞ ζ)
    {M : ℝ} (hM : ∀ z, ‖fderiv ℝ ζ z‖ ≤ M) {t : Transverse} (ht : M * ‖t‖ < 1 / 2)
    {U_core : Set Cartesian} (hUm : MeasurableSet U_core)
    (hShiftEq : flatShift ζ t '' U_core = U_core) {g : Cartesian → F}
    (hg : MemLp g 2 (volume.restrict (shear a '' U_core))) :
    MemLp (fun x => g ((physShiftHomeo ha hζ_cd hM ht).symm x)) 2
      (volume.restrict (shear a '' U_core)) :=
  ⟨hg.aestronglyMeasurable.comp_quasiMeasurePreserving
      (quasiMeasurePreserving_physShift_symm ha hζ_cd hM ht hUm hShiftEq),
    (eLpNorm_comp_physShift_symm_le ha hζ_cd hM ht hUm hShiftEq g).trans_lt
      (ENNReal.mul_lt_top ENNReal.coe_lt_top hg.eLpNorm_lt_top)⟩

end TangentialDiffeo

namespace CapWeakExtension

open Lemma03LocalMollify Lemma03WeakCutoff Lemma03WeakExtension Lemma03WeakClosure
  Lemma03LocalizedDensity Lemma05NormalShear Lemma05CapHilbert Lemma05ShiftedWeakForm
  Lemma05MixedInverse Lemma05CapMixedSolve Lemma05CompactLinfty Lemma03PhysicalGradient
  AppC.Lemma02Stress RigidNormalization WallFTCAbsorption TangentialDiffeo

private theorem setIntegral_eq_of_support_subset {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {Q Ω : Set Cartesian} (hΩ : IsOpen Ω) (hΩQ : Ω ⊆ Q)
    {g : Cartesian → F} (hg : ∀ x, x ∉ Ω → g x = 0) :
    (∫ x in Q, g x) = ∫ x in Ω, g x := by
  have hInd : Ω.indicator g = g := funext fun x => by
    by_cases hx : x ∈ Ω
    · simp [hx]
    · simp [hx, hg x hx]
  calc
    (∫ x in Q, g x) = ∫ x in Q, Ω.indicator g x := by rw [hInd]
    _ = ∫ x in Q ∩ Ω, g x := MeasureTheory.setIntegral_indicator hΩ.measurableSet
    _ = ∫ x in Ω, g x := by rw [Set.inter_eq_self_of_subset_right hΩQ]

private theorem weakDerivative_restrict_open {Q Ω : Set Cartesian} (hΩ : IsOpen Ω) (hΩQ : Ω ⊆ Q)
    {u : Cartesian → Cartesian} {G : Cartesian → Tensor}
    (hWeak : WeakDerivative volume Q u G) : WeakDerivative volume Ω u G := by
  intro e φ hφ hφc hφΩ
  have hφQ : tsupport φ ⊆ Q := hφΩ.trans hΩQ
  have hL : (∫ x in Ω, fderiv ℝ φ x e • u x) = ∫ x in Q, fderiv ℝ φ x e • u x := by
    refine (setIntegral_eq_of_support_subset hΩ hΩQ fun x hx => ?_).symm
    have hNot : x ∉ tsupport φ := fun hm => hx (hφΩ hm)
    have hEv : φ =ᶠ[𝓝 x] (fun _ => (0 : ℝ)) := notMem_tsupport_iff_eventuallyEq.mp hNot
    have hZ : fderiv ℝ φ x = 0 := by rw [hEv.fderiv_eq]; exact fderiv_const_apply 0
    simp [hZ]
  have hR : (∫ x in Ω, φ x • G x e) = ∫ x in Q, φ x • G x e := by
    refine (setIntegral_eq_of_support_subset hΩ hΩQ fun x hx => ?_).symm
    have hNot : x ∉ tsupport φ := fun hm => hx (hφΩ hm)
    simp [image_eq_zero_of_notMem_tsupport hNot]
  rw [hL, hR]
  exact hWeak e φ hφ hφc hφQ

structure CapWeakSetup where
  η : ℝ
  hη : 0 < η
  a : Transverse → ℝ
  ha : ContDiff ℝ ∞ a
  z₀ : Cartesian
  R_cap : ℝ
  hRcap : 0 < R_cap
  U_core : Set Cartesian
  hU_open : IsOpen U_core
  hU_bnd : Bornology.IsBounded U_core
  hU_ne : U_core.Nonempty
  hU_conv : Convex ℝ U_core
  hU_sub : U_core ⊆ ball z₀ R_cap
  hU_slice : ∀ z w : Cartesian, z ∈ ball z₀ (R_cap / 8) → w ∈ ball z₀ (R_cap / 8) →
    w 2 = z 2 → (z ∈ U_core ↔ w ∈ U_core)
  hU_vert : ∀ z ∈ closure U_core, ∀ s : ℝ, 0 < s →
    z + s • axis 2 ∈ U_core ∪ (ball z₀ (R_cap / 2))ᶜ
  hU_off : (shear a '' U_core \ closure (shear a '' ball z₀ (R_cap / 4))).Nonempty
  u : Cartesian → Cartesian
  G : Cartesian → Tensor
  p : Cartesian → ℝ
  f_eff : Cartesian → Cartesian
  Φ_eff : Cartesian → Tensor
  d : Cartesian → ℝ
  hf_cd : ContDiffOn ℝ ∞ f_eff (shear a '' ball z₀ (R_cap / 2))
  hΦ_cd : ContDiffOn ℝ ∞ Φ_eff (shear a '' ball z₀ (R_cap / 2))
  hd_cd : ContDiffOn ℝ ∞ d (shear a '' ball z₀ (R_cap / 2))
  hu_lp : MemLp u 2 (volume.restrict (shear a '' U_core))
  hG_lp : MemLp G 2 (volume.restrict (shear a '' U_core))
  hp_lp : MemLp p 2 (volume.restrict (shear a '' U_core))
  hWeak : WeakDerivative volume (shear a '' U_core) u G
  hDiv : ∀ᵐ y ∂volume.restrict (shear a '' U_core), divergenceOf (G y) = d y
  hMom : ∀ ψ : Cartesian → Cartesian, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
    tsupport ψ ⊆ shear a '' ball z₀ (R_cap / 2) →
    (∫ y in shear a '' U_core,
        frobeniusPairing (stress η (p y) (G y) + Φ_eff y) (fderiv ℝ ψ y)) =
      ∫ y in shear a '' U_core, ⟪f_eff y, ψ y⟫_ℝ

private noncomputable def adjointCLM : Tensor →L[ℝ] Tensor where
  toFun := ContinuousLinearMap.adjoint
  map_add' A B := map_add ContinuousLinearMap.adjoint A B
  map_smul' c A := by simp only [RingHom.id_apply, map_smul]
  cont := ContinuousLinearMap.adjoint.continuous

private noncomputable def strainCLM : Tensor →L[ℝ] Tensor :=
  (1 / 2 : ℝ) • (ContinuousLinearMap.id ℝ Tensor + adjointCLM)

@[simp] private theorem strainCLM_apply (A : Tensor) : strainCLM A = strain A := rfl

private noncomputable def divergenceOfCLM : Tensor →L[ℝ] ℝ where
  toFun := divergenceOf
  map_add' A B := by simp [divergenceOf, Finset.sum_add_distrib]
  map_smul' c A := by simp [divergenceOf, Finset.mul_sum]
  cont := continuous_finsetSum Finset.univ fun i _ =>
    (EuclideanSpace.proj i : Cartesian →L[ℝ] ℝ).continuous.comp
      ((ContinuousLinearMap.apply ℝ Cartesian (EuclideanSpace.single i 1)).continuous)

@[simp] private theorem divergenceOfCLM_apply (A : Tensor) :
    divergenceOfCLM A = divergenceOf A := rfl

private theorem frobeniusPairing_eq_frob_inner (A₁ A₂ : Tensor) :
    ⟪cartesianFrobenius A₁, cartesianFrobenius A₂⟫_ℝ = frobeniusPairing A₁ A₂ := by
  have hFrob : frobeniusPairing A₁ A₂ =
      ∑ j : Fin 3, ⟪A₁ (EuclideanSpace.single j 1), A₂ (EuclideanSpace.single j 1)⟫_ℝ := rfl
  rw [hFrob, PiLp.inner_apply, Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [cartesianFrobenius_apply, mul_comm]

private theorem memLp_frob_stress {μ : Measure Cartesian} {η : ℝ} {p : Cartesian → ℝ}
    {G : Cartesian → Tensor} (hp : MemLp p 2 μ) (hG : MemLp G 2 μ) :
    MemLp (fun y => cartesianFrobenius (stress η (p y) (G y))) 2 μ := by
  let F : Tensor →L[ℝ] Lemma01ZeroTraceGraph.FrobeniusGradient :=
    cartesianFrobenius.toContinuousLinearMap
  let F_inv : Lemma01ZeroTraceGraph.FrobeniusGradient →L[ℝ] Tensor :=
    cartesianFrobenius.symm.toContinuousLinearMap
  let cid : Lemma01ZeroTraceGraph.FrobeniusGradient := F (ContinuousLinearMap.id ℝ Cartesian)
  let L1 : ℝ →L[ℝ] Lemma01ZeroTraceGraph.FrobeniusGradient :=
    (1 : ℝ →L[ℝ] ℝ).smulRight cid
  let L2 : Lemma01ZeroTraceGraph.FrobeniusGradient →L[ℝ] Lemma01ZeroTraceGraph.FrobeniusGradient :=
    (2 * η) • (F.comp (strainCLM.comp F_inv))
  have h1 : MemLp (fun y => L1 (-p y)) 2 μ := L1.comp_memLp' hp.neg
  have h2 : MemLp (fun y => L2 (F (G y))) 2 μ := L2.comp_memLp' (F.comp_memLp' hG)
  have hEq : (fun y => cartesianFrobenius (stress η (p y) (G y))) =
      fun y => L1 (-p y) + L2 (F (G y)) := by
    funext y
    have hL1 : L1 (-p y) = (-p y) • cartesianFrobenius (ContinuousLinearMap.id ℝ Cartesian) := by
      simp [L1, cid, F]
    have hL2 : L2 (F (G y)) = (2 * η) • cartesianFrobenius (strain (G y)) := by
      simp [L2, F, F_inv]
    rw [hL1, hL2]
    simp [stress, neg_smul]
  rw [hEq]
  exact MemLp.add h1 h2

private theorem integrable_frobeniusPairing_of_frob {μ : Measure Cartesian}
    {S B : Cartesian → Tensor}
    (hS : MemLp (fun y => cartesianFrobenius (S y)) 2 μ)
    (hB : MemLp (fun y => cartesianFrobenius (B y)) 2 μ) :
    Integrable (fun y => frobeniusPairing (S y) (B y)) μ := by
  have hEq : (fun y => frobeniusPairing (S y) (B y)) =
      fun y => ∑ k : Fin 3 × Fin 3, cartesianFrobenius (S y) k * cartesianFrobenius (B y) k := by
    ext y
    rw [← frobeniusPairing_eq_frob_inner, PiLp.inner_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Real.inner_apply, mul_comm]
  rw [hEq]
  refine integrable_finsetSum _ fun k _ => ?_
  let projK : Lemma01ZeroTraceGraph.FrobeniusGradient →L[ℝ] ℝ := EuclideanSpace.proj k
  exact (projK.comp_memLp' hS).integrable_mul (projK.comp_memLp' hB)

private theorem integrable_frobeniusPairing {μ : Measure Cartesian}
    {S B : Cartesian → Tensor} (hS : MemLp S 2 μ) (hB : MemLp B 2 μ) :
    Integrable (fun y => frobeniusPairing (S y) (B y)) μ :=
  let F := cartesianFrobenius.toContinuousLinearMap
  integrable_frobeniusPairing_of_frob (F.comp_memLp' hS) (F.comp_memLp' hB)

private theorem integrable_inner_memLp {μ : Measure Cartesian}
    {f g : Cartesian → Cartesian} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    Integrable (fun y => ⟪f y, g y⟫_ℝ) μ := by
  have hEq : (fun y => ⟪f y, g y⟫_ℝ) = fun y => ∑ i : Fin 3, f y i * g y i := by
    ext y
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Real.inner_apply, mul_comm]
  rw [hEq]
  refine integrable_finsetSum _ fun i _ => ?_
  let projI : Cartesian →L[ℝ] ℝ := EuclideanSpace.proj i
  exact (projI.comp_memLp' hf).integrable_mul (projI.comp_memLp' hg)

private theorem memLp_of_contDiffOn_closure {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {s U : Set Cartesian} (hs : IsOpen s) (hsB : Bornology.IsBounded s) (hSub : closure s ⊆ U)
    {g : Cartesian → F} (hg : ContDiffOn ℝ ∞ g U) : MemLp g 2 (volume.restrict s) := by
  have : IsFiniteMeasure (volume.restrict s) :=
    isFiniteMeasure_restrict.mpr hsB.measure_lt_top.ne
  have hCont : ContinuousOn g (closure s) := hg.continuousOn.mono hSub
  obtain ⟨C, hC⟩ := hsB.isCompact_closure.bddAbove_image hCont.norm
  refine MemLp.of_bound ((hCont.mono subset_closure).aestronglyMeasurable hs.measurableSet) C ?_
  exact (ae_restrict_mem hs.measurableSet).mono fun x hx => hC ⟨x, subset_closure hx, rfl⟩

private theorem memLp_of_contDiff_bounded {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {s : Set Cartesian} (hs : IsOpen s) (hsB : Bornology.IsBounded s)
    {g : Cartesian → F} (hg : ContDiff ℝ ∞ g) : MemLp g 2 (volume.restrict s) :=
  memLp_of_contDiffOn_closure hs hsB (subset_univ _) hg.contDiffOn

private theorem tendsto_integral_inner_of_eLpNorm {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] {μ : Measure Cartesian} {f_n : ℕ → Cartesian → F} {f g : Cartesian → F}
    (hf_n : ∀ n, MemLp (f_n n) 2 μ) (hf : MemLp f 2 μ) (hg : MemLp g 2 μ)
    (hLim : Tendsto (fun n => eLpNorm (f_n n - f) 2 μ) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ y, ⟪f_n n y, g y⟫_ℝ ∂μ) atTop (𝓝 (∫ y, ⟪f y, g y⟫_ℝ ∂μ)) := by
  let x_n : ℕ → Lp F 2 μ := fun n => (hf_n n).toLp (f_n n)
  let x : Lp F 2 μ := hf.toLp f
  let yLp : Lp F 2 μ := hg.toLp g
  have hTendstoLp : Tendsto x_n atTop (𝓝 x) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hNorm (n : ℕ) : ‖x_n n - x‖ = (eLpNorm (f_n n - f) 2 μ).toReal := by
      rw [Lp.norm_def]
      congr 1
      refine eLpNorm_congr_ae ?_
      filter_upwards [Lp.coeFn_sub (x_n n) x, (hf_n n).coeFn_toLp, hf.coeFn_toLp] with z hz1 hz2 hz3
      rw [hz1, Pi.sub_apply, hz2, hz3]
      rfl
    simp_rw [hNorm]
    simpa only [Function.comp_def, ENNReal.toReal_zero] using
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hLim
  have hCont : Continuous (fun z : Lp F 2 μ => ⟪z, yLp⟫_ℝ) := continuous_id.inner continuous_const
  have hMain := (hCont.tendsto x).comp hTendstoLp
  have hEqN (n : ℕ) : ⟪x_n n, yLp⟫_ℝ = ∫ y, ⟪f_n n y, g y⟫_ℝ ∂μ := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [(hf_n n).coeFn_toLp, hg.coeFn_toLp] with z hz1 hz2
    rw [hz1, hz2]
  have hEq : ⟪x, yLp⟫_ℝ = ∫ y, ⟪f y, g y⟫_ℝ ∂μ := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with z hz1 hz2
    rw [hz1, hz2]
  simpa only [Function.comp_def, hEqN, hEq] using hMain

private theorem tendsto_integral_frobenius_of_eLpNorm {μ : Measure Cartesian}
    {S_n : ℕ → Cartesian → Tensor} {S B : Cartesian → Tensor}
    (hS_n : ∀ n, MemLp (S_n n) 2 μ) (hS : MemLp S 2 μ) (hB : MemLp B 2 μ)
    (hLim : Tendsto (fun n => eLpNorm (S_n n - S) 2 μ) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ y, frobeniusPairing (S_n n y) (B y) ∂μ) atTop
      (𝓝 (∫ y, frobeniusPairing (S y) (B y) ∂μ)) := by
  let F : Tensor →L[ℝ] Lemma01ZeroTraceGraph.FrobeniusGradient :=
    cartesianFrobenius.toContinuousLinearMap
  have hFn : ∀ n, MemLp (F ∘ S_n n) 2 μ := fun n => F.comp_memLp' (hS_n n)
  have hF : MemLp (F ∘ S) 2 μ := F.comp_memLp' hS
  have hFB : MemLp (F ∘ B) 2 μ := F.comp_memLp' hB
  have hTop : Tendsto (fun n => ENNReal.ofReal ‖F‖ * eLpNorm (S_n n - S) 2 μ) atTop (𝓝 0) := by
    simpa only [mul_zero] using ENNReal.Tendsto.const_mul hLim (Or.inr ENNReal.ofReal_ne_top)
  have hLimF : Tendsto (fun n => eLpNorm (F ∘ S_n n - F ∘ S) 2 μ) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hTop
      (fun _ => zero_le) fun n => ?_
    calc
      eLpNorm (F ∘ S_n n - F ∘ S) 2 μ = eLpNorm (fun y => F (S_n n y - S y)) 2 μ := by
        refine eLpNorm_congr_ae (Eventually.of_forall fun y => ?_)
        simp only [Pi.sub_apply, Function.comp_apply, map_sub]
      _ ≤ eLpNorm (‖F‖ • fun y => ‖S_n n y - S y‖) 2 μ := by
        refine eLpNorm_mono_real fun y => ?_
        simpa only [Pi.smul_apply, smul_eq_mul] using F.le_opNorm (S_n n y - S y)
      _ = ENNReal.ofReal ‖F‖ * eLpNorm (fun y => ‖S_n n y - S y‖) 2 μ := by
        rw [eLpNorm_const_smul, Real.enorm_eq_ofReal_abs, abs_of_nonneg (norm_nonneg F)]
      _ = ENNReal.ofReal ‖F‖ * eLpNorm (S_n n - S) 2 μ := by
        congr 1
        exact eLpNorm_norm (S_n n - S)
  have hInnerEq (A₁ A₂ : Tensor) : ⟪F A₁, F A₂⟫_ℝ = frobeniusPairing A₁ A₂ :=
    frobeniusPairing_eq_frob_inner A₁ A₂
  have hMain := tendsto_integral_inner_of_eLpNorm hFn hF hFB hLimF
  simpa only [Function.comp_apply, hInnerEq] using hMain

def CapWeakSetup.ofNormalizedBoundary {η R : ℝ} (hη : 0 < η)
    {a : Transverse → ℝ} (ha : ContDiff ℝ ∞ a)
    {u : Cartesian → Cartesian} {G : Cartesian → Tensor} {p : Cartesian → ℝ}
    {f : Cartesian → Cartesian} {Φ : Cartesian → Tensor} {d : Cartesian → ℝ}
    {b : Cartesian → Cartesian}
    (hSol : Lemma05Statement.LocalWeakSolution η
      {y : Cartesian | y ∈ ball 0 R ∧ a (Lemma05NormalShear.horizontal y) < y 2}
      (ball 0 R) (canonicalWallPairing a R) u G p f Φ d b)
    (hf : ContDiffOn ℝ ∞ f (ball 0 R)) (hΦ : ContDiffOn ℝ ∞ Φ (ball 0 R))
    (hd : ContDiffOn ℝ ∞ d (ball 0 R)) (hb : ContDiffOn ℝ ∞ b (ball 0 R))
    {z₀ : Cartesian} (hz₀2 : z₀ 2 = 0) {R_cap : ℝ} (hRcap : 0 < R_cap)
    (hCapBall : shear a '' closedBall z₀ R_cap ⊆ ball 0 R) : CapWeakSetup := by
  let W := Classical.choice (exists_wallFTCData ha hz₀2 hRcap hCapBall hb)
  let U_core : Set Cartesian := ball z₀ R_cap ∩ {z | 0 < z 2}
  let Q_graph : Set Cartesian :=
    {y : Cartesian | y ∈ ball 0 R ∧ a (Lemma05NormalShear.horizontal y) < y 2}
  have hQ_open : IsOpen Q_graph :=
    isOpen_ball.inter
      (isOpen_lt (ha.continuous.comp Lemma05NormalShear.horizontal.continuous)
        (EuclideanSpace.proj (2 : Fin 3) : Cartesian →L[ℝ] ℝ).continuous)
  have hU_open : IsOpen U_core :=
    isOpen_ball.inter
      (isOpen_lt continuous_const (EuclideanSpace.proj (2 : Fin 3) : Cartesian →L[ℝ] ℝ).continuous)
  have hΩ_open : IsOpen (shear a '' U_core) := (shearHomeomorph ha).isOpenMap _ hU_open
  have hΩ_sub : shear a '' U_core ⊆ Q_graph := by
    rintro y ⟨z, hz, rfl⟩
    refine ⟨hCapBall ⟨z, ball_subset_closedBall hz.1, rfl⟩, ?_⟩
    have hHor : Lemma05NormalShear.horizontal (shear a z) = Lemma05NormalShear.horizontal z := by
      ext i; fin_cases i <;> simp [Lemma05NormalShear.horizontal, shear, axis]
    have h2 : (shear a z) 2 = z 2 + a (Lemma05NormalShear.horizontal z) := by
      simp [shear, axis]
    have hz2 : 0 < z.ofLp 2 := hz.2
    rw [hHor, h2]
    linarith
  have hMid_sub : shear a '' ball z₀ (R_cap / 2) ⊆ ball 0 R :=
    (image_mono (ball_subset_ball (by linarith) |>.trans ball_subset_closedBall)).trans hCapBall
  have hRestLe : volume.restrict (shear a '' U_core) ≤ volume.restrict Q_graph :=
    Measure.restrict_mono hΩ_sub le_rfl
  refine
    { η := η
      hη := hη
      a := a
      ha := ha
      z₀ := z₀
      R_cap := R_cap
      hRcap := hRcap
      U_core := U_core
      hU_open := hU_open
      hU_bnd := isBounded_ball.subset inter_subset_left
      hU_ne := ⟨z₀ + (R_cap / 2) • axis 2, by
        refine ⟨?_, ?_⟩
        · rw [mem_ball, dist_self_add_left, norm_smul, Real.norm_eq_abs,
            abs_of_pos (by linarith), show ‖axis (2 : Fin 3)‖ = 1 by simp [axis, PiLp.norm_single],
            mul_one]
          linarith
        · simp [axis, hz₀2]; linarith⟩
      hU_conv := convex_ball z₀ R_cap |>.inter (convex_halfSpace_gt
        (EuclideanSpace.proj (2 : Fin 3) : Cartesian →L[ℝ] ℝ).isLinear 0)
      hU_sub := inter_subset_left
      hU_slice := fun z w hz hw hzw => by
        have hzR : z ∈ ball z₀ R_cap := ball_subset_ball (by linarith) hz
        have hwR : w ∈ ball z₀ R_cap := ball_subset_ball (by linarith) hw
        simp [U_core, hzR, hwR, hzw]
      hU_vert := ?_
      hU_off := ?_
      u := u
      G := G
      p := p
      f_eff := fun y => f y - W.f_b y
      Φ_eff := fun y => Φ y - W.Φ_b y
      d := d
      hf_cd := (hf.mono hMid_sub).sub W.contDiff_f.contDiffOn
      hΦ_cd := (hΦ.mono hMid_sub).sub W.contDiff_Φ.contDiffOn
      hd_cd := hd.mono hMid_sub
      hu_lp := hSol.velocity_memLp.mono_measure hRestLe
      hG_lp := hSol.gradient_memLp.mono_measure hRestLe
      hp_lp := hSol.pressure_memLp.mono_measure hRestLe
      hWeak := weakDerivative_restrict_open hΩ_open hΩ_sub hSol.weakGradient
      hDiv := ae_restrict_of_ae_restrict_of_subset hΩ_sub hSol.divergence
      hMom := ?_ }
  · intro z hz s hs
    have hz2 : 0 ≤ z 2 := by
      have hSub : closure U_core ⊆ {w : Cartesian | 0 ≤ w 2} :=
        closure_minimal (inter_subset_right.trans fun w (hw : 0 < w 2) => hw.le)
          (isClosed_le continuous_const
            (EuclideanSpace.proj (2 : Fin 3) : Cartesian →L[ℝ] ℝ).continuous)
      exact hSub hz
    have hPos2 : 0 < (z + s • axis 2) 2 := by
      simp [axis]; linarith
    by_cases hBall : z + s • axis 2 ∈ ball z₀ R_cap
    · exact Or.inl ⟨hBall, hPos2⟩
    · refine Or.inr fun hm => hBall (ball_subset_ball (by linarith) hm)
  · refine ⟨shear a (z₀ + (R_cap / 2) • axis 2), ?_, ?_⟩
    · refine ⟨z₀ + (R_cap / 2) • axis 2, ⟨?_, ?_⟩, rfl⟩
      · rw [mem_ball, dist_self_add_left, norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith),
          show ‖axis (2 : Fin 3)‖ = 1 by simp [axis, PiLp.norm_single], mul_one]
        linarith
      · simp [axis, hz₀2]; linarith
    · have hIm : (shearHomeomorph ha) '' ball z₀ (R_cap / 4) =
          shear a '' ball z₀ (R_cap / 4) := rfl
      have hImC : (shearHomeomorph ha) '' closedBall z₀ (R_cap / 4) =
          shear a '' closedBall z₀ (R_cap / 4) := rfl
      have hCl : closure (shear a '' ball z₀ (R_cap / 4)) = shear a '' closedBall z₀ (R_cap / 4) := by
        rw [← hIm, ← (shearHomeomorph ha).image_closure,
          closure_ball _ (by linarith : R_cap / 4 ≠ 0), hImC]
      intro hm
      rw [hCl] at hm
      rcases hm with ⟨z, hz, hEq⟩
      have hzEq : z = z₀ + (R_cap / 2) • axis 2 := (shearHomeomorph ha).injective hEq
      rw [hzEq, mem_closedBall, dist_self_add_left, norm_smul, Real.norm_eq_abs,
        abs_of_pos (by linarith), show ‖axis (2 : Fin 3)‖ = 1 by simp [axis, PiLp.norm_single],
        mul_one] at hz
      linarith
  · intro ψ hψ hψc hψS
    have hMom := hSol.momentum ψ hψ hψc (hψS.trans hMid_sub)
    have hSuppΩ (y : Cartesian) (hyQ : y ∈ Q_graph) (hyNot : y ∉ shear a '' U_core) :
        y ∉ tsupport ψ := by
      intro hyT
      rcases hψS hyT with ⟨z, hz, rfl⟩
      refine hyNot ⟨z, ⟨ball_subset_ball (by linarith) hz, ?_⟩, rfl⟩
      have h2 : (shear a z) 2 = z 2 + a (Lemma05NormalShear.horizontal z) := by
        simp [shear, axis]
      have hHor : Lemma05NormalShear.horizontal (shear a z) = Lemma05NormalShear.horizontal z := by
        ext i; fin_cases i <;> simp [Lemma05NormalShear.horizontal, shear, axis]
      have hIn := hyQ.2
      rw [hHor, h2] at hIn
      change 0 < z.ofLp 2
      linarith
    have hL_eq : (∫ y in Q_graph, frobeniusPairing (stress η (p y) (G y) + Φ y) (fderiv ℝ ψ y)) =
        ∫ y in shear a '' U_core,
          frobeniusPairing (stress η (p y) (G y) + Φ y) (fderiv ℝ ψ y) := by
      have hSub : Q_graph ∩ (shear a '' U_core) = shear a '' U_core :=
        inter_eq_self_of_subset_right hΩ_sub
      have hAE : ∀ᵐ y ∂volume.restrict Q_graph,
          (shear a '' U_core).indicator
            (fun y => frobeniusPairing (stress η (p y) (G y) + Φ y) (fderiv ℝ ψ y)) y =
          frobeniusPairing (stress η (p y) (G y) + Φ y) (fderiv ℝ ψ y) := by
        refine (ae_restrict_mem hQ_open.measurableSet).mono fun y hyQ => ?_
        by_cases hyΩ : y ∈ shear a '' U_core
        · rw [indicator_of_mem hyΩ]
        · rw [indicator_of_notMem hyΩ]
          have hNot : y ∉ tsupport ψ := hSuppΩ y hyQ hyΩ
          have hEv : ψ =ᶠ[𝓝 y] (fun _ => (0 : Cartesian)) := notMem_tsupport_iff_eventuallyEq.mp hNot
          have hZ : fderiv ℝ ψ y = 0 := by rw [hEv.fderiv_eq]; exact fderiv_const_apply (0 : Cartesian)
          have hP0 : ∀ S : Tensor, frobeniusPairing S (0 : Tensor) = 0 := fun S => by
            have hEq : frobeniusPairing S (0 : Tensor) =
                ∑ j : Fin 3, ⟪S (EuclideanSpace.single j 1), (0 : Cartesian)⟫_ℝ := rfl
            rw [hEq]; simp
          rw [hZ, hP0]
      rw [← integral_congr_ae hAE, MeasureTheory.setIntegral_indicator hΩ_open.measurableSet, hSub]
    have hR_eq : (∫ y in Q_graph, ⟪f y, ψ y⟫_ℝ) =
        ∫ y in shear a '' U_core, ⟪f y, ψ y⟫_ℝ := by
      have hSub : Q_graph ∩ (shear a '' U_core) = shear a '' U_core :=
        inter_eq_self_of_subset_right hΩ_sub
      have hAE : ∀ᵐ y ∂volume.restrict Q_graph,
          (shear a '' U_core).indicator (fun y => ⟪f y, ψ y⟫_ℝ) y = ⟪f y, ψ y⟫_ℝ := by
        refine (ae_restrict_mem hQ_open.measurableSet).mono fun y hyQ => ?_
        by_cases hyΩ : y ∈ shear a '' U_core
        · rw [indicator_of_mem hyΩ]
        · rw [indicator_of_notMem hyΩ]
          have hZ : ψ y = 0 := image_eq_zero_of_notMem_tsupport (hSuppΩ y hyQ hyΩ)
          rw [hZ, inner_zero_right]
      rw [← integral_congr_ae hAE, MeasureTheory.setIntegral_indicator hΩ_open.measurableSet, hSub]
    rw [hL_eq, hR_eq, W.eq_wall ψ hψ hψc hψS] at hMom
    have hΩ_bnd : Bornology.IsBounded (shear a '' U_core) := by
      have hSubCl : shear a '' U_core ⊆ shear a '' closedBall z₀ R_cap :=
        image_mono (inter_subset_left.trans ball_subset_closedBall)
      exact ((isCompact_closedBall z₀ R_cap).image (contDiff_shear ha).continuous).isBounded.subset
        hSubCl
    have hClosSub : closure (shear a '' U_core) ⊆ ball 0 R := by
      have hSubCl : shear a '' U_core ⊆ shear a '' closedBall z₀ R_cap :=
        image_mono (inter_subset_left.trans ball_subset_closedBall)
      exact (closure_minimal hSubCl
        ((isCompact_closedBall z₀ R_cap).image (contDiff_shear ha).continuous).isClosed).trans
        hCapBall
    let F : Tensor →L[ℝ] Lemma01ZeroTraceGraph.FrobeniusGradient :=
      cartesianFrobenius.toContinuousLinearMap
    have hΦ_lp : MemLp (fun y => cartesianFrobenius (Φ y)) 2
        (volume.restrict (shear a '' U_core)) :=
      memLp_of_contDiffOn_closure hΩ_open hΩ_bnd hClosSub (F.contDiff.comp_contDiffOn hΦ)
    have hf_lp : MemLp f 2 (volume.restrict (shear a '' U_core)) :=
      memLp_of_contDiffOn_closure hΩ_open hΩ_bnd hClosSub hf
    have hΦb_lp : MemLp (fun y => cartesianFrobenius (W.Φ_b y)) 2
        (volume.restrict (shear a '' U_core)) :=
      memLp_of_contDiff_bounded hΩ_open hΩ_bnd (F.contDiff.comp W.contDiff_Φ)
    have hfb_lp : MemLp W.f_b 2 (volume.restrict (shear a '' U_core)) :=
      memLp_of_contDiff_bounded hΩ_open hΩ_bnd W.contDiff_f
    have hStress0 : MemLp (fun y => cartesianFrobenius (stress η (p y) (G y))) 2
        (volume.restrict (shear a '' U_core)) :=
      memLp_frob_stress (MemLp.mono_measure hRestLe hSol.pressure_memLp)
        (MemLp.mono_measure hRestLe hSol.gradient_memLp)
    have hStress_lp : MemLp (fun y => cartesianFrobenius (stress η (p y) (G y) + Φ y)) 2
        (volume.restrict (shear a '' U_core)) := by
      have hSumEq : (fun y => cartesianFrobenius (stress η (p y) (G y) + Φ y)) =
          (fun y => cartesianFrobenius (stress η (p y) (G y))) +
            fun y => cartesianFrobenius (Φ y) := by
        ext y k; simp [map_add]
      rw [hSumEq]
      exact MemLp.add hStress0 hΦ_lp
    have hPsi_lp : MemLp ψ 2 (volume.restrict (shear a '' U_core)) :=
      hψ.continuous.memLp_of_hasCompactSupport hψc
    have hDPsi_lp : MemLp (fun y => cartesianFrobenius (fderiv ℝ ψ y)) 2
        (volume.restrict (shear a '' U_core)) :=
      (F.continuous.comp (hψ.continuous_fderiv (by simp))).memLp_of_hasCompactSupport
        ((hψc.fderiv ℝ).comp_left (map_zero F))
    have hI1 := integrable_frobeniusPairing_of_frob hStress_lp hDPsi_lp
    have hI2 := integrable_frobeniusPairing_of_frob hΦb_lp hDPsi_lp
    have hI3 := integrable_inner_memLp hf_lp hPsi_lp
    have hI4 := integrable_inner_memLp hfb_lp hPsi_lp
    have hLHS : (∫ y in shear a '' U_core,
          frobeniusPairing (stress η (p y) (G y) + (Φ y - W.Φ_b y)) (fderiv ℝ ψ y)) =
        (∫ y in shear a '' U_core,
          frobeniusPairing (stress η (p y) (G y) + Φ y) (fderiv ℝ ψ y)) -
        ∫ y in shear a '' U_core, frobeniusPairing (W.Φ_b y) (fderiv ℝ ψ y) := by
      have hFun : (fun y => frobeniusPairing (stress η (p y) (G y) + (Φ y - W.Φ_b y))
            (fderiv ℝ ψ y)) =
          fun y => frobeniusPairing (stress η (p y) (G y) + Φ y) (fderiv ℝ ψ y) -
            frobeniusPairing (W.Φ_b y) (fderiv ℝ ψ y) := by
        ext y
        rw [← add_sub_assoc, frobeniusPairing_sub_left]
      rw [hFun, integral_sub hI1 hI2]
    have hRHS : (∫ y in shear a '' U_core, ⟪f y - W.f_b y, ψ y⟫_ℝ) =
        (∫ y in shear a '' U_core, ⟪f y, ψ y⟫_ℝ) -
        ∫ y in shear a '' U_core, ⟪W.f_b y, ψ y⟫_ℝ := by
      have hFun : (fun y => ⟪f y - W.f_b y, ψ y⟫_ℝ) =
          fun y => ⟪f y, ψ y⟫_ℝ - ⟪W.f_b y, ψ y⟫_ℝ := by
        ext y; exact inner_sub_left _ _ _
      rw [hFun, integral_sub hI3 hI4]
    have hWallSub : (∫ y in shear a '' U_core,
          (frobeniusPairing (W.Φ_b y) (fderiv ℝ ψ y) - ⟪W.f_b y, ψ y⟫_ℝ)) =
        (∫ y in shear a '' U_core, frobeniusPairing (W.Φ_b y) (fderiv ℝ ψ y)) -
        ∫ y in shear a '' U_core, ⟪W.f_b y, ψ y⟫_ℝ :=
      integral_sub hI2 hI4
    rw [hWallSub] at hMom
    rw [hLHS, hRHS]
    linarith

def CapWeakSetup.ofInterior {η : ℝ} (hη : 0 < η) {Q T : Set Cartesian}
    {wall : (Cartesian → Cartesian) → (Cartesian → Cartesian) → ℝ}
    {u : Cartesian → Cartesian} {G : Cartesian → Tensor} {p : Cartesian → ℝ}
    {f : Cartesian → Cartesian} {Φ : Cartesian → Tensor} {d : Cartesian → ℝ}
    {b : Cartesian → Cartesian}
    (hSol : Lemma05Statement.LocalWeakSolution η Q T wall u G p f Φ d b)
    {x₀ : Cartesian} {R_int : ℝ} (hRint : 0 < R_int)
    (hBallQ : ball x₀ R_int ⊆ Q) (hBallT : ball x₀ (R_int / 2) ⊆ T)
    (hWallZero : ∀ ψ : Cartesian → Cartesian, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      tsupport ψ ⊆ ball x₀ (R_int / 2) → wall b ψ = 0)
    (hf : ContDiffOn ℝ ∞ f (ball x₀ (R_int / 2)))
    (hΦ : ContDiffOn ℝ ∞ Φ (ball x₀ (R_int / 2)))
    (hd : ContDiffOn ℝ ∞ d (ball x₀ (R_int / 2))) : CapWeakSetup := by
  have hShear0 : shear (0 : Transverse → ℝ) = id := by
    ext x i; simp [shear]
  have hRestLe : volume.restrict (ball x₀ R_int) ≤ volume.restrict Q :=
    Measure.restrict_mono hBallQ le_rfl
  refine
    { η := η
      hη := hη
      a := 0
      ha := contDiff_const
      z₀ := x₀
      R_cap := R_int
      hRcap := hRint
      U_core := ball x₀ R_int
      hU_open := isOpen_ball
      hU_bnd := isBounded_ball
      hU_ne := ⟨x₀, mem_ball_self hRint⟩
      hU_conv := convex_ball x₀ R_int
      hU_sub := Subset.rfl
      hU_slice := fun z w hz hw _ => by
        exact ⟨fun _ => ball_subset_ball (by linarith) hw,
          fun _ => ball_subset_ball (by linarith) hz⟩
      hU_vert := fun z _ s _ => by
        by_cases hBall : z + s • axis 2 ∈ ball x₀ R_int
        · exact Or.inl hBall
        · exact Or.inr fun hm => hBall (ball_subset_ball (by linarith) hm)
      hU_off := ?_
      u := u
      G := G
      p := p
      f_eff := f
      Φ_eff := Φ
      d := d
      hf_cd := by simpa only [hShear0, image_id] using hf
      hΦ_cd := by simpa only [hShear0, image_id] using hΦ
      hd_cd := by simpa only [hShear0, image_id] using hd
      hu_lp := by simpa only [hShear0, image_id] using hSol.velocity_memLp.mono_measure hRestLe
      hG_lp := by simpa only [hShear0, image_id] using hSol.gradient_memLp.mono_measure hRestLe
      hp_lp := by simpa only [hShear0, image_id] using hSol.pressure_memLp.mono_measure hRestLe
      hWeak := by
        simpa only [hShear0, image_id] using
          weakDerivative_restrict_open isOpen_ball hBallQ hSol.weakGradient
      hDiv := by
        simpa only [hShear0, image_id] using
          ae_restrict_of_ae_restrict_of_subset hBallQ hSol.divergence
      hMom := ?_ }
  · rw [hShear0, image_id, image_id]
    refine ⟨x₀ + (R_int / 2) • axis 2, ?_, ?_⟩
    · rw [mem_ball, dist_self_add_left, norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith),
        show ‖axis (2 : Fin 3)‖ = 1 by simp [axis, PiLp.norm_single], mul_one]
      linarith
    · intro hm
      have hMem : x₀ + (R_int / 2) • axis 2 ∈ closedBall x₀ (R_int / 4) := by
        simpa only [closure_ball _ (by linarith : R_int / 4 ≠ 0)] using hm
      rw [mem_closedBall, dist_self_add_left, norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith),
        show ‖axis (2 : Fin 3)‖ = 1 by simp [axis, PiLp.norm_single], mul_one] at hMem
      linarith
  · intro ψ hψ hψc hψS
    rw [hShear0, image_id] at hψS ⊢
    have hMom := hSol.momentum ψ hψ hψc (hψS.trans hBallT)
    rw [hWallZero ψ hψ hψc hψS, add_zero] at hMom
    have hL : (∫ y in Q, frobeniusPairing (stress η (p y) (G y) + Φ y) (fderiv ℝ ψ y)) =
        ∫ y in ball x₀ R_int, frobeniusPairing (stress η (p y) (G y) + Φ y) (fderiv ℝ ψ y) := by
      refine setIntegral_eq_of_support_subset isOpen_ball hBallQ fun y hy => ?_
      have hNot : y ∉ tsupport ψ := fun hm => hy (ball_subset_ball (by linarith) (hψS hm))
      have hEv : ψ =ᶠ[𝓝 y] (fun _ => (0 : Cartesian)) := notMem_tsupport_iff_eventuallyEq.mp hNot
      have hZ : fderiv ℝ ψ y = 0 := by rw [hEv.fderiv_eq]; exact fderiv_const_apply (0 : Cartesian)
      have hP0 : ∀ S : Tensor, frobeniusPairing S (0 : Tensor) = 0 := fun S => by
        have hEq : frobeniusPairing S (0 : Tensor) =
            ∑ j : Fin 3, ⟪S (EuclideanSpace.single j 1), (0 : Cartesian)⟫_ℝ := rfl
        rw [hEq]; simp
      rw [hZ, hP0]
    have hR : (∫ y in Q, ⟪f y, ψ y⟫_ℝ) = ∫ y in ball x₀ R_int, ⟪f y, ψ y⟫_ℝ := by
      refine setIntegral_eq_of_support_subset isOpen_ball hBallQ fun y hy => ?_
      have hNot : y ∉ tsupport ψ := fun hm => hy (ball_subset_ball (by linarith) (hψS hm))
      rw [image_eq_zero_of_notMem_tsupport hNot, inner_zero_right]
    rw [← hL, ← hR]
    exact hMom

private noncomputable def innerPairCLM_eval {V W H : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (L₁ : V →L[ℝ] H) (L₂ : W →L[ℝ] H) : V →L[ℝ] W →L[ℝ] ℝ :=
  LinearMap.mkContinuous₂
    (LinearMap.mk₂ ℝ (fun (v : V) (w : W) => ⟪L₁ v, L₂ w⟫_ℝ)
      (fun v₁ v₂ w => by simp only [map_add, inner_add_left])
      (fun c v w => by simp only [map_smul, real_inner_smul_left, smul_eq_mul])
      (fun v w₁ w₂ => by simp only [map_add, inner_add_right])
      (fun c v w => by simp only [map_smul, real_inner_smul_right, smul_eq_mul]))
    (‖L₁‖ * ‖L₂‖)
    (fun v w => by
      calc
        ‖⟪L₁ v, L₂ w⟫_ℝ‖ ≤ ‖L₁ v‖ * ‖L₂ w‖ := norm_inner_le_norm _ _
        _ ≤ (‖L₁‖ * ‖v‖) * (‖L₂‖ * ‖w‖) :=
          mul_le_mul (L₁.le_opNorm v) (L₂.le_opNorm w) (norm_nonneg _)
            (mul_nonneg (norm_nonneg L₁) (norm_nonneg v))
        _ = (‖L₁‖ * ‖L₂‖) * ‖v‖ * ‖w‖ := by ring)

@[simp] private theorem innerPairCLM_eval_apply {V W H : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (L₁ : V →L[ℝ] H) (L₂ : W →L[ℝ] H) (v : V) (w : W) :
    innerPairCLM_eval L₁ L₂ v w = ⟪L₁ v, L₂ w⟫_ℝ := rfl

private theorem innerPairCLM_eval_norm_le {V W H : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (L₁ : V →L[ℝ] H) (L₂ : W →L[ℝ] H) :
    ‖innerPairCLM_eval L₁ L₂‖ ≤ ‖L₁‖ * ‖L₂‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (norm_nonneg L₁) (norm_nonneg L₂))
    fun v => ContinuousLinearMap.opNorm_le_bound _
      (mul_nonneg (mul_nonneg (norm_nonneg L₁) (norm_nonneg L₂)) (norm_nonneg v)) fun w => ?_
  calc
    ‖(innerPairCLM_eval L₁ L₂ v) w‖ = ‖⟪L₁ v, L₂ w⟫_ℝ‖ := rfl
    _ ≤ ‖L₁ v‖ * ‖L₂ w‖ := norm_inner_le_norm _ _
    _ ≤ (‖L₁‖ * ‖v‖) * (‖L₂‖ * ‖w‖) :=
      mul_le_mul (L₁.le_opNorm v) (L₂.le_opNorm w) (norm_nonneg _)
        (mul_nonneg (norm_nonneg L₁) (norm_nonneg v))
    _ = ‖L₁‖ * ‖L₂‖ * ‖v‖ * ‖w‖ := by ring

private theorem contDiffAt_innerPairCLM_eval {E V W H : Type} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W]
    [NormedSpace ℝ W] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {L₁ : E → V →L[ℝ] H} {L₂ : E → W →L[ℝ] H} {t₀ : E} {n : WithTop ℕ∞}
    (hL₁ : ContDiffAt ℝ n L₁ t₀) (hL₂ : ContDiffAt ℝ n L₂ t₀) :
    ContDiffAt ℝ n (fun t => innerPairCLM_eval (L₁ t) (L₂ t)) t₀ := by
  have hCd : ContDiff ℝ n
      (fun p : (V →L[ℝ] H) × (W →L[ℝ] H) => innerPairCLM_eval p.1 p.2) :=
    IsBoundedBilinearMap.contDiff
      { add_left := fun L₁ L₁' L₂ => by ext v w; simp [inner_add_left]
        smul_left := fun c L₁ L₂ => by ext v w; simp [real_inner_smul_left]
        add_right := fun L₁ L₂ L₂' => by ext v w; simp [inner_add_right]
        smul_right := fun c L₁ L₂ => by ext v w; simp [real_inner_smul_right]
        bound := ⟨1, zero_lt_one, fun L₁ L₂ => by
          rw [one_mul]; exact innerPairCLM_eval_norm_le L₁ L₂⟩ }
  exact hCd.contDiffAt.comp t₀ (hL₁.prodMk hL₂)

private noncomputable def innerVecCLM {V H : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] :
    H →L[ℝ] (V →L[ℝ] H) →L[ℝ] (V →L[ℝ] ℝ) :=
  LinearMap.mkContinuous₂
    (LinearMap.mk₂ ℝ
      (fun h L => (innerSL ℝ h).comp L)
      (fun h₁ h₂ L => by ext v; simp)
      (fun c h L => by ext v; simp)
      (fun h L₁ L₂ => by ext v; simp)
      (fun c h L => by ext v; simp))
    1
    (fun h L => by
      dsimp only [LinearMap.mk₂_apply]
      rw [one_mul]
      refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (norm_nonneg h) (norm_nonneg L))
        fun v => ?_
      calc
        ‖(innerSL ℝ h).comp L v‖ = ‖⟪h, L v⟫_ℝ‖ := rfl
        _ ≤ ‖h‖ * ‖L v‖ := norm_inner_le_norm _ _
        _ ≤ ‖h‖ * (‖L‖ * ‖v‖) := mul_le_mul_of_nonneg_left (L.le_opNorm v) (norm_nonneg h)
        _ = ‖h‖ * ‖L‖ * ‖v‖ := (mul_assoc _ _ _).symm)

@[simp] private theorem innerVecCLM_apply {V H : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] (h : H) (L : V →L[ℝ] H) (v : V) :
    innerVecCLM h L v = ⟪h, L v⟫_ℝ := rfl

private theorem memLp_of_frob {μ : Measure Cartesian} {D : Cartesian → Tensor}
    (hD : MemLp (fun y => cartesianFrobenius (D y)) 2 μ) : MemLp D 2 μ := by
  let F_inv : Lemma01ZeroTraceGraph.FrobeniusGradient →L[ℝ] Tensor :=
    cartesianFrobenius.symm.toContinuousLinearMap
  have hEq : F_inv ∘ (fun y => cartesianFrobenius (D y)) = D := by
    funext y; exact cartesianFrobenius.symm_apply_apply (D y)
  simpa only [hEq] using F_inv.comp_memLp' hD

private theorem memLp_tensor_comp_bounded {U : Set Cartesian} (hUb : Bornology.IsBounded U)
    {D : Cartesian → Tensor} (hD : MemLp D 2 (volume.restrict U))
    {A : Cartesian → Tensor} (hA : ContinuousOn A (closure U)) :
    MemLp (fun z => (D z).comp (A z)) 2 (volume.restrict U) := by
  have : CompactSpace (closure U) := isCompact_iff_compactSpace.mp hUb.isCompact_closure
  let fA : C(closure U, Tensor) := ⟨fun x => A x.1, hA.domRestrict⟩
  let A_top : Lp Tensor ⊤ (volume.restrict U) := Lemma05CompactLinfty.continuousToLinfty U fA
  let D_lp : Lp Tensor 2 (volume.restrict U) := hD.toLp D
  let P : Lp Tensor 2 (volume.restrict U) := lpTopCompL2 (volume.restrict U) A_top D_lp
  refine (Lp.memLp P).ae_eq ?_
  filter_upwards [lpTopCompL2_ae (volume.restrict U) A_top D_lp,
    Lemma05CompactLinfty.continuousToLinfty_ae_of_subset (Q := U) subset_closure fA,
    hD.coeFn_toLp] with z hzP hzA hzD
  rcases hzA with ⟨hzK, hzA⟩
  rw [hzP, hzA, hzD]
  rfl

private theorem memLp_cutoffDerivative {U : Set Cartesian} (hU : IsOpen U)
    (hUb : Bornology.IsBounded U) {χ : Cartesian → ℝ} (hχ : ContDiff ℝ ∞ χ)
    {u : Cartesian → Cartesian} {D : Cartesian → Tensor}
    (hu : MemLp u 2 (volume.restrict U)) (hD : MemLp D 2 (volume.restrict U)) :
    MemLp (cutoffDerivative χ u D) 2 (volume.restrict U) := by
  let F : Tensor →L[ℝ] Lemma01ZeroTraceGraph.FrobeniusGradient :=
    cartesianFrobenius.toContinuousLinearMap
  have hχCont : ContinuousOn χ (closure U) := hχ.continuous.continuousOn
  obtain ⟨Cχ, hCχ⟩ := hUb.isCompact_closure.bddAbove_image hχCont.norm
  have hCχ_pos : 0 ≤ max Cχ 0 := le_max_right _ _
  let DF : Cartesian → Tensor := fun y => χ y • D y
  have hF_D : MemLp (fun y => F (D y)) 2 (volume.restrict U) := F.comp_memLp' hD
  have hDF_m : AEStronglyMeasurable (fun y => χ y • F (D y)) (volume.restrict U) :=
    hχ.continuous.aestronglyMeasurable.smul hF_D.aestronglyMeasurable
  have hDF_frob : MemLp (fun y => χ y • F (D y)) 2 (volume.restrict U) := by
    refine MemLp.mono' (MemLp.const_smul hF_D.norm (max Cχ 0)) hDF_m ?_
    refine (ae_restrict_mem hU.measurableSet).mono fun y hy => ?_
    have hBound : ‖χ y‖ ≤ max Cχ 0 :=
      (hCχ ⟨y, subset_closure hy, rfl⟩).trans (le_max_left _ _)
    rw [norm_smul, Pi.smul_apply, smul_eq_mul]
    exact mul_le_mul_of_nonneg_right hBound (norm_nonneg _)
  let B : (Cartesian →L[ℝ] ℝ) →L[ℝ] Cartesian →L[ℝ] Tensor :=
    ContinuousLinearMap.smulRightL ℝ Cartesian Cartesian
  let dχMap : Cartesian → Cartesian →L[ℝ] Lemma01ZeroTraceGraph.FrobeniusGradient :=
    fun y => F.comp (B (fderiv ℝ χ y))
  have hdχCont : Continuous dχMap :=
    ((ContinuousLinearMap.compSL Cartesian Tensor _ (RingHom.id ℝ) (RingHom.id ℝ) F).continuous.comp
      (B.continuous.comp (hχ.continuous_fderiv (by simp))))
  obtain ⟨Cdχ, hCdχ⟩ := hUb.isCompact_closure.bddAbove_image hdχCont.continuousOn.norm
  have hCdχ_m : AEStronglyMeasurable (fun y => dχMap y (u y)) (volume.restrict U) := by
    let ev : (Cartesian →L[ℝ] Lemma01ZeroTraceGraph.FrobeniusGradient) × Cartesian →
        Lemma01ZeroTraceGraph.FrobeniusGradient := fun p => p.1 p.2
    have hEvCont : Continuous ev := isBoundedBilinearMap_apply.continuous
    exact hEvCont.comp_aestronglyMeasurable
      (hdχCont.aestronglyMeasurable.prodMk hu.aestronglyMeasurable)
  have hCdχ_frob : MemLp (fun y => dχMap y (u y)) 2 (volume.restrict U) := by
    refine MemLp.mono' (MemLp.const_smul hu.norm (max Cdχ 0)) hCdχ_m ?_
    refine (ae_restrict_mem hU.measurableSet).mono fun y hy => ?_
    have hBound : ‖dχMap y‖ ≤ max Cdχ 0 :=
      (hCdχ ⟨y, subset_closure hy, rfl⟩).trans (le_max_left _ _)
    calc
      ‖dχMap y (u y)‖ ≤ ‖dχMap y‖ * ‖u y‖ := (dχMap y).le_opNorm (u y)
      _ ≤ (max Cdχ 0) * ‖u y‖ := mul_le_mul_of_nonneg_right hBound (norm_nonneg _)
      _ = ((max Cdχ 0) • fun z => ‖u z‖) y := rfl
  have hSumEq : (fun y => cartesianFrobenius (cutoffDerivative χ u D y)) =
      (fun y => χ y • F (D y)) + fun y => dχMap y (u y) := by
    funext y
    simp [cutoffDerivative, F, dχMap, B]
  refine memLp_of_frob ?_
  rw [hSumEq]
  exact MemLp.add hDF_frob hCdχ_frob

private noncomputable def capVelocityOfWeak {Ω : Set Cartesian} {u : Cartesian → Cartesian}
    {G : Cartesian → Tensor} (hu : MemLp u 2 (volume.restrict Ω))
    (hG : MemLp G 2 (volume.restrict Ω)) (hWeak : WeakDerivative volume Ω u G) :
    CapVelocity Ω :=
  (toVelocityJets Ω).symm
    ⟨(hu.toLp u, hG.toLp G),
      Lemma03PhysicalH1.weakDerivative_congr hWeak hu.coeFn_toLp.symm hG.coeFn_toLp.symm⟩

private theorem velocityProjection_capVelocityOfWeak {Ω : Set Cartesian}
    {u : Cartesian → Cartesian} {G : Cartesian → Tensor} (hu : MemLp u 2 (volume.restrict Ω))
    (hG : MemLp G 2 (volume.restrict Ω)) (hWeak : WeakDerivative volume Ω u G) :
    (velocityProjection Ω (capVelocityOfWeak hu hG hWeak) : Cartesian → Cartesian) =ᵐ[volume.restrict Ω]
      u := by
  have hFst : velocityProjection Ω (capVelocityOfWeak hu hG hWeak) = hu.toLp u := by
    rw [← toVelocityJets_fst, capVelocityOfWeak, ContinuousLinearEquiv.apply_symm_apply]
  exact hFst ▸ hu.coeFn_toLp

private theorem operatorGradientProjection_capVelocityOfWeak {Ω : Set Cartesian}
    {u : Cartesian → Cartesian} {G : Cartesian → Tensor} (hu : MemLp u 2 (volume.restrict Ω))
    (hG : MemLp G 2 (volume.restrict Ω)) (hWeak : WeakDerivative volume Ω u G) :
    (operatorGradientProjection Ω (capVelocityOfWeak hu hG hWeak) : Cartesian → Tensor) =ᵐ[volume.restrict Ω]
      G := by
  have hSnd : operatorGradientProjection Ω (capVelocityOfWeak hu hG hWeak) = hG.toLp G := by
    rw [← toVelocityJets_snd, capVelocityOfWeak, ContinuousLinearEquiv.apply_symm_apply]
  exact hSnd ▸ hG.coeFn_toLp

private theorem unshear_eq_shear_neg (a : Transverse → ℝ) : unshear a = shear (-a) := by
  ext y i
  simp [unshear, shear, neg_smul, sub_eq_add_neg]

private theorem measurePreserving_unshear {a : Transverse → ℝ} (ha : ContDiff ℝ ∞ a)
    (U : Set Cartesian) :
    MeasurePreserving (unshear a) (volume.restrict (shear a '' U)) (volume.restrict U) := by
  have hEmb : MeasurableEmbedding (unshear a) :=
    (shearHomeomorph ha).symm.toMeasurableEquiv.measurableEmbedding
  have hPre : unshear a ⁻¹' U = shear a '' U := by
    ext y
    constructor
    · intro hy; exact ⟨unshear a y, hy, shear_unshear a y⟩
    · rintro ⟨z, hz, rfl⟩; rw [Set.mem_preimage, unshear_shear]; exact hz
  have hMP : MeasurePreserving (unshear a) volume volume := by
    rw [unshear_eq_shear_neg]
    exact measurePreserving_shear ha.neg
  simpa only [hPre] using hMP.restrict_preimage_emb hEmb U

private theorem flatShift_image_U_core (S : CapWeakSetup) {ζ : Cartesian → ℝ}
    (hζ_cd : ContDiff ℝ ∞ ζ) (hζ_supp : tsupport ζ ⊆ ball S.z₀ (S.R_cap / 8))
    {M : ℝ} (hM : ∀ z, ‖fderiv ℝ ζ z‖ ≤ M) {t : Transverse} (ht : M * ‖t‖ < 1 / 2) :
    flatShift ζ t '' S.U_core = S.U_core := by
  have hBall : flatShift ζ t '' ball S.z₀ (S.R_cap / 8) = ball S.z₀ (S.R_cap / 8) :=
    flatShift_image_subset_self hζ_cd hM ht hζ_supp
  let H := flatShiftHomeo hζ_cd hM ht
  have hMemBall : ∀ z : Cartesian, z ∈ ball S.z₀ (S.R_cap / 8) ↔
      flatShift ζ t z ∈ ball S.z₀ (S.R_cap / 8) := by
    intro z
    constructor
    · intro hz
      have : flatShift ζ t z ∈ flatShift ζ t '' ball S.z₀ (S.R_cap / 8) := ⟨z, hz, rfl⟩
      rwa [hBall] at this
    · intro hfz
      rw [← hBall] at hfz
      rcases hfz with ⟨w, hw, hEq⟩
      have hzw : w = z := H.injective hEq
      rwa [← hzw]
  have hMemU : ∀ z : Cartesian, z ∈ S.U_core ↔ flatShift ζ t z ∈ S.U_core := by
    intro z
    by_cases hz : z ∈ ball S.z₀ (S.R_cap / 8)
    · have hfz : flatShift ζ t z ∈ ball S.z₀ (S.R_cap / 8) := (hMemBall z).mp hz
      have h2 : (flatShift ζ t z) 2 = z 2 := by simp [flatShift, horizVecL]
      exact S.hU_slice z (flatShift ζ t z) hz hfz h2
    · have hNot : z ∉ tsupport ζ := fun hm => hz (hζ_supp hm)
      rw [flatShift_eq_of_notMem_tsupport hNot]
  ext w
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact (hMemU z).mp hz
  · intro hw
    refine ⟨H.symm w, ?_, H.apply_symm_apply w⟩
    refine (hMemU (H.symm w)).mpr ?_
    change flatShift ζ t (flatInvShift hζ_cd hM ht.le w) ∈ S.U_core
    rw [flatShift_flatInvShift]
    exact hw

private theorem physShift_eq_id_of_notMem_tsupport {a : Transverse → ℝ} {ζ : Cartesian → ℝ}
    {t : Transverse} {y : Cartesian} (hy : unshear a y ∉ tsupport ζ) :
    physShift a ζ t y = y := by
  rw [physShift, flatShift_eq_of_notMem_tsupport hy, shear_unshear]

private theorem physShiftDeriv_eq_id_of_notMem_tsupport {a : Transverse → ℝ}
    (ha : ContDiff ℝ ∞ a) {ζ : Cartesian → ℝ} {t : Transverse} {y : Cartesian}
    (hy : unshear a y ∉ tsupport ζ) :
    physShiftDeriv (a := a) ζ t y = ContinuousLinearMap.id ℝ Cartesian := by
  have hEv : ζ =ᶠ[𝓝 (unshear a y)] (fun _ => (0 : ℝ)) := notMem_tsupport_iff_eventuallyEq.mp hy
  have hZ : fderiv ℝ ζ (unshear a y) = 0 := by rw [hEv.fderiv_eq]; exact fderiv_const_apply 0
  have hFlatZ : flatShift ζ t (unshear a y) = unshear a y := flatShift_eq_of_notMem_tsupport hy
  have hFlatD : flatShiftDeriv ζ t (unshear a y) = ContinuousLinearMap.id ℝ Cartesian := by
    simp [flatShiftDeriv, hZ]
  rw [physShiftDeriv, hFlatZ, hFlatD, ContinuousLinearMap.id_comp]
  exact fderiv_shear_comp_unshear ha y

private theorem physShiftInvLin_eq_id_of_notMem_tsupport {a : Transverse → ℝ}
    (ha : ContDiff ℝ ∞ a) {ζ : Cartesian → ℝ} {t : Transverse} {y : Cartesian}
    (hy : unshear a y ∉ tsupport ζ) :
    physShiftInvLin a ζ t y = ContinuousLinearMap.id ℝ Cartesian := by
  have hEv : ζ =ᶠ[𝓝 (unshear a y)] (fun _ => (0 : ℝ)) := notMem_tsupport_iff_eventuallyEq.mp hy
  have hZ : fderiv ℝ ζ (unshear a y) = 0 := by rw [hEv.fderiv_eq]; exact fderiv_const_apply 0
  have hP : physShift a ζ t y = y := physShift_eq_id_of_notMem_tsupport hy
  have hSm0 : (0 : Cartesian →L[ℝ] ℝ).smulRight (horizVecL t) = 0 := by ext e; simp
  have hDet0 : (physShiftDet a ζ t y)⁻¹ • (0 : Tensor) = 0 := by ext e; simp
  rw [physShiftInvLin_eq_sub, hZ, hP, hSm0, ContinuousLinearMap.zero_comp,
    ContinuousLinearMap.comp_zero, hDet0, sub_zero]
  exact fderiv_shear_comp_unshear ha y

private theorem physShiftDet_eq_one_of_notMem_tsupport {a : Transverse → ℝ} {ζ : Cartesian → ℝ}
    {t : Transverse} {y : Cartesian} (hy : unshear a y ∉ tsupport ζ) :
    physShiftDet a ζ t y = 1 := by
  have hEv : ζ =ᶠ[𝓝 (unshear a y)] (fun _ => (0 : ℝ)) := notMem_tsupport_iff_eventuallyEq.mp hy
  have hZ : fderiv ℝ ζ (unshear a y) = 0 := by rw [hEv.fderiv_eq]; exact fderiv_const_apply 0
  simp [physShiftDet, flatShiftDet, hZ]

private theorem physShiftHomeo_symm_eq_self_of_notMem_tsupport {a : Transverse → ℝ}
    (ha : ContDiff ℝ ∞ a) {ζ : Cartesian → ℝ} (hζ_cd : ContDiff ℝ ∞ ζ) {M : ℝ}
    (hM : ∀ z, ‖fderiv ℝ ζ z‖ ≤ M) {t : Transverse} (ht : M * ‖t‖ < 1 / 2)
    {y : Cartesian} (hy : unshear a y ∉ tsupport ζ) :
    (physShiftHomeo ha hζ_cd hM ht).symm y = y := by
  refine (physShiftHomeo ha hζ_cd hM ht).symm_apply_eq.mpr ?_
  exact (physShift_eq_id_of_notMem_tsupport hy).symm

private theorem physShiftHomeo_symm_mem_shear_ball_iff {a : Transverse → ℝ}
    (ha : ContDiff ℝ ∞ a) {ζ : Cartesian → ℝ} (hζ_cd : ContDiff ℝ ∞ ζ) {M : ℝ}
    (hM : ∀ z, ‖fderiv ℝ ζ z‖ ≤ M) {t : Transverse} (ht : M * ‖t‖ < 1 / 2)
    {z₀ : Cartesian} {r : ℝ} (hSupp : tsupport ζ ⊆ ball z₀ r) (y : Cartesian) :
    (physShiftHomeo ha hζ_cd hM ht).symm y ∈ shear a '' ball z₀ r ↔ y ∈ shear a '' ball z₀ r := by
  have hBall := flatShift_image_subset_self hζ_cd hM ht hSupp
  have hPhys : physShift a ζ t '' (shear a '' ball z₀ r) = shear a '' ball z₀ r := by
    ext w
    constructor
    · rintro ⟨x, ⟨z, hz, rfl⟩, rfl⟩
      rw [physShift, unshear_shear]
      have hz' : flatShift ζ t z ∈ flatShift ζ t '' ball z₀ r := ⟨z, hz, rfl⟩
      rw [hBall] at hz'
      exact ⟨_, hz', rfl⟩
    · rintro ⟨z, hz, rfl⟩
      rw [← hBall] at hz
      rcases hz with ⟨z', hz', hEq⟩
      refine ⟨shear a z', ⟨z', hz', rfl⟩, ?_⟩
      simp only [physShift, unshear_shear, hEq]
  let H := physShiftHomeo ha hζ_cd hM ht
  have hH_eq : H '' (shear a '' ball z₀ r) = shear a '' ball z₀ r := hPhys
  constructor
  · intro hy
    have : H (H.symm y) ∈ H '' (shear a '' ball z₀ r) := ⟨H.symm y, hy, rfl⟩
    rw [H.apply_symm_apply, hH_eq] at this
    exact this
  · intro hy
    rw [← hH_eq] at hy
    rcases hy with ⟨x, hx, hEq⟩
    have hx' : x = H.symm y := by rw [← hEq, H.symm_apply_apply]
    rwa [← hx']

private theorem mem_shear_image_iff {a : Transverse → ℝ} (ha : ContDiff ℝ ∞ a)
    {U : Set Cartesian} {z : Cartesian} :
    shear a z ∈ shear a '' U ↔ z ∈ U :=
  ⟨fun ⟨_, hx, hEq⟩ => (shearHomeomorph ha).injective hEq ▸ hx, fun hz => ⟨z, hz, rfl⟩⟩

private theorem norm_smulRight_le_opNorm (c : Cartesian →L[ℝ] ℝ) (x : Cartesian) :
    ‖c.smulRight x‖ ≤ ‖c‖ * ‖x‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (norm_nonneg c) (norm_nonneg x)) fun e => by
    calc
      ‖c.smulRight x e‖ = ‖c e‖ * ‖x‖ := by rw [ContinuousLinearMap.smulRight_apply, norm_smul]
      _ ≤ (‖c‖ * ‖e‖) * ‖x‖ := mul_le_mul_of_nonneg_right (c.le_opNorm e) (norm_nonneg x)
      _ = ‖c‖ * ‖x‖ * ‖e‖ := by ring

private theorem exists_smooth_approx_shearedCap (S : CapWeakSetup) {w : Cartesian → Cartesian}
    {G_w : Cartesian → Tensor} (hw : MemLp w 2 (volume.restrict (shear S.a '' S.U_core)))
    (hGw : MemLp G_w 2 (volume.restrict (shear S.a '' S.U_core)))
    (hWeak : WeakDerivative volume (shear S.a '' S.U_core) w G_w)
    (hw0 : ∀ y ∈ shear S.a '' S.U_core, y ∉ shear S.a '' closedBall S.z₀ (2 * S.R_cap / 5) → w y = 0)
    (hGw0 : ∀ y ∈ shear S.a '' S.U_core, y ∉ shear S.a '' closedBall S.z₀ (2 * S.R_cap / 5) → G_w y = 0) :
    ∃ v_n : ℕ → Cartesian → Cartesian,
      (∀ k, ContDiff ℝ ∞ (v_n k) ∧ HasCompactSupport (v_n k)) ∧
      Tendsto (fun k => eLpNorm (v_n k - w) 2 (volume.restrict (shear S.a '' S.U_core)))
        atTop (𝓝 0) ∧
      Tendsto (fun k => eLpNorm (fderiv ℝ (v_n k) - G_w) 2 (volume.restrict (shear S.a '' S.U_core)))
        atTop (𝓝 0) := by
  let Ω := shear S.a '' S.U_core
  have hΩ_open : IsOpen Ω := (shearHomeomorph S.ha).isOpenMap _ S.hU_open
  have hΩ_bnd : Bornology.IsBounded Ω := by
    have hK : IsCompact (shear S.a '' closure S.U_core) :=
      S.hU_bnd.isCompact_closure.image (contDiff_shear S.ha).continuous
    exact hK.isBounded.subset (image_mono subset_closure)
  have hPreU : shear S.a ⁻¹' Ω = S.U_core := by
    ext z
    simp [Ω, mem_shear_image_iff S.ha]
  let w_flat : Cartesian → Cartesian := w ∘ shear S.a
  let G_flat : Cartesian → Tensor := fun z => (G_w (shear S.a z)).comp (fderiv ℝ (shear S.a) z)
  have hMP_shear : MeasurePreserving (shear S.a) (volume.restrict S.U_core) (volume.restrict Ω) := by
    have hEmb := (shearHomeomorph S.ha).toMeasurableEquiv.measurableEmbedding
    simpa only [hPreU] using (measurePreserving_shear S.ha).restrict_preimage_emb hEmb Ω
  have hw_flat : MemLp w_flat 2 (volume.restrict S.U_core) :=
    hw.comp_measurePreserving hMP_shear
  have hGw_flat0 : MemLp (fun z => G_w (shear S.a z)) 2 (volume.restrict S.U_core) :=
    hGw.comp_measurePreserving hMP_shear
  have hG_flat : MemLp G_flat 2 (volume.restrict S.U_core) :=
    memLp_tensor_comp_bounded S.hU_bnd hGw_flat0
      (((contDiff_shear S.ha).continuous_fderiv (by simp)).continuousOn)
  have hWeak_flat : WeakDerivative volume S.U_core w_flat G_flat := by
    have h := Lemma05NormalShear.weakDerivative_shear S.ha hWeak hw hGw
    rwa [hPreU] at h
  let K_flat : Set Cartesian := closedBall S.z₀ (2 * S.R_cap / 5)
  have hK_closed : IsClosed K_flat := isClosed_closedBall
  have hw_flat0 : ∀ z ∈ S.U_core, z ∉ K_flat → w_flat z = 0 := by
    intro z hz hnz
    refine hw0 (shear S.a z) ⟨z, hz, rfl⟩ ?_
    rwa [mem_shear_image_iff S.ha]
  have hG_flat0 : ∀ z ∈ S.U_core, z ∉ K_flat → G_flat z = 0 := by
    intro z hz hnz
    have hGz : G_w (shear S.a z) = 0 := by
      refine hGw0 (shear S.a z) ⟨z, hz, rfl⟩ ?_
      rwa [mem_shear_image_iff S.ha]
    simp [G_flat, hGz]
  have hCover : ∀ s ∈ Ioo (0 : ℝ) 1, ∀ z ∈ closure S.U_core,
      z + s • axis 2 ∈ S.U_core ∪ K_flatᶜ := by
    intro s hs z hz
    rcases S.hU_vert z hz s hs.1 with hIn | hOut
    · exact Or.inl hIn
    · exact Or.inr fun (hm : z + s • axis 2 ∈ closedBall S.z₀ (2 * S.R_cap / 5)) =>
        hOut (mem_ball.mpr ((mem_closedBall.mp hm).trans_lt (by linarith [S.hRcap])))
  have hApprox (k : ℕ) : ∃ vf : Cartesian → Cartesian,
      ContDiff ℝ ∞ vf ∧ HasCompactSupport vf ∧
      eLpNorm (vf - w_flat) 2 (volume.restrict S.U_core) < ENNReal.ofReal (1 / (k + 1 : ℝ)) ∧
      eLpNorm (fderiv ℝ vf - G_flat) 2 (volume.restrict S.U_core) < ENNReal.ofReal (1 / (k + 1 : ℝ)) :=
    Lemma03LocalizedDensity.exists_smooth_approximation (μ := volume) S.hU_open S.hU_bnd
      hK_closed hWeak_flat hw_flat hG_flat hw_flat0 hG_flat0 (axis 2) zero_lt_one hCover
      (ENNReal.ofReal_pos.mpr (by positivity)) ENNReal.ofReal_ne_top
  choose vf hvf_cd hvf_supp hvf_u hvf_G using hApprox
  let v_n : ℕ → Cartesian → Cartesian := fun k y => vf k (unshear S.a y)
  have hUnshearCont : Continuous (fun y => fderiv ℝ (unshear S.a) y) :=
    (contDiff_unshear S.ha).continuous_fderiv (by simp)
  obtain ⟨C_u, hC_u⟩ := hΩ_bnd.isCompact_closure.bddAbove_image hUnshearCont.continuousOn.norm
  let M_u : ℝ := max C_u 1
  have hM_u_pos : 0 < M_u := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hMP_un : MeasurePreserving (unshear S.a) (volume.restrict Ω) (volume.restrict S.U_core) :=
    measurePreserving_unshear S.ha S.U_core
  have hEpsLim : Tendsto (fun k : ℕ => ENNReal.ofReal (1 / (k + 1 : ℝ))) atTop (𝓝 0) := by
    simpa only [ENNReal.ofReal_zero] using
      ENNReal.tendsto_ofReal tendsto_one_div_add_atTop_nhds_zero_nat
  refine ⟨v_n, fun k => ?_, ?_, ?_⟩
  · refine ⟨(hvf_cd k).comp (contDiff_unshear S.ha), ?_⟩
    refine HasCompactSupport.of_support_subset_isCompact
      ((hvf_supp k).isCompact.image (contDiff_shear S.ha).continuous) ?_
    intro y hy
    have hy' : unshear S.a y ∈ tsupport (vf k) :=
      subset_closure (Function.mem_support.mpr (by simpa [v_n] using Function.mem_support.mp hy))
    exact ⟨unshear S.a y, hy', shear_unshear S.a y⟩
  · have hEq (k : ℕ) : eLpNorm (v_n k - w) 2 (volume.restrict Ω) =
        eLpNorm (vf k - w_flat) 2 (volume.restrict S.U_core) := by
      have hFun : v_n k - w = (vf k - w_flat) ∘ unshear S.a := by
        ext y; simp [v_n, w_flat, shear_unshear]
      rw [hFun]
      exact eLpNorm_comp_measurePreserving
        ((hvf_cd k).continuous.aestronglyMeasurable.sub hw_flat.aestronglyMeasurable) hMP_un
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hEpsLim
      (fun _ => zero_le) fun k => ?_
    rw [hEq k]
    exact (hvf_u k).le
  · have hEpsLimG : Tendsto (fun k : ℕ => ENNReal.ofReal M_u * ENNReal.ofReal (1 / (k + 1 : ℝ)))
        atTop (𝓝 0) := by
      simpa only [mul_zero] using
        ENNReal.Tendsto.const_mul hEpsLim (Or.inr ENNReal.ofReal_ne_top)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hEpsLimG
      (fun _ => zero_le) fun k => ?_
    have hD_eq (y : Cartesian) : fderiv ℝ (v_n k) y - G_w y =
        (fderiv ℝ (vf k) (unshear S.a y) - G_flat (unshear S.a y)).comp
          (fderiv ℝ (unshear S.a) y) := by
      have h1 := ((hvf_cd k).differentiable (by simp) (unshear S.a y)).hasFDerivAt
      have h2 := ((contDiff_unshear S.ha).differentiable (by simp) y).hasFDerivAt
      have hDeriv : fderiv ℝ (v_n k) y =
          (fderiv ℝ (vf k) (unshear S.a y)).comp (fderiv ℝ (unshear S.a) y) :=
        (h1.comp y h2).fderiv
      have hGw_eq : G_w y = (G_flat (unshear S.a y)).comp (fderiv ℝ (unshear S.a) y) := by
        dsimp only [G_flat]
        rw [shear_unshear, ContinuousLinearMap.comp_assoc, fderiv_shear_comp_unshear S.ha y,
          ContinuousLinearMap.comp_id]
      rw [hDeriv, hGw_eq, ContinuousLinearMap.sub_comp]
    have hLe : eLpNorm (fderiv ℝ (v_n k) - G_w) 2 (volume.restrict Ω) ≤
        eLpNorm (M_u • fun y => ‖(fderiv ℝ (vf k) - G_flat) (unshear S.a y)‖) 2
          (volume.restrict Ω) := by
      refine eLpNorm_mono_ae_real ?_
      refine (ae_restrict_mem hΩ_open.measurableSet).mono fun y hy => ?_
      have hBound : ‖fderiv ℝ (unshear S.a) y‖ ≤ M_u :=
        (hC_u ⟨y, subset_closure hy, rfl⟩).trans (le_max_left _ _)
      dsimp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      rw [hD_eq y]
      calc
        ‖(fderiv ℝ (vf k) (unshear S.a y) - G_flat (unshear S.a y)).comp
            (fderiv ℝ (unshear S.a) y)‖
            ≤ ‖fderiv ℝ (vf k) (unshear S.a y) - G_flat (unshear S.a y)‖ *
                ‖fderiv ℝ (unshear S.a) y‖ := ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ ‖fderiv ℝ (vf k) (unshear S.a y) - G_flat (unshear S.a y)‖ * M_u :=
          mul_le_mul_of_nonneg_left hBound (norm_nonneg _)
        _ = M_u * ‖(fderiv ℝ (vf k) - G_flat) (unshear S.a y)‖ := mul_comm _ _
    calc
      eLpNorm (fderiv ℝ (v_n k) - G_w) 2 (volume.restrict Ω)
          ≤ eLpNorm (M_u • fun y => ‖(fderiv ℝ (vf k) - G_flat) (unshear S.a y)‖) 2
              (volume.restrict Ω) := hLe
      _ = ENNReal.ofReal M_u * eLpNorm (fun y => ‖(fderiv ℝ (vf k) - G_flat) (unshear S.a y)‖) 2
              (volume.restrict Ω) := by
        rw [eLpNorm_const_smul, Real.enorm_eq_ofReal_abs, abs_of_pos hM_u_pos]
      _ = ENNReal.ofReal M_u * eLpNorm ((fun z => ‖(fderiv ℝ (vf k) - G_flat) z‖) ∘ unshear S.a) 2
              (volume.restrict Ω) := rfl
      _ = ENNReal.ofReal M_u * eLpNorm (fun z => ‖(fderiv ℝ (vf k) - G_flat) z‖) 2
              (volume.restrict S.U_core) := by
        congr 1
        have hMeas : AEStronglyMeasurable (fun z => ‖(fderiv ℝ (vf k) - G_flat) z‖)
            (volume.restrict S.U_core) :=
          (((hvf_cd k).continuous_fderiv (by simp)).aestronglyMeasurable.sub
            hG_flat.aestronglyMeasurable).norm
        exact eLpNorm_comp_measurePreserving hMeas hMP_un
      _ = ENNReal.ofReal M_u * eLpNorm (fderiv ℝ (vf k) - G_flat) 2 (volume.restrict S.U_core) := by
        rw [eLpNorm_norm]
      _ ≤ ENNReal.ofReal M_u * ENNReal.ofReal (1 / (k + 1 : ℝ)) :=
        mul_le_mul_of_nonneg_left (hvf_G k).le zero_le

private theorem continuous_physShiftDeriv {a : Transverse → ℝ} (ha : ContDiff ℝ ∞ a)
    {ζ : Cartesian → ℝ} (hζ : ContDiff ℝ ∞ ζ) (t : Transverse) :
    Continuous (fun y => physShiftDeriv (a := a) ζ t y) := by
  have h1 : Continuous (fun y => fderiv ℝ (shear a) (flatShift ζ t (unshear a y))) :=
    ((contDiff_shear ha).continuous_fderiv (by simp)).comp
      (((contDiff_flatShift hζ).continuous.comp
        (continuous_const.prodMk (contDiff_unshear ha).continuous)))
  have h2 : Continuous (fun y => flatShiftDeriv ζ t (unshear a y)) := by
    let B : (Cartesian →L[ℝ] ℝ) →L[ℝ] Cartesian →L[ℝ] Tensor :=
      ContinuousLinearMap.smulRightL ℝ Cartesian Cartesian
    have hD : Continuous (fun y => fderiv ℝ ζ (unshear a y)) :=
      (hζ.continuous_fderiv (by simp)).comp (contDiff_unshear ha).continuous
    have hR : Continuous (fun y => (fderiv ℝ ζ (unshear a y)).smulRight (horizVecL t)) :=
      (B.continuous.comp hD).clm_apply continuous_const
    exact continuous_const.add hR
  have h3 : Continuous (fun y => fderiv ℝ (unshear a) y) :=
    (contDiff_unshear ha).continuous_fderiv (by simp)
  exact h1.clm_comp (h2.clm_comp h3)

private theorem weakDerivative_comp_physShift (S : CapWeakSetup) {ζ : Cartesian → ℝ}
    (hζ_cd : ContDiff ℝ ∞ ζ) (hζ_supp : tsupport ζ ⊆ ball S.z₀ (S.R_cap / 8))
    {M : ℝ} (hM : ∀ z, ‖fderiv ℝ ζ z‖ ≤ M) {t : Transverse} (ht : M * ‖t‖ < 1 / 2)
    {w : Cartesian → Cartesian} {G_w : Cartesian → Tensor}
    (hw : MemLp w 2 (volume.restrict (shear S.a '' S.U_core)))
    (hGw : MemLp G_w 2 (volume.restrict (shear S.a '' S.U_core)))
    (hWeak : WeakDerivative volume (shear S.a '' S.U_core) w G_w)
    (hw0 : ∀ y ∈ shear S.a '' S.U_core, y ∉ shear S.a '' closedBall S.z₀ (2 * S.R_cap / 5) → w y = 0)
    (hGw0 : ∀ y ∈ shear S.a '' S.U_core, y ∉ shear S.a '' closedBall S.z₀ (2 * S.R_cap / 5) → G_w y = 0) :
    WeakDerivative volume (shear S.a '' S.U_core)
      (fun x => w (physShift S.a ζ t x))
      (fun x => (G_w (physShift S.a ζ t x)).comp (physShiftDeriv (a := S.a) ζ t x)) := by
  let Ω := shear S.a '' S.U_core
  have hΩ_open : IsOpen Ω := (shearHomeomorph S.ha).isOpenMap _ S.hU_open
  have hΩ_bnd : Bornology.IsBounded Ω := by
    have hK : IsCompact (shear S.a '' closure S.U_core) :=
      S.hU_bnd.isCompact_closure.image (contDiff_shear S.ha).continuous
    exact hK.isBounded.subset (image_mono subset_closure)
  have hShiftU : flatShift ζ t '' S.U_core = S.U_core :=
    flatShift_image_U_core S hζ_cd hζ_supp hM ht
  obtain ⟨v_n, hv_cd, hv_u, hv_G⟩ :=
    exists_smooth_approx_shearedCap S hw hGw hWeak hw0 hGw0
  let Φ : Cartesian → Cartesian := physShift S.a ζ t
  let DΦ : Cartesian → Tensor := physShiftDeriv (a := S.a) ζ t
  let w_n : ℕ → Cartesian → Cartesian := fun k x => v_n k (Φ x)
  let E_n : ℕ → Cartesian → Tensor := fun k x => (fderiv ℝ (v_n k) (Φ x)).comp (DΦ x)
  have hΦ_cd : ContDiff ℝ ∞ Φ :=
    (contDiff_physShift S.ha hζ_cd).comp (contDiff_const.prodMk contDiff_id)
  have hDΦ_cont : Continuous DΦ := continuous_physShiftDeriv S.ha hζ_cd t
  obtain ⟨C_D, hC_D⟩ := hΩ_bnd.isCompact_closure.bddAbove_image hDΦ_cont.continuousOn.norm
  let M_D : ℝ := max C_D 1
  have hM_D_pos : 0 < M_D := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hw_t : MemLp (fun x => w (Φ x)) 2 (volume.restrict Ω) :=
    memLp_comp_physShift S.ha hζ_cd hM ht S.hU_open.measurableSet hShiftU hw
  have hGw_t0 : MemLp (fun x => G_w (Φ x)) 2 (volume.restrict Ω) :=
    memLp_comp_physShift S.ha hζ_cd hM ht S.hU_open.measurableSet hShiftU hGw
  have hE_t : MemLp (fun x => (G_w (Φ x)).comp (DΦ x)) 2 (volume.restrict Ω) :=
    memLp_tensor_comp_bounded hΩ_bnd hGw_t0 hDΦ_cont.continuousOn
  have hw_n (k : ℕ) : MemLp (w_n k) 2 (volume.restrict Ω) :=
    memLp_of_contDiff_bounded hΩ_open hΩ_bnd ((hv_cd k).1.comp hΦ_cd)
  have hE_n (k : ℕ) : MemLp (E_n k) 2 (volume.restrict Ω) := by
    have h1 := memLp_of_contDiff_bounded hΩ_open hΩ_bnd
      (((hv_cd k).1.fderiv_right (by simp)).comp hΦ_cd)
    exact memLp_tensor_comp_bounded hΩ_bnd h1 hDΦ_cont.continuousOn
  have hWeak_n (k : ℕ) : WeakDerivative volume Ω (w_n k) (E_n k) := by
    have hDeriv : fderiv ℝ (w_n k) = E_n k := by
      funext x
      have h1 := ((hv_cd k).1.differentiable (by simp) (Φ x)).hasFDerivAt
      have h2 := hasFDerivAt_physShift S.ha hζ_cd t x
      exact (h1.comp x h2).fderiv
    rw [← hDeriv]
    exact Lemma03WeakClosure.weakDerivative_fderiv (((hv_cd k).1.comp hΦ_cd).of_le (by simp))
  have hw_lim : Tendsto (fun k => eLpNorm (w_n k - fun x => w (Φ x)) 2 (volume.restrict Ω))
      atTop (𝓝 0) := by
    have hTop : Tendsto
        (fun k => ENNReal.ofReal (Real.sqrt 2) * eLpNorm (v_n k - w) 2 (volume.restrict Ω))
        atTop (𝓝 0) := by
      simpa only [mul_zero] using
        ENNReal.Tendsto.const_mul hv_u (Or.inr ENNReal.ofReal_ne_top)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hTop
      (fun _ => zero_le) fun k => ?_
    exact eLpNorm_comp_physShift_le S.ha hζ_cd hM ht S.hU_open.measurableSet hShiftU (v_n k - w)
  have hE_lim : Tendsto
      (fun k => eLpNorm (E_n k - fun x => (G_w (Φ x)).comp (DΦ x)) 2 (volume.restrict Ω))
      atTop (𝓝 0) := by
    have hConst : Tendsto
        (fun k => ENNReal.ofReal M_D *
          (ENNReal.ofReal (Real.sqrt 2) *
            eLpNorm (fderiv ℝ (v_n k) - G_w) 2 (volume.restrict Ω)))
        atTop (𝓝 0) := by
      have h1 : Tendsto
          (fun k => ENNReal.ofReal (Real.sqrt 2) *
            eLpNorm (fderiv ℝ (v_n k) - G_w) 2 (volume.restrict Ω))
          atTop (𝓝 0) := by
        simpa only [mul_zero] using
          ENNReal.Tendsto.const_mul hv_G (Or.inr ENNReal.ofReal_ne_top)
      simpa only [mul_zero] using
        ENNReal.Tendsto.const_mul h1 (Or.inr ENNReal.ofReal_ne_top)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hConst
      (fun _ => zero_le) fun k => ?_
    calc
      eLpNorm (E_n k - fun x => (G_w (Φ x)).comp (DΦ x)) 2 (volume.restrict Ω)
          ≤ eLpNorm (M_D • fun x => ‖(fderiv ℝ (v_n k) - G_w) (Φ x)‖) 2 (volume.restrict Ω) := by
        refine eLpNorm_mono_ae_real ?_
        refine (ae_restrict_mem hΩ_open.measurableSet).mono fun x hx => ?_
        have hBound : ‖DΦ x‖ ≤ M_D :=
          (hC_D ⟨x, subset_closure hx, rfl⟩).trans (le_max_left _ _)
        dsimp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, E_n]
        rw [← ContinuousLinearMap.sub_comp]
        calc
          ‖(fderiv ℝ (v_n k) (Φ x) - G_w (Φ x)).comp (DΦ x)‖
              ≤ ‖fderiv ℝ (v_n k) (Φ x) - G_w (Φ x)‖ * ‖DΦ x‖ :=
            ContinuousLinearMap.opNorm_comp_le _ _
          _ ≤ ‖fderiv ℝ (v_n k) (Φ x) - G_w (Φ x)‖ * M_D :=
            mul_le_mul_of_nonneg_left hBound (norm_nonneg _)
          _ = M_D * ‖(fderiv ℝ (v_n k) - G_w) (Φ x)‖ := mul_comm _ _
      _ = ENNReal.ofReal M_D *
            eLpNorm (fun x => ‖(fderiv ℝ (v_n k) - G_w) (Φ x)‖) 2 (volume.restrict Ω) := by
        rw [eLpNorm_const_smul, Real.enorm_eq_ofReal_abs, abs_of_pos hM_D_pos]
      _ = ENNReal.ofReal M_D *
            eLpNorm (fun x => (fderiv ℝ (v_n k) - G_w) (Φ x)) 2 (volume.restrict Ω) := by
        rw [eLpNorm_norm]
      _ ≤ ENNReal.ofReal M_D *
            (ENNReal.ofReal (Real.sqrt 2) *
              eLpNorm (fderiv ℝ (v_n k) - G_w) 2 (volume.restrict Ω)) :=
        mul_le_mul_of_nonneg_left
          (eLpNorm_comp_physShift_le S.ha hζ_cd hM ht S.hU_open.measurableSet hShiftU
            (fderiv ℝ (v_n k) - G_w)) zero_le
  exact Lemma03WeakClosure.weakDerivative_of_tendsto_L2 hw_t hE_t hw_n hE_n hWeak_n hw_lim hE_lim

private theorem weakMomentum_cutoff_physShiftInv (S : CapWeakSetup)
    {ζ θ_flat η_mid_flat : Cartesian → ℝ} (hζ_cd : ContDiff ℝ ∞ ζ)
    (hζ_supp : tsupport ζ ⊆ ball S.z₀ (S.R_cap / 8)) {M : ℝ}
    (hM : ∀ z, ‖fderiv ℝ ζ z‖ ≤ M) {t : Transverse} (ht : M * ‖t‖ < 1 / 2)
    (hθ_cd : ContDiff ℝ ∞ θ_flat) (hθ_supp : tsupport θ_flat ⊆ ball S.z₀ (S.R_cap / 4))
    (hη_cd : ContDiff ℝ ∞ η_mid_flat)
    (hη_one : ∀ z ∈ ball S.z₀ (S.R_cap / 4), η_mid_flat z = 1)
    (hη_supp : tsupport η_mid_flat ⊆ closedBall S.z₀ (2 * S.R_cap / 5))
    (v : CapVelocity (shear S.a '' S.U_core)) :
    let Ω := shear S.a '' S.U_core
    let H := physShiftHomeo S.ha hζ_cd hM ht
    let θ_phys : Cartesian → ℝ := fun y => θ_flat (unshear S.a y)
    let v_u := (velocityProjection Ω v : Cartesian → Cartesian)
    let v_G := (operatorGradientProjection Ω v : Cartesian → Tensor)
    (∫ y in Ω, frobeniusPairing (stress S.η (S.p y) (S.G y) + S.Φ_eff y)
        ((fderiv ℝ θ_phys y).smulRight (v_u (H.symm y)) +
          θ_phys y • ((v_G (H.symm y)).comp (physShiftInvLin S.a ζ t (H.symm y))))) =
      ∫ y in Ω, ⟪θ_phys y • S.f_eff y, v_u (H.symm y)⟫_ℝ := by
  intro Ω H θ_phys v_u v_G
  have hΩ_open : IsOpen Ω := (shearHomeomorph S.ha).isOpenMap _ S.hU_open
  have hΩ_bnd : Bornology.IsBounded Ω := by
    have hK : IsCompact (shear S.a '' closure S.U_core) :=
      S.hU_bnd.isCompact_closure.image (contDiff_shear S.ha).continuous
    exact hK.isBounded.subset (image_mono subset_closure)
  have hShiftU : flatShift ζ t '' S.U_core = S.U_core :=
    flatShift_image_U_core S hζ_cd hζ_supp hM ht
  let η_mid : Cartesian → ℝ := fun y => η_mid_flat (unshear S.a y)
  have hη_phys_cd : ContDiff ℝ ∞ η_mid := hη_cd.comp (contDiff_unshear S.ha)
  have hθ_phys_cd : ContDiff ℝ ∞ θ_phys := hθ_cd.comp (contDiff_unshear S.ha)
  have hv_u_lp : MemLp v_u 2 (volume.restrict Ω) := Lp.memLp _
  have hv_G_lp : MemLp v_G 2 (volume.restrict Ω) := Lp.memLp _
  have hv_weak : WeakDerivative volume Ω v_u v_G := Lemma05CapHilbert.weakDerivative v
  let w := fun y => η_mid y • v_u y
  let G_w := cutoffDerivative η_mid v_u v_G
  have hw_lp : MemLp w 2 (volume.restrict Ω) := by
    have hC : ContinuousOn η_mid (closure Ω) := hη_phys_cd.continuous.continuousOn
    obtain ⟨C, hC⟩ := hΩ_bnd.isCompact_closure.bddAbove_image hC.norm
    have hm : AEStronglyMeasurable w (volume.restrict Ω) :=
      hη_phys_cd.continuous.aestronglyMeasurable.smul hv_u_lp.aestronglyMeasurable
    refine MemLp.mono' (MemLp.const_smul hv_u_lp.norm (max C 0)) hm ?_
    refine (ae_restrict_mem hΩ_open.measurableSet).mono fun y hy => ?_
    have hb : ‖η_mid y‖ ≤ max C 0 := (hC ⟨y, subset_closure hy, rfl⟩).trans (le_max_left _ _)
    rw [norm_smul, Pi.smul_apply, smul_eq_mul]
    exact mul_le_mul_of_nonneg_right hb (norm_nonneg _)
  have hGw_lp : MemLp G_w 2 (volume.restrict Ω) :=
    memLp_cutoffDerivative hΩ_open hΩ_bnd hη_phys_cd hv_u_lp hv_G_lp
  have hw_weak : WeakDerivative volume Ω w G_w :=
    Lemma03WeakCutoff.weakDerivative_smul hη_phys_cd hv_weak hv_u_lp hv_G_lp
  have hNotEta : ∀ y, y ∉ shear S.a '' closedBall S.z₀ (2 * S.R_cap / 5) →
      η_mid y = 0 ∧ fderiv ℝ η_mid y = 0 := by
    intro y hy
    have hyU : unshear S.a y ∉ closedBall S.z₀ (2 * S.R_cap / 5) := fun hm =>
      hy ⟨unshear S.a y, hm, shear_unshear S.a y⟩
    have hNotSup : unshear S.a y ∉ tsupport η_mid_flat := fun hm => hyU (hη_supp hm)
    have hEvFlat : η_mid_flat =ᶠ[𝓝 (unshear S.a y)] (fun _ => (0 : ℝ)) :=
      notMem_tsupport_iff_eventuallyEq.mp hNotSup
    have hEv : η_mid =ᶠ[𝓝 y] (fun _ => (0 : ℝ)) :=
      ((contDiff_unshear S.ha).continuous.continuousAt.eventually hEvFlat).mono fun x hx => hx
    exact ⟨hEv.eq_of_nhds, by rw [hEv.fderiv_eq]; exact fderiv_const_apply 0⟩
  have hw0 : ∀ y ∈ Ω, y ∉ shear S.a '' closedBall S.z₀ (2 * S.R_cap / 5) → w y = 0 :=
    fun y _ hy => by simp [w, (hNotEta y hy).1]
  have hGw0 : ∀ y ∈ Ω, y ∉ shear S.a '' closedBall S.z₀ (2 * S.R_cap / 5) → G_w y = 0 :=
    fun y _ hy => by simp [G_w, cutoffDerivative, (hNotEta y hy).1, (hNotEta y hy).2]
  obtain ⟨v_n, hv_cd, hv_u, hv_G⟩ :=
    exists_smooth_approx_shearedCap S hw_lp hGw_lp hw_weak hw0 hGw0
  have hThetaSupp : tsupport θ_phys ⊆ shear S.a '' ball S.z₀ (S.R_cap / 4) := by
    have hSupSub : support θ_phys ⊆ shear S.a '' tsupport θ_flat := by
      intro y hy
      refine ⟨unshear S.a y, subset_closure (Function.mem_support.mpr ?_), shear_unshear S.a y⟩
      simpa [θ_phys] using Function.mem_support.mp hy
    have hClosed : IsClosed (shear S.a '' tsupport θ_flat) :=
      (shearHomeomorph S.ha).isClosedMap _ isClosed_closure
    exact (closure_minimal hSupSub hClosed).trans ((image_mono hθ_supp))
  have hEtaOnTheta : ∀ y ∈ tsupport θ_phys,
      η_mid (H.symm y) = 1 ∧ fderiv ℝ η_mid (H.symm y) = 0 := by
    intro y hy
    have hyBall : y ∈ shear S.a '' ball S.z₀ (S.R_cap / 4) := hThetaSupp hy
    have hSuppZeta : tsupport ζ ⊆ ball S.z₀ (S.R_cap / 4) :=
      hζ_supp.trans (ball_subset_ball (by linarith [S.hRcap]))
    have hSymmBall : H.symm y ∈ shear S.a '' ball S.z₀ (S.R_cap / 4) :=
      (physShiftHomeo_symm_mem_shear_ball_iff S.ha hζ_cd hM ht hSuppZeta y).mpr hyBall
    have hUnMem : unshear S.a (H.symm y) ∈ ball S.z₀ (S.R_cap / 4) := by
      rcases hSymmBall with ⟨z, hz, hEq⟩
      simpa only [← hEq, unshear_shear] using hz
    have hEvFlat : η_mid_flat =ᶠ[𝓝 (unshear S.a (H.symm y))] (fun _ => (1 : ℝ)) :=
      Filter.eventually_of_mem (isOpen_ball.mem_nhds hUnMem) fun z hz => hη_one z hz
    have hEv : η_mid =ᶠ[𝓝 (H.symm y)] (fun _ => (1 : ℝ)) :=
      ((contDiff_unshear S.ha).continuous.continuousAt.eventually hEvFlat).mono fun x hx => hx
    exact ⟨hEv.eq_of_nhds, by rw [hEv.fderiv_eq]; exact fderiv_const_apply 1⟩
  let ψ_n : ℕ → Cartesian → Cartesian := fun k y => θ_phys y • v_n k (H.symm y)
  have hHsymm_cd : ContDiff ℝ ∞ H.symm := contDiff_physShiftHomeo_symm S.ha hζ_cd hM ht
  have hψ_cd (k : ℕ) : ContDiff ℝ ∞ (ψ_n k) :=
    hθ_phys_cd.smul ((hv_cd k).1.comp hHsymm_cd)
  have hθ_supp_cpt : HasCompactSupport θ_phys := by
    have hSupC : HasCompactSupport θ_flat := by
      refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall S.z₀ (S.R_cap / 4)) ?_
      exact fun z hz => ball_subset_closedBall (hθ_supp (subset_closure hz))
    refine HasCompactSupport.of_support_subset_isCompact
      (hSupC.isCompact.image (contDiff_shear S.ha).continuous) ?_
    intro y hy
    refine ⟨unshear S.a y, subset_closure (Function.mem_support.mpr ?_), shear_unshear S.a y⟩
    simpa [θ_phys] using Function.mem_support.mp hy
  have hψ_supp (k : ℕ) : HasCompactSupport (ψ_n k) := hθ_supp_cpt.smul_right
  have hψ_tsupp (k : ℕ) : tsupport (ψ_n k) ⊆ shear S.a '' ball S.z₀ (S.R_cap / 2) :=
    (tsupport_smul_subset_left (f := θ_phys) (g := fun y => v_n k (H.symm y))).trans
      (hThetaSupp.trans (image_mono (ball_subset_ball (by linarith [S.hRcap]))))
  have hMomK (k : ℕ) :
      (∫ y in Ω, frobeniusPairing (stress S.η (S.p y) (S.G y) + S.Φ_eff y) (fderiv ℝ (ψ_n k) y)) =
        ∫ y in Ω, ⟪S.f_eff y, ψ_n k y⟫_ℝ :=
    S.hMom (ψ_n k) (hψ_cd k) (hψ_supp k) (hψ_tsupp k)
  let B_lim : Cartesian → Tensor := fun y =>
    (fderiv ℝ θ_phys y).smulRight (v_u (H.symm y)) +
      θ_phys y • ((v_G (H.symm y)).comp (physShiftInvLin S.a ζ t (H.symm y)))
  let w_lim : Cartesian → Cartesian := fun y => θ_phys y • v_u (H.symm y)
  let F : Tensor →L[ℝ] Lemma01ZeroTraceGraph.FrobeniusGradient :=
    cartesianFrobenius.toContinuousLinearMap
  have hInvLin_cont : Continuous (fun y => physShiftInvLin S.a ζ t (H.symm y)) := by
    let s : Set (Transverse × Cartesian) := {p | M * ‖p.1‖ < 1 / 2}
    have hs_open : IsOpen s :=
      isOpen_lt (continuous_const.mul continuous_fst.norm) continuous_const
    have hOn : ContDiffOn ℝ ∞
        (fun p : Transverse × Cartesian => physShiftInvLin S.a ζ p.1 p.2) s :=
      contDiffOn_physShiftInvLin S.ha hζ_cd fun p hp =>
        (lt_trans (by norm_num) (flatShiftDet_bounds hM hp _).1).ne'
    exact hOn.continuousOn.comp_continuous (continuous_const.prodMk H.symm.continuous) fun y => ht
  have hEtaOnThetaSelf : ∀ y ∈ tsupport θ_phys, η_mid y = 1 := by
    intro y hy
    rcases hThetaSupp hy with ⟨z, hz, rfl⟩
    simpa only [η_mid, unshear_shear] using hη_one z hz
  have hContOff : ∀ {G_t : Type} [NormedAddCommGroup G_t] [NormedSpace ℝ G_t]
      (g : Cartesian → G_t) (hg : ContDiffOn ℝ ∞ g (shear S.a '' ball S.z₀ (S.R_cap / 2))),
      ContDiff ℝ ∞ (fun y => η_mid y • g y) := by
    intro G_t _ _ g hg
    let W : Set Cartesian := shear S.a '' ball S.z₀ (S.R_cap / 2)
    let K : Set Cartesian := shear S.a '' closedBall S.z₀ (2 * S.R_cap / 5)
    have hW_open : IsOpen W := (shearHomeomorph S.ha).isOpenMap _ isOpen_ball
    have hK_closed : IsClosed K := (shearHomeomorph S.ha).isClosedMap _ isClosed_closedBall
    have hKW : K ⊆ W := image_mono fun z (hz : z ∈ closedBall S.z₀ (2 * S.R_cap / 5)) =>
      mem_ball.mpr ((mem_closedBall.mp hz).trans_lt (by linarith [S.hRcap]))
    rw [← contDiffOn_univ]
    intro y _
    by_cases hyW : y ∈ W
    · exact ((hη_phys_cd.contDiffOn.smul hg).contDiffAt (hW_open.mem_nhds hyW)).contDiffWithinAt
    · have hyKc : y ∈ Kᶜ := fun hm => hyW (hKW hm)
      have hEv : (fun x => η_mid x • g x) =ᶠ[𝓝 y] 0 := by
        filter_upwards [hK_closed.isOpen_compl.mem_nhds hyKc] with x hx
        simp [(hNotEta x hx).1]
      exact (contDiffAt_const.congr_of_eventuallyEq hEv).contDiffWithinAt
  let Φ_loc : Cartesian → Tensor := fun y => η_mid y • S.Φ_eff y
  let f_loc : Cartesian → Cartesian := fun y => η_mid y • S.f_eff y
  have hΦ_loc_cd : ContDiff ℝ ∞ Φ_loc := hContOff S.Φ_eff S.hΦ_cd
  have hf_loc_cd : ContDiff ℝ ∞ f_loc := hContOff S.f_eff S.hf_cd
  have hPsiDeriv (k : ℕ) (y : Cartesian) :
      fderiv ℝ (ψ_n k) y =
        (fderiv ℝ θ_phys y).smulRight (v_n k (H.symm y)) +
          θ_phys y • ((fderiv ℝ (v_n k) (H.symm y)).comp (physShiftInvLin S.a ζ t (H.symm y))) := by
    have h1 := (hθ_phys_cd.differentiable (by simp) y).hasFDerivAt
    have h2v := ((hv_cd k).1.differentiable (by simp) (H.symm y)).hasFDerivAt
    have hH : HasFDerivAt H.symm (physShiftInvLin S.a ζ t (H.symm y)) y := by
      have hRaw := hasFDerivAt_physShiftHomeo_symm S.ha hζ_cd hM ht (H.symm y)
      change HasFDerivAt H.symm (physShiftInvLin S.a ζ t (H.symm y)) (H (H.symm y)) at hRaw
      rwa [H.apply_symm_apply] at hRaw
    have h2 : HasFDerivAt (fun x => v_n k (H.symm x))
        ((fderiv ℝ (v_n k) (H.symm y)).comp (physShiftInvLin S.a ζ t (H.symm y))) y :=
      h2v.comp y hH
    have hProd := (h1.smul h2).fderiv
    exact hProd.trans (add_comm _ _)
  have hMomK' (k : ℕ) :
      (∫ y in Ω, frobeniusPairing (stress S.η (S.p y) (S.G y) + Φ_loc y) (fderiv ℝ (ψ_n k) y)) =
        ∫ y in Ω, ⟪f_loc y, ψ_n k y⟫_ℝ := by
    have hL : (∫ y in Ω, frobeniusPairing (stress S.η (S.p y) (S.G y) + Φ_loc y)
          (fderiv ℝ (ψ_n k) y)) =
        ∫ y in Ω, frobeniusPairing (stress S.η (S.p y) (S.G y) + S.Φ_eff y)
          (fderiv ℝ (ψ_n k) y) := by
      refine setIntegral_congr_ae hΩ_open.measurableSet (Eventually.of_forall fun y _ => ?_)
      by_cases hy : y ∈ tsupport θ_phys
      · simp [Φ_loc, hEtaOnThetaSelf y hy]
      · have hEv : ψ_n k =ᶠ[𝓝 y] (fun _ => (0 : Cartesian)) := by
          have hT : θ_phys =ᶠ[𝓝 y] (fun _ => (0 : ℝ)) := notMem_tsupport_iff_eventuallyEq.mp hy
          exact hT.mono fun x hx => by simp [ψ_n, hx]
        have hZ : fderiv ℝ (ψ_n k) y = 0 := by
          rw [hEv.fderiv_eq]; exact fderiv_const_apply (0 : Cartesian)
        have hP0 (A : Tensor) : frobeniusPairing A (0 : Tensor) = 0 := by
          have hEq : frobeniusPairing A (0 : Tensor) =
              ∑ j : Fin 3, ⟪A (EuclideanSpace.single j 1), (0 : Cartesian)⟫_ℝ := rfl
          rw [hEq]; simp
        rw [hZ, hP0, hP0]
    have hR : (∫ y in Ω, ⟪f_loc y, ψ_n k y⟫_ℝ) = ∫ y in Ω, ⟪S.f_eff y, ψ_n k y⟫_ℝ := by
      refine setIntegral_congr_ae hΩ_open.measurableSet (Eventually.of_forall fun y _ => ?_)
      by_cases hy : y ∈ tsupport θ_phys
      · simp [f_loc, hEtaOnThetaSelf y hy]
      · have hθ0 : θ_phys y = 0 := image_eq_zero_of_notMem_tsupport hy
        simp [ψ_n, hθ0]
    rw [hL, hR]
    exact hMomK k
  have hDiffW (k : ℕ) (y : Cartesian) :
      ψ_n k y - w_lim y = θ_phys y • (v_n k (H.symm y) - w (H.symm y)) := by
    by_cases hy : y ∈ tsupport θ_phys
    · simp [ψ_n, w_lim, w, (hEtaOnTheta y hy).1, smul_sub]
    · have hθ0 : θ_phys y = 0 := image_eq_zero_of_notMem_tsupport hy
      simp [ψ_n, w_lim, hθ0]
  have hDiffB (k : ℕ) (y : Cartesian) :
      fderiv ℝ (ψ_n k) y - B_lim y =
        (fderiv ℝ θ_phys y).smulRight (v_n k (H.symm y) - w (H.symm y)) +
          θ_phys y • ((fderiv ℝ (v_n k) (H.symm y) - G_w (H.symm y)).comp
            (physShiftInvLin S.a ζ t (H.symm y))) := by
    rw [hPsiDeriv k y]
    by_cases hy : y ∈ tsupport θ_phys
    · have hEta1 := (hEtaOnTheta y hy).1
      have hEta2 := (hEtaOnTheta y hy).2
      have hW_eq : w (H.symm y) = v_u (H.symm y) := by simp [w, hEta1]
      have hG_eq : G_w (H.symm y) = v_G (H.symm y) := by simp [G_w, cutoffDerivative, hEta1, hEta2]
      rw [hW_eq, hG_eq]
      refine ContinuousLinearMap.ext fun e => ?_
      simp [B_lim, sub_eq_add_neg]
      abel
    · have hEv : θ_phys =ᶠ[𝓝 y] (fun _ => (0 : ℝ)) := notMem_tsupport_iff_eventuallyEq.mp hy
      have hθ0 : θ_phys y = 0 := hEv.eq_of_nhds
      have hDθ0 : fderiv ℝ θ_phys y = 0 := by rw [hEv.fderiv_eq]; exact fderiv_const_apply 0
      have hSm0 (v : Cartesian) : (0 : Cartesian →L[ℝ] ℝ).smulRight v = 0 := by ext e; simp
      have hZsm (A : Tensor) : (0 : ℝ) • A = 0 := zero_smul ℝ A
      rw [hθ0, hDθ0]
      simp [B_lim, hθ0, hDθ0, hSm0, hZsm]
  have hw_symm_lp : MemLp (fun y => v_u (H.symm y)) 2 (volume.restrict Ω) :=
    memLp_comp_physShift_symm S.ha hζ_cd hM ht S.hU_open.measurableSet hShiftU hv_u_lp
  have hvG_symm_lp : MemLp (fun y => v_G (H.symm y)) 2 (volume.restrict Ω) :=
    memLp_comp_physShift_symm S.ha hζ_cd hM ht S.hU_open.measurableSet hShiftU hv_G_lp
  have hθ_bnd : ∃ Cθ : ℝ, 0 < Cθ ∧ (∀ y ∈ Ω, ‖θ_phys y‖ ≤ Cθ) ∧
      (∀ y ∈ Ω, ‖fderiv ℝ θ_phys y‖ ≤ Cθ) := by
    obtain ⟨C1, hC1⟩ := hΩ_bnd.isCompact_closure.bddAbove_image
      hθ_phys_cd.continuous.continuousOn.norm
    obtain ⟨C2, hC2⟩ := hΩ_bnd.isCompact_closure.bddAbove_image
      (hθ_phys_cd.continuous_fderiv (by simp)).continuousOn.norm
    refine ⟨max (max C1 C2) 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _),
      fun y hy => (hC1 ⟨y, subset_closure hy, rfl⟩).trans ((le_max_left _ _).trans (le_max_left _ _)),
      fun y hy => (hC2 ⟨y, subset_closure hy, rfl⟩).trans ((le_max_right _ _).trans (le_max_left _ _))⟩
  rcases hθ_bnd with ⟨Cθ, hCθ_pos, hθ_b1, hθ_b2⟩
  obtain ⟨CI, hCI⟩ := hΩ_bnd.isCompact_closure.bddAbove_image hInvLin_cont.continuousOn.norm
  let MI : ℝ := max CI 1
  have hMI_pos : 0 < MI := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hInvLin_b : ∀ y ∈ Ω, ‖physShiftInvLin S.a ζ t (H.symm y)‖ ≤ MI := fun y hy =>
    (hCI ⟨y, subset_closure hy, rfl⟩).trans (le_max_left _ _)
  have hw_lim_lp : MemLp w_lim 2 (volume.restrict Ω) := by
    have hm : AEStronglyMeasurable w_lim (volume.restrict Ω) :=
      hθ_phys_cd.continuous.aestronglyMeasurable.smul hw_symm_lp.aestronglyMeasurable
    refine MemLp.mono' (MemLp.const_smul hw_symm_lp.norm Cθ) hm ?_
    refine (ae_restrict_mem hΩ_open.measurableSet).mono fun y hy => ?_
    rw [norm_smul, Pi.smul_apply, smul_eq_mul]
    exact mul_le_mul_of_nonneg_right (hθ_b1 y hy) (norm_nonneg _)
  have hψ_lp (k : ℕ) : MemLp (ψ_n k) 2 (volume.restrict Ω) :=
    memLp_of_contDiff_bounded hΩ_open hΩ_bnd (hψ_cd k)
  have hf_loc_lp : MemLp f_loc 2 (volume.restrict Ω) :=
    memLp_of_contDiff_bounded hΩ_open hΩ_bnd hf_loc_cd
  have hw_lim_tendsto :
      Tendsto (fun k => eLpNorm (ψ_n k - w_lim) 2 (volume.restrict Ω)) atTop (𝓝 0) := by
    have hTop : Tendsto
        (fun k => ENNReal.ofReal Cθ *
          (ENNReal.ofReal (Real.sqrt (3 / 2)) * eLpNorm (v_n k - w) 2 (volume.restrict Ω)))
        atTop (𝓝 0) := by
      have h1 : Tendsto
          (fun k => ENNReal.ofReal (Real.sqrt (3 / 2)) * eLpNorm (v_n k - w) 2 (volume.restrict Ω))
          atTop (𝓝 0) := by
        simpa only [mul_zero] using ENNReal.Tendsto.const_mul hv_u (Or.inr ENNReal.ofReal_ne_top)
      simpa only [mul_zero] using ENNReal.Tendsto.const_mul h1 (Or.inr ENNReal.ofReal_ne_top)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hTop
      (fun _ => zero_le) fun k => ?_
    calc
      eLpNorm (ψ_n k - w_lim) 2 (volume.restrict Ω)
          ≤ eLpNorm (Cθ • fun y => ‖(v_n k - w) (H.symm y)‖) 2 (volume.restrict Ω) := by
        refine eLpNorm_mono_ae_real ?_
        refine (ae_restrict_mem hΩ_open.measurableSet).mono fun y hy => ?_
        dsimp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        rw [hDiffW k y, norm_smul]
        exact mul_le_mul_of_nonneg_right (hθ_b1 y hy) (norm_nonneg _)
      _ = ENNReal.ofReal Cθ *
            eLpNorm (fun y => ‖(v_n k - w) (H.symm y)‖) 2 (volume.restrict Ω) := by
        rw [eLpNorm_const_smul, Real.enorm_eq_ofReal_abs, abs_of_pos hCθ_pos]
      _ = ENNReal.ofReal Cθ *
            eLpNorm (fun y => (v_n k - w) (H.symm y)) 2 (volume.restrict Ω) := by
        rw [eLpNorm_norm]
      _ ≤ ENNReal.ofReal Cθ *
            (ENNReal.ofReal (Real.sqrt (3 / 2)) * eLpNorm (v_n k - w) 2 (volume.restrict Ω)) :=
        mul_le_mul_of_nonneg_left
          (eLpNorm_comp_physShift_symm_le S.ha hζ_cd hM ht S.hU_open.measurableSet hShiftU
            (v_n k - w)) zero_le
  have hS_loc_lp : MemLp (fun y => stress S.η (S.p y) (S.G y) + Φ_loc y) 2 (volume.restrict Ω) := by
    have hΦ_loc_frob : MemLp (fun y => F (Φ_loc y)) 2 (volume.restrict Ω) :=
      memLp_of_contDiff_bounded hΩ_open hΩ_bnd (F.contDiff.comp hΦ_loc_cd)
    have hStress_frob : MemLp (fun y => F (stress S.η (S.p y) (S.G y))) 2 (volume.restrict Ω) :=
      memLp_frob_stress S.hp_lp S.hG_lp
    have hEq : (fun y => cartesianFrobenius (stress S.η (S.p y) (S.G y) + Φ_loc y)) =
        (fun y => F (stress S.η (S.p y) (S.G y))) + fun y => F (Φ_loc y) := by
      funext y; simp [F, map_add]
    refine memLp_of_frob ?_
    rw [hEq]
    exact MemLp.add hStress_frob hΦ_loc_frob
  have hΨ_deriv_lp (k : ℕ) : MemLp (fderiv ℝ (ψ_n k)) 2 (volume.restrict Ω) :=
    memLp_of_contDiff_bounded hΩ_open hΩ_bnd ((hψ_cd k).fderiv_right (by simp))
  have hB_lim_lp : MemLp B_lim 2 (volume.restrict Ω) := by
    let f1 : Cartesian → Lemma01ZeroTraceGraph.FrobeniusGradient :=
      fun y => F ((fderiv ℝ θ_phys y).smulRight (v_u (H.symm y)))
    let f2 : Cartesian → Lemma01ZeroTraceGraph.FrobeniusGradient :=
      fun y => θ_phys y • F ((v_G (H.symm y)).comp (physShiftInvLin S.a ζ t (H.symm y)))
    have hf1_lp : MemLp f1 2 (volume.restrict Ω) := by
      have hF1_sum : f1 = fun y => ∑ k : Fin 3 × Fin 3,
          (fderiv ℝ θ_phys y (EuclideanSpace.single k.2 1) * v_u (H.symm y) k.1) •
            EuclideanSpace.single k 1 := by
        funext y
        ext ⟨i, j⟩
        have hOfSum (s : Finset (Fin 3 × Fin 3))
            (g : Fin 3 × Fin 3 → Lemma01ZeroTraceGraph.FrobeniusGradient) :
            (∑ k ∈ s, g k).ofLp (i, j) = ∑ k ∈ s, (g k).ofLp (i, j) := by
          induction s using Finset.induction_on with
          | empty => simp
          | insert a s ha ih => simp [ha, ih]
        rw [hOfSum]
        simp [f1, F, cartesianFrobenius_apply, PiLp.smul_apply, smul_eq_mul]
      rw [hF1_sum]
      refine memLp_finsetSum Finset.univ fun k _ => ?_
      let proj1 : Cartesian →L[ℝ] ℝ := EuclideanSpace.proj k.1
      have hv_k : MemLp (fun y => v_u (H.symm y) k.1) 2 (volume.restrict Ω) :=
        proj1.comp_memLp' hw_symm_lp
      let c_k : Cartesian → ℝ := fun y => fderiv ℝ θ_phys y (EuclideanSpace.single k.2 1)
      have hc_cont : Continuous c_k :=
        (hθ_phys_cd.continuous_fderiv (by simp)).clm_apply continuous_const
      have hScalar : MemLp (fun y => c_k y * v_u (H.symm y) k.1) 2 (volume.restrict Ω) := by
        have hm : AEStronglyMeasurable (fun y => c_k y * v_u (H.symm y) k.1) (volume.restrict Ω) :=
          hc_cont.aestronglyMeasurable.mul hv_k.aestronglyMeasurable
        refine MemLp.mono' (MemLp.const_smul hv_k.norm Cθ) hm ?_
        refine (ae_restrict_mem hΩ_open.measurableSet).mono fun y hy => ?_
        have hNormSingle : ‖EuclideanSpace.single k.2 (1 : ℝ)‖ = 1 := by
          simp [PiLp.norm_single]
        have hcB : ‖c_k y‖ ≤ Cθ := by
          calc
            ‖c_k y‖ ≤ ‖fderiv ℝ θ_phys y‖ * ‖EuclideanSpace.single k.2 (1 : ℝ)‖ :=
              (fderiv ℝ θ_phys y).le_opNorm _
            _ ≤ Cθ * 1 := by rw [hNormSingle]; exact mul_le_mul_of_nonneg_right (hθ_b2 y hy) zero_le_one
            _ = Cθ := mul_one _
        rw [Real.norm_eq_abs, abs_mul, Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (by simpa only [Real.norm_eq_abs] using hcB)
          (abs_nonneg _)
      let spanK : ℝ →L[ℝ] Lemma01ZeroTraceGraph.FrobeniusGradient :=
        (1 : ℝ →L[ℝ] ℝ).smulRight (EuclideanSpace.single k 1)
      simpa only [Function.comp_def, spanK, ContinuousLinearMap.smulRight_apply,
        one_apply_eq_self] using spanK.comp_memLp' hScalar
    have hvG_comp_lp : MemLp (fun y => (v_G (H.symm y)).comp (physShiftInvLin S.a ζ t (H.symm y)))
        2 (volume.restrict Ω) :=
      memLp_tensor_comp_bounded hΩ_bnd hvG_symm_lp hInvLin_cont.continuousOn
    have hf2_base : MemLp (fun y => F ((v_G (H.symm y)).comp (physShiftInvLin S.a ζ t (H.symm y))))
        2 (volume.restrict Ω) := F.comp_memLp' hvG_comp_lp
    have hf2_lp : MemLp f2 2 (volume.restrict Ω) := by
      have hm : AEStronglyMeasurable f2 (volume.restrict Ω) :=
        hθ_phys_cd.continuous.aestronglyMeasurable.smul hf2_base.aestronglyMeasurable
      refine MemLp.mono' (MemLp.const_smul hf2_base.norm Cθ) hm ?_
      refine (ae_restrict_mem hΩ_open.measurableSet).mono fun y hy => ?_
      rw [norm_smul, Pi.smul_apply, smul_eq_mul]
      exact mul_le_mul_of_nonneg_right (hθ_b1 y hy) (norm_nonneg _)
    have hEq : (fun y => cartesianFrobenius (B_lim y)) = f1 + f2 := by
      funext y
      simp [B_lim, f1, f2, F]
    refine memLp_of_frob ?_
    rw [hEq]
    exact MemLp.add hf1_lp hf2_lp
  have hB_lim_tendsto :
      Tendsto (fun k => eLpNorm (fderiv ℝ (ψ_n k) - B_lim) 2 (volume.restrict Ω)) atTop (𝓝 0) := by
    have hT1 : Tendsto
        (fun k => ENNReal.ofReal Cθ *
          (ENNReal.ofReal (Real.sqrt (3 / 2)) * eLpNorm (v_n k - w) 2 (volume.restrict Ω)))
        atTop (𝓝 0) := by
      have h1 : Tendsto
          (fun k => ENNReal.ofReal (Real.sqrt (3 / 2)) * eLpNorm (v_n k - w) 2 (volume.restrict Ω))
          atTop (𝓝 0) := by
        simpa only [mul_zero] using ENNReal.Tendsto.const_mul hv_u (Or.inr ENNReal.ofReal_ne_top)
      simpa only [mul_zero] using ENNReal.Tendsto.const_mul h1 (Or.inr ENNReal.ofReal_ne_top)
    have hT2 : Tendsto
        (fun k => ENNReal.ofReal (Cθ * MI) *
          (ENNReal.ofReal (Real.sqrt (3 / 2)) *
            eLpNorm (fderiv ℝ (v_n k) - G_w) 2 (volume.restrict Ω)))
        atTop (𝓝 0) := by
      have h1 : Tendsto
          (fun k => ENNReal.ofReal (Real.sqrt (3 / 2)) *
            eLpNorm (fderiv ℝ (v_n k) - G_w) 2 (volume.restrict Ω))
          atTop (𝓝 0) := by
        simpa only [mul_zero] using ENNReal.Tendsto.const_mul hv_G (Or.inr ENNReal.ofReal_ne_top)
      simpa only [mul_zero] using ENNReal.Tendsto.const_mul h1 (Or.inr ENNReal.ofReal_ne_top)
    have hTop : Tendsto
        (fun k =>
          ENNReal.ofReal Cθ *
            (ENNReal.ofReal (Real.sqrt (3 / 2)) * eLpNorm (v_n k - w) 2 (volume.restrict Ω)) +
          ENNReal.ofReal (Cθ * MI) *
            (ENNReal.ofReal (Real.sqrt (3 / 2)) *
              eLpNorm (fderiv ℝ (v_n k) - G_w) 2 (volume.restrict Ω)))
        atTop (𝓝 0) := by
      simpa only [add_zero] using hT1.add hT2
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hTop
      (fun _ => zero_le) fun k => ?_
    let g1 : Cartesian → ℝ := fun y => Cθ * ‖(v_n k - w) (H.symm y)‖
    let g2 : Cartesian → ℝ := fun y => (Cθ * MI) * ‖(fderiv ℝ (v_n k) - G_w) (H.symm y)‖
    have hQMP := quasiMeasurePreserving_physShift_symm S.ha hζ_cd hM ht
      S.hU_open.measurableSet hShiftU
    have hg1_m : AEStronglyMeasurable g1 (volume.restrict Ω) :=
      continuous_const.aestronglyMeasurable.mul
        ((((hv_cd k).1.continuous.aestronglyMeasurable.sub hw_lp.aestronglyMeasurable).comp_quasiMeasurePreserving
          hQMP).norm)
    have hg2_m : AEStronglyMeasurable g2 (volume.restrict Ω) :=
      continuous_const.aestronglyMeasurable.mul
        (((((hv_cd k).1.continuous_fderiv (by simp)).aestronglyMeasurable.sub
          hGw_lp.aestronglyMeasurable).comp_quasiMeasurePreserving hQMP).norm)
    have hMono : eLpNorm (fderiv ℝ (ψ_n k) - B_lim) 2 (volume.restrict Ω) ≤
        eLpNorm (g1 + g2) 2 (volume.restrict Ω) := by
      refine eLpNorm_mono_ae_real ?_
      refine (ae_restrict_mem hΩ_open.measurableSet).mono fun y hy => ?_
      dsimp only [Pi.sub_apply, Pi.add_apply, g1, g2]
      rw [hDiffB k y]
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · calc
          ‖(fderiv ℝ θ_phys y).smulRight (v_n k (H.symm y) - w (H.symm y))‖
              ≤ ‖fderiv ℝ θ_phys y‖ * ‖v_n k (H.symm y) - w (H.symm y)‖ :=
            norm_smulRight_le_opNorm _ _
          _ ≤ Cθ * ‖(v_n k - w) (H.symm y)‖ :=
            mul_le_mul_of_nonneg_right (hθ_b2 y hy) (norm_nonneg _)
      · calc
          ‖θ_phys y • ((fderiv ℝ (v_n k) (H.symm y) - G_w (H.symm y)).comp
              (physShiftInvLin S.a ζ t (H.symm y)))‖
              = ‖θ_phys y‖ * ‖(fderiv ℝ (v_n k) (H.symm y) - G_w (H.symm y)).comp
                  (physShiftInvLin S.a ζ t (H.symm y))‖ := norm_smul _ _
          _ ≤ Cθ * (‖fderiv ℝ (v_n k) (H.symm y) - G_w (H.symm y)‖ *
                ‖physShiftInvLin S.a ζ t (H.symm y)‖) :=
            mul_le_mul (hθ_b1 y hy) (ContinuousLinearMap.opNorm_comp_le _ _)
              (norm_nonneg _) hCθ_pos.le
          _ ≤ Cθ * (‖(fderiv ℝ (v_n k) - G_w) (H.symm y)‖ * MI) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (hInvLin_b y hy) (norm_nonneg _)) hCθ_pos.le
          _ = (Cθ * MI) * ‖(fderiv ℝ (v_n k) - G_w) (H.symm y)‖ := by ring
    calc
      eLpNorm (fderiv ℝ (ψ_n k) - B_lim) 2 (volume.restrict Ω)
          ≤ eLpNorm (g1 + g2) 2 (volume.restrict Ω) := hMono
      _ ≤ eLpNorm g1 2 (volume.restrict Ω) + eLpNorm g2 2 (volume.restrict Ω) :=
        eLpNorm_add_le hg1_m hg2_m (by norm_num)
      _ = ENNReal.ofReal Cθ *
            eLpNorm (fun y => ‖(v_n k - w) (H.symm y)‖) 2 (volume.restrict Ω) +
          ENNReal.ofReal (Cθ * MI) *
            eLpNorm (fun y => ‖(fderiv ℝ (v_n k) - G_w) (H.symm y)‖) 2 (volume.restrict Ω) := by
        have hg1_sm : g1 = Cθ • fun y => ‖(v_n k - w) (H.symm y)‖ := rfl
        have hg2_sm : g2 = (Cθ * MI) • fun y => ‖(fderiv ℝ (v_n k) - G_w) (H.symm y)‖ := rfl
        rw [hg1_sm, hg2_sm, eLpNorm_const_smul, eLpNorm_const_smul, Real.enorm_eq_ofReal_abs,
          Real.enorm_eq_ofReal_abs, abs_of_pos hCθ_pos, abs_of_pos (mul_pos hCθ_pos hMI_pos)]
      _ = ENNReal.ofReal Cθ * eLpNorm (fun y => (v_n k - w) (H.symm y)) 2 (volume.restrict Ω) +
          ENNReal.ofReal (Cθ * MI) *
            eLpNorm (fun y => (fderiv ℝ (v_n k) - G_w) (H.symm y)) 2 (volume.restrict Ω) := by
        rw [eLpNorm_norm, eLpNorm_norm]
      _ ≤ _ := add_le_add
        (mul_le_mul_of_nonneg_left
          (eLpNorm_comp_physShift_symm_le S.ha hζ_cd hM ht S.hU_open.measurableSet hShiftU
            (v_n k - w)) zero_le)
        (mul_le_mul_of_nonneg_left
          (eLpNorm_comp_physShift_symm_le S.ha hζ_cd hM ht S.hU_open.measurableSet hShiftU
            (fderiv ℝ (v_n k) - G_w)) zero_le)
  have hFrobSymm (A B : Tensor) : frobeniusPairing A B = frobeniusPairing B A := by
    rw [← frobeniusPairing_eq_frob_inner, ← frobeniusPairing_eq_frob_inner, real_inner_comm]
  have hLimL : Tendsto
      (fun k => ∫ y in Ω, frobeniusPairing (stress S.η (S.p y) (S.G y) + Φ_loc y)
        (fderiv ℝ (ψ_n k) y))
      atTop
      (𝓝 (∫ y in Ω, frobeniusPairing (stress S.η (S.p y) (S.G y) + Φ_loc y) (B_lim y))) := by
    have hT := tendsto_integral_frobenius_of_eLpNorm hΨ_deriv_lp hB_lim_lp hS_loc_lp hB_lim_tendsto
    have hFun1 : (fun k => ∫ y in Ω, frobeniusPairing (fderiv ℝ (ψ_n k) y)
          (stress S.η (S.p y) (S.G y) + Φ_loc y)) =
        fun k => ∫ y in Ω, frobeniusPairing (stress S.η (S.p y) (S.G y) + Φ_loc y)
          (fderiv ℝ (ψ_n k) y) := by
      funext k
      refine setIntegral_congr_ae hΩ_open.measurableSet (Eventually.of_forall fun y _ => ?_)
      exact hFrobSymm _ _
    have hFun2 : (∫ y in Ω, frobeniusPairing (B_lim y)
          (stress S.η (S.p y) (S.G y) + Φ_loc y)) =
        ∫ y in Ω, frobeniusPairing (stress S.η (S.p y) (S.G y) + Φ_loc y) (B_lim y) := by
      refine setIntegral_congr_ae hΩ_open.measurableSet (Eventually.of_forall fun y _ => ?_)
      exact hFrobSymm _ _
    rwa [hFun1, hFun2] at hT
  have hLimR : Tendsto
      (fun k => ∫ y in Ω, ⟪f_loc y, ψ_n k y⟫_ℝ)
      atTop
      (𝓝 (∫ y in Ω, ⟪f_loc y, w_lim y⟫_ℝ)) := by
    have hT := tendsto_integral_inner_of_eLpNorm hψ_lp hw_lim_lp hf_loc_lp hw_lim_tendsto
    have hFun1 : (fun k => ∫ y in Ω, ⟪ψ_n k y, f_loc y⟫_ℝ) =
        fun k => ∫ y in Ω, ⟪f_loc y, ψ_n k y⟫_ℝ := by
      funext k
      refine setIntegral_congr_ae hΩ_open.measurableSet (Eventually.of_forall fun y _ => ?_)
      exact real_inner_comm _ _
    have hFun2 : (∫ y in Ω, ⟪w_lim y, f_loc y⟫_ℝ) = ∫ y in Ω, ⟪f_loc y, w_lim y⟫_ℝ := by
      refine setIntegral_congr_ae hΩ_open.measurableSet (Eventually.of_forall fun y _ => ?_)
      exact real_inner_comm _ _
    rwa [hFun1, hFun2] at hT
  have hEqLoc :
      (∫ y in Ω, frobeniusPairing (stress S.η (S.p y) (S.G y) + Φ_loc y) (B_lim y)) =
        ∫ y in Ω, ⟪f_loc y, w_lim y⟫_ℝ :=
    tendsto_nhds_unique (by simpa only [hMomK'] using hLimL) hLimR
  have hEqL :
      (∫ y in Ω, frobeniusPairing (stress S.η (S.p y) (S.G y) + Φ_loc y) (B_lim y)) =
        ∫ y in Ω, frobeniusPairing (stress S.η (S.p y) (S.G y) + S.Φ_eff y) (B_lim y) := by
    refine setIntegral_congr_ae hΩ_open.measurableSet (Eventually.of_forall fun y _ => ?_)
    by_cases hy : y ∈ tsupport θ_phys
    · simp [Φ_loc, hEtaOnThetaSelf y hy]
    · have hEv : θ_phys =ᶠ[𝓝 y] (fun _ => (0 : ℝ)) := notMem_tsupport_iff_eventuallyEq.mp hy
      have hθ0 : θ_phys y = 0 := hEv.eq_of_nhds
      have hDθ0 : fderiv ℝ θ_phys y = 0 := by rw [hEv.fderiv_eq]; exact fderiv_const_apply 0
      have hSm0 : (0 : Cartesian →L[ℝ] ℝ).smulRight (v_u (H.symm y)) = 0 := by ext e; simp
      have hZsm : (0 : ℝ) • ((v_G (H.symm y)).comp (physShiftInvLin S.a ζ t (H.symm y))) = 0 := by
        ext e; simp
      have hB0 : B_lim y = 0 := by simp [B_lim, hθ0, hDθ0, hSm0, hZsm]
      have hP0 (A : Tensor) : frobeniusPairing A (0 : Tensor) = 0 := by
        have hEq : frobeniusPairing A (0 : Tensor) =
            ∑ j : Fin 3, ⟪A (EuclideanSpace.single j 1), (0 : Cartesian)⟫_ℝ := rfl
        rw [hEq]; simp
      rw [hB0, hP0, hP0]
  have hEqR :
      (∫ y in Ω, ⟪f_loc y, w_lim y⟫_ℝ) =
        ∫ y in Ω, ⟪θ_phys y • S.f_eff y, v_u (H.symm y)⟫_ℝ := by
    refine setIntegral_congr_ae hΩ_open.measurableSet (Eventually.of_forall fun y _ => ?_)
    by_cases hy : y ∈ tsupport θ_phys
    · simp [f_loc, w_lim, hEtaOnThetaSelf y hy, real_inner_smul_left, real_inner_smul_right]
    · have hθ0 : θ_phys y = 0 := image_eq_zero_of_notMem_tsupport hy
      simp [w_lim, hθ0]
  rw [← hEqL, ← hEqR]
  exact hEqLoc

private theorem contDiffOn_cutoff_comp_physShift (S : CapWeakSetup) {ζ θ_flat : Cartesian → ℝ}
    (hζ_cd : ContDiff ℝ ∞ ζ) (hζ_supp : tsupport ζ ⊆ ball S.z₀ (S.R_cap / 8))
    {M : ℝ} (hM : ∀ z, ‖fderiv ℝ ζ z‖ ≤ M) {δ_t : ℝ}
    (hδ_sub : ∀ t ∈ ball (0 : Transverse) δ_t, M * ‖t‖ < 1 / 2)
    (hθ_cd : ContDiff ℝ ∞ θ_flat) (hθ_supp : tsupport θ_flat ⊆ ball S.z₀ (S.R_cap / 4))
    {G_t : Type} [NormedAddCommGroup G_t] [NormedSpace ℝ G_t] {g : Cartesian → G_t}
    (hg : ContDiffOn ℝ ∞ g (shear S.a '' ball S.z₀ (S.R_cap / 2))) :
    ContDiffOn ℝ ∞
      (fun p : Transverse × Cartesian => θ_flat (unshear S.a p.2) • g (physShift S.a ζ p.1 p.2))
      ((ball (0 : Transverse) δ_t) ×ˢ (univ : Set Cartesian)) := by
  let θ_phys : Cartesian → ℝ := fun y => θ_flat (unshear S.a y)
  have hθ_phys_cd : ContDiff ℝ ∞ θ_phys := hθ_cd.comp (contDiff_unshear S.ha)
  have hθ_supp_phys : tsupport θ_phys ⊆ shear S.a '' ball S.z₀ (S.R_cap / 4) := by
    have hSub : support θ_phys ⊆ shear S.a '' tsupport θ_flat := by
      intro y hy
      refine ⟨unshear S.a y, subset_closure (Function.mem_support.mpr ?_), shear_unshear S.a y⟩
      simpa [θ_phys] using Function.mem_support.mp hy
    have hClosed : IsClosed (shear S.a '' tsupport θ_flat) :=
      (shearHomeomorph S.ha).isClosedMap _ isClosed_closure
    exact (closure_minimal hSub hClosed).trans (image_mono hθ_supp)
  let V₁ : Set Cartesian := shear S.a '' ball S.z₀ (S.R_cap / 3)
  let K : Set Cartesian := shear S.a '' closedBall S.z₀ (S.R_cap / 4)
  have hV₁_open : IsOpen V₁ := (shearHomeomorph S.ha).isOpenMap _ isOpen_ball
  have hK_closed : IsClosed K := (shearHomeomorph S.ha).isClosedMap _ isClosed_closedBall
  have hKV₁ : K ⊆ V₁ := image_mono fun z (hz : z ∈ closedBall S.z₀ (S.R_cap / 4)) =>
    mem_ball.mpr ((mem_closedBall.mp hz).trans_lt (by linarith [S.hRcap]))
  have hθ_supp_K : tsupport θ_phys ⊆ K :=
    hθ_supp_phys.trans (image_mono ball_subset_closedBall)
  intro p₀ hp₀
  by_cases hpV : p₀.2 ∈ V₁
  · have hOpenN : IsOpen ((ball (0 : Transverse) δ_t) ×ˢ V₁) := isOpen_ball.prod hV₁_open
    have hpN : p₀ ∈ (ball (0 : Transverse) δ_t) ×ˢ V₁ := ⟨hp₀.1, hpV⟩
    have hMaps : MapsTo (fun p : Transverse × Cartesian => physShift S.a ζ p.1 p.2)
        ((ball (0 : Transverse) δ_t) ×ˢ V₁) (shear S.a '' ball S.z₀ (S.R_cap / 2)) := by
      intro p hp
      have ht : M * ‖p.1‖ < 1 / 2 := hδ_sub p.1 hp.1
      have hSupp3 : tsupport ζ ⊆ ball S.z₀ (S.R_cap / 3) :=
        hζ_supp.trans (ball_subset_ball (by linarith [S.hRcap]))
      have hImg3 : flatShift ζ p.1 '' ball S.z₀ (S.R_cap / 3) = ball S.z₀ (S.R_cap / 3) :=
        flatShift_image_subset_self hζ_cd hM ht hSupp3
      rcases hp.2 with ⟨z, hz, hzEq⟩
      have hfz : flatShift ζ p.1 z ∈ flatShift ζ p.1 '' ball S.z₀ (S.R_cap / 3) := ⟨z, hz, rfl⟩
      rw [hImg3] at hfz
      refine ⟨flatShift ζ p.1 z, ball_subset_ball (by linarith [S.hRcap]) hfz, ?_⟩
      simp only [physShift, ← hzEq, unshear_shear]
    have hOn : ContDiffOn ℝ ∞
        (fun p : Transverse × Cartesian => θ_phys p.2 • g (physShift S.a ζ p.1 p.2))
        ((ball (0 : Transverse) δ_t) ×ˢ V₁) :=
      (hθ_phys_cd.comp contDiff_snd).contDiffOn.smul
        (hg.comp (contDiff_physShift S.ha hζ_cd).contDiffOn hMaps)
    exact (hOn.contDiffAt (hOpenN.mem_nhds hpN)).contDiffWithinAt
  · have hpKc : p₀.2 ∈ Kᶜ := fun hm => hpV (hKV₁ hm)
    have hOpenN : IsOpen ((univ : Set Transverse) ×ˢ Kᶜ) := isOpen_univ.prod hK_closed.isOpen_compl
    have hpN : p₀ ∈ (univ : Set Transverse) ×ˢ Kᶜ := ⟨mem_univ _, hpKc⟩
    have hEv : (fun p : Transverse × Cartesian => θ_phys p.2 • g (physShift S.a ζ p.1 p.2)) =ᶠ[𝓝 p₀]
        0 := by
      filter_upwards [hOpenN.mem_nhds hpN] with p hp
      have hNotSupp : p.2 ∉ tsupport θ_phys := fun hm => hp.2 (hθ_supp_K hm)
      simp [image_eq_zero_of_notMem_tsupport hNotSupp]
    exact (contDiffAt_const.congr_of_eventuallyEq hEv).contDiffWithinAt

private theorem theta_phys_comp_physShift_eq (S : CapWeakSetup) {ζ θ_flat : Cartesian → ℝ}
    (hζ_cd : ContDiff ℝ ∞ ζ) (hζ_supp : tsupport ζ ⊆ ball S.z₀ (S.R_cap / 8))
    {M : ℝ} (hM : ∀ z, ‖fderiv ℝ ζ z‖ ≤ M) {t : Transverse} (ht : M * ‖t‖ < 1 / 2)
    (hθ_one : ∀ z ∈ closedBall S.z₀ (S.R_cap / 6), θ_flat z = 1) (x : Cartesian) :
    θ_flat (unshear S.a (physShift S.a ζ t x)) = θ_flat (unshear S.a x) := by
  by_cases hx : unshear S.a x ∈ ball S.z₀ (S.R_cap / 8)
  · have hImg := flatShift_image_subset_self hζ_cd hM ht hζ_supp
    have hfx : flatShift ζ t (unshear S.a x) ∈ ball S.z₀ (S.R_cap / 8) := by
      have : flatShift ζ t (unshear S.a x) ∈ flatShift ζ t '' ball S.z₀ (S.R_cap / 8) :=
        ⟨unshear S.a x, hx, rfl⟩
      rwa [hImg] at this
    have h1 := hθ_one _ (ball_subset_closedBall (ball_subset_ball (by linarith [S.hRcap]) hfx))
    have h2 := hθ_one _ (ball_subset_closedBall (ball_subset_ball (by linarith [S.hRcap]) hx))
    simp only [physShift, unshear_shear, h1, h2]
  · have hNot : unshear S.a x ∉ tsupport ζ := fun hm => hx (hζ_supp hm)
    rw [physShift_eq_id_of_notMem_tsupport hNot]

private theorem fderiv_theta_phys_eq_zero_of_mem (S : CapWeakSetup) {θ_flat : Cartesian → ℝ}
    (hθ_one : ∀ z ∈ closedBall S.z₀ (S.R_cap / 6), θ_flat z = 1)
    {y : Cartesian} (hy : y ∈ shear S.a '' ball S.z₀ (S.R_cap / 6)) :
    fderiv ℝ (fun x => θ_flat (unshear S.a x)) y = 0 := by
  have hOpen : IsOpen (shear S.a '' ball S.z₀ (S.R_cap / 6)) :=
    (shearHomeomorph S.ha).isOpenMap _ isOpen_ball
  have hEv : (fun x => θ_flat (unshear S.a x)) =ᶠ[𝓝 y] (fun _ => (1 : ℝ)) := by
    filter_upwards [hOpen.mem_nhds hy] with x hx
    rcases hx with ⟨z, hz, rfl⟩
    simpa only [unshear_shear] using hθ_one z (ball_subset_closedBall hz)
  rw [hEv.fderiv_eq]
  exact fderiv_const_apply 1

private theorem memLp_smulRight_frob {Ω : Set Cartesian} (hΩ : IsOpen Ω)
    (hΩb : Bornology.IsBounded Ω) {χ : Cartesian → ℝ} (hχ : ContDiff ℝ ∞ χ)
    {u : Cartesian → Cartesian} (hu : MemLp u 2 (volume.restrict Ω)) :
    MemLp (fun y => cartesianFrobenius ((fderiv ℝ χ y).smulRight (u y))) 2 (volume.restrict Ω) := by
  obtain ⟨C, hC⟩ := hΩb.isCompact_closure.bddAbove_image
    (hχ.continuous_fderiv (by simp)).continuousOn.norm
  let M : ℝ := max C 0
  have hSum : (fun y => cartesianFrobenius ((fderiv ℝ χ y).smulRight (u y))) =
      fun y => ∑ k : Fin 3 × Fin 3,
        (fderiv ℝ χ y (EuclideanSpace.single k.2 1) * u y k.1) • EuclideanSpace.single k 1 := by
    funext y
    ext ⟨i, j⟩
    have hOfSum (s : Finset (Fin 3 × Fin 3))
        (g : Fin 3 × Fin 3 → Lemma01ZeroTraceGraph.FrobeniusGradient) :
        (∑ k ∈ s, g k).ofLp (i, j) = ∑ k ∈ s, (g k).ofLp (i, j) := by
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih => simp [ha, ih]
    rw [hOfSum]
    simp [cartesianFrobenius_apply, PiLp.smul_apply, smul_eq_mul]
  rw [hSum]
  refine memLp_finsetSum Finset.univ fun k _ => ?_
  let proj1 : Cartesian →L[ℝ] ℝ := EuclideanSpace.proj k.1
  have hu_k : MemLp (fun y => u y k.1) 2 (volume.restrict Ω) := proj1.comp_memLp' hu
  let c_k : Cartesian → ℝ := fun y => fderiv ℝ χ y (EuclideanSpace.single k.2 1)
  have hc_cont : Continuous c_k := (hχ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hScalar : MemLp (fun y => c_k y * u y k.1) 2 (volume.restrict Ω) := by
    have hm : AEStronglyMeasurable (fun y => c_k y * u y k.1) (volume.restrict Ω) :=
      hc_cont.aestronglyMeasurable.mul hu_k.aestronglyMeasurable
    refine MemLp.mono' (MemLp.const_smul hu_k.norm M) hm ?_
    refine (ae_restrict_mem hΩ.measurableSet).mono fun y hy => ?_
    have hNormSingle : ‖EuclideanSpace.single k.2 (1 : ℝ)‖ = 1 := by simp [PiLp.norm_single]
    have hBnd : ‖fderiv ℝ χ y‖ ≤ M := (hC ⟨y, subset_closure hy, rfl⟩).trans (le_max_left _ _)
    have hcB : ‖c_k y‖ ≤ M := by
      calc
        ‖c_k y‖ ≤ ‖fderiv ℝ χ y‖ * ‖EuclideanSpace.single k.2 (1 : ℝ)‖ :=
          (fderiv ℝ χ y).le_opNorm _
        _ ≤ M * 1 := by rw [hNormSingle]; exact mul_le_mul_of_nonneg_right hBnd zero_le_one
        _ = M := mul_one _
    rw [Real.norm_eq_abs, abs_mul, Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (by simpa only [Real.norm_eq_abs] using hcB) (abs_nonneg _)
  let spanK : ℝ →L[ℝ] Lemma01ZeroTraceGraph.FrobeniusGradient :=
    (1 : ℝ →L[ℝ] ℝ).smulRight (EuclideanSpace.single k 1)
  simpa only [Function.comp_def, spanK, ContinuousLinearMap.smulRight_apply,
    one_apply_eq_self] using spanK.comp_memLp' hScalar

private theorem frobeniusPairing_neg_smul_id (c : ℝ) (A : Tensor) :
    frobeniusPairing (-c • ContinuousLinearMap.id ℝ Cartesian) A = -(c * divergenceOf A) := by
  have hF : frobeniusPairing (-c • ContinuousLinearMap.id ℝ Cartesian) A =
      ∑ j : Fin 3, ⟪(-c • ContinuousLinearMap.id ℝ Cartesian) (EuclideanSpace.single j 1),
        A (EuclideanSpace.single j 1)⟫_ℝ := rfl
  rw [hF, divergenceOf, Finset.mul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [smul_apply, ContinuousLinearMap.id_apply, neg_smul,
    inner_neg_left, PiLp.inner_apply, Real.inner_apply]
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ hi
    simp [hi]
  · intro hNot; exact False.elim (hNot (Finset.mem_univ _))

structure CapWeakPack (S : CapWeakSetup) where
  Ω_core : Set Cartesian
  hΩ_eq : Ω_core = shear S.a '' S.U_core
  hΩ_open : IsOpen Ω_core
  hΩ_bnd : Bornology.IsBounded Ω_core
  ζ : Cartesian → ℝ
  hζ_cd : ContDiff ℝ ∞ ζ
  hζ_one : ∀ z ∈ ball S.z₀ (S.R_cap / 16), ζ z = 1
  hζ_supp : tsupport ζ ⊆ ball S.z₀ (S.R_cap / 8)
  M_ζ : ℝ
  hM_ζ : ∀ z, ‖fderiv ℝ ζ z‖ ≤ M_ζ
  hM_ζ_pos : 0 < M_ζ
  δ_t : ℝ
  hδ_t : 0 < δ_t
  hδ_bound : ∀ t ∈ ball (0 : Transverse) δ_t, M_ζ * ‖t‖ < 1 / 2
  θ_flat : Cartesian → ℝ
  hθ_flat_cd : ContDiff ℝ ∞ θ_flat
  hθ_flat_one : ∀ z ∈ closedBall S.z₀ (S.R_cap / 6), θ_flat z = 1
  hθ_flat_supp : tsupport θ_flat ⊆ ball S.z₀ (S.R_cap / 4)
  θ_phys : Cartesian → ℝ
  hθ_phys_eq : ∀ y, θ_phys y = θ_flat (unshear S.a y)
  sol_vel : Transverse → CapVelocity Ω_core
  sol_pres : Transverse → Lemma02ZeroTrace.ScalarLp Ω_core
  hSol_cont : ContDiffAt ℝ ∞ (fun t => (sol_vel t, sol_pres t)) 0
  hSol_vel_ae : ∀ t, t ∈ ball (0 : Transverse) δ_t →
    (velocityProjection Ω_core (sol_vel t) : Cartesian → Cartesian) =ᵐ[volume.restrict Ω_core]
      fun x => θ_phys (physShift S.a ζ t x) • S.u (physShift S.a ζ t x)
  hSol_grad_ae : ∀ t, t ∈ ball (0 : Transverse) δ_t →
    (operatorGradientProjection Ω_core (sol_vel t) : Cartesian → Tensor) =ᵐ[volume.restrict Ω_core]
      fun x => (cutoffDerivative θ_phys S.u S.G (physShift S.a ζ t x)).comp
        (physShiftDeriv (a := S.a) ζ t x)
  hSol_pres_ae : ∀ t, t ∈ ball (0 : Transverse) δ_t →
    (sol_pres t : Cartesian → ℝ) =ᵐ[volume.restrict Ω_core]
      fun x => θ_phys (physShift S.a ζ t x) * S.p (physShift S.a ζ t x)

private theorem physShiftDet_zero (a : Transverse → ℝ) (ζ : Cartesian → ℝ) (y : Cartesian) :
    physShiftDet a ζ 0 y = 1 := by
  simp [physShiftDet, flatShiftDet]

private theorem physShiftInvLin_zero {a : Transverse → ℝ} (ha : ContDiff ℝ ∞ a)
    (ζ : Cartesian → ℝ) (y : Cartesian) :
    physShiftInvLin a ζ 0 y = ContinuousLinearMap.id ℝ Cartesian := by
  have hSm0 : (fderiv ℝ ζ (unshear a y)).smulRight (horizVecL (0 : Transverse)) = 0 := by
    ext e; simp
  rw [physShiftInvLin_eq_sub, physShift_zero, hSm0, ContinuousLinearMap.zero_comp,
    ContinuousLinearMap.comp_zero]
  have hDet0 : (physShiftDet a ζ 0 y)⁻¹ • (0 : Tensor) = 0 := by ext e; simp
  rw [hDet0, sub_zero]
  exact fderiv_shear_comp_unshear ha y

private theorem physShiftDeriv_zero {a : Transverse → ℝ} (ha : ContDiff ℝ ∞ a)
    (ζ : Cartesian → ℝ) (y : Cartesian) :
    physShiftDeriv (a := a) ζ 0 y = ContinuousLinearMap.id ℝ Cartesian := by
  have hSm0 : (fderiv ℝ ζ (unshear a y)).smulRight (horizVecL (0 : Transverse)) = 0 := by
    ext e; simp
  simp only [physShiftDeriv, flatShift_zero, flatShiftDeriv, hSm0, add_zero,
    ContinuousLinearMap.id_comp]
  exact fderiv_shear_comp_unshear ha y

private theorem contDiffAt_V_frob {μ : Measure Cartesian} {V : Type}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (toFrobLp : Lp Tensor 2 μ →L[ℝ] Lp Lemma01ZeroTraceGraph.FrobeniusGradient 2 μ)
    (gProj : V →L[ℝ] Lp Tensor 2 μ) {B_top : Transverse → Lp Tensor ⊤ μ}
    (hB : ContDiffAt ℝ ∞ B_top 0) :
    ContDiffAt ℝ ∞ (fun t => toFrobLp.comp ((lpTopCompL2 μ (B_top t)).comp gProj)) 0 := by
  have hLin : IsBoundedLinearMap ℝ
      (fun B : Lp Tensor ⊤ μ => toFrobLp.comp ((lpTopCompL2 μ B).comp gProj)) :=
    { map_add := fun B₁ B₂ => by ext v; simp [map_add]
      map_smul := fun c B => by ext v; simp [map_smul]
      bound := ⟨‖toFrobLp‖ * ‖gProj‖ + 1, by positivity, fun B =>
        ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => by
          calc
            ‖toFrobLp ((lpTopCompL2 μ B) (gProj v))‖
                ≤ ‖toFrobLp‖ * ‖(lpTopCompL2 μ B) (gProj v)‖ := toFrobLp.le_opNorm _
            _ ≤ ‖toFrobLp‖ * (‖B‖ * ‖gProj v‖) :=
              mul_le_mul_of_nonneg_left (lpTopCompL2_apply_norm_le μ B (gProj v))
                (norm_nonneg toFrobLp)
            _ ≤ ‖toFrobLp‖ * (‖B‖ * (‖gProj‖ * ‖v‖)) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left (gProj.le_opNorm v) (norm_nonneg B))
                (norm_nonneg toFrobLp)
            _ = (‖toFrobLp‖ * ‖gProj‖) * ‖B‖ * ‖v‖ := by ring
            _ ≤ (‖toFrobLp‖ * ‖gProj‖ + 1) * ‖B‖ * ‖v‖ :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg _))
                (norm_nonneg _)⟩ }
  exact hLin.contDiff.contDiffAt.comp 0 hB

private theorem contDiffAt_strain_J {μ : Measure Cartesian} {V : Type}
    [NormedAddCommGroup V] [NormedSpace ℝ V] (c_η : ℝ)
    (strainFrobLp : Lp Tensor 2 μ →L[ℝ] Lp Lemma01ZeroTraceGraph.FrobeniusGradient 2 μ)
    (gProj : V →L[ℝ] Lp Tensor 2 μ)
    {J_top : Transverse → Lp ℝ ⊤ μ} {B_top : Transverse → Lp Tensor ⊤ μ}
    (hJ : ContDiffAt ℝ ∞ J_top 0) (hB : ContDiffAt ℝ ∞ B_top 0) :
    ContDiffAt ℝ ∞
      (fun t => (lpTopSmulL2 μ (J_top t)).comp
        ((c_η • strainFrobLp).comp ((lpTopCompL2 μ (B_top t)).comp gProj))) 0 := by
  let fS : (Lp ℝ ⊤ μ) × (Lp Tensor ⊤ μ) →
      (V →L[ℝ] Lp Lemma01ZeroTraceGraph.FrobeniusGradient 2 μ) :=
    fun p => (lpTopSmulL2 μ p.1).comp ((c_η • strainFrobLp).comp ((lpTopCompL2 μ p.2).comp gProj))
  have hBilin : IsBoundedBilinearMap ℝ fS :=
    { add_left := fun J₁ J₂ B => by ext v; simp [fS, map_add]
      smul_left := fun c J B => by ext v; simp [fS, map_smul, smul_comm c_η c]
      add_right := fun J B₁ B₂ => by ext v; simp [fS, map_add]
      smul_right := fun c J B => by ext v; simp [fS, map_smul, smul_comm c_η c]
      bound := ⟨‖c_η • strainFrobLp‖ * ‖gProj‖ + 1, by positivity, fun J B =>
        ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => by
          calc
            ‖(lpTopSmulL2 μ J) ((c_η • strainFrobLp) ((lpTopCompL2 μ B) (gProj v)))‖
                ≤ ‖J‖ * ‖(c_η • strainFrobLp) ((lpTopCompL2 μ B) (gProj v))‖ :=
              lpTopSmulL2_apply_norm_le μ J _
            _ ≤ ‖J‖ * (‖c_η • strainFrobLp‖ * ‖(lpTopCompL2 μ B) (gProj v)‖) :=
              mul_le_mul_of_nonneg_left ((c_η • strainFrobLp).le_opNorm _) (norm_nonneg _)
            _ ≤ ‖J‖ * (‖c_η • strainFrobLp‖ * (‖B‖ * ‖gProj v‖)) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left (lpTopCompL2_apply_norm_le μ B (gProj v))
                  (norm_nonneg (c_η • strainFrobLp)))
                (norm_nonneg J)
            _ ≤ ‖J‖ * (‖c_η • strainFrobLp‖ * (‖B‖ * (‖gProj‖ * ‖v‖))) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_left (gProj.le_opNorm v) (norm_nonneg B))
                  (norm_nonneg (c_η • strainFrobLp)))
                (norm_nonneg J)
            _ = (‖c_η • strainFrobLp‖ * ‖gProj‖) * ‖J‖ * ‖B‖ * ‖v‖ := by ring
            _ ≤ (‖c_η • strainFrobLp‖ * ‖gProj‖ + 1) * ‖J‖ * ‖B‖ * ‖v‖ :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg _))
                  (norm_nonneg _))
                (norm_nonneg _)⟩ }
  exact hBilin.contDiff.contDiffAt.comp 0 (hJ.prodMk hB)

private theorem contDiffAt_pres_J {μ : Measure Cartesian} {Q : Type}
    [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    (presFrobLp : Q →L[ℝ] Lp Lemma01ZeroTraceGraph.FrobeniusGradient 2 μ)
    {J_top : Transverse → Lp ℝ ⊤ μ} (hJ : ContDiffAt ℝ ∞ J_top 0) :
    ContDiffAt ℝ ∞ (fun t => (lpTopSmulL2 μ (J_top t)).comp presFrobLp) 0 := by
  have hLin : IsBoundedLinearMap ℝ (fun J : Lp ℝ ⊤ μ => (lpTopSmulL2 μ J).comp presFrobLp) :=
    { map_add := fun J₁ J₂ => by ext q; simp [map_add]
      map_smul := fun c J => by ext q; simp [map_smul]
      bound := ⟨‖presFrobLp‖ + 1, by positivity, fun J =>
        ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun q => by
          calc
            ‖(lpTopSmulL2 μ J) (presFrobLp q)‖ ≤ ‖J‖ * ‖presFrobLp q‖ :=
              lpTopSmulL2_apply_norm_le μ J _
            _ ≤ ‖J‖ * (‖presFrobLp‖ * ‖q‖) :=
              mul_le_mul_of_nonneg_left (presFrobLp.le_opNorm q) (norm_nonneg _)
            _ = ‖presFrobLp‖ * ‖J‖ * ‖q‖ := by ring
            _ ≤ (‖presFrobLp‖ + 1) * ‖J‖ * ‖q‖ :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg _))
                (norm_nonneg _)⟩ }
  exact hLin.contDiff.contDiffAt.comp 0 hJ

private theorem contDiffAt_postD {μ : Measure Cartesian} {E V Q : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    (e_div : Q →L[ℝ] E) (divLp : Lp Tensor 2 μ →L[ℝ] Q)
    (gProj : V →L[ℝ] Lp Tensor 2 μ) (fstVQ : E →L[ℝ] V)
    {B_top : Transverse → Lp Tensor ⊤ μ} (hB : ContDiffAt ℝ ∞ B_top 0) :
    ContDiffAt ℝ ∞
      (fun t => e_div.comp (divLp.comp (((lpTopCompL2 μ (B_top t)).comp gProj).comp fstVQ))) 0 := by
  let postD : Lp Tensor ⊤ μ → (E →L[ℝ] E) := fun B =>
    e_div.comp (divLp.comp (((lpTopCompL2 μ B).comp gProj).comp fstVQ))
  have hLin : IsBoundedLinearMap ℝ postD :=
    { map_add := fun B₁ B₂ => by ext x; simp [postD, map_add]
      map_smul := fun c B => by ext x; simp [postD, map_smul]
      bound := ⟨‖e_div‖ * ‖divLp‖ * ‖gProj‖ * ‖fstVQ‖ + 1, by positivity, fun B =>
        ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => by
          calc
            ‖e_div (divLp ((lpTopCompL2 μ B) (gProj (fstVQ x))))‖
                ≤ ‖e_div‖ * ‖divLp ((lpTopCompL2 μ B) (gProj (fstVQ x)))‖ := e_div.le_opNorm _
            _ ≤ ‖e_div‖ * (‖divLp‖ * ‖(lpTopCompL2 μ B) (gProj (fstVQ x))‖) :=
              mul_le_mul_of_nonneg_left (divLp.le_opNorm _) (norm_nonneg _)
            _ ≤ ‖e_div‖ * (‖divLp‖ * (‖B‖ * ‖gProj (fstVQ x)‖)) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left (lpTopCompL2_apply_norm_le μ B _) (norm_nonneg divLp))
                (norm_nonneg e_div)
            _ ≤ ‖e_div‖ * (‖divLp‖ * (‖B‖ * (‖gProj‖ * (‖fstVQ‖ * ‖x‖)))) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_left
                    ((gProj.le_opNorm _).trans
                      (mul_le_mul_of_nonneg_left (fstVQ.le_opNorm x) (norm_nonneg gProj)))
                    (norm_nonneg B))
                  (norm_nonneg divLp))
                (norm_nonneg e_div)
            _ = (‖e_div‖ * ‖divLp‖ * ‖gProj‖ * ‖fstVQ‖) * ‖B‖ * ‖x‖ := by ring
            _ ≤ (‖e_div‖ * ‖divLp‖ * ‖gProj‖ * ‖fstVQ‖ + 1) * ‖B‖ * ‖x‖ :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg _))
                (norm_nonneg _)⟩ }
  exact hLin.contDiff.contDiffAt.comp 0 hB

private theorem mixed_lhs_eval {Ω : Set Cartesian}
    (L₁ L₂ : CapVelocity Ω →L[ℝ] CapVelocity Ω →L[ℝ] ℝ)
    (L₃ : Lemma02ZeroTrace.ScalarLp Ω →L[ℝ] CapVelocity Ω →L[ℝ] ℝ)
    (D : (CapVelocity Ω × Lemma02ZeroTrace.ScalarLp Ω) →L[ℝ] Lemma02ZeroTrace.ScalarLp Ω)
    (w v : CapVelocity Ω) (q : Lemma02ZeroTrace.ScalarLp Ω) :
    ((((L₁ + L₂).comp
          (ContinuousLinearMap.fst ℝ (CapVelocity Ω) (Lemma02ZeroTrace.ScalarLp Ω)) +
        L₃.comp
          (ContinuousLinearMap.snd ℝ (CapVelocity Ω) (Lemma02ZeroTrace.ScalarLp Ω))).prod D)
      (w, q)).1 v = L₁ w v + L₂ w v + L₃ q v :=
  rfl

private theorem mixed_rhs2_eval {Ω : Set Cartesian}
    (M : (CapVelocity Ω × Lemma02ZeroTrace.ScalarLp Ω) →L[ℝ] (CapVelocity Ω →L[ℝ] ℝ))
    (B_op0 : CapVelocity Ω →L[ℝ] Lp Tensor 2 (volume.restrict Ω))
    (w : CapVelocity Ω) (q : Lemma02ZeroTrace.ScalarLp Ω) :
    ((M.prod ((divergenceOfCLM.compLpL 2 (volume.restrict Ω)).comp
      (B_op0.comp
        (ContinuousLinearMap.fst ℝ (CapVelocity Ω) (Lemma02ZeroTrace.ScalarLp Ω)))))
      (w, q)).2 = (divergenceOfCLM.compLpL 2 (volume.restrict Ω)) (B_op0 w) :=
  rfl

private theorem mixedOp_zero_rhs {Ω : Set Cartesian} (η : ℝ) {ρ : Cartesian → ℝ}
    (hρ_mem : MemLp (fun y => Real.sqrt (ρ y)) ⊤ (volume.restrict Ω))
    (hρ_nonneg : ∀ y, 0 ≤ ρ y) (w v : CapVelocity Ω) (q : Lemma02ZeroTrace.ScalarLp Ω) :
    (Lemma05MixedInverse.mixedOperator
        (Lemma05ShiftedWeakForm.shiftedForm η hρ_mem)
        (Lemma05CapHilbert.divergence Ω) (w, q)).1 v =
      2 * η * (∫ x in Ω, frobeniusPairing
          (strain (Lemma05CapHilbert.operatorGradientProjection Ω w x))
          (Lemma05CapHilbert.operatorGradientProjection Ω v x)) +
        (∫ x in Ω, ρ x * ⟪Lemma05CapHilbert.velocityProjection Ω w x,
          Lemma05CapHilbert.velocityProjection Ω v x⟫_ℝ) -
        ∫ x in Ω, q x * divergenceOf (Lemma05CapHilbert.operatorGradientProjection Ω v x) :=
  congrArg₂ (· - ·)
    (Lemma05ShiftedWeakForm.shiftedForm_eq_integrals η hρ_mem hρ_nonneg w v)
    (Lemma05ShiftedWeakForm.pressure_pair_eq_integral q v)

private theorem mixedOp_zero_T1 {Ω : Set Cartesian} (η : ℝ)
    (V_frob0 strain_J0 : CapVelocity Ω →L[ℝ]
      Lp Lemma01ZeroTraceGraph.FrobeniusGradient 2 (volume.restrict Ω))
    (hV : ∀ v, (V_frob0 v : Cartesian → Lemma01ZeroTraceGraph.FrobeniusGradient) =ᵐ[volume.restrict Ω]
      fun x => cartesianFrobenius (Lemma05CapHilbert.operatorGradientProjection Ω v x))
    (hStrain : ∀ w,
      (strain_J0 w : Cartesian → Lemma01ZeroTraceGraph.FrobeniusGradient) =ᵐ[volume.restrict Ω]
        fun x => (2 * η) • cartesianFrobenius
          (strain (Lemma05CapHilbert.operatorGradientProjection Ω w x)))
    (w v : CapVelocity Ω) :
    innerPairCLM_eval strain_J0 V_frob0 w v =
      2 * η * ∫ x in Ω, frobeniusPairing
        (strain (Lemma05CapHilbert.operatorGradientProjection Ω w x))
        (Lemma05CapHilbert.operatorGradientProjection Ω v x) := by
  change ⟪strain_J0 w, V_frob0 v⟫_ℝ = _
  refine (L2.inner_def (strain_J0 w) (V_frob0 v)).trans
    ((integral_congr_ae ?_).trans (integral_const_mul (2 * η) _))
  filter_upwards [hStrain w, hV v] with x hx1 hx2
  calc
    ⟪strain_J0 w x, V_frob0 v x⟫_ℝ
        = ⟪(2 * η) • cartesianFrobenius (strain (Lemma05CapHilbert.operatorGradientProjection Ω w x)),
            cartesianFrobenius (Lemma05CapHilbert.operatorGradientProjection Ω v x)⟫_ℝ :=
      congrArg₂ (fun a b => ⟪a, b⟫_ℝ) hx1 hx2
    _ = 2 * η * frobeniusPairing (strain (Lemma05CapHilbert.operatorGradientProjection Ω w x))
          (Lemma05CapHilbert.operatorGradientProjection Ω v x) := by
      rw [real_inner_smul_left, frobeniusPairing_eq_frob_inner]

private theorem mixedOp_zero_T2 {Ω : Set Cartesian} {ρ : Cartesian → ℝ}
    (hρ_nonneg : ∀ y, 0 ≤ ρ y)
    (shift_op : CapVelocity Ω →L[ℝ] Lp Cartesian 2 (volume.restrict Ω))
    (hShift : ∀ w, (shift_op w : Cartesian → Cartesian) =ᵐ[volume.restrict Ω]
      fun x => Real.sqrt (ρ x) • Lemma05CapHilbert.velocityProjection Ω w x)
    (w v : CapVelocity Ω) :
    innerPairCLM_eval shift_op shift_op w v =
      ∫ x in Ω, ρ x * ⟪Lemma05CapHilbert.velocityProjection Ω w x,
        Lemma05CapHilbert.velocityProjection Ω v x⟫_ℝ := by
  change ⟪shift_op w, shift_op v⟫_ℝ = _
  refine (L2.inner_def (shift_op w) (shift_op v)).trans (integral_congr_ae ?_)
  filter_upwards [hShift w, hShift v] with x hw1 hv1
  calc
    ⟪shift_op w x, shift_op v x⟫_ℝ
        = ⟪Real.sqrt (ρ x) • Lemma05CapHilbert.velocityProjection Ω w x,
            Real.sqrt (ρ x) • Lemma05CapHilbert.velocityProjection Ω v x⟫_ℝ :=
      congrArg₂ (fun a b => ⟪a, b⟫_ℝ) hw1 hv1
    _ = ρ x * ⟪Lemma05CapHilbert.velocityProjection Ω w x,
          Lemma05CapHilbert.velocityProjection Ω v x⟫_ℝ := by
      rw [real_inner_smul_left, real_inner_smul_right]
      exact (mul_assoc _ _ _).symm.trans
        (congrArg (· * _) (Real.mul_self_sqrt (hρ_nonneg x)))

private theorem mixedOp_zero_T3 {Ω : Set Cartesian}
    (V_frob0 : CapVelocity Ω →L[ℝ]
      Lp Lemma01ZeroTraceGraph.FrobeniusGradient 2 (volume.restrict Ω))
    (pres_J0 : Lemma02ZeroTrace.ScalarLp Ω →L[ℝ]
      Lp Lemma01ZeroTraceGraph.FrobeniusGradient 2 (volume.restrict Ω))
    (hV : ∀ v, (V_frob0 v : Cartesian → Lemma01ZeroTraceGraph.FrobeniusGradient) =ᵐ[volume.restrict Ω]
      fun x => cartesianFrobenius (Lemma05CapHilbert.operatorGradientProjection Ω v x))
    (hPres : ∀ q,
      (pres_J0 q : Cartesian → Lemma01ZeroTraceGraph.FrobeniusGradient) =ᵐ[volume.restrict Ω]
        fun x => cartesianFrobenius (-q x • ContinuousLinearMap.id ℝ Cartesian))
    (q : Lemma02ZeroTrace.ScalarLp Ω) (v : CapVelocity Ω) :
    innerPairCLM_eval pres_J0 V_frob0 q v =
      -(∫ x in Ω, q x * divergenceOf (Lemma05CapHilbert.operatorGradientProjection Ω v x)) := by
  change ⟪pres_J0 q, V_frob0 v⟫_ℝ = _
  refine (L2.inner_def (pres_J0 q) (V_frob0 v)).trans
    ((integral_congr_ae ?_).trans (integral_neg _))
  filter_upwards [hPres q, hV v] with x hx1 hx2
  calc
    ⟪pres_J0 q x, V_frob0 v x⟫_ℝ
        = ⟪cartesianFrobenius (-q x • ContinuousLinearMap.id ℝ Cartesian),
            cartesianFrobenius (Lemma05CapHilbert.operatorGradientProjection Ω v x)⟫_ℝ :=
      congrArg₂ (fun a b => ⟪a, b⟫_ℝ) hx1 hx2
    _ = -(q x * divergenceOf (Lemma05CapHilbert.operatorGradientProjection Ω v x)) := by
      rw [frobeniusPairing_eq_frob_inner, frobeniusPairing_neg_smul_id]

private theorem mixedOp_zero_comp2 {Ω : Set Cartesian}
    {B_op0 : CapVelocity Ω →L[ℝ] Lp Tensor 2 (volume.restrict Ω)}
    (hB : ∀ w, (B_op0 w : Cartesian → Tensor) =ᵐ[volume.restrict Ω]
      (Lemma05CapHilbert.operatorGradientProjection Ω w : Cartesian → Tensor))
    (w : CapVelocity Ω) :
    (divergenceOfCLM.compLpL 2 (volume.restrict Ω)) (B_op0 w) =
      Lemma05CapHilbert.divergence Ω w := by
  refine Lp.ext ?_
  filter_upwards [divergenceOfCLM.coeFn_compLpL (B_op0 w), hB w,
    Lemma05CapHilbert.divergence_ae w] with x hx1 hx2 hx3
  rw [hx1, hx2, hx3]
  rfl

private theorem mixedOp_zero_rhs2 {Ω : Set Cartesian} (η : ℝ) {ρ : Cartesian → ℝ}
    (hρ_mem : MemLp (fun y => Real.sqrt (ρ y)) ⊤ (volume.restrict Ω))
    (w : CapVelocity Ω) (q : Lemma02ZeroTrace.ScalarLp Ω) :
    (Lemma05MixedInverse.mixedOperator
        (Lemma05ShiftedWeakForm.shiftedForm η hρ_mem)
        (Lemma05CapHilbert.divergence Ω) (w, q)).2 =
      Lemma05CapHilbert.divergence Ω w :=
  rfl

private theorem mixedOp_zero_eq {Ω : Set Cartesian} (η : ℝ) {ρ : Cartesian → ℝ}
    (hρ_mem : MemLp (fun y => Real.sqrt (ρ y)) ⊤ (volume.restrict Ω))
    (hρ_nonneg : ∀ y, 0 ≤ ρ y)
    {B_op0 : CapVelocity Ω →L[ℝ] Lp Tensor 2 (volume.restrict Ω)}
    {V_frob0 strain_J0 : CapVelocity Ω →L[ℝ]
      Lp Lemma01ZeroTraceGraph.FrobeniusGradient 2 (volume.restrict Ω)}
    {pres_J0 : Lemma02ZeroTrace.ScalarLp Ω →L[ℝ]
      Lp Lemma01ZeroTraceGraph.FrobeniusGradient 2 (volume.restrict Ω)}
    {shift_op : CapVelocity Ω →L[ℝ] Lp Cartesian 2 (volume.restrict Ω)}
    (hB : ∀ w, (B_op0 w : Cartesian → Tensor) =ᵐ[volume.restrict Ω]
      (Lemma05CapHilbert.operatorGradientProjection Ω w : Cartesian → Tensor))
    (hV : ∀ v, (V_frob0 v : Cartesian → Lemma01ZeroTraceGraph.FrobeniusGradient) =ᵐ[volume.restrict Ω]
      fun x => cartesianFrobenius (Lemma05CapHilbert.operatorGradientProjection Ω v x))
    (hStrain : ∀ w,
      (strain_J0 w : Cartesian → Lemma01ZeroTraceGraph.FrobeniusGradient) =ᵐ[volume.restrict Ω]
        fun x => (2 * η) • cartesianFrobenius
          (strain (Lemma05CapHilbert.operatorGradientProjection Ω w x)))
    (hPres : ∀ q,
      (pres_J0 q : Cartesian → Lemma01ZeroTraceGraph.FrobeniusGradient) =ᵐ[volume.restrict Ω]
        fun x => cartesianFrobenius (-q x • ContinuousLinearMap.id ℝ Cartesian))
    (hShift : ∀ w, (shift_op w : Cartesian → Cartesian) =ᵐ[volume.restrict Ω]
      fun x => Real.sqrt (ρ x) • Lemma05CapHilbert.velocityProjection Ω w x) :
    ((innerPairCLM_eval strain_J0 V_frob0 + innerPairCLM_eval shift_op shift_op).comp
        (ContinuousLinearMap.fst ℝ (CapVelocity Ω) (Lemma02ZeroTrace.ScalarLp Ω)) +
      (innerPairCLM_eval pres_J0 V_frob0).comp
        (ContinuousLinearMap.snd ℝ (CapVelocity Ω) (Lemma02ZeroTrace.ScalarLp Ω))).prod
      ((divergenceOfCLM.compLpL 2 (volume.restrict Ω)).comp
        (B_op0.comp (ContinuousLinearMap.fst ℝ (CapVelocity Ω) (Lemma02ZeroTrace.ScalarLp Ω)))) =
      Lemma05MixedInverse.mixedOperator
        (Lemma05ShiftedWeakForm.shiftedForm η hρ_mem)
        (Lemma05CapHilbert.divergence Ω) := by
  refine ContinuousLinearMap.ext fun ⟨w, q⟩ => Prod.ext (ContinuousLinearMap.ext fun v => ?_) ?_
  · refine (mixed_lhs_eval _ _ _ _ w v q).trans ?_
    have hSum : innerPairCLM_eval strain_J0 V_frob0 w v +
        innerPairCLM_eval shift_op shift_op w v +
        innerPairCLM_eval pres_J0 V_frob0 q v =
        2 * η * (∫ x in Ω, frobeniusPairing
            (strain (Lemma05CapHilbert.operatorGradientProjection Ω w x))
            (Lemma05CapHilbert.operatorGradientProjection Ω v x)) +
          (∫ x in Ω, ρ x * ⟪Lemma05CapHilbert.velocityProjection Ω w x,
            Lemma05CapHilbert.velocityProjection Ω v x⟫_ℝ) -
          ∫ x in Ω, q x * divergenceOf (Lemma05CapHilbert.operatorGradientProjection Ω v x) :=
      (congrArg₂ (· + ·)
        (congrArg₂ (· + ·)
          (mixedOp_zero_T1 η V_frob0 strain_J0 hV hStrain w v)
          (mixedOp_zero_T2 hρ_nonneg shift_op hShift w v))
        (mixedOp_zero_T3 V_frob0 pres_J0 hV hPres q v)).trans (sub_eq_add_neg _ _).symm
    exact hSum.trans (mixedOp_zero_rhs η hρ_mem hρ_nonneg w v q).symm
  · exact ((mixed_rhs2_eval _ B_op0 w q).trans (mixedOp_zero_comp2 hB w)).trans
      (mixedOp_zero_rhs2 η hρ_mem w q).symm

private theorem capWeak_toLinfty_cd {Ω : Set Cartesian} [CompactSpace (closure Ω)]
    {δ : ℝ} (hδ : 0 < δ) {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (G : Transverse × Cartesian → H)
    (hG : ContDiffOn ℝ ∞ G ((ball (0 : Transverse) δ) ×ˢ (univ : Set Cartesian))) :
    ContDiffAt ℝ ∞ (fun t => Lemma05CompactLinfty.continuousToLinfty Ω
      (curryCompact (closure Ω) (ball (0 : Transverse) δ) G hG.continuousOn t)) 0 := by
  let L : C(closure Ω, H) →L[ℝ] Lp H ⊤ (volume.restrict Ω) :=
    Lemma05CompactLinfty.continuousToLinfty (K := closure Ω) Ω
  exact L.contDiff.contDiffAt.comp (0 : Transverse)
    (contDiffAt_curryCompact (closure Ω) isOpen_ball G hG (mem_ball_self hδ))

private abbrev capOmega (S : CapWeakSetup) : Set Cartesian := shear S.a '' S.U_core

private theorem capWeak_toLinfty_ae {Ω : Set Cartesian} [CompactSpace (closure Ω)]
    {δ : ℝ} {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (G : Transverse × Cartesian → H)
    (hG : ContinuousOn G ((ball (0 : Transverse) δ) ×ˢ (univ : Set Cartesian)))
    {t : Transverse} (ht : t ∈ ball (0 : Transverse) δ) :
    (Lemma05CompactLinfty.continuousToLinfty Ω
      (curryCompact (closure Ω) (ball (0 : Transverse) δ) G hG t) : Cartesian → H) =ᵐ[volume.restrict Ω]
      fun y => G (t, y) := by
  filter_upwards [Lemma05CompactLinfty.continuousToLinfty_ae_of_subset
    (Q := Ω) subset_closure
    (curryCompact (closure Ω) (ball (0 : Transverse) δ) G hG t)] with y ⟨hyK, hyEq⟩
  rw [hyEq]
  change (curryCompact (closure Ω) (ball (0 : Transverse) δ) G hG t) ⟨y, hyK⟩ = G (t, y)
  dsimp only [curryCompact]
  rw [dite_eq_left ht]
  rfl

private structure CapWeakCutoffs (S : CapWeakSetup) where
  hΩ_open : IsOpen (capOmega S)
  hΩ_bnd : Bornology.IsBounded (capOmega S)
  hK_cpt : CompactSpace (closure (capOmega S))
  ζ : Cartesian → ℝ
  hζ_cd : ContDiff ℝ ∞ ζ
  hζ_one : ∀ z ∈ ball S.z₀ (S.R_cap / 16), ζ z = 1
  hζ_supp : tsupport ζ ⊆ ball S.z₀ (S.R_cap / 8)
  M_ζ : ℝ
  hM_ζ : ∀ z, ‖fderiv ℝ ζ z‖ ≤ M_ζ
  hM_ζ_pos : 0 < M_ζ
  δ_t : ℝ
  hδ_t : 0 < δ_t
  hδ_bound : ∀ t ∈ ball (0 : Transverse) δ_t, M_ζ * ‖t‖ < 1 / 2
  θ_flat : Cartesian → ℝ
  hθ_cd : ContDiff ℝ ∞ θ_flat
  hθ_one : ∀ z ∈ closedBall S.z₀ (S.R_cap / 6), θ_flat z = 1
  hθ_supp : tsupport θ_flat ⊆ ball S.z₀ (S.R_cap / 4)
  η_mid_flat : Cartesian → ℝ
  hη_cd : ContDiff ℝ ∞ η_mid_flat
  hη_one : ∀ z ∈ ball S.z₀ (S.R_cap / 4), η_mid_flat z = 1
  hη_supp : tsupport η_mid_flat ⊆ closedBall S.z₀ (2 * S.R_cap / 5)
  hθ_phys_cd : ContDiff ℝ ∞ (fun y => θ_flat (unshear S.a y))
  hθ_supp_phys : tsupport (fun y => θ_flat (unshear S.a y)) ⊆ shear S.a '' ball S.z₀ (S.R_cap / 4)
  η_mid : Cartesian → ℝ
  hη_phys_cd : ContDiff ℝ ∞ η_mid
  hNotEta : ∀ y, y ∉ shear S.a '' closedBall S.z₀ (2 * S.R_cap / 5) →
    η_mid y = 0 ∧ fderiv ℝ η_mid y = 0
  hEtaOnThetaSelf : ∀ y ∈ tsupport (fun y => θ_flat (unshear S.a y)), η_mid y = 1
  ρ : Cartesian → ℝ
  O_off : Set Cartesian
  hO_open : IsOpen O_off
  hO_ne : O_off.Nonempty
  hO_sub : O_off ⊆ capOmega S
  hρ_nonneg : ∀ y, 0 ≤ ρ y
  hρ_pos : ∀ y ∈ O_off, 0 < ρ y
  hρ_mem : MemLp (fun y => Real.sqrt (ρ y)) ⊤ (volume.restrict (capOmega S))
  hρ_disj : ∀ y, ρ y * θ_flat (unshear S.a y) = 0

private def CapWeakCutoffs.θ_phys {S : CapWeakSetup} (C : CapWeakCutoffs S) (y : Cartesian) : ℝ :=
  C.θ_flat (unshear S.a y)

private noncomputable def CapWeakCutoffs.build (S : CapWeakSetup) : CapWeakCutoffs S := by
  classical
  let Ω : Set Cartesian := capOmega S
  have hΩ_open : IsOpen Ω := (shearHomeomorph S.ha).isOpenMap _ S.hU_open
  have hΩ_bnd : Bornology.IsBounded Ω := by
    have hK : IsCompact (shear S.a '' closure S.U_core) :=
      S.hU_bnd.isCompact_closure.image (contDiff_shear S.ha).continuous
    exact hK.isBounded.subset (image_mono subset_closure)
  have hK_cpt : CompactSpace (closure Ω) := isCompact_iff_compactSpace.mp hΩ_bnd.isCompact_closure
  have hR : 0 < S.R_cap := S.hRcap
  let ζb : ContDiffBump S.z₀ := ⟨S.R_cap / 16, S.R_cap / 10, by linarith, by linarith⟩
  let θb : ContDiffBump S.z₀ := ⟨S.R_cap / 6, S.R_cap / 5, by linarith, by linarith⟩
  let ηb : ContDiffBump S.z₀ := ⟨S.R_cap / 3, 2 * S.R_cap / 5, by linarith, by linarith⟩
  let ζ : Cartesian → ℝ := ζb
  let θ_flat : Cartesian → ℝ := θb
  let η_mid_flat : Cartesian → ℝ := ηb
  have hζ_cd : ContDiff ℝ ∞ ζ := ζb.contDiff
  have hζ_supp_c : HasCompactSupport ζ := ζb.hasCompactSupport
  have hζ_one : ∀ z ∈ ball S.z₀ (S.R_cap / 16), ζ z = 1 := fun z hz =>
    ζb.one_of_mem_closedBall (ball_subset_closedBall hz)
  have hζ_supp : tsupport ζ ⊆ ball S.z₀ (S.R_cap / 8) := by
    rw [ζb.tsupport_eq]
    intro z hz
    change z ∈ closedBall S.z₀ (S.R_cap / 10) at hz
    exact mem_ball.mpr ((mem_closedBall.mp hz).trans_lt (by linarith))
  have hθ_cd : ContDiff ℝ ∞ θ_flat := θb.contDiff
  have hθ_one : ∀ z ∈ closedBall S.z₀ (S.R_cap / 6), θ_flat z = 1 := fun z hz =>
    θb.one_of_mem_closedBall hz
  have hθ_supp : tsupport θ_flat ⊆ ball S.z₀ (S.R_cap / 4) := by
    rw [θb.tsupport_eq]
    intro z hz
    change z ∈ closedBall S.z₀ (S.R_cap / 5) at hz
    exact mem_ball.mpr ((mem_closedBall.mp hz).trans_lt (by linarith))
  have hη_cd : ContDiff ℝ ∞ η_mid_flat := ηb.contDiff
  have hη_one : ∀ z ∈ ball S.z₀ (S.R_cap / 4), η_mid_flat z = 1 := fun z hz => by
    refine ηb.one_of_mem_closedBall ?_
    change z ∈ closedBall S.z₀ (S.R_cap / 3)
    exact mem_closedBall.mpr ((mem_ball.mp hz).le.trans (by linarith))
  have hη_supp : tsupport η_mid_flat ⊆ closedBall S.z₀ (2 * S.R_cap / 5) :=
    ηb.tsupport_eq.subset
  let θ_phys : Cartesian → ℝ := fun y => θ_flat (unshear S.a y)
  have hθ_phys_cd : ContDiff ℝ ∞ θ_phys := hθ_cd.comp (contDiff_unshear S.ha)
  have hθ_supp_phys : tsupport θ_phys ⊆ shear S.a '' ball S.z₀ (S.R_cap / 4) := by
    have hSub : support θ_phys ⊆ shear S.a '' tsupport θ_flat := by
      intro y hy
      refine ⟨unshear S.a y, subset_closure (Function.mem_support.mpr ?_), shear_unshear S.a y⟩
      simpa [θ_phys] using Function.mem_support.mp hy
    have hClosed : IsClosed (shear S.a '' tsupport θ_flat) :=
      (shearHomeomorph S.ha).isClosedMap _ isClosed_closure
    exact (closure_minimal hSub hClosed).trans (image_mono hθ_supp)
  let η_mid : Cartesian → ℝ := fun y => η_mid_flat (unshear S.a y)
  have hη_phys_cd : ContDiff ℝ ∞ η_mid := hη_cd.comp (contDiff_unshear S.ha)
  have hNotEta : ∀ y, y ∉ shear S.a '' closedBall S.z₀ (2 * S.R_cap / 5) →
      η_mid y = 0 ∧ fderiv ℝ η_mid y = 0 := by
    intro y hy
    have hyU : unshear S.a y ∉ closedBall S.z₀ (2 * S.R_cap / 5) := fun hm =>
      hy ⟨unshear S.a y, hm, shear_unshear S.a y⟩
    have hNotSup : unshear S.a y ∉ tsupport η_mid_flat := fun hm => hyU (hη_supp hm)
    have hEvFlat : η_mid_flat =ᶠ[𝓝 (unshear S.a y)] (fun _ => (0 : ℝ)) :=
      notMem_tsupport_iff_eventuallyEq.mp hNotSup
    have hEv : η_mid =ᶠ[𝓝 y] (fun _ => (0 : ℝ)) :=
      ((contDiff_unshear S.ha).continuous.continuousAt.eventually hEvFlat).mono fun x hx => hx
    exact ⟨hEv.eq_of_nhds, by rw [hEv.fderiv_eq]; exact fderiv_const_apply 0⟩
  have hEtaOnThetaSelf : ∀ y ∈ tsupport θ_phys, η_mid y = 1 := by
    intro y hy
    rcases hθ_supp_phys hy with ⟨z, hz, rfl⟩
    simpa only [η_mid, unshear_shear] using hη_one z hz
  have hBoundEx := exists_fderiv_bound_of_hasCompactSupport hζ_cd hζ_supp_c
  let M_ζ : ℝ := Classical.choose hBoundEx
  have hM_ζ_spec : 1 ≤ M_ζ ∧ ∀ z, ‖fderiv ℝ ζ z‖ ≤ M_ζ := Classical.choose_spec hBoundEx
  have hM_ζ : ∀ z, ‖fderiv ℝ ζ z‖ ≤ M_ζ := hM_ζ_spec.2
  have hM_ζ_pos : 0 < M_ζ := lt_of_lt_of_le zero_lt_one hM_ζ_spec.1
  let δ_t : ℝ := 1 / (4 * M_ζ)
  have hδ_t : 0 < δ_t := by positivity
  have hδ_bound : ∀ t ∈ ball (0 : Transverse) δ_t, M_ζ * ‖t‖ < 1 / 2 := by
    intro t ht
    have ht' : ‖t‖ < δ_t := by simpa [mem_ball, dist_zero_right] using ht
    calc
      M_ζ * ‖t‖ < M_ζ * δ_t := mul_lt_mul_of_pos_left ht' hM_ζ_pos
      _ = 1 / 4 := by dsimp [δ_t]; field_simp [hM_ζ_pos.ne']
      _ < 1 / 2 := by norm_num
  have hW_off_open : IsOpen (Ω \ closure (shear S.a '' ball S.z₀ (S.R_cap / 4))) :=
    hΩ_open.sdiff isClosed_closure
  let y_off : Cartesian := S.hU_off.some
  have hy_off : y_off ∈ Ω \ closure (shear S.a '' ball S.z₀ (S.R_cap / 4)) := S.hU_off.some_mem
  have hε_ex := Metric.isOpen_iff.mp hW_off_open y_off hy_off
  let ε_off : ℝ := Classical.choose hε_ex
  have hε_off_spec : 0 < ε_off ∧ ball y_off ε_off ⊆ Ω \ closure (shear S.a '' ball S.z₀ (S.R_cap / 4)) :=
    Classical.choose_spec hε_ex
  have hε_off_pos : 0 < ε_off := hε_off_spec.1
  have hε_off_sub : ball y_off ε_off ⊆ Ω \ closure (shear S.a '' ball S.z₀ (S.R_cap / 4)) :=
    hε_off_spec.2
  let r_off : ℝ := ε_off / 3
  have hr_off : 0 < r_off := by dsimp [r_off]; linarith
  let ρb : ContDiffBump y_off := ⟨r_off, 2 * r_off, hr_off, by dsimp [r_off]; linarith⟩
  let ρ : Cartesian → ℝ := ρb
  let O_off : Set Cartesian := ball y_off r_off
  have hO_open : IsOpen O_off := isOpen_ball
  have hO_ne : O_off.Nonempty := ⟨y_off, mem_ball_self hr_off⟩
  have hO_sub : O_off ⊆ Ω := (ball_subset_ball (by dsimp [r_off]; linarith)).trans
    (hε_off_sub.trans sdiff_subset)
  have hρ_nonneg : ∀ y, 0 ≤ ρ y := fun _ => ρb.nonneg
  have hρ_pos : ∀ y ∈ O_off, 0 < ρ y := fun y hy => by
    have h1 : ρ y = 1 := ρb.one_of_mem_closedBall (ball_subset_closedBall hy)
    linarith
  have hρ_mem : MemLp (fun y => Real.sqrt (ρ y)) ⊤ (volume.restrict Ω) := by
    have hCont : Continuous (fun y => Real.sqrt (ρ y)) :=
      Real.continuous_sqrt.comp ρb.continuous
    refine memLp_top_of_bound hCont.aestronglyMeasurable 1 (Eventually.of_forall fun y => ?_)
    have hSq : ‖Real.sqrt (ρ y)‖ = Real.sqrt (ρ y) :=
      Real.norm_of_nonneg (Real.sqrt_nonneg _)
    rw [hSq, Real.sqrt_le_one]
    exact ρb.le_one
  have hρ_disj : ∀ y, ρ y * θ_phys y = 0 := by
    intro y
    by_cases hy : y ∈ tsupport ρ
    · have hyB : y ∈ closedBall y_off (2 * r_off) := by rwa [← ρb.tsupport_eq]
      have hyW : y ∈ Ω \ closure (shear S.a '' ball S.z₀ (S.R_cap / 4)) :=
        hε_off_sub (mem_ball.mpr ((mem_closedBall.mp hyB).trans_lt (by dsimp [r_off]; linarith)))
      have hNotθ : y ∉ tsupport θ_phys := fun hm => hyW.2 (subset_closure (hθ_supp_phys hm))
      simp [image_eq_zero_of_notMem_tsupport hNotθ]
    · simp [image_eq_zero_of_notMem_tsupport hy]
  exact
    { hΩ_open := hΩ_open
      hΩ_bnd := hΩ_bnd
      hK_cpt := hK_cpt
      ζ := ζ
      hζ_cd := hζ_cd
      hζ_one := hζ_one
      hζ_supp := hζ_supp
      M_ζ := M_ζ
      hM_ζ := hM_ζ
      hM_ζ_pos := hM_ζ_pos
      δ_t := δ_t
      hδ_t := hδ_t
      hδ_bound := hδ_bound
      θ_flat := θ_flat
      hθ_cd := hθ_cd
      hθ_one := hθ_one
      hθ_supp := hθ_supp
      η_mid_flat := η_mid_flat
      hη_cd := hη_cd
      hη_one := hη_one
      hη_supp := hη_supp
      hθ_phys_cd := hθ_phys_cd
      hθ_supp_phys := hθ_supp_phys
      η_mid := η_mid
      hη_phys_cd := hη_phys_cd
      hNotEta := hNotEta
      hEtaOnThetaSelf := hEtaOnThetaSelf
      ρ := ρ
      O_off := O_off
      hO_open := hO_open
      hO_ne := hO_ne
      hO_sub := hO_sub
      hρ_nonneg := hρ_nonneg
      hρ_pos := hρ_pos
      hρ_mem := hρ_mem
      hρ_disj := hρ_disj }

private structure CapWeakOps (S : CapWeakSetup) where
  C : CapWeakCutoffs S
  hJ_cd : ContDiffOn ℝ ∞ (fun p : Transverse × Cartesian => physShiftDet S.a C.ζ p.1 p.2)
    ((ball (0 : Transverse) C.δ_t) ×ˢ (univ : Set Cartesian))
  hB_cd : ContDiffOn ℝ ∞ (fun p : Transverse × Cartesian => physShiftInvLin S.a C.ζ p.1 p.2)
    ((ball (0 : Transverse) C.δ_t) ×ˢ (univ : Set Cartesian))
  hf_tx_cd : ContDiffOn ℝ ∞
    (fun p : Transverse × Cartesian =>
      physShiftDet S.a C.ζ p.1 p.2 • (C.θ_phys p.2 • S.f_eff (physShift S.a C.ζ p.1 p.2)))
    ((ball (0 : Transverse) C.δ_t) ×ˢ (univ : Set Cartesian))
  hΦ_tx_cd : ContDiffOn ℝ ∞
    (fun p : Transverse × Cartesian =>
      physShiftDet S.a C.ζ p.1 p.2 •
        cartesianFrobenius.toContinuousLinearMap (C.θ_phys p.2 • S.Φ_eff (physShift S.a C.ζ p.1 p.2)))
    ((ball (0 : Transverse) C.δ_t) ×ˢ (univ : Set Cartesian))
  hd_tx_cd : ContDiffOn ℝ ∞
    (fun p : Transverse × Cartesian => C.θ_phys p.2 * S.d (physShift S.a C.ζ p.1 p.2))
    ((ball (0 : Transverse) C.δ_t) ×ˢ (univ : Set Cartesian))

private noncomputable def CapWeakOps.build (S : CapWeakSetup) : CapWeakOps S := by
  let C := CapWeakCutoffs.build S
  let U_tx : Set (Transverse × Cartesian) := (ball (0 : Transverse) C.δ_t) ×ˢ (univ : Set Cartesian)
  let F : Tensor →L[ℝ] Lemma01ZeroTraceGraph.FrobeniusGradient :=
    cartesianFrobenius.toContinuousLinearMap
  have hJ_cd : ContDiffOn ℝ ∞ (fun p : Transverse × Cartesian => physShiftDet S.a C.ζ p.1 p.2) U_tx :=
    (contDiff_physShiftDet S.ha C.hζ_cd).contDiffOn
  have hB_cd : ContDiffOn ℝ ∞
      (fun p : Transverse × Cartesian => physShiftInvLin S.a C.ζ p.1 p.2) U_tx := by
    refine contDiffOn_physShiftInvLin S.ha C.hζ_cd fun p hp => ?_
    exact (lt_trans (by norm_num) (flatShiftDet_bounds C.hM_ζ (C.hδ_bound p.1 hp.1) _).1).ne'
  have hf_tx_cd : ContDiffOn ℝ ∞
      (fun p : Transverse × Cartesian =>
        physShiftDet S.a C.ζ p.1 p.2 • (C.θ_phys p.2 • S.f_eff (physShift S.a C.ζ p.1 p.2))) U_tx :=
    hJ_cd.smul (contDiffOn_cutoff_comp_physShift S C.hζ_cd C.hζ_supp C.hM_ζ C.hδ_bound
      C.hθ_cd C.hθ_supp S.hf_cd)
  have hΦ_tx_cd : ContDiffOn ℝ ∞
      (fun p : Transverse × Cartesian =>
        physShiftDet S.a C.ζ p.1 p.2 • F (C.θ_phys p.2 • S.Φ_eff (physShift S.a C.ζ p.1 p.2))) U_tx :=
    hJ_cd.smul (F.contDiff.comp_contDiffOn
      (contDiffOn_cutoff_comp_physShift S C.hζ_cd C.hζ_supp C.hM_ζ C.hδ_bound
        C.hθ_cd C.hθ_supp S.hΦ_cd))
  have hd_tx_cd : ContDiffOn ℝ ∞
      (fun p : Transverse × Cartesian =>
        C.θ_phys p.2 * S.d (physShift S.a C.ζ p.1 p.2)) U_tx :=
    contDiffOn_cutoff_comp_physShift S C.hζ_cd C.hζ_supp C.hM_ζ C.hδ_bound
      C.hθ_cd C.hθ_supp S.hd_cd
  exact
    { C := C
      hJ_cd := hJ_cd
      hB_cd := hB_cd
      hf_tx_cd := hf_tx_cd
      hΦ_tx_cd := hΦ_tx_cd
      hd_tx_cd := hd_tx_cd }

namespace CapWeakOps

private noncomputable def J_top {S : CapWeakSetup} (O : CapWeakOps S) :
    Transverse → Lp ℝ ⊤ (volume.restrict (capOmega S)) :=
  letI := O.C.hK_cpt
  fun t => Lemma05CompactLinfty.continuousToLinfty (capOmega S)
    (curryCompact (closure (capOmega S)) (ball 0 O.C.δ_t) _ O.hJ_cd.continuousOn t)

private noncomputable def B_top {S : CapWeakSetup} (O : CapWeakOps S) :
    Transverse → Lp Tensor ⊤ (volume.restrict (capOmega S)) :=
  letI := O.C.hK_cpt
  fun t => Lemma05CompactLinfty.continuousToLinfty (capOmega S)
    (curryCompact (closure (capOmega S)) (ball 0 O.C.δ_t) _ O.hB_cd.continuousOn t)

private noncomputable def f_top {S : CapWeakSetup} (O : CapWeakOps S) :
    Transverse → Lp Cartesian ⊤ (volume.restrict (capOmega S)) :=
  letI := O.C.hK_cpt
  fun t => Lemma05CompactLinfty.continuousToLinfty (capOmega S)
    (curryCompact (closure (capOmega S)) (ball 0 O.C.δ_t) _ O.hf_tx_cd.continuousOn t)

private noncomputable def Φ_top {S : CapWeakSetup} (O : CapWeakOps S) :
    Transverse → Lp Lemma01ZeroTraceGraph.FrobeniusGradient ⊤ (volume.restrict (capOmega S)) :=
  letI := O.C.hK_cpt
  fun t => Lemma05CompactLinfty.continuousToLinfty (capOmega S)
    (curryCompact (closure (capOmega S)) (ball 0 O.C.δ_t) _ O.hΦ_tx_cd.continuousOn t)

private noncomputable def d_top {S : CapWeakSetup} (O : CapWeakOps S) :
    Transverse → Lp ℝ ⊤ (volume.restrict (capOmega S)) :=
  letI := O.C.hK_cpt
  fun t => Lemma05CompactLinfty.continuousToLinfty (capOmega S)
    (curryCompact (closure (capOmega S)) (ball 0 O.C.δ_t) _ O.hd_tx_cd.continuousOn t)

private theorem hJ_top_cd {S : CapWeakSetup} (O : CapWeakOps S) : ContDiffAt ℝ ∞ O.J_top 0 := by
  have := O.C.hK_cpt
  exact capWeak_toLinfty_cd O.C.hδ_t _ O.hJ_cd

private theorem hB_top_cd {S : CapWeakSetup} (O : CapWeakOps S) : ContDiffAt ℝ ∞ O.B_top 0 := by
  have := O.C.hK_cpt
  exact capWeak_toLinfty_cd O.C.hδ_t _ O.hB_cd

private theorem hf_top_cd {S : CapWeakSetup} (O : CapWeakOps S) : ContDiffAt ℝ ∞ O.f_top 0 := by
  have := O.C.hK_cpt
  exact capWeak_toLinfty_cd O.C.hδ_t _ O.hf_tx_cd

private theorem hΦ_top_cd {S : CapWeakSetup} (O : CapWeakOps S) : ContDiffAt ℝ ∞ O.Φ_top 0 := by
  have := O.C.hK_cpt
  exact capWeak_toLinfty_cd O.C.hδ_t _ O.hΦ_tx_cd

private theorem hd_top_cd {S : CapWeakSetup} (O : CapWeakOps S) : ContDiffAt ℝ ∞ O.d_top 0 := by
  have := O.C.hK_cpt
  exact capWeak_toLinfty_cd O.C.hδ_t _ O.hd_tx_cd

private noncomputable def B_op {S : CapWeakSetup} (O : CapWeakOps S) (t : Transverse) :
    CapVelocity (capOmega S) →L[ℝ] Lp Tensor 2 (volume.restrict (capOmega S)) :=
  (lpTopCompL2 (volume.restrict (capOmega S)) (O.B_top t)).comp
    (Lemma05CapHilbert.operatorGradientProjection (capOmega S))

private noncomputable def V_frob {S : CapWeakSetup} (O : CapWeakOps S) (t : Transverse) :
    CapVelocity (capOmega S) →L[ℝ]
      Lp Lemma01ZeroTraceGraph.FrobeniusGradient 2 (volume.restrict (capOmega S)) :=
  (cartesianFrobenius.toContinuousLinearMap.compLpL 2 (volume.restrict (capOmega S))).comp (O.B_op t)

private noncomputable def strain_J {S : CapWeakSetup} (O : CapWeakOps S) (t : Transverse) :
    CapVelocity (capOmega S) →L[ℝ]
      Lp Lemma01ZeroTraceGraph.FrobeniusGradient 2 (volume.restrict (capOmega S)) :=
  (lpTopSmulL2 (volume.restrict (capOmega S)) (O.J_top t)).comp
    (((2 * S.η) • ((cartesianFrobenius.toContinuousLinearMap.comp strainCLM).compLpL 2
      (volume.restrict (capOmega S)))).comp (O.B_op t))

private noncomputable def pres_J {S : CapWeakSetup} (O : CapWeakOps S) (t : Transverse) :
    Lemma02ZeroTrace.ScalarLp (capOmega S) →L[ℝ]
      Lp Lemma01ZeroTraceGraph.FrobeniusGradient 2 (volume.restrict (capOmega S)) :=
  (lpTopSmulL2 (volume.restrict (capOmega S)) (O.J_top t)).comp
    (((1 : ℝ →L[ℝ] ℝ).smulRight (-cartesianFrobenius.toContinuousLinearMap
      (ContinuousLinearMap.id ℝ Cartesian))).compLpL 2 (volume.restrict (capOmega S)))

private noncomputable def shift_op {S : CapWeakSetup} (O : CapWeakOps S) :
    CapVelocity (capOmega S) →L[ℝ] Lp Cartesian 2 (volume.restrict (capOmega S)) :=
  (lpTopSmulL2 (volume.restrict (capOmega S))
    (O.C.hρ_mem.toLp (fun y => Real.sqrt (O.C.ρ y)))).comp
    (Lemma05CapHilbert.velocityProjection (capOmega S))

private noncomputable def momOp {S : CapWeakSetup} (O : CapWeakOps S) (t : Transverse) :
    (CapVelocity (capOmega S) × Lemma02ZeroTrace.ScalarLp (capOmega S)) →L[ℝ]
      (CapVelocity (capOmega S) →L[ℝ] ℝ) :=
  ((innerPairCLM_eval (O.strain_J t) (O.V_frob t) +
      innerPairCLM_eval O.shift_op O.shift_op).comp
      (ContinuousLinearMap.fst ℝ (CapVelocity (capOmega S)) (Lemma02ZeroTrace.ScalarLp (capOmega S)))) +
    ((innerPairCLM_eval (O.pres_J t) (O.V_frob t)).comp
      (ContinuousLinearMap.snd ℝ (CapVelocity (capOmega S)) (Lemma02ZeroTrace.ScalarLp (capOmega S))))

private noncomputable def divOp {S : CapWeakSetup} (O : CapWeakOps S) (t : Transverse) :
    (CapVelocity (capOmega S) × Lemma02ZeroTrace.ScalarLp (capOmega S)) →L[ℝ]
      Lemma02ZeroTrace.ScalarLp (capOmega S) :=
  (divergenceOfCLM.compLpL 2 (volume.restrict (capOmega S))).comp
    ((O.B_op t).comp
      (ContinuousLinearMap.fst ℝ (CapVelocity (capOmega S)) (Lemma02ZeroTrace.ScalarLp (capOmega S))))

private noncomputable def mixedOp {S : CapWeakSetup} (O : CapWeakOps S) (t : Transverse) :
    (CapVelocity (capOmega S) × Lemma02ZeroTrace.ScalarLp (capOmega S)) →L[ℝ]
      ((CapVelocity (capOmega S) →L[ℝ] ℝ) × Lemma02ZeroTrace.ScalarLp (capOmega S)) :=
  (O.momOp t).prod (O.divOp t)

private theorem momOp_apply {S : CapWeakSetup} (O : CapWeakOps S) (t : Transverse)
    (w : CapVelocity (capOmega S)) (q : Lemma02ZeroTrace.ScalarLp (capOmega S)) :
    O.momOp t (w, q) =
      innerPairCLM_eval (O.strain_J t) (O.V_frob t) w +
        innerPairCLM_eval O.shift_op O.shift_op w +
        innerPairCLM_eval (O.pres_J t) (O.V_frob t) q :=
  rfl

private theorem mixedOp_eq_prod {S : CapWeakSetup} (O : CapWeakOps S) (t : Transverse) :
    O.mixedOp t = (O.momOp t).prod (O.divOp t) :=
  rfl

private theorem momOp_eq_sum {S : CapWeakSetup} (O : CapWeakOps S) (t : Transverse) :
    O.momOp t =
      ((innerPairCLM_eval (O.strain_J t) (O.V_frob t) +
          innerPairCLM_eval O.shift_op O.shift_op).comp
          (ContinuousLinearMap.fst ℝ (CapVelocity (capOmega S))
            (Lemma02ZeroTrace.ScalarLp (capOmega S)))) +
        ((innerPairCLM_eval (O.pres_J t) (O.V_frob t)).comp
          (ContinuousLinearMap.snd ℝ (CapVelocity (capOmega S))
            (Lemma02ZeroTrace.ScalarLp (capOmega S)))) :=
  rfl

private theorem divOp_eq {S : CapWeakSetup} (O : CapWeakOps S) (t : Transverse) :
    O.divOp t =
      (divergenceOfCLM.compLpL 2 (volume.restrict (capOmega S))).comp
        ((O.B_op t).comp
          (ContinuousLinearMap.fst ℝ (CapVelocity (capOmega S))
            (Lemma02ZeroTrace.ScalarLp (capOmega S)))) :=
  rfl

private theorem hV_frob_cd {S : CapWeakSetup} (O : CapWeakOps S) :
    ContDiffAt ℝ ∞ O.V_frob 0 :=
  contDiffAt_V_frob _ _ O.hB_top_cd

private theorem hstrain_J_cd {S : CapWeakSetup} (O : CapWeakOps S) :
    ContDiffAt ℝ ∞ O.strain_J 0 :=
  contDiffAt_strain_J (2 * S.η) _ _ O.hJ_top_cd O.hB_top_cd

private theorem hpres_J_cd {S : CapWeakSetup} (O : CapWeakOps S) :
    ContDiffAt ℝ ∞ O.pres_J 0 :=
  contDiffAt_pres_J _ O.hJ_top_cd

private theorem mixedOp_zero {S : CapWeakSetup} (O : CapWeakOps S) :
    O.mixedOp 0 = Lemma05MixedInverse.mixedOperator
      (Lemma05ShiftedWeakForm.shiftedForm S.η O.C.hρ_mem)
      (Lemma05CapHilbert.divergence (capOmega S)) := by
  let μ := volume.restrict (capOmega S)
  have := O.C.hK_cpt
  let gProj := Lemma05CapHilbert.operatorGradientProjection (capOmega S)
  let vProj := Lemma05CapHilbert.velocityProjection (capOmega S)
  let F := cartesianFrobenius.toContinuousLinearMap
  have hJ0 : (O.J_top 0 : Cartesian → ℝ) =ᵐ[μ] fun _ => 1 := by
    filter_upwards [capWeak_toLinfty_ae _ O.hJ_cd.continuousOn (mem_ball_self O.C.hδ_t)] with x hx
    exact hx.trans (physShiftDet_zero S.a O.C.ζ x)
  have hB0 : (O.B_top 0 : Cartesian → Tensor) =ᵐ[μ]
      fun _ => ContinuousLinearMap.id ℝ Cartesian := by
    filter_upwards [capWeak_toLinfty_ae _ O.hB_cd.continuousOn (mem_ball_self O.C.hδ_t)] with x hx
    exact hx.trans (physShiftInvLin_zero S.ha O.C.ζ x)
  have hB_ae : ∀ w, (O.B_op 0 w : Cartesian → Tensor) =ᵐ[μ] (gProj w : Cartesian → Tensor) :=
    fun w => by
      filter_upwards [lpTopCompL2_ae μ (O.B_top 0) (gProj w), hB0] with x hx1 hx2
      exact hx1.trans ((congrArg (gProj w x).comp hx2).trans (ContinuousLinearMap.comp_id _))
  have hV_ae : ∀ v, (O.V_frob 0 v : Cartesian → Lemma01ZeroTraceGraph.FrobeniusGradient) =ᵐ[μ]
      fun x => F (gProj v x) := fun v => by
    filter_upwards [F.coeFn_compLpL (O.B_op 0 v), hB_ae v] with x hx1 hx2
    dsimp only [CapWeakOps.V_frob]
    exact hx1.trans (congrArg F hx2)
  have hStrain_ae : ∀ w,
      (O.strain_J 0 w : Cartesian → Lemma01ZeroTraceGraph.FrobeniusGradient) =ᵐ[μ]
        fun x => (2 * S.η) • F (strain (gProj w x)) := fun w => by
    let strainFrobLp := (F.comp strainCLM).compLpL 2 μ
    filter_upwards [lpTopSmulL2_ae μ (O.J_top 0) (((2 * S.η) • strainFrobLp) (O.B_op 0 w)),
      hJ0, Lp.coeFn_smul (2 * S.η) (strainFrobLp (O.B_op 0 w)),
      (F.comp strainCLM).coeFn_compLpL (O.B_op 0 w), hB_ae w] with x h1 h2 h3 h4 h5
    change ((lpTopSmulL2 μ (O.J_top 0)) (((2 * S.η) • strainFrobLp) (O.B_op 0 w))) x = _
    rw [h1, h2, one_smul]
    change ((2 * S.η) • strainFrobLp (O.B_op 0 w)) x = _
    rw [h3, Pi.smul_apply, h4, ContinuousLinearMap.comp_apply, h5]
    rfl
  have hPres_ae : ∀ q,
      (O.pres_J 0 q : Cartesian → Lemma01ZeroTraceGraph.FrobeniusGradient) =ᵐ[μ]
        fun x => F (-q x • ContinuousLinearMap.id ℝ Cartesian) := fun q => by
    let presFrobLp := ((1 : ℝ →L[ℝ] ℝ).smulRight (-F (ContinuousLinearMap.id ℝ Cartesian))).compLpL 2 μ
    filter_upwards [lpTopSmulL2_ae μ (O.J_top 0) (presFrobLp q), hJ0,
      ((1 : ℝ →L[ℝ] ℝ).smulRight (-F (ContinuousLinearMap.id ℝ Cartesian))).coeFn_compLpL q]
      with x h1 h2 h3
    dsimp only [CapWeakOps.pres_J]
    rw [ContinuousLinearMap.comp_apply, h1, h2, one_smul, h3]
    simp [F, map_smul, neg_smul]
  have hShift_ae : ∀ w, (O.shift_op w : Cartesian → Cartesian) =ᵐ[μ]
      fun x => Real.sqrt (O.C.ρ x) • vProj w x := fun w => by
    filter_upwards [lpTopSmulL2_ae μ (O.C.hρ_mem.toLp (fun y => Real.sqrt (O.C.ρ y))) (vProj w),
      O.C.hρ_mem.coeFn_toLp] with x h1 h2
    dsimp only [CapWeakOps.shift_op]
    exact h1.trans (congrArg (· • vProj w x) h2)
  exact mixedOp_zero_eq S.η O.C.hρ_mem O.C.hρ_nonneg hB_ae hV_ae hStrain_ae hPres_ae hShift_ae

private theorem invZero {S : CapWeakSetup} (O : CapWeakOps S) :
    (O.mixedOp 0).IsInvertible := by
  rw [O.mixedOp_zero]
  exact Lemma05CapMixedSolve.isInvertible_shearedCap_mixedOperator S.ha S.hU_open S.hU_bnd
    S.hU_ne S.hU_conv O.C.hO_open O.C.hO_ne O.C.hO_sub O.C.hρ_mem O.C.hρ_nonneg O.C.hρ_pos S.hη

end CapWeakOps

private structure CapWeakRhs (S : CapWeakSetup) where
  O : CapWeakOps S
  hΦ_loc_cd : ContDiff ℝ ∞ (fun y => O.C.η_mid y • S.Φ_eff y)
  hS_loc_frob_lp : MemLp
    (fun y => cartesianFrobenius (stress S.η (S.p y) (S.G y) + O.C.η_mid y • S.Φ_eff y))
    2 (volume.restrict (capOmega S))
  dθ_top : Fin 3 → Lp ℝ ⊤ (volume.restrict (capOmega S))
  hdθ_ae : ∀ j, (dθ_top j : Cartesian → ℝ) =ᵐ[volume.restrict (capOmega S)]
    fun y => fderiv ℝ O.C.θ_phys y (EuclideanSpace.single j 1)
  div_err_mem : MemLp (fun y => divergenceOf ((fderiv ℝ O.C.θ_phys y).smulRight (S.u y)))
    2 (volume.restrict (capOmega S))
  hG₁_lp : MemLp (cutoffDerivative O.C.θ_phys S.u S.G) 2 (volume.restrict (capOmega S))
  hp₁_lp : MemLp (fun y => O.C.θ_phys y * S.p y) 2 (volume.restrict (capOmega S))
  sol_vel : Transverse → CapVelocity (capOmega S)
  sol_pres : Transverse → Lemma02ZeroTrace.ScalarLp (capOmega S)
  hSol_vel_ae : ∀ t, t ∈ ball (0 : Transverse) O.C.δ_t →
    (Lemma05CapHilbert.velocityProjection (capOmega S) (sol_vel t) : Cartesian → Cartesian) =ᵐ[
        volume.restrict (capOmega S)]
      fun x => O.C.θ_phys (physShift S.a O.C.ζ t x) • S.u (physShift S.a O.C.ζ t x)
  hSol_grad_ae : ∀ t, t ∈ ball (0 : Transverse) O.C.δ_t →
    (Lemma05CapHilbert.operatorGradientProjection (capOmega S) (sol_vel t) : Cartesian → Tensor) =ᵐ[
        volume.restrict (capOmega S)]
      fun x => (cutoffDerivative O.C.θ_phys S.u S.G (physShift S.a O.C.ζ t x)).comp
        (physShiftDeriv (a := S.a) O.C.ζ t x)
  hSol_pres_ae : ∀ t, t ∈ ball (0 : Transverse) O.C.δ_t →
    (sol_pres t : Cartesian → ℝ) =ᵐ[volume.restrict (capOmega S)]
      fun x => O.C.θ_phys (physShift S.a O.C.ζ t x) * S.p (physShift S.a O.C.ζ t x)

namespace CapWeakRhs

private noncomputable def L_c1 {S : CapWeakSetup} (R : CapWeakRhs S) :
    CapVelocity (capOmega S) →L[ℝ]
      Lp Lemma01ZeroTraceGraph.FrobeniusGradient 2 (volume.restrict (capOmega S)) :=
  let μ := volume.restrict (capOmega S)
  ∑ k : Fin 3 × Fin 3,
    ((((1 : ℝ →L[ℝ] ℝ).smulRight (EuclideanSpace.single k 1)).compLpL 2 μ).comp
      ((lpTopSmulL2 μ (R.dθ_top k.2)).comp
        (((EuclideanSpace.proj k.1 : Cartesian →L[ℝ] ℝ).compLpL 2 μ).comp
          (Lemma05CapHilbert.velocityProjection (capOmega S)))))

private noncomputable def rhsConst₁ {S : CapWeakSetup} (R : CapWeakRhs S) :
    CapVelocity (capOmega S) →L[ℝ] ℝ :=
  innerVecCLM (R.hS_loc_frob_lp.toLp _) R.L_c1

private noncomputable def S_c2_lp {S : CapWeakSetup} (R : CapWeakRhs S) :
    Lp Lemma01ZeroTraceGraph.FrobeniusGradient 2 (volume.restrict (capOmega S)) :=
  (((2 * S.η) • (cartesianFrobenius.toContinuousLinearMap.comp strainCLM)).comp_memLp'
    (memLp_of_frob (memLp_smulRight_frob R.O.C.hΩ_open R.O.C.hΩ_bnd R.O.C.hθ_phys_cd
      S.hu_lp))).toLp _

private noncomputable def rhsConst₂ {S : CapWeakSetup} (R : CapWeakRhs S) :
    CapVelocity (capOmega S) →L[ℝ] ℝ :=
  innerVecCLM R.S_c2_lp (Lemma05CapHilbert.gradientProjection (capOmega S))

private noncomputable def rhsMom {S : CapWeakSetup} (R : CapWeakRhs S) (t : Transverse) :
    CapVelocity (capOmega S) →L[ℝ] ℝ :=
  innerVecCLM (lpTopToL2 R.O.C.hΩ_bnd (R.O.f_top t))
      (Lemma05CapHilbert.velocityProjection (capOmega S)) -
    innerVecCLM (lpTopToL2 R.O.C.hΩ_bnd (R.O.Φ_top t)) (R.O.V_frob t) -
    R.rhsConst₁ + R.rhsConst₂

private noncomputable def rhsDiv {S : CapWeakSetup} (R : CapWeakRhs S) (t : Transverse) :
    Lemma02ZeroTrace.ScalarLp (capOmega S) :=
  lpTopToL2 R.O.C.hΩ_bnd (R.O.d_top t) + R.div_err_mem.toLp _

private theorem rhsMom_eq {S : CapWeakSetup} (R : CapWeakRhs S) (t : Transverse) :
    R.rhsMom t =
      innerVecCLM (lpTopToL2 R.O.C.hΩ_bnd (R.O.f_top t))
          (Lemma05CapHilbert.velocityProjection (capOmega S)) -
        innerVecCLM (lpTopToL2 R.O.C.hΩ_bnd (R.O.Φ_top t)) (R.O.V_frob t) -
        R.rhsConst₁ + R.rhsConst₂ :=
  rfl

private theorem rhsDiv_eq {S : CapWeakSetup} (R : CapWeakRhs S) (t : Transverse) :
    R.rhsDiv t = lpTopToL2 R.O.C.hΩ_bnd (R.O.d_top t) + R.div_err_mem.toLp _ :=
  rfl

private noncomputable def build (S : CapWeakSetup) : CapWeakRhs S := by
  classical
  let O := CapWeakOps.build S
  let C := O.C
  let Ω := capOmega S
  let μ := volume.restrict Ω
  let F := cartesianFrobenius.toContinuousLinearMap
  have hΦ_loc_cd : ContDiff ℝ ∞ (fun y => C.η_mid y • S.Φ_eff y) := by
    let W : Set Cartesian := shear S.a '' ball S.z₀ (S.R_cap / 2)
    let K : Set Cartesian := shear S.a '' closedBall S.z₀ (2 * S.R_cap / 5)
    have hW_open : IsOpen W := (shearHomeomorph S.ha).isOpenMap _ isOpen_ball
    have hK_closed : IsClosed K := (shearHomeomorph S.ha).isClosedMap _ isClosed_closedBall
    have hKW : K ⊆ W := image_mono fun z (hz : z ∈ closedBall S.z₀ (2 * S.R_cap / 5)) =>
      mem_ball.mpr ((mem_closedBall.mp hz).trans_lt (by linarith [S.hRcap]))
    rw [← contDiffOn_univ]
    intro y _
    by_cases hyW : y ∈ W
    · exact ((C.hη_phys_cd.contDiffOn.smul S.hΦ_cd).contDiffAt (hW_open.mem_nhds hyW)).contDiffWithinAt
    · have hyKc : y ∈ Kᶜ := fun hm => hyW (hKW hm)
      have hEv : (fun x => C.η_mid x • S.Φ_eff x) =ᶠ[𝓝 y] fun _ => 0 := by
        filter_upwards [hK_closed.isOpen_compl.mem_nhds hyKc] with x hx
        rw [(C.hNotEta x hx).1]
        exact zero_smul ℝ (S.Φ_eff x)
      exact (contDiffAt_const.congr_of_eventuallyEq hEv).contDiffWithinAt
  let Φ_loc : Cartesian → Tensor := fun y => C.η_mid y • S.Φ_eff y
  have hS_loc_frob_lp : MemLp (fun y => F (stress S.η (S.p y) (S.G y) + Φ_loc y)) 2 μ := by
    have hΦ_loc_frob : MemLp (fun y => F (Φ_loc y)) 2 μ :=
      memLp_of_contDiff_bounded C.hΩ_open C.hΩ_bnd (F.contDiff.comp hΦ_loc_cd)
    have hStress_frob : MemLp (fun y => F (stress S.η (S.p y) (S.G y))) 2 μ :=
      memLp_frob_stress S.hp_lp S.hG_lp
    have hEq : (fun y => F (stress S.η (S.p y) (S.G y) + Φ_loc y)) =
        (fun y => F (stress S.η (S.p y) (S.G y))) + fun y => F (Φ_loc y) := by
      funext y; simp [map_add]
    rw [hEq]
    exact MemLp.add hStress_frob hΦ_loc_frob
  letI := C.hK_cpt
  let dθ_top (j : Fin 3) : Lp ℝ ⊤ μ := Lemma05CompactLinfty.continuousToLinfty Ω
    ⟨fun y : closure Ω => fderiv ℝ C.θ_phys y.1 (EuclideanSpace.single j 1),
      ((C.hθ_phys_cd.continuous_fderiv (by simp)).clm_apply continuous_const).continuousOn.domRestrict⟩
  have hdθ_ae : ∀ j, (dθ_top j : Cartesian → ℝ) =ᵐ[μ]
      fun y => fderiv ℝ C.θ_phys y (EuclideanSpace.single j 1) := by
    intro j
    let fDθ : C(closure Ω, ℝ) :=
      ⟨fun y : closure Ω => fderiv ℝ C.θ_phys y.1 (EuclideanSpace.single j 1),
        ((C.hθ_phys_cd.continuous_fderiv (by simp)).clm_apply continuous_const).continuousOn.domRestrict⟩
    filter_upwards [Lemma05CompactLinfty.continuousToLinfty_ae_of_subset
      (Q := Ω) subset_closure fDθ] with y ⟨_, hyEq⟩
    exact hyEq
  let div_err_mem : MemLp (fun y => divergenceOf ((fderiv ℝ C.θ_phys y).smulRight (S.u y))) 2 μ :=
    divergenceOfCLM.comp_memLp' (memLp_of_frob (memLp_smulRight_frob C.hΩ_open C.hΩ_bnd C.hθ_phys_cd S.hu_lp))
  let u₁ : Cartesian → Cartesian := fun y => C.θ_phys y • S.u y
  let G₁ : Cartesian → Tensor := cutoffDerivative C.θ_phys S.u S.G
  let p₁ : Cartesian → ℝ := fun y => C.θ_phys y * S.p y
  have hu₁_lp : MemLp u₁ 2 μ := by
    obtain ⟨M, hM⟩ := C.hΩ_bnd.isCompact_closure.bddAbove_image
      C.hθ_phys_cd.continuous.continuousOn.norm
    refine MemLp.mono' (MemLp.const_smul S.hu_lp.norm (max M 0))
      (C.hθ_phys_cd.continuous.aestronglyMeasurable.smul S.hu_lp.aestronglyMeasurable) ?_
    refine (ae_restrict_mem C.hΩ_open.measurableSet).mono fun y hy => ?_
    rw [norm_smul, Pi.smul_apply, smul_eq_mul]
    exact mul_le_mul_of_nonneg_right ((hM ⟨y, subset_closure hy, rfl⟩).trans (le_max_left _ _))
      (norm_nonneg _)
  have hG₁_lp : MemLp G₁ 2 μ := memLp_cutoffDerivative C.hΩ_open C.hΩ_bnd C.hθ_phys_cd S.hu_lp S.hG_lp
  have hp₁_lp : MemLp p₁ 2 μ := by
    obtain ⟨M, hM⟩ := C.hΩ_bnd.isCompact_closure.bddAbove_image
      C.hθ_phys_cd.continuous.continuousOn.norm
    refine MemLp.mono' (MemLp.const_smul S.hp_lp.norm (max M 0))
      (C.hθ_phys_cd.continuous.aestronglyMeasurable.mul S.hp_lp.aestronglyMeasurable) ?_
    refine (ae_restrict_mem C.hΩ_open.measurableSet).mono fun y hy => ?_
    rw [Real.norm_eq_abs, abs_mul, Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right ((hM ⟨y, subset_closure hy, rfl⟩).trans (le_max_left _ _))
      (abs_nonneg _)
  have hWeak₁ : WeakDerivative volume Ω u₁ G₁ :=
    Lemma03WeakCutoff.weakDerivative_smul C.hθ_phys_cd S.hWeak S.hu_lp S.hG_lp
  have hNotTheta : ∀ y, y ∉ shear S.a '' closedBall S.z₀ (2 * S.R_cap / 5) →
      C.θ_phys y = 0 ∧ fderiv ℝ C.θ_phys y = 0 := by
    intro y hy
    have hySub : y ∉ tsupport C.θ_phys := fun hm =>
      hy (by
        rcases C.hθ_supp_phys hm with ⟨z, hz, rfl⟩
        exact ⟨z, mem_closedBall.mpr ((mem_ball.mp hz).le.trans (by linarith [S.hRcap])), rfl⟩)
    have hEv : C.θ_phys =ᶠ[𝓝 y] (fun _ => (0 : ℝ)) := notMem_tsupport_iff_eventuallyEq.mp hySub
    exact ⟨hEv.eq_of_nhds, by rw [hEv.fderiv_eq]; exact fderiv_const_apply 0⟩
  have hu₁0 : ∀ y ∈ Ω, y ∉ shear S.a '' closedBall S.z₀ (2 * S.R_cap / 5) → u₁ y = 0 :=
    fun y _ hy => by simp [u₁, (hNotTheta y hy).1]
  have hG₁0 : ∀ y ∈ Ω, y ∉ shear S.a '' closedBall S.z₀ (2 * S.R_cap / 5) → G₁ y = 0 :=
    fun y _ hy => by simp [G₁, cutoffDerivative, (hNotTheta y hy).1, (hNotTheta y hy).2]
  have hu_t (t : Transverse) (ht : t ∈ ball (0 : Transverse) C.δ_t) :
      MemLp (fun x => u₁ (physShift S.a C.ζ t x)) 2 μ :=
    memLp_comp_physShift S.ha C.hζ_cd C.hM_ζ (C.hδ_bound t ht) S.hU_open.measurableSet
      (flatShift_image_U_core S C.hζ_cd C.hζ_supp C.hM_ζ (C.hδ_bound t ht)) hu₁_lp
  have hG_t (t : Transverse) (ht : t ∈ ball (0 : Transverse) C.δ_t) :
      MemLp (fun x => (G₁ (physShift S.a C.ζ t x)).comp (physShiftDeriv (a := S.a) C.ζ t x)) 2 μ :=
    memLp_tensor_comp_bounded C.hΩ_bnd
      (memLp_comp_physShift S.ha C.hζ_cd C.hM_ζ (C.hδ_bound t ht) S.hU_open.measurableSet
        (flatShift_image_U_core S C.hζ_cd C.hζ_supp C.hM_ζ (C.hδ_bound t ht)) hG₁_lp)
      (continuous_physShiftDeriv S.ha C.hζ_cd t).continuousOn
  have hp_t (t : Transverse) (ht : t ∈ ball (0 : Transverse) C.δ_t) :
      MemLp (fun x => p₁ (physShift S.a C.ζ t x)) 2 μ :=
    memLp_comp_physShift S.ha C.hζ_cd C.hM_ζ (C.hδ_bound t ht) S.hU_open.measurableSet
      (flatShift_image_U_core S C.hζ_cd C.hζ_supp C.hM_ζ (C.hδ_bound t ht)) hp₁_lp
  have hWeak_t (t : Transverse) (ht : t ∈ ball (0 : Transverse) C.δ_t) :
      WeakDerivative volume Ω (fun x => u₁ (physShift S.a C.ζ t x))
        (fun x => (G₁ (physShift S.a C.ζ t x)).comp (physShiftDeriv (a := S.a) C.ζ t x)) :=
    weakDerivative_comp_physShift S C.hζ_cd C.hζ_supp C.hM_ζ (C.hδ_bound t ht) hu₁_lp hG₁_lp
      hWeak₁ hu₁0 hG₁0
  let sol_vel : Transverse → CapVelocity Ω := fun t =>
    if ht : t ∈ ball (0 : Transverse) C.δ_t then capVelocityOfWeak (hu_t t ht) (hG_t t ht) (hWeak_t t ht)
    else 0
  let sol_pres : Transverse → Lemma02ZeroTrace.ScalarLp Ω := fun t =>
    if ht : t ∈ ball (0 : Transverse) C.δ_t then (hp_t t ht).toLp (fun x => p₁ (physShift S.a C.ζ t x))
    else 0
  have hSol_vel_ae : ∀ t (ht : t ∈ ball (0 : Transverse) C.δ_t),
      (Lemma05CapHilbert.velocityProjection Ω (sol_vel t) : Cartesian → Cartesian) =ᵐ[μ]
        fun x => C.θ_phys (physShift S.a C.ζ t x) • S.u (physShift S.a C.ζ t x) := by
    intro t ht
    simp only [sol_vel, dite_eq_left ht]
    exact velocityProjection_capVelocityOfWeak (hu_t t ht) (hG_t t ht) (hWeak_t t ht)
  have hSol_grad_ae : ∀ t (ht : t ∈ ball (0 : Transverse) C.δ_t),
      (Lemma05CapHilbert.operatorGradientProjection Ω (sol_vel t) : Cartesian → Tensor) =ᵐ[μ]
        fun x => (G₁ (physShift S.a C.ζ t x)).comp (physShiftDeriv (a := S.a) C.ζ t x) := by
    intro t ht
    simp only [sol_vel, dite_eq_left ht]
    exact operatorGradientProjection_capVelocityOfWeak (hu_t t ht) (hG_t t ht) (hWeak_t t ht)
  have hSol_pres_ae : ∀ t (ht : t ∈ ball (0 : Transverse) C.δ_t),
      (sol_pres t : Cartesian → ℝ) =ᵐ[μ]
        fun x => C.θ_phys (physShift S.a C.ζ t x) * S.p (physShift S.a C.ζ t x) := by
    intro t ht
    simp only [sol_pres, dite_eq_left ht]
    exact (hp_t t ht).coeFn_toLp
  exact
    { O := O
      hΦ_loc_cd := hΦ_loc_cd
      hS_loc_frob_lp := hS_loc_frob_lp
      dθ_top := dθ_top
      hdθ_ae := hdθ_ae
      div_err_mem := div_err_mem
      hG₁_lp := hG₁_lp
      hp₁_lp := hp₁_lp
      sol_vel := sol_vel
      sol_pres := sol_pres
      hSol_vel_ae := hSol_vel_ae
      hSol_grad_ae := hSol_grad_ae
      hSol_pres_ae := hSol_pres_ae }

private theorem capWeak_L_c1_ae {S : CapWeakSetup} (R : CapWeakRhs S)
    (v : CapVelocity (capOmega S)) :
    (R.L_c1 v : Cartesian → Lemma01ZeroTraceGraph.FrobeniusGradient) =ᵐ[
        volume.restrict (capOmega S)]
      fun y => cartesianFrobenius.toContinuousLinearMap
        ((fderiv ℝ R.O.C.θ_phys y).smulRight
          (Lemma05CapHilbert.velocityProjection (capOmega S) v y)) := by
  let μ := volume.restrict (capOmega S)
  let F := cartesianFrobenius.toContinuousLinearMap
  let vProj := Lemma05CapHilbert.velocityProjection (capOmega S)
  have hSumAE : ∀ (s : Finset (Fin 3 × Fin 3))
      (g : Fin 3 × Fin 3 → Lp Lemma01ZeroTraceGraph.FrobeniusGradient 2 μ),
      ((∑ k ∈ s, g k : Lp Lemma01ZeroTraceGraph.FrobeniusGradient 2 μ) :
        Cartesian → Lemma01ZeroTraceGraph.FrobeniusGradient) =ᵐ[μ]
        fun y => ∑ k ∈ s, (g k : Cartesian → Lemma01ZeroTraceGraph.FrobeniusGradient) y := by
    intro s g
    induction s using Finset.induction_on with
    | empty =>
      rw [Finset.sum_empty]
      exact (Lp.coeFn_zero Lemma01ZeroTraceGraph.FrobeniusGradient 2 μ).mono fun y hy => by
        simpa only [Finset.sum_empty, Pi.zero_apply] using hy
    | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      filter_upwards [Lp.coeFn_add (g a) (∑ k ∈ s, g k), ih] with y hAdd hRest
      simp only [Finset.sum_insert ha]
      rw [hAdd, Pi.add_apply, hRest]
  let term : Fin 3 × Fin 3 → Lp Lemma01ZeroTraceGraph.FrobeniusGradient 2 μ := fun k =>
    ((1 : ℝ →L[ℝ] ℝ).smulRight (EuclideanSpace.single k 1)).compLpL 2 μ
      (lpTopSmulL2 μ (R.dθ_top k.2)
        (((EuclideanSpace.proj k.1 : Cartesian →L[ℝ] ℝ).compLpL 2 μ) (vProj v)))
  have hTermAE (k : Fin 3 × Fin 3) :
      (term k : Cartesian → Lemma01ZeroTraceGraph.FrobeniusGradient) =ᵐ[μ]
        fun y => (fderiv ℝ R.O.C.θ_phys y (EuclideanSpace.single k.2 1) * vProj v y k.1) •
          EuclideanSpace.single k 1 := by
    let projK : Cartesian →L[ℝ] ℝ := EuclideanSpace.proj k.1
    let spanK : ℝ →L[ℝ] Lemma01ZeroTraceGraph.FrobeniusGradient :=
      (1 : ℝ →L[ℝ] ℝ).smulRight (EuclideanSpace.single k 1)
    filter_upwards [spanK.coeFn_compLpL
        (lpTopSmulL2 μ (R.dθ_top k.2) (projK.compLpL 2 μ (vProj v))),
      lpTopSmulL2_ae μ (R.dθ_top k.2) (projK.compLpL 2 μ (vProj v)),
      R.hdθ_ae k.2, projK.coeFn_compLpL (vProj v)] with y h1 h2 h3 h4
    have hT : term k = spanK.compLpL 2 μ
        (lpTopSmulL2 μ (R.dθ_top k.2) (projK.compLpL 2 μ (vProj v))) := rfl
    rw [hT, h1, h2, h3, h4]
    simp [spanK, projK, smul_eq_mul]
  have hAll : ∀ᵐ y ∂μ, ∀ k : Fin 3 × Fin 3, (term k) y =
      (fderiv ℝ R.O.C.θ_phys y (EuclideanSpace.single k.2 1) * vProj v y k.1) •
        EuclideanSpace.single k 1 :=
    ae_all_iff.mpr hTermAE
  have hLC1_eq : R.L_c1 v = ∑ k : Fin 3 × Fin 3, term k := by
    dsimp only [CapWeakRhs.L_c1]
    rw [FunLike.coe_sum, Finset.sum_apply]
    exact Finset.sum_congr rfl fun k _ => rfl
  have hSumEq : (R.L_c1 v : Cartesian → Lemma01ZeroTraceGraph.FrobeniusGradient) =ᵐ[μ]
      fun y => ∑ k : Fin 3 × Fin 3, (term k : Cartesian → Lemma01ZeroTraceGraph.FrobeniusGradient) y :=
    hLC1_eq ▸ hSumAE Finset.univ term
  filter_upwards [hSumEq, hAll] with y hS hK
  rw [hS]
  ext ⟨i, j⟩
  have hOfSum (s : Finset (Fin 3 × Fin 3))
      (g : Fin 3 × Fin 3 → Lemma01ZeroTraceGraph.FrobeniusGradient) :
      (∑ k ∈ s, g k).ofLp (i, j) = ∑ k ∈ s, (g k).ofLp (i, j) := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => simp [ha, ih]
  rw [hOfSum]
  rw [Finset.sum_congr rfl fun k _ => congrArg (fun z => z.ofLp (i, j)) (hK k)]
  have hCollapse :
      ∑ k : Fin 3 × Fin 3,
        ((fderiv ℝ R.O.C.θ_phys y (EuclideanSpace.single k.2 1) * vProj v y k.1) •
          (EuclideanSpace.single k (1 : ℝ) : Lemma01ZeroTraceGraph.FrobeniusGradient)).ofLp
          (i, j) =
      fderiv ℝ R.O.C.θ_phys y (EuclideanSpace.single j 1) * vProj v y i := by
    refine (Finset.sum_eq_single (i, j) (fun k _ hk => ?_) (fun hNot =>
        (hNot (Finset.mem_univ _)).elim)).trans ?_
    · simp only [PiLp.smul_apply, smul_eq_mul, PiLp.single_apply]
      split_ifs with h
      · subst h; exact absurd rfl hk
      · exact mul_zero _
    · simp only [PiLp.smul_apply, smul_eq_mul, PiLp.single_apply, ↓reduceIte, mul_one]
  rw [hCollapse]
  change _ = (cartesianFrobenius ((fderiv ℝ R.O.C.θ_phys y).smulRight (vProj v y))).ofLp (i, j)
  rw [cartesianFrobenius_apply, ContinuousLinearMap.smulRight_apply, PiLp.smul_apply, smul_eq_mul]

private theorem stress_cutoffDerivative (η θ p : ℝ) (G : Tensor) (df : Cartesian →L[ℝ] ℝ)
    (u : Cartesian) :
    θ • stress η p G =
      stress η (θ * p) (θ • G + df.smulRight u) - (2 * η) • strain (df.smulRight u) := by
  have hStrainAdd : strain (θ • G + df.smulRight u) =
      θ • strain G + strain (df.smulRight u) := by
    change strainCLM (θ • G + df.smulRight u) = θ • strainCLM G + strainCLM (df.smulRight u)
    rw [strainCLM.map_add, strainCLM.map_smul]
  have hId : θ • ((-p) • ContinuousLinearMap.id ℝ Cartesian) =
      (-(θ * p)) • ContinuousLinearMap.id ℝ Cartesian := by
    rw [smul_smul, mul_neg]
  have hSt : θ • ((2 * η) • strain G) = (2 * η) • (θ • strain G) := by
    rw [smul_smul, smul_smul, mul_comm]
  have hRHS_s : stress η (θ * p) (θ • G + df.smulRight u) =
      (-(θ * p)) • ContinuousLinearMap.id ℝ Cartesian +
        ((2 * η) • (θ • strain G) + (2 * η) • strain (df.smulRight u)) := by
    dsimp only [stress]
    rw [hStrainAdd, smul_add]
  calc
    θ • stress η p G
        = θ • ((-p) • ContinuousLinearMap.id ℝ Cartesian + (2 * η) • strain G) := rfl
    _ = θ • ((-p) • ContinuousLinearMap.id ℝ Cartesian) + θ • ((2 * η) • strain G) :=
      smul_add _ _ _
    _ = (-(θ * p)) • ContinuousLinearMap.id ℝ Cartesian + (2 * η) • (θ • strain G) :=
      congrArg₂ (· + ·) hId hSt
    _ = ((-(θ * p)) • ContinuousLinearMap.id ℝ Cartesian + (2 * η) • (θ • strain G) +
          (2 * η) • strain (df.smulRight u)) - (2 * η) • strain (df.smulRight u) :=
      (add_sub_cancel_right _ _).symm
    _ = stress η (θ * p) (θ • G + df.smulRight u) - (2 * η) • strain (df.smulRight u) := by
      rw [hRHS_s, add_assoc]

private theorem mixedEq_pt (η p : ℝ) (u vSymm vHere : Cartesian) (G gSymm gHere Φ Bsymm : Tensor)
    (θ_phys η_mid : Cartesian → ℝ) (y : Cartesian)
    (hEta : y ∈ tsupport θ_phys → η_mid y = 1)
    (hFix : fderiv ℝ θ_phys y ≠ 0 →
      vSymm = vHere ∧ gSymm = gHere ∧ Bsymm = ContinuousLinearMap.id ℝ Cartesian) :
    let Gv := gSymm.comp Bsymm
    let p₁ := θ_phys y * p
    let G₁ := θ_phys y • G + (fderiv ℝ θ_phys y).smulRight u
    let I₁ := frobeniusPairing (stress η p G + η_mid y • Φ) ((fderiv ℝ θ_phys y).smulRight vHere)
    let I₂ := frobeniusPairing (θ_phys y • Φ) Gv
    let I₃ := frobeniusPairing (stress η p₁ G₁) Gv
    let I₄ := frobeniusPairing ((2 * η) • strain ((fderiv ℝ θ_phys y).smulRight u)) gHere
    frobeniusPairing (stress η p G + Φ) ((fderiv ℝ θ_phys y).smulRight vSymm + θ_phys y • Gv) =
      I₁ + I₂ + I₃ - I₄ := by
  intro Gv p₁ G₁ I₁ I₂ I₃ I₄
  have hT1_eq : (fderiv ℝ θ_phys y).smulRight vSymm = (fderiv ℝ θ_phys y).smulRight vHere := by
    by_cases hD : fderiv ℝ θ_phys y = 0
    · simp [hD]
    · rw [(hFix hD).1]
  have hP1 : frobeniusPairing (stress η p G + Φ) ((fderiv ℝ θ_phys y).smulRight vSymm) = I₁ := by
    rw [hT1_eq]
    by_cases hy : y ∈ tsupport θ_phys
    · dsimp only [I₁]; rw [hEta hy, one_smul]
    · have hEv : θ_phys =ᶠ[𝓝 y] (fun _ => (0 : ℝ)) := notMem_tsupport_iff_eventuallyEq.mp hy
      have hD : fderiv ℝ θ_phys y = 0 := by rw [hEv.fderiv_eq]; exact fderiv_const_apply 0
      have hSm0 : (0 : Cartesian →L[ℝ] ℝ).smulRight vHere = 0 :=
        ContinuousLinearMap.ext fun _ => zero_smul ℝ _
      have hP0 (A : Tensor) : frobeniusPairing A (0 : Tensor) = 0 := by
        rw [← frobeniusPairing_eq_frob_inner, map_zero, inner_zero_right]
      dsimp only [I₁]
      rw [hD, hSm0, hP0, hP0]
  have hP2_phi : frobeniusPairing Φ (θ_phys y • Gv) = I₂ := by
    rw [frobeniusPairing_smul_right, ← frobeniusPairing_smul_left]
  have hStressSplit : θ_phys y • stress η p G =
      stress η p₁ G₁ - (2 * η) • strain ((fderiv ℝ θ_phys y).smulRight u) :=
    stress_cutoffDerivative η (θ_phys y) p G (fderiv ℝ θ_phys y) u
  have hI4_eq : frobeniusPairing ((2 * η) • strain ((fderiv ℝ θ_phys y).smulRight u)) Gv = I₄ := by
    by_cases hD : fderiv ℝ θ_phys y = 0
    · have hSm0 : (0 : Cartesian →L[ℝ] ℝ).smulRight u = 0 :=
        ContinuousLinearMap.ext fun _ => zero_smul ℝ _
      have hP0 (A : Tensor) : frobeniusPairing (0 : Tensor) A = 0 := by
        rw [← frobeniusPairing_eq_frob_inner, map_zero, inner_zero_left]
      have hSt0 : (2 * η) • strain (0 : Tensor) = 0 := by
        change (2 * η) • strainCLM 0 = 0
        rw [strainCLM.map_zero]
        exact smul_zero (2 * η)
      dsimp only [I₄]
      rw [hD, hSm0, hSt0, hP0, hP0]
    · have hNF := hFix hD
      dsimp only [I₄, Gv]
      rw [hNF.2.2, ContinuousLinearMap.comp_id, hNF.2.1]
  rw [frobeniusPairing_add_right, hP1, frobeniusPairing_add_left, hP2_phi,
    frobeniusPairing_smul_right, ← frobeniusPairing_smul_left, hStressSplit,
    frobeniusPairing_sub_left, hI4_eq]
  linarith only

private theorem capWeak_BG_sol_ae {S : CapWeakSetup} (R : CapWeakRhs S)
    {t : Transverse} (ht : t ∈ ball (0 : Transverse) R.O.C.δ_t) :
    (R.O.B_op t (R.sol_vel t) : Cartesian → Tensor) =ᵐ[volume.restrict (capOmega S)]
      fun x => cutoffDerivative R.O.C.θ_phys S.u S.G (physShift S.a R.O.C.ζ t x) := by
  let O := R.O
  let C := O.C
  let μ := volume.restrict (capOmega S)
  have := C.hK_cpt
  have hM := C.hδ_bound t ht
  have hB_t : (O.B_top t : Cartesian → Tensor) =ᵐ[μ] fun x => physShiftInvLin S.a C.ζ t x :=
    capWeak_toLinfty_ae _ O.hB_cd.continuousOn ht
  have hDetPos : ∀ x, physShiftDet S.a C.ζ t x ≠ 0 := fun x =>
    (lt_trans (by norm_num) (flatShiftDet_bounds C.hM_ζ hM _).1).ne'
  filter_upwards [lpTopCompL2_ae μ (O.B_top t) (Lemma05CapHilbert.operatorGradientProjection (capOmega S) (R.sol_vel t)),
    hB_t, R.hSol_grad_ae t ht] with x h1 h2 h3
  exact h1.trans ((congrArg (·.comp (O.B_top t x)) h3).trans
    ((congrArg ((cutoffDerivative C.θ_phys S.u S.G (physShift S.a C.ζ t x)).comp
        (physShiftDeriv (a := S.a) C.ζ t x)).comp h2).trans
      ((ContinuousLinearMap.comp_assoc _ _ _).trans
        ((congrArg (cutoffDerivative C.θ_phys S.u S.G (physShift S.a C.ζ t x)).comp
          (physShiftDeriv_comp_invLin S.ha (hDetPos x))).trans
          (ContinuousLinearMap.comp_id _)))))

private theorem mixedEq_div {S : CapWeakSetup} (R : CapWeakRhs S)
    {t : Transverse} (ht : t ∈ ball (0 : Transverse) R.O.C.δ_t) :
    R.O.divOp t (R.sol_vel t, R.sol_pres t) = R.rhsDiv t := by
  let O := R.O
  let C := O.C
  let Ω := capOmega S
  let μ := volume.restrict Ω
  have := C.hK_cpt
  have hM := C.hδ_bound t ht
  have hShiftU : flatShift C.ζ t '' S.U_core = S.U_core :=
    flatShift_image_U_core S C.hζ_cd C.hζ_supp C.hM_ζ hM
  have hQMP := quasiMeasurePreserving_physShift S.ha C.hζ_cd C.hM_ζ hM
    S.hU_open.measurableSet hShiftU
  have hDiv_t := hQMP.ae S.hDiv
  have hBG_sol := capWeak_BG_sol_ae R ht
  let rhsDivConst : Lemma02ZeroTrace.ScalarLp Ω := R.div_err_mem.toLp _
  refine Lp.ext ?_
  filter_upwards [divergenceOfCLM.coeFn_compLpL (O.B_op t (R.sol_vel t)), hBG_sol,
    hDiv_t, Lp.coeFn_add (lpTopToL2 C.hΩ_bnd (O.d_top t)) rhsDivConst,
    (lpTopToL2_ae C.hΩ_bnd (O.d_top t)).trans (capWeak_toLinfty_ae _ O.hd_tx_cd.continuousOn ht),
    R.div_err_mem.coeFn_toLp] with x h1 h2 h3 h4 h5 h6
  change ((divergenceOfCLM.compLpL 2 μ) (O.B_op t (R.sol_vel t))) x =
    (lpTopToL2 C.hΩ_bnd (O.d_top t) + rhsDivConst) x
  rw [h1, h2, h4, Pi.add_apply, h5, h6]
  have hFder : fderiv ℝ C.θ_phys (physShift S.a C.ζ t x) = fderiv ℝ C.θ_phys x ∧
      (fderiv ℝ C.θ_phys x).smulRight (S.u (physShift S.a C.ζ t x)) =
        (fderiv ℝ C.θ_phys x).smulRight (S.u x) := by
    by_cases hx : unshear S.a x ∈ ball S.z₀ (S.R_cap / 8)
    · have hImg := flatShift_image_subset_self C.hζ_cd C.hM_ζ hM C.hζ_supp
      have hfx : flatShift C.ζ t (unshear S.a x) ∈ ball S.z₀ (S.R_cap / 8) := by
        have : flatShift C.ζ t (unshear S.a x) ∈ flatShift C.ζ t '' ball S.z₀ (S.R_cap / 8) :=
          ⟨unshear S.a x, hx, rfl⟩
        rwa [hImg] at this
      have h1z : fderiv ℝ C.θ_phys (physShift S.a C.ζ t x) = 0 :=
        fderiv_theta_phys_eq_zero_of_mem S C.hθ_one
          ⟨flatShift C.ζ t (unshear S.a x), ball_subset_ball (by linarith [S.hRcap]) hfx, rfl⟩
      have h2z : fderiv ℝ C.θ_phys x = 0 :=
        fderiv_theta_phys_eq_zero_of_mem S C.hθ_one
          ⟨unshear S.a x, ball_subset_ball (by linarith [S.hRcap]) hx,
            shear_unshear S.a x⟩
      rw [h1z, h2z]
      exact ⟨rfl, ContinuousLinearMap.ext fun _ => (zero_smul ℝ _).trans (zero_smul ℝ _).symm⟩
    · have hNot : unshear S.a x ∉ tsupport C.ζ := fun hm => hx (C.hζ_supp hm)
      rw [physShift_eq_id_of_notMem_tsupport hNot]
      exact ⟨rfl, rfl⟩
  dsimp only [cutoffDerivative]
  rw [hFder.1, hFder.2, map_add, map_smul, divergenceOfCLM_apply, divergenceOfCLM_apply,
    smul_eq_mul]
  dsimp only [CapWeakCutoffs.θ_phys]
  rw [theta_phys_comp_physShift_eq S C.hζ_cd C.hζ_supp C.hM_ζ hM C.hθ_one x, h3, add_comm]

private theorem frob_toCLM_apply (A : Tensor) :
    cartesianFrobenius.toContinuousLinearMap A = cartesianFrobenius A := rfl

private theorem physShiftHomeo_symm_physShift {a : Transverse → ℝ} (ha : ContDiff ℝ ∞ a)
    {ζ : Cartesian → ℝ} (hζ_cd : ContDiff ℝ ∞ ζ) {M : ℝ} (hM : ∀ z, ‖fderiv ℝ ζ z‖ ≤ M)
    {t : Transverse} (ht : M * ‖t‖ < 1 / 2) (x : Cartesian) :
    (physShiftHomeo ha hζ_cd hM ht).symm (physShift a ζ t x) = x := by
  rw [← physShiftHomeo_apply ha hζ_cd hM ht x]
  exact (physShiftHomeo ha hζ_cd hM ht).symm_apply_apply x

private theorem shift_op_apply {S : CapWeakSetup} (O : CapWeakOps S)
    (w : CapVelocity (capOmega S)) :
    O.shift_op w =
      lpTopSmulL2 (volume.restrict (capOmega S))
        (O.C.hρ_mem.toLp (fun y => Real.sqrt (O.C.ρ y)))
        (Lemma05CapHilbert.velocityProjection (capOmega S) w) := rfl

private theorem strain_J_apply {S : CapWeakSetup} (O : CapWeakOps S) (t : Transverse)
    (w : CapVelocity (capOmega S)) :
    O.strain_J t w =
      lpTopSmulL2 (volume.restrict (capOmega S)) (O.J_top t)
        (((2 * S.η) • ((cartesianFrobenius.toContinuousLinearMap.comp strainCLM).compLpL 2
          (volume.restrict (capOmega S)))) (O.B_op t w)) := rfl

private theorem pres_J_apply {S : CapWeakSetup} (O : CapWeakOps S) (t : Transverse)
    (q : Lemma02ZeroTrace.ScalarLp (capOmega S)) :
    O.pres_J t q =
      lpTopSmulL2 (volume.restrict (capOmega S)) (O.J_top t)
        ((((1 : ℝ →L[ℝ] ℝ).smulRight
          (-cartesianFrobenius.toContinuousLinearMap
            (ContinuousLinearMap.id ℝ Cartesian))).compLpL
          2 (volume.restrict (capOmega S))) q) := rfl

private theorem mixedEq_BV {S : CapWeakSetup} (R : CapWeakRhs S)
    {t : Transverse} (ht : t ∈ ball (0 : Transverse) R.O.C.δ_t)
    (v : CapVelocity (capOmega S)) :
    (R.O.V_frob t v : Cartesian → Lemma01ZeroTraceGraph.FrobeniusGradient) =ᵐ[
        volume.restrict (capOmega S)]
      fun x => cartesianFrobenius
        ((Lemma05CapHilbert.operatorGradientProjection (capOmega S) v x).comp
          (physShiftInvLin S.a R.O.C.ζ t x)) := by
  have := R.O.C.hK_cpt
  have hB_t : (R.O.B_top t : Cartesian → Tensor) =ᵐ[volume.restrict (capOmega S)]
      fun x => physShiftInvLin S.a R.O.C.ζ t x :=
    capWeak_toLinfty_ae _ R.O.hB_cd.continuousOn ht
  filter_upwards [cartesianFrobenius.toContinuousLinearMap.coeFn_compLpL (R.O.B_op t v),
    lpTopCompL2_ae (volume.restrict (capOmega S)) (R.O.B_top t)
      (Lemma05CapHilbert.operatorGradientProjection (capOmega S) v),
    hB_t] with x h1 h2 h3
  have hV1 : R.O.V_frob t v =
      (cartesianFrobenius.toContinuousLinearMap.compLpL 2 (volume.restrict (capOmega S)))
        (R.O.B_op t v) := rfl
  have hB1 : R.O.B_op t v =
      (lpTopCompL2 (volume.restrict (capOmega S)) (R.O.B_top t))
        (Lemma05CapHilbert.operatorGradientProjection (capOmega S) v) := rfl
  rw [hV1, h1, hB1, h2, h3]
  rfl

private theorem mixedEq_I2_lhs {S : CapWeakSetup} (R : CapWeakRhs S)
    {t : Transverse} (ht : t ∈ ball (0 : Transverse) R.O.C.δ_t)
    (v : CapVelocity (capOmega S)) :
    (∫ y in capOmega S,
        frobeniusPairing (R.O.C.θ_phys y • S.Φ_eff y)
          ((Lemma05CapHilbert.operatorGradientProjection (capOmega S) v
              ((physShiftHomeo S.ha R.O.C.hζ_cd R.O.C.hM_ζ (R.O.C.hδ_bound t ht)).symm y)).comp
            (physShiftInvLin S.a R.O.C.ζ t
              ((physShiftHomeo S.ha R.O.C.hζ_cd R.O.C.hM_ζ (R.O.C.hδ_bound t ht)).symm y)))) =
      ∫ x in capOmega S,
        physShiftDet S.a R.O.C.ζ t x *
          frobeniusPairing (R.O.C.θ_phys x • S.Φ_eff (physShift S.a R.O.C.ζ t x))
            ((Lemma05CapHilbert.operatorGradientProjection (capOmega S) v x).comp
              (physShiftInvLin S.a R.O.C.ζ t x)) := by
  have hM := R.O.C.hδ_bound t ht
  have hShiftU : flatShift R.O.C.ζ t '' S.U_core = S.U_core :=
    flatShift_image_U_core S R.O.C.hζ_cd R.O.C.hζ_supp R.O.C.hM_ζ hM
  rw [integral_shearCap_comp_physShift S.ha R.O.C.hζ_cd R.O.C.hM_ζ hM
    S.hU_open.measurableSet hShiftU]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  dsimp only
  rw [smul_eq_mul, physShiftHomeo_symm_physShift S.ha R.O.C.hζ_cd R.O.C.hM_ζ hM x]
  dsimp only [CapWeakCutoffs.θ_phys]
  rw [theta_phys_comp_physShift_eq S R.O.C.hζ_cd R.O.C.hζ_supp R.O.C.hM_ζ hM R.O.C.hθ_one x]

private theorem mixedEq_I2_rhs {S : CapWeakSetup} (R : CapWeakRhs S)
    {t : Transverse} (ht : t ∈ ball (0 : Transverse) R.O.C.δ_t)
    (v : CapVelocity (capOmega S)) :
    (∫ x in capOmega S,
        physShiftDet S.a R.O.C.ζ t x *
          frobeniusPairing (R.O.C.θ_phys x • S.Φ_eff (physShift S.a R.O.C.ζ t x))
            ((Lemma05CapHilbert.operatorGradientProjection (capOmega S) v x).comp
              (physShiftInvLin S.a R.O.C.ζ t x))) =
      innerVecCLM (lpTopToL2 R.O.C.hΩ_bnd (R.O.Φ_top t)) (R.O.V_frob t) v := by
  have := R.O.C.hK_cpt
  rw [innerVecCLM_apply, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [(lpTopToL2_ae R.O.C.hΩ_bnd (R.O.Φ_top t)).trans
      (capWeak_toLinfty_ae _ R.O.hΦ_tx_cd.continuousOn ht),
    mixedEq_BV R ht v] with x hx1 hx2
  rw [hx1, hx2, frob_toCLM_apply, real_inner_smul_left, frobeniusPairing_eq_frob_inner]

private theorem mixedEq_I2 {S : CapWeakSetup} (R : CapWeakRhs S)
    {t : Transverse} (ht : t ∈ ball (0 : Transverse) R.O.C.δ_t)
    (v : CapVelocity (capOmega S)) :
    (∫ y in capOmega S,
        frobeniusPairing (R.O.C.θ_phys y • S.Φ_eff y)
          ((Lemma05CapHilbert.operatorGradientProjection (capOmega S) v
              ((physShiftHomeo S.ha R.O.C.hζ_cd R.O.C.hM_ζ (R.O.C.hδ_bound t ht)).symm y)).comp
            (physShiftInvLin S.a R.O.C.ζ t
              ((physShiftHomeo S.ha R.O.C.hζ_cd R.O.C.hM_ζ (R.O.C.hδ_bound t ht)).symm y)))) =
      innerVecCLM (lpTopToL2 R.O.C.hΩ_bnd (R.O.Φ_top t)) (R.O.V_frob t) v :=
  (mixedEq_I2_lhs R ht v).trans (mixedEq_I2_rhs R ht v)

private theorem mixedEq_I3_lhs {S : CapWeakSetup} (R : CapWeakRhs S)
    {t : Transverse} (ht : t ∈ ball (0 : Transverse) R.O.C.δ_t)
    (v : CapVelocity (capOmega S)) :
    (∫ y in capOmega S,
        frobeniusPairing
          (stress S.η (R.O.C.θ_phys y * S.p y) (cutoffDerivative R.O.C.θ_phys S.u S.G y))
          ((Lemma05CapHilbert.operatorGradientProjection (capOmega S) v
              ((physShiftHomeo S.ha R.O.C.hζ_cd R.O.C.hM_ζ (R.O.C.hδ_bound t ht)).symm y)).comp
            (physShiftInvLin S.a R.O.C.ζ t
              ((physShiftHomeo S.ha R.O.C.hζ_cd R.O.C.hM_ζ (R.O.C.hδ_bound t ht)).symm y)))) =
      ∫ x in capOmega S,
        physShiftDet S.a R.O.C.ζ t x *
          frobeniusPairing
            (stress S.η (R.O.C.θ_phys (physShift S.a R.O.C.ζ t x) * S.p (physShift S.a R.O.C.ζ t x))
              (cutoffDerivative R.O.C.θ_phys S.u S.G (physShift S.a R.O.C.ζ t x)))
            ((Lemma05CapHilbert.operatorGradientProjection (capOmega S) v x).comp
              (physShiftInvLin S.a R.O.C.ζ t x)) := by
  have hM := R.O.C.hδ_bound t ht
  have hShiftU : flatShift R.O.C.ζ t '' S.U_core = S.U_core :=
    flatShift_image_U_core S R.O.C.hζ_cd R.O.C.hζ_supp R.O.C.hM_ζ hM
  rw [integral_shearCap_comp_physShift S.ha R.O.C.hζ_cd R.O.C.hM_ζ hM
    S.hU_open.measurableSet hShiftU]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  dsimp only
  rw [smul_eq_mul, physShiftHomeo_symm_physShift S.ha R.O.C.hζ_cd R.O.C.hM_ζ hM x]

private theorem mixedEq_I3_strainAt {S : CapWeakSetup} (R : CapWeakRhs S)
    {t : Transverse} (ht : t ∈ ball (0 : Transverse) R.O.C.δ_t) :
    (R.O.strain_J t (R.sol_vel t) : Cartesian → Lemma01ZeroTraceGraph.FrobeniusGradient) =ᵐ[
        volume.restrict (capOmega S)]
      fun x => physShiftDet S.a R.O.C.ζ t x •
        ((2 * S.η) • cartesianFrobenius (strain (cutoffDerivative R.O.C.θ_phys S.u S.G
          (physShift S.a R.O.C.ζ t x)))) := by
  have := R.O.C.hK_cpt
  have hJ_t : (R.O.J_top t : Cartesian → ℝ) =ᵐ[volume.restrict (capOmega S)]
      fun x => physShiftDet S.a R.O.C.ζ t x :=
    capWeak_toLinfty_ae _ R.O.hJ_cd.continuousOn ht
  filter_upwards [lpTopSmulL2_ae (volume.restrict (capOmega S)) (R.O.J_top t)
      (((2 * S.η) • ((cartesianFrobenius.toContinuousLinearMap.comp strainCLM).compLpL 2
        (volume.restrict (capOmega S)))) (R.O.B_op t (R.sol_vel t))),
    Lp.coeFn_smul (2 * S.η)
      (((cartesianFrobenius.toContinuousLinearMap.comp strainCLM).compLpL 2
        (volume.restrict (capOmega S))) (R.O.B_op t (R.sol_vel t))),
    (cartesianFrobenius.toContinuousLinearMap.comp strainCLM).coeFn_compLpL
      (R.O.B_op t (R.sol_vel t)),
    capWeak_BG_sol_ae R ht, hJ_t] with x hs1 hs2_smul hs2_comp hBG hJx
  rw [strain_J_apply, hs1, hJx]
  congr 1
  rw [smul_apply, hs2_smul, Pi.smul_apply, hs2_comp,
    ContinuousLinearMap.comp_apply, hBG, frob_toCLM_apply]
  rfl

private theorem mixedEq_I3_presAt {S : CapWeakSetup} (R : CapWeakRhs S)
    {t : Transverse} (ht : t ∈ ball (0 : Transverse) R.O.C.δ_t) :
    (R.O.pres_J t (R.sol_pres t) : Cartesian → Lemma01ZeroTraceGraph.FrobeniusGradient) =ᵐ[
        volume.restrict (capOmega S)]
      fun x => physShiftDet S.a R.O.C.ζ t x •
        (-(R.O.C.θ_phys (physShift S.a R.O.C.ζ t x) * S.p (physShift S.a R.O.C.ζ t x)) •
          cartesianFrobenius (ContinuousLinearMap.id ℝ Cartesian)) := by
  have := R.O.C.hK_cpt
  have hJ_t : (R.O.J_top t : Cartesian → ℝ) =ᵐ[volume.restrict (capOmega S)]
      fun x => physShiftDet S.a R.O.C.ζ t x :=
    capWeak_toLinfty_ae _ R.O.hJ_cd.continuousOn ht
  filter_upwards [lpTopSmulL2_ae (volume.restrict (capOmega S)) (R.O.J_top t)
      ((((1 : ℝ →L[ℝ] ℝ).smulRight
        (-cartesianFrobenius.toContinuousLinearMap
          (ContinuousLinearMap.id ℝ Cartesian))).compLpL
        2 (volume.restrict (capOmega S))) (R.sol_pres t)),
    ((1 : ℝ →L[ℝ] ℝ).smulRight
      (-cartesianFrobenius.toContinuousLinearMap (ContinuousLinearMap.id ℝ Cartesian))).coeFn_compLpL
      (R.sol_pres t),
    R.hSol_pres_ae t ht, hJ_t] with x hp1 hp2 hpAE hJx
  rw [pres_J_apply, hp1, hJx]
  congr 1
  have hOne : ∀ r : ℝ, (1 : ℝ →L[ℝ] ℝ) r = r := fun _ => rfl
  rw [hp2, ContinuousLinearMap.smulRight_apply, hOne, hpAE,
    frob_toCLM_apply, smul_neg, neg_smul]

private theorem mixedEq_I3_pt (η J p₀ : ℝ) (G₀ V₀ : Tensor)
    {S_val P_val V_val : Lemma01ZeroTraceGraph.FrobeniusGradient}
    (hs : S_val = J • ((2 * η) • cartesianFrobenius (strain G₀)))
    (hp : P_val = J • (-p₀ • cartesianFrobenius (ContinuousLinearMap.id ℝ Cartesian)))
    (hv : V_val = cartesianFrobenius V₀) :
    J * frobeniusPairing (stress η p₀ G₀) V₀ = ⟪S_val, V_val⟫_ℝ + ⟪P_val, V_val⟫_ℝ := by
  rw [hs, hp, hv, real_inner_smul_left, real_inner_smul_left,
    real_inner_smul_left, real_inner_smul_left,
    frobeniusPairing_eq_frob_inner, frobeniusPairing_eq_frob_inner]
  have hSplit : stress η p₀ G₀ = (2 * η) • strain G₀ + (-p₀ • ContinuousLinearMap.id ℝ Cartesian) := by
    dsimp only [stress]; exact add_comm _ _
  rw [hSplit, frobeniusPairing_add_left, frobeniusPairing_smul_left, frobeniusPairing_smul_left]
  ring

private theorem mixedEq_I3_rhs {S : CapWeakSetup} (R : CapWeakRhs S)
    {t : Transverse} (ht : t ∈ ball (0 : Transverse) R.O.C.δ_t)
    (v : CapVelocity (capOmega S)) :
    (∫ x in capOmega S,
        physShiftDet S.a R.O.C.ζ t x *
          frobeniusPairing
            (stress S.η (R.O.C.θ_phys (physShift S.a R.O.C.ζ t x) * S.p (physShift S.a R.O.C.ζ t x))
              (cutoffDerivative R.O.C.θ_phys S.u S.G (physShift S.a R.O.C.ζ t x)))
            ((Lemma05CapHilbert.operatorGradientProjection (capOmega S) v x).comp
              (physShiftInvLin S.a R.O.C.ζ t x))) =
      innerPairCLM_eval (R.O.strain_J t) (R.O.V_frob t) (R.sol_vel t) v +
        innerPairCLM_eval (R.O.pres_J t) (R.O.V_frob t) (R.sol_pres t) v := by
  have hEval :
      innerPairCLM_eval (R.O.strain_J t) (R.O.V_frob t) (R.sol_vel t) v +
          innerPairCLM_eval (R.O.pres_J t) (R.O.V_frob t) (R.sol_pres t) v =
        ∫ x in capOmega S,
          ⟪R.O.strain_J t (R.sol_vel t) x, R.O.V_frob t v x⟫_ℝ +
            ⟪R.O.pres_J t (R.sol_pres t) x, R.O.V_frob t v x⟫_ℝ := by
    have h1 := innerPairCLM_eval_apply (R.O.strain_J t) (R.O.V_frob t) (R.sol_vel t) v
    have h2 := innerPairCLM_eval_apply (R.O.pres_J t) (R.O.V_frob t) (R.sol_pres t) v
    have hInt1 : Integrable (fun x => ⟪R.O.strain_J t (R.sol_vel t) x, R.O.V_frob t v x⟫_ℝ)
        (volume.restrict (capOmega S)) :=
      L2.integrable_inner (R.O.strain_J t (R.sol_vel t)) (R.O.V_frob t v)
    have hInt2 : Integrable (fun x => ⟪R.O.pres_J t (R.sol_pres t) x, R.O.V_frob t v x⟫_ℝ)
        (volume.restrict (capOmega S)) :=
      L2.integrable_inner (R.O.pres_J t (R.sol_pres t)) (R.O.V_frob t v)
    have hInt := integral_add hInt1 hInt2
    exact (congrArg₂ (· + ·) h1 h2).trans
      ((congrArg₂ (· + ·)
        (L2.inner_def (R.O.strain_J t (R.sol_vel t)) (R.O.V_frob t v))
        (L2.inner_def (R.O.pres_J t (R.sol_pres t)) (R.O.V_frob t v))).trans hInt.symm)
  rw [hEval]
  refine integral_congr_ae ?_
  filter_upwards [mixedEq_I3_strainAt R ht, mixedEq_I3_presAt R ht, mixedEq_BV R ht v]
    with x hs hp hv
  exact mixedEq_I3_pt S.η (physShiftDet S.a R.O.C.ζ t x)
    (R.O.C.θ_phys (physShift S.a R.O.C.ζ t x) * S.p (physShift S.a R.O.C.ζ t x))
    (cutoffDerivative R.O.C.θ_phys S.u S.G (physShift S.a R.O.C.ζ t x))
    ((Lemma05CapHilbert.operatorGradientProjection (capOmega S) v x).comp
      (physShiftInvLin S.a R.O.C.ζ t x))
    hs hp hv

private theorem mixedEq_I3 {S : CapWeakSetup} (R : CapWeakRhs S)
    {t : Transverse} (ht : t ∈ ball (0 : Transverse) R.O.C.δ_t)
    (v : CapVelocity (capOmega S)) :
    (∫ y in capOmega S,
        frobeniusPairing
          (stress S.η (R.O.C.θ_phys y * S.p y) (cutoffDerivative R.O.C.θ_phys S.u S.G y))
          ((Lemma05CapHilbert.operatorGradientProjection (capOmega S) v
              ((physShiftHomeo S.ha R.O.C.hζ_cd R.O.C.hM_ζ (R.O.C.hδ_bound t ht)).symm y)).comp
            (physShiftInvLin S.a R.O.C.ζ t
              ((physShiftHomeo S.ha R.O.C.hζ_cd R.O.C.hM_ζ (R.O.C.hδ_bound t ht)).symm y)))) =
      innerPairCLM_eval (R.O.strain_J t) (R.O.V_frob t) (R.sol_vel t) v +
        innerPairCLM_eval (R.O.pres_J t) (R.O.V_frob t) (R.sol_pres t) v :=
  (mixedEq_I3_lhs R ht v).trans (mixedEq_I3_rhs R ht v)

private theorem mixedEq_shiftZero {S : CapWeakSetup} (R : CapWeakRhs S)
    {t : Transverse} (ht : t ∈ ball (0 : Transverse) R.O.C.δ_t)
    (v : CapVelocity (capOmega S)) :
    innerPairCLM_eval R.O.shift_op R.O.shift_op (R.sol_vel t) v = 0 := by
  have hM := R.O.C.hδ_bound t ht
  rw [innerPairCLM_eval_apply, L2.inner_def]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [lpTopSmulL2_ae (volume.restrict (capOmega S))
      (R.O.C.hρ_mem.toLp (fun y => Real.sqrt (R.O.C.ρ y)))
      (Lemma05CapHilbert.velocityProjection (capOmega S) (R.sol_vel t)),
    lpTopSmulL2_ae (volume.restrict (capOmega S))
      (R.O.C.hρ_mem.toLp (fun y => Real.sqrt (R.O.C.ρ y)))
      (Lemma05CapHilbert.velocityProjection (capOmega S) v),
    R.O.C.hρ_mem.coeFn_toLp, R.hSol_vel_ae t ht] with x hx1 hx2 hr hVel
  change ⟪R.O.shift_op (R.sol_vel t) x, R.O.shift_op v x⟫_ℝ = 0
  rw [shift_op_apply, shift_op_apply, hx1, hx2, hr, hVel, real_inner_smul_left,
    real_inner_smul_right, ← mul_assoc, Real.mul_self_sqrt (R.O.C.hρ_nonneg x),
    real_inner_smul_left]
  dsimp only [CapWeakCutoffs.θ_phys]
  rw [theta_phys_comp_physShift_eq S R.O.C.hζ_cd R.O.C.hζ_supp R.O.C.hM_ζ hM R.O.C.hθ_one x]
  have hZ : R.O.C.ρ x * R.O.C.θ_flat (unshear S.a x) = 0 := R.O.C.hρ_disj x
  rw [← mul_assoc, hZ, zero_mul]

private theorem mixedEq_rhsF_lhs {S : CapWeakSetup} (R : CapWeakRhs S)
    {t : Transverse} (ht : t ∈ ball (0 : Transverse) R.O.C.δ_t)
    (v : CapVelocity (capOmega S)) :
    (∫ y in capOmega S,
        ⟪R.O.C.θ_phys y • S.f_eff y,
          Lemma05CapHilbert.velocityProjection (capOmega S) v
            ((physShiftHomeo S.ha R.O.C.hζ_cd R.O.C.hM_ζ (R.O.C.hδ_bound t ht)).symm y)⟫_ℝ) =
      ∫ x in capOmega S,
        physShiftDet S.a R.O.C.ζ t x *
          ⟪R.O.C.θ_phys x • S.f_eff (physShift S.a R.O.C.ζ t x),
            Lemma05CapHilbert.velocityProjection (capOmega S) v x⟫_ℝ := by
  have hM := R.O.C.hδ_bound t ht
  have hShiftU : flatShift R.O.C.ζ t '' S.U_core = S.U_core :=
    flatShift_image_U_core S R.O.C.hζ_cd R.O.C.hζ_supp R.O.C.hM_ζ hM
  rw [integral_shearCap_comp_physShift S.ha R.O.C.hζ_cd R.O.C.hM_ζ hM
    S.hU_open.measurableSet hShiftU]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  dsimp only
  rw [smul_eq_mul, physShiftHomeo_symm_physShift S.ha R.O.C.hζ_cd R.O.C.hM_ζ hM x]
  dsimp only [CapWeakCutoffs.θ_phys]
  rw [theta_phys_comp_physShift_eq S R.O.C.hζ_cd R.O.C.hζ_supp R.O.C.hM_ζ hM R.O.C.hθ_one x]

private theorem mixedEq_rhsF_rhs {S : CapWeakSetup} (R : CapWeakRhs S)
    {t : Transverse} (ht : t ∈ ball (0 : Transverse) R.O.C.δ_t)
    (v : CapVelocity (capOmega S)) :
    (∫ x in capOmega S,
        physShiftDet S.a R.O.C.ζ t x *
          ⟪R.O.C.θ_phys x • S.f_eff (physShift S.a R.O.C.ζ t x),
            Lemma05CapHilbert.velocityProjection (capOmega S) v x⟫_ℝ) =
      innerVecCLM (lpTopToL2 R.O.C.hΩ_bnd (R.O.f_top t))
        (Lemma05CapHilbert.velocityProjection (capOmega S)) v := by
  have := R.O.C.hK_cpt
  rw [innerVecCLM_apply, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [(lpTopToL2_ae R.O.C.hΩ_bnd (R.O.f_top t)).trans
      (capWeak_toLinfty_ae _ R.O.hf_tx_cd.continuousOn ht)] with x hx
  rw [hx]
  exact (real_inner_smul_left
    (R.O.C.θ_phys x • S.f_eff (physShift S.a R.O.C.ζ t x))
    (Lemma05CapHilbert.velocityProjection (capOmega S) v x)
    (physShiftDet S.a R.O.C.ζ t x)).symm

private theorem mixedEq_rhsF {S : CapWeakSetup} (R : CapWeakRhs S)
    {t : Transverse} (ht : t ∈ ball (0 : Transverse) R.O.C.δ_t)
    (v : CapVelocity (capOmega S)) :
    (∫ y in capOmega S,
        ⟪R.O.C.θ_phys y • S.f_eff y,
          Lemma05CapHilbert.velocityProjection (capOmega S) v
            ((physShiftHomeo S.ha R.O.C.hζ_cd R.O.C.hM_ζ (R.O.C.hδ_bound t ht)).symm y)⟫_ℝ) =
      innerVecCLM (lpTopToL2 R.O.C.hΩ_bnd (R.O.f_top t))
        (Lemma05CapHilbert.velocityProjection (capOmega S)) v :=
  (mixedEq_rhsF_lhs R ht v).trans (mixedEq_rhsF_rhs R ht v)

private theorem mixedEq_I1 {S : CapWeakSetup} (R : CapWeakRhs S)
    (v : CapVelocity (capOmega S)) :
    (∫ y in capOmega S,
        frobeniusPairing (stress S.η (S.p y) (S.G y) + R.O.C.η_mid y • S.Φ_eff y)
          ((fderiv ℝ R.O.C.θ_phys y).smulRight
            (Lemma05CapHilbert.velocityProjection (capOmega S) v y))) =
      R.rhsConst₁ v := by
  dsimp only [CapWeakRhs.rhsConst₁]
  rw [innerVecCLM_apply, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [R.hS_loc_frob_lp.coeFn_toLp, capWeak_L_c1_ae R v] with y hS hL
  rw [hS, hL]
  exact (frobeniusPairing_eq_frob_inner _ _).symm

private theorem mixedEq_I4 {S : CapWeakSetup} (R : CapWeakRhs S)
    (v : CapVelocity (capOmega S)) :
    (∫ y in capOmega S,
        frobeniusPairing
          ((2 * S.η) • strain ((fderiv ℝ R.O.C.θ_phys y).smulRight (S.u y)))
          (Lemma05CapHilbert.operatorGradientProjection (capOmega S) v y)) =
      R.rhsConst₂ v := by
  have hSc2_mem : MemLp
      (fun y => cartesianFrobenius.toContinuousLinearMap
        ((2 * S.η) • strain ((fderiv ℝ R.O.C.θ_phys y).smulRight (S.u y))))
      2 (volume.restrict (capOmega S)) :=
    ((2 * S.η) • (cartesianFrobenius.toContinuousLinearMap.comp strainCLM)).comp_memLp'
      (memLp_of_frob (memLp_smulRight_frob R.O.C.hΩ_open R.O.C.hΩ_bnd R.O.C.hθ_phys_cd S.hu_lp))
  have hS_c2_ae : (R.S_c2_lp : Cartesian → Lemma01ZeroTraceGraph.FrobeniusGradient) =ᵐ[
      volume.restrict (capOmega S)]
      fun y => cartesianFrobenius
        ((2 * S.η) • strain ((fderiv ℝ R.O.C.θ_phys y).smulRight (S.u y))) :=
    hSc2_mem.coeFn_toLp
  dsimp only [CapWeakRhs.rhsConst₂]
  rw [innerVecCLM_apply, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hS_c2_ae, Lemma05CapHilbert.gradientProjection_ae v] with y h1 h2
  rw [h1, h2]
  exact (frobeniusPairing_eq_frob_inner _ _).symm

private theorem weakMomentum_cap {S : CapWeakSetup} (R : CapWeakRhs S)
    {t : Transverse} (ht : t ∈ ball (0 : Transverse) R.O.C.δ_t)
    (v : CapVelocity (capOmega S)) :
    (∫ y in capOmega S,
        frobeniusPairing (stress S.η (S.p y) (S.G y) + S.Φ_eff y)
          ((fderiv ℝ R.O.C.θ_phys y).smulRight
              (Lemma05CapHilbert.velocityProjection (capOmega S) v
                ((physShiftHomeo S.ha R.O.C.hζ_cd R.O.C.hM_ζ (R.O.C.hδ_bound t ht)).symm y)) +
            R.O.C.θ_phys y •
              ((Lemma05CapHilbert.operatorGradientProjection (capOmega S) v
                  ((physShiftHomeo S.ha R.O.C.hζ_cd R.O.C.hM_ζ (R.O.C.hδ_bound t ht)).symm y)).comp
                (physShiftInvLin S.a R.O.C.ζ t
                  ((physShiftHomeo S.ha R.O.C.hζ_cd R.O.C.hM_ζ (R.O.C.hδ_bound t ht)).symm y))))) =
      ∫ y in capOmega S,
        ⟪R.O.C.θ_phys y • S.f_eff y,
          Lemma05CapHilbert.velocityProjection (capOmega S) v
            ((physShiftHomeo S.ha R.O.C.hζ_cd R.O.C.hM_ζ (R.O.C.hδ_bound t ht)).symm y)⟫_ℝ := by
  have hEqTheta : R.O.C.θ_phys = fun y => R.O.C.θ_flat (unshear S.a y) := rfl
  rw [hEqTheta]
  exact weakMomentum_cutoff_physShiftInv S R.O.C.hζ_cd R.O.C.hζ_supp R.O.C.hM_ζ
    (R.O.C.hδ_bound t ht) R.O.C.hθ_cd R.O.C.hθ_supp R.O.C.hη_cd R.O.C.hη_one R.O.C.hη_supp v

private theorem mixedEq_LHS_split {S : CapWeakSetup} (R : CapWeakRhs S)
    {t : Transverse} (ht : t ∈ ball (0 : Transverse) R.O.C.δ_t)
    (v : CapVelocity (capOmega S)) :
    (∫ y in capOmega S,
        frobeniusPairing (stress S.η (S.p y) (S.G y) + S.Φ_eff y)
          ((fderiv ℝ R.O.C.θ_phys y).smulRight
              (Lemma05CapHilbert.velocityProjection (capOmega S) v
                ((physShiftHomeo S.ha R.O.C.hζ_cd R.O.C.hM_ζ (R.O.C.hδ_bound t ht)).symm y)) +
            R.O.C.θ_phys y •
              ((Lemma05CapHilbert.operatorGradientProjection (capOmega S) v
                  ((physShiftHomeo S.ha R.O.C.hζ_cd R.O.C.hM_ζ (R.O.C.hδ_bound t ht)).symm y)).comp
                (physShiftInvLin S.a R.O.C.ζ t
                  ((physShiftHomeo S.ha R.O.C.hζ_cd R.O.C.hM_ζ (R.O.C.hδ_bound t ht)).symm y))))) =
      (∫ y in capOmega S,
          frobeniusPairing (stress S.η (S.p y) (S.G y) + R.O.C.η_mid y • S.Φ_eff y)
            ((fderiv ℝ R.O.C.θ_phys y).smulRight
              (Lemma05CapHilbert.velocityProjection (capOmega S) v y))) +
        (∫ y in capOmega S,
          frobeniusPairing (R.O.C.θ_phys y • S.Φ_eff y)
            ((Lemma05CapHilbert.operatorGradientProjection (capOmega S) v
                ((physShiftHomeo S.ha R.O.C.hζ_cd R.O.C.hM_ζ (R.O.C.hδ_bound t ht)).symm y)).comp
              (physShiftInvLin S.a R.O.C.ζ t
                ((physShiftHomeo S.ha R.O.C.hζ_cd R.O.C.hM_ζ (R.O.C.hδ_bound t ht)).symm y)))) +
        (∫ y in capOmega S,
          frobeniusPairing
            (stress S.η (R.O.C.θ_phys y * S.p y) (cutoffDerivative R.O.C.θ_phys S.u S.G y))
            ((Lemma05CapHilbert.operatorGradientProjection (capOmega S) v
                ((physShiftHomeo S.ha R.O.C.hζ_cd R.O.C.hM_ζ (R.O.C.hδ_bound t ht)).symm y)).comp
              (physShiftInvLin S.a R.O.C.ζ t
                ((physShiftHomeo S.ha R.O.C.hζ_cd R.O.C.hM_ζ (R.O.C.hδ_bound t ht)).symm y)))) -
        (∫ y in capOmega S,
          frobeniusPairing
            ((2 * S.η) • strain ((fderiv ℝ R.O.C.θ_phys y).smulRight (S.u y)))
            (Lemma05CapHilbert.operatorGradientProjection (capOmega S) v y)) := by
  let C := R.O.C
  have hM := C.hδ_bound t ht
  have hShiftU : flatShift C.ζ t '' S.U_core = S.U_core :=
    flatShift_image_U_core S C.hζ_cd C.hζ_supp C.hM_ζ hM
  let H := physShiftHomeo S.ha C.hζ_cd C.hM_ζ hM
  let vProj := Lemma05CapHilbert.velocityProjection (capOmega S)
  let gProj := Lemma05CapHilbert.operatorGradientProjection (capOmega S)
  have hNotFixed : ∀ y, fderiv ℝ C.θ_phys y ≠ 0 →
      H.symm y = y ∧ physShiftInvLin S.a C.ζ t (H.symm y) = ContinuousLinearMap.id ℝ Cartesian := by
    intro y hy
    have hyOut : y ∉ shear S.a '' ball S.z₀ (S.R_cap / 6) := fun hm =>
      hy (fderiv_theta_phys_eq_zero_of_mem S C.hθ_one hm)
    have hUnNot : unshear S.a y ∉ tsupport C.ζ := fun hm =>
      hyOut ⟨unshear S.a y, ball_subset_ball (by linarith [S.hRcap]) (C.hζ_supp hm),
        shear_unshear S.a y⟩
    have hSymm : H.symm y = y := physShiftHomeo_symm_eq_self_of_notMem_tsupport S.ha C.hζ_cd
      C.hM_ζ hM hUnNot
    rw [hSymm]
    exact ⟨rfl, physShiftInvLin_eq_id_of_notMem_tsupport S.ha hUnNot⟩
  have hQMP_symm := quasiMeasurePreserving_physShift_symm S.ha C.hζ_cd C.hM_ζ hM
    S.hU_open.measurableSet hShiftU
  have hV_symm := memLp_comp_physShift_symm S.ha C.hζ_cd C.hM_ζ hM S.hU_open.measurableSet
    hShiftU (Lp.memLp (R.O.V_frob t v))
  have hGv_frob_lp : MemLp
      (fun y => cartesianFrobenius ((gProj v (H.symm y)).comp (physShiftInvLin S.a C.ζ t (H.symm y))))
      2 (volume.restrict (capOmega S)) :=
    hV_symm.ae_eq (hQMP_symm.ae (mixedEq_BV R ht v))
  have hPhiΘ_frob : MemLp (fun y => cartesianFrobenius (C.θ_phys y • S.Φ_eff y))
      2 (volume.restrict (capOmega S)) := by
    have hEq : (fun y => cartesianFrobenius (C.θ_phys y • S.Φ_eff y)) =
        fun y => C.θ_phys y • cartesianFrobenius (C.η_mid y • S.Φ_eff y) := by
      funext y
      rw [map_smul]
      by_cases hy : y ∈ tsupport fun z => C.θ_flat (unshear S.a z)
      · rw [C.hEtaOnThetaSelf y hy, one_smul]
      · have h0 : C.θ_phys y = 0 := image_eq_zero_of_notMem_tsupport hy
        rw [h0, zero_smul, zero_smul]
    rw [hEq]
    have hPhi_loc_frob : MemLp (fun y => cartesianFrobenius (C.η_mid y • S.Φ_eff y))
        2 (volume.restrict (capOmega S)) :=
      memLp_of_contDiff_bounded C.hΩ_open C.hΩ_bnd
        (cartesianFrobenius.toContinuousLinearMap.contDiff.comp R.hΦ_loc_cd)
    obtain ⟨Mθ, hMθ⟩ := C.hΩ_bnd.isCompact_closure.bddAbove_image
      C.hθ_phys_cd.continuous.continuousOn.norm
    refine MemLp.mono' (MemLp.const_smul hPhi_loc_frob.norm (max Mθ 0))
      (C.hθ_phys_cd.continuous.aestronglyMeasurable.smul hPhi_loc_frob.aestronglyMeasurable) ?_
    refine (ae_restrict_mem C.hΩ_open.measurableSet).mono fun y hy => ?_
    rw [norm_smul, Pi.smul_apply, smul_eq_mul]
    exact mul_le_mul_of_nonneg_right ((hMθ ⟨y, subset_closure hy, rfl⟩).trans (le_max_left _ _))
      (norm_nonneg _)
  have hSc2_frob : MemLp
      (fun y => cartesianFrobenius ((2 * S.η) • strain ((fderiv ℝ C.θ_phys y).smulRight (S.u y))))
      2 (volume.restrict (capOmega S)) :=
    ((2 * S.η) • (cartesianFrobenius.toContinuousLinearMap.comp strainCLM)).comp_memLp'
      (memLp_of_frob (memLp_smulRight_frob C.hΩ_open C.hΩ_bnd C.hθ_phys_cd S.hu_lp))
  have hI₁ : Integrable
      (fun y => frobeniusPairing (stress S.η (S.p y) (S.G y) + C.η_mid y • S.Φ_eff y)
        ((fderiv ℝ C.θ_phys y).smulRight (vProj v y)))
      (volume.restrict (capOmega S)) :=
    integrable_frobeniusPairing_of_frob R.hS_loc_frob_lp
      ((Lp.memLp (R.L_c1 v)).ae_eq (capWeak_L_c1_ae R v))
  have hI₂ : Integrable
      (fun y => frobeniusPairing (C.θ_phys y • S.Φ_eff y)
        ((gProj v (H.symm y)).comp (physShiftInvLin S.a C.ζ t (H.symm y))))
      (volume.restrict (capOmega S)) :=
    integrable_frobeniusPairing_of_frob hPhiΘ_frob hGv_frob_lp
  have hI₃ : Integrable
      (fun y => frobeniusPairing
        (stress S.η (C.θ_phys y * S.p y) (cutoffDerivative C.θ_phys S.u S.G y))
        ((gProj v (H.symm y)).comp (physShiftInvLin S.a C.ζ t (H.symm y))))
      (volume.restrict (capOmega S)) :=
    integrable_frobeniusPairing_of_frob (memLp_frob_stress R.hp₁_lp R.hG₁_lp) hGv_frob_lp
  have hI₄ : Integrable
      (fun y => frobeniusPairing
        ((2 * S.η) • strain ((fderiv ℝ C.θ_phys y).smulRight (S.u y))) (gProj v y))
      (volume.restrict (capOmega S)) :=
    integrable_frobeniusPairing_of_frob hSc2_frob
      (cartesianFrobenius.toContinuousLinearMap.comp_memLp' (Lp.memLp (gProj v)))
  have hPt : ∀ y : Cartesian,
      frobeniusPairing (stress S.η (S.p y) (S.G y) + S.Φ_eff y)
          ((fderiv ℝ C.θ_phys y).smulRight (vProj v (H.symm y)) +
            C.θ_phys y • ((gProj v (H.symm y)).comp (physShiftInvLin S.a C.ζ t (H.symm y)))) =
        frobeniusPairing (stress S.η (S.p y) (S.G y) + C.η_mid y • S.Φ_eff y)
            ((fderiv ℝ C.θ_phys y).smulRight (vProj v y)) +
          frobeniusPairing (C.θ_phys y • S.Φ_eff y)
            ((gProj v (H.symm y)).comp (physShiftInvLin S.a C.ζ t (H.symm y))) +
          frobeniusPairing
            (stress S.η (C.θ_phys y * S.p y) (cutoffDerivative C.θ_phys S.u S.G y))
            ((gProj v (H.symm y)).comp (physShiftInvLin S.a C.ζ t (H.symm y))) -
          frobeniusPairing
            ((2 * S.η) • strain ((fderiv ℝ C.θ_phys y).smulRight (S.u y))) (gProj v y) :=
    fun y =>
      mixedEq_pt S.η (S.p y) (S.u y) (vProj v (H.symm y)) (vProj v y) (S.G y)
        (gProj v (H.symm y)) (gProj v y) (S.Φ_eff y) (physShiftInvLin S.a C.ζ t (H.symm y))
        C.θ_phys C.η_mid y (fun hy => C.hEtaOnThetaSelf y hy)
        (fun hD => ⟨congrArg (vProj v) (hNotFixed y hD).1,
          congrArg (gProj v) (hNotFixed y hD).1, (hNotFixed y hD).2⟩)
  exact (integral_congr_ae (Eventually.of_forall hPt)).trans
    ((integral_sub
        ((hI₁.add hI₂).add hI₃ :
          Integrable (fun y =>
            frobeniusPairing (stress S.η (S.p y) (S.G y) + C.η_mid y • S.Φ_eff y)
                ((fderiv ℝ C.θ_phys y).smulRight (vProj v y)) +
              frobeniusPairing (C.θ_phys y • S.Φ_eff y)
                ((gProj v (H.symm y)).comp (physShiftInvLin S.a C.ζ t (H.symm y))) +
              frobeniusPairing
                (stress S.η (C.θ_phys y * S.p y) (cutoffDerivative C.θ_phys S.u S.G y))
                ((gProj v (H.symm y)).comp (physShiftInvLin S.a C.ζ t (H.symm y))))
            (volume.restrict (capOmega S)))
        hI₄).trans
      (congrArg
        (fun x => x - ∫ y in capOmega S,
          frobeniusPairing ((2 * S.η) • strain ((fderiv ℝ C.θ_phys y).smulRight (S.u y)))
            (gProj v y))
        ((integral_add
          (hI₁.add hI₂ :
            Integrable (fun y =>
              frobeniusPairing (stress S.η (S.p y) (S.G y) + C.η_mid y • S.Φ_eff y)
                  ((fderiv ℝ C.θ_phys y).smulRight (vProj v y)) +
                frobeniusPairing (C.θ_phys y • S.Φ_eff y)
                  ((gProj v (H.symm y)).comp (physShiftInvLin S.a C.ζ t (H.symm y))))
              (volume.restrict (capOmega S)))
          hI₃).trans
          (congrArg
            (fun x => x + ∫ y in capOmega S,
              frobeniusPairing
                (stress S.η (C.θ_phys y * S.p y) (cutoffDerivative C.θ_phys S.u S.G y))
                ((gProj v (H.symm y)).comp (physShiftInvLin S.a C.ζ t (H.symm y))))
            (integral_add hI₁ hI₂)))))

private theorem momOp_eval {S : CapWeakSetup} (O : CapWeakOps S) (t : Transverse)
    (w : CapVelocity (capOmega S)) (q : Lemma02ZeroTrace.ScalarLp (capOmega S))
    (v : CapVelocity (capOmega S)) :
    O.momOp t (w, q) v =
      innerPairCLM_eval (O.strain_J t) (O.V_frob t) w v +
        innerPairCLM_eval O.shift_op O.shift_op w v +
        innerPairCLM_eval (O.pres_J t) (O.V_frob t) q v :=
  (congrFun (congrArg DFunLike.coe (O.momOp_apply t w q)) v).trans
    ((add_apply _ _ v).trans
      (congrArg (· + innerPairCLM_eval (O.pres_J t) (O.V_frob t) q v)
        (add_apply _ _ v)))

private theorem rhsMom_eval {S : CapWeakSetup} (R : CapWeakRhs S) (t : Transverse)
    (v : CapVelocity (capOmega S)) :
    R.rhsMom t v =
      innerVecCLM (lpTopToL2 R.O.C.hΩ_bnd (R.O.f_top t))
          (Lemma05CapHilbert.velocityProjection (capOmega S)) v -
        innerVecCLM (lpTopToL2 R.O.C.hΩ_bnd (R.O.Φ_top t)) (R.O.V_frob t) v -
        R.rhsConst₁ v + R.rhsConst₂ v :=
  (congrFun (congrArg DFunLike.coe (R.rhsMom_eq t)) v).trans
    ((add_apply _ _ v).trans
      (congrArg (· + R.rhsConst₂ v)
        ((sub_apply _ _ v).trans
          (congrArg (· - R.rhsConst₁ v) (sub_apply _ _ v)))))

private theorem mixedEq_mom {S : CapWeakSetup} (R : CapWeakRhs S)
    {t : Transverse} (ht : t ∈ ball (0 : Transverse) R.O.C.δ_t)
    (v : CapVelocity (capOmega S)) :
    R.O.momOp t (R.sol_vel t, R.sol_pres t) v = R.rhsMom t v := by
  have hMom :
      R.rhsConst₁ v +
          innerVecCLM (lpTopToL2 R.O.C.hΩ_bnd (R.O.Φ_top t)) (R.O.V_frob t) v +
          (innerPairCLM_eval (R.O.strain_J t) (R.O.V_frob t) (R.sol_vel t) v +
            innerPairCLM_eval (R.O.pres_J t) (R.O.V_frob t) (R.sol_pres t) v) -
          R.rhsConst₂ v =
        innerVecCLM (lpTopToL2 R.O.C.hΩ_bnd (R.O.f_top t))
          (Lemma05CapHilbert.velocityProjection (capOmega S)) v :=
    (congrArg₂ (· - ·)
      (congrArg₂ (· + ·)
        (congrArg₂ (· + ·) (mixedEq_I1 R v).symm (mixedEq_I2 R ht v).symm)
        (mixedEq_I3 R ht v).symm)
      (mixedEq_I4 R v).symm).trans
      ((mixedEq_LHS_split R ht v).symm.trans ((weakMomentum_cap R ht v).trans (mixedEq_rhsF R ht v)))
  have hAlg : ∀ a₁ a₂ a₃ a₄ a₅ a₆ : ℝ,
      a₁ + a₂ + (a₃ + a₄) - a₅ = a₆ → a₃ + 0 + a₄ = a₆ - a₂ - a₁ + a₅ := fun _ _ _ _ _ _ h => by
    linarith
  have hL := (momOp_eval R.O t (R.sol_vel t) (R.sol_pres t) v).trans
    (congrArg
      (fun b => innerPairCLM_eval (R.O.strain_J t) (R.O.V_frob t) (R.sol_vel t) v + b +
        innerPairCLM_eval (R.O.pres_J t) (R.O.V_frob t) (R.sol_pres t) v)
      (mixedEq_shiftZero R ht v))
  exact hL.trans ((hAlg _ _ _ _ _ _ hMom).trans (rhsMom_eval R t v).symm)

private theorem mixedEq {S : CapWeakSetup} (R : CapWeakRhs S) :
    ∀ t ∈ ball (0 : Transverse) R.O.C.δ_t,
      R.O.mixedOp t (R.sol_vel t, R.sol_pres t) = (R.rhsMom t, R.rhsDiv t) := by
  intro t ht
  rw [R.O.mixedOp_eq_prod t, ContinuousLinearMap.prod_apply]
  exact Prod.ext (ContinuousLinearMap.ext (mixedEq_mom R ht)) (mixedEq_div R ht)
private abbrev CapMixedDomain (Ω : Set Cartesian) :=
  CapVelocity Ω × Lemma02ZeroTrace.ScalarLp Ω

private abbrev CapMixedCodomain (Ω : Set Cartesian) :=
  (CapVelocity Ω →L[ℝ] ℝ) × Lemma02ZeroTrace.ScalarLp Ω

private noncomputable def pairBilin_CLM
    {E A B H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (P : E →L[ℝ] B) (L₀ : (A →L[ℝ] ℝ) →L[ℝ] E) :
    (B →L[ℝ] H) × (A →L[ℝ] H) → (E →L[ℝ] E) :=
  fun p => L₀.comp ((innerPairCLM_eval p.1 p.2).comp P)

private theorem contDiffAt_pairBilin_CLM
    {E A B H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (P : E →L[ℝ] B) (L₀ : (A →L[ℝ] ℝ) →L[ℝ] E)
    {f₁ : Transverse → B →L[ℝ] H} {f₂ : Transverse → A →L[ℝ] H}
    (hf₁ : ContDiffAt ℝ ∞ f₁ 0) (hf₂ : ContDiffAt ℝ ∞ f₂ 0) :
    ContDiffAt ℝ ∞ (fun t => pairBilin_CLM P L₀ (f₁ t, f₂ t)) 0 := by
  have hBound (L₁ : B →L[ℝ] H) (L₂ : A →L[ℝ] H) :
      ‖pairBilin_CLM P L₀ (L₁, L₂)‖ ≤ (‖L₀‖ * ‖P‖ + 1) * ‖L₁‖ * ‖L₂‖ := by
    calc
      ‖pairBilin_CLM P L₀ (L₁, L₂)‖
          = ‖L₀.comp ((innerPairCLM_eval L₁ L₂).comp P)‖ := rfl
      _ ≤ ‖L₀‖ * ‖(innerPairCLM_eval L₁ L₂).comp P‖ :=
        ContinuousLinearMap.opNorm_comp_le L₀ ((innerPairCLM_eval L₁ L₂).comp P)
      _ ≤ ‖L₀‖ * (‖innerPairCLM_eval L₁ L₂‖ * ‖P‖) :=
        mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le (innerPairCLM_eval L₁ L₂) P)
          (norm_nonneg L₀)
      _ ≤ ‖L₀‖ * ((‖L₁‖ * ‖L₂‖) * ‖P‖) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (innerPairCLM_eval_norm_le L₁ L₂) (norm_nonneg P))
          (norm_nonneg L₀)
      _ = (‖L₀‖ * ‖P‖) * ‖L₁‖ * ‖L₂‖ := by ring
      _ ≤ (‖L₀‖ * ‖P‖ + 1) * ‖L₁‖ * ‖L₂‖ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg L₁))
        (norm_nonneg L₂)
  have hB : IsBoundedBilinearMap ℝ (pairBilin_CLM P L₀) :=
    { add_left := fun (L₁ L₁' : B →L[ℝ] H) (L₂ : A →L[ℝ] H) => ContinuousLinearMap.ext fun x => by
        simp only [pairBilin_CLM, add_apply, ContinuousLinearMap.comp_apply]
        rw [← L₀.map_add]
        refine congrArg L₀ (ContinuousLinearMap.ext fun y => ?_)
        simp only [add_apply, innerPairCLM_eval_apply, inner_add_left]
      smul_left := fun c (L₁ : B →L[ℝ] H) (L₂ : A →L[ℝ] H) => ContinuousLinearMap.ext fun x => by
        simp only [pairBilin_CLM, smul_apply, ContinuousLinearMap.comp_apply]
        rw [← L₀.map_smul]
        refine congrArg L₀ (ContinuousLinearMap.ext fun y => ?_)
        simp only [smul_apply, innerPairCLM_eval_apply, real_inner_smul_left, smul_eq_mul]
      add_right := fun (L₁ : B →L[ℝ] H) (L₂ L₂' : A →L[ℝ] H) => ContinuousLinearMap.ext fun x => by
        simp only [pairBilin_CLM, add_apply, ContinuousLinearMap.comp_apply]
        rw [← L₀.map_add]
        refine congrArg L₀ (ContinuousLinearMap.ext fun y => ?_)
        simp only [add_apply, innerPairCLM_eval_apply, inner_add_right]
      smul_right := fun c (L₁ : B →L[ℝ] H) (L₂ : A →L[ℝ] H) => ContinuousLinearMap.ext fun x => by
        simp only [pairBilin_CLM, smul_apply, ContinuousLinearMap.comp_apply]
        rw [← L₀.map_smul]
        refine congrArg L₀ (ContinuousLinearMap.ext fun y => ?_)
        simp only [smul_apply, innerPairCLM_eval_apply, real_inner_smul_right, smul_eq_mul]
      bound := ⟨‖L₀‖ * ‖P‖ + 1, by positivity, hBound⟩ }
  exact hB.contDiff.contDiffAt.comp 0 (hf₁.prodMk hf₂)

private theorem contDiffAt_innerPair_comp
    {E A B H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (P : E →L[ℝ] B) (L₀ : (A →L[ℝ] ℝ) →L[ℝ] E)
    {f₁ : Transverse → B →L[ℝ] H} {f₂ : Transverse → A →L[ℝ] H}
    (hf₁ : ContDiffAt ℝ ∞ f₁ 0) (hf₂ : ContDiffAt ℝ ∞ f₂ 0) :
    ContDiffAt ℝ ∞ (fun t => L₀.comp ((innerPairCLM_eval (f₁ t) (f₂ t)).comp P)) 0 :=
  contDiffAt_pairBilin_CLM P L₀ hf₁ hf₂

private theorem clm_comp_prod_mom_split {V Q : Type}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    (L : ((V →L[ℝ] ℝ) × Q) →L[ℝ] (V × Q))
    (M₁ M₂ : V →L[ℝ] (V →L[ℝ] ℝ)) (M₃ : Q →L[ℝ] (V →L[ℝ] ℝ))
    (D : (V × Q) →L[ℝ] Q) :
    L.comp ((((M₁ + M₂).comp (ContinuousLinearMap.fst ℝ V Q)) +
        M₃.comp (ContinuousLinearMap.snd ℝ V Q)).prod D) =
      (L.comp (ContinuousLinearMap.inl ℝ (V →L[ℝ] ℝ) Q)).comp
          (M₁.comp (ContinuousLinearMap.fst ℝ V Q)) +
        (L.comp (ContinuousLinearMap.inl ℝ (V →L[ℝ] ℝ) Q)).comp
          (M₂.comp (ContinuousLinearMap.fst ℝ V Q)) +
        (L.comp (ContinuousLinearMap.inl ℝ (V →L[ℝ] ℝ) Q)).comp
          (M₃.comp (ContinuousLinearMap.snd ℝ V Q)) +
        (L.comp (ContinuousLinearMap.inr ℝ (V →L[ℝ] ℝ) Q)).comp D := by
  refine ContinuousLinearMap.ext fun ⟨w, q⟩ => ?_
  let fstVQ := ContinuousLinearMap.fst ℝ V Q
  let sndVQ := ContinuousLinearMap.snd ℝ V Q
  let e_mom := L.comp (ContinuousLinearMap.inl ℝ (V →L[ℝ] ℝ) Q)
  let e_div := L.comp (ContinuousLinearMap.inr ℝ (V →L[ℝ] ℝ) Q)
  let M := ((M₁ + M₂).comp fstVQ) + (M₃.comp sndVQ)
  have hSplit : (M (w, q), D (w, q)) =
      (M (w, q), (0 : Q)) + ((0 : V →L[ℝ] ℝ), D (w, q)) :=
    Prod.ext (add_zero _).symm (zero_add _).symm
  have hM : M (w, q) = M₁ w + M₂ w + M₃ q := by
    change (((M₁ + M₂).comp fstVQ) + (M₃.comp sndVQ)) (w, q) = _
    rw [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, add_apply]
    rfl
  calc
    (L.comp (M.prod D)) (w, q) = L (M (w, q), D (w, q)) := rfl
    _ = L ((M (w, q), (0 : Q)) + ((0 : V →L[ℝ] ℝ), D (w, q))) := congrArg L hSplit
    _ = e_mom (M (w, q)) + e_div (D (w, q)) := L.map_add _ _
    _ = (e_mom (M₁ w) + e_mom (M₂ w) + e_mom (M₃ q)) + e_div (D (w, q)) := by
        rw [hM, e_mom.map_add, e_mom.map_add]
    _ = _ := rfl

private theorem contDiffAt_four_add {X F : Type}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f g₁ g₂ g₃ g₄ : X → F} {x₀ : X}
    (hEq : ∀ x, f x = g₁ x + g₂ x + g₃ x + g₄ x)
    (h₁ : ContDiffAt ℝ ∞ g₁ x₀) (h₂ : ContDiffAt ℝ ∞ g₂ x₀)
    (h₃ : ContDiffAt ℝ ∞ g₃ x₀) (h₄ : ContDiffAt ℝ ∞ g₄ x₀) :
    ContDiffAt ℝ ∞ f x₀ := by
  have hF : f = fun x => g₁ x + g₂ x + g₃ x + g₄ x := funext hEq
  rw [hF]
  exact ((h₁.add h₂).add h₃).add h₄

private theorem contDiffAt_six_terms {X F : Type}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f a b e : X → F} (c d g : F) {x₀ : X}
    (hEq : ∀ x, f x = a x - b x - c + d + e x + g)
    (ha : ContDiffAt ℝ ∞ a x₀) (hb : ContDiffAt ℝ ∞ b x₀)
    (he : ContDiffAt ℝ ∞ e x₀) :
    ContDiffAt ℝ ∞ f x₀ := by
  have hF : f = fun x => a x - b x - c + d + e x + g := funext hEq
  rw [hF]
  exact (((((ha.sub hb).sub contDiffAt_const).add contDiffAt_const).add he).add
    contDiffAt_const)

private theorem contDiffAt_innerVec_left {E V H₀ H₁ : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup H₀] [NormedSpace ℝ H₀]
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
    (L₀ : (V →L[ℝ] ℝ) →L[ℝ] E) (T : H₀ →L[ℝ] H₁) (P : V →L[ℝ] H₁)
    {f : Transverse → H₀} (hf : ContDiffAt ℝ ∞ f 0) :
    ContDiffAt ℝ ∞ (fun t => L₀ (innerVecCLM (T (f t)) P)) 0 := by
  let g : H₀ → E := fun h => L₀ (innerVecCLM (T h) P)
  have hInnerBound (x : H₁) : ‖innerVecCLM x P‖ ≤ ‖x‖ * ‖P‖ :=
    ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (norm_nonneg x) (norm_nonneg P)) fun v =>
      ((norm_inner_le_norm x (P v)).trans
        (mul_le_mul_of_nonneg_left (P.le_opNorm v) (norm_nonneg x))).trans_eq
        (mul_assoc _ _ _).symm
  have hLin : IsBoundedLinearMap ℝ g :=
    { map_add := fun h₁ h₂ => by
        dsimp only [g]
        rw [T.map_add, (innerVecCLM (V := V) (H := H₁)).map_add, add_apply, L₀.map_add]
      map_smul := fun c h => by
        dsimp only [g]
        rw [T.map_smul, (innerVecCLM (V := V) (H := H₁)).map_smul, smul_apply, L₀.map_smul]
      bound := ⟨‖L₀‖ * ‖T‖ * ‖P‖ + 1, by positivity, fun h => by
        calc
          ‖g h‖ ≤ ‖L₀‖ * ‖innerVecCLM (T h) P‖ := L₀.le_opNorm _
          _ ≤ ‖L₀‖ * (‖T h‖ * ‖P‖) :=
            mul_le_mul_of_nonneg_left (hInnerBound (T h)) (norm_nonneg L₀)
          _ ≤ ‖L₀‖ * ((‖T‖ * ‖h‖) * ‖P‖) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right (T.le_opNorm h) (norm_nonneg P)) (norm_nonneg L₀)
          _ = (‖L₀‖ * ‖T‖ * ‖P‖) * ‖h‖ := by ring
          _ ≤ (‖L₀‖ * ‖T‖ * ‖P‖ + 1) * ‖h‖ :=
            mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg h)⟩ }
  exact hLin.contDiff.contDiffAt.comp 0 hf

private theorem contDiffAt_innerVec_pair {E V H₀ H₁ : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup H₀] [NormedSpace ℝ H₀]
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
    (L₀ : (V →L[ℝ] ℝ) →L[ℝ] E) (T : H₀ →L[ℝ] H₁)
    {f : Transverse → H₀} {P : Transverse → V →L[ℝ] H₁}
    (hf : ContDiffAt ℝ ∞ f 0) (hP : ContDiffAt ℝ ∞ P 0) :
    ContDiffAt ℝ ∞ (fun t => L₀ (innerVecCLM (T (f t)) (P t))) 0 := by
  let b : H₀ × (V →L[ℝ] H₁) → E := fun p => L₀ (innerVecCLM (T p.1) p.2)
  have hInnerBound (x : H₁) (Q : V →L[ℝ] H₁) : ‖innerVecCLM x Q‖ ≤ ‖x‖ * ‖Q‖ :=
    ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (norm_nonneg x) (norm_nonneg Q)) fun v =>
      ((norm_inner_le_norm x (Q v)).trans
        (mul_le_mul_of_nonneg_left (Q.le_opNorm v) (norm_nonneg x))).trans_eq
        (mul_assoc _ _ _).symm
  have hB : IsBoundedBilinearMap ℝ b :=
    { add_left := fun h₁ h₂ Q => by
        dsimp only [b]
        rw [T.map_add, (innerVecCLM (V := V) (H := H₁)).map_add, add_apply, L₀.map_add]
      smul_left := fun c h Q => by
        dsimp only [b]
        rw [T.map_smul, (innerVecCLM (V := V) (H := H₁)).map_smul, smul_apply, L₀.map_smul]
      add_right := fun h Q₁ Q₂ => by
        dsimp only [b]
        rw [(innerVecCLM (T h)).map_add, L₀.map_add]
      smul_right := fun c h Q => by
        dsimp only [b]
        rw [(innerVecCLM (T h)).map_smul, L₀.map_smul]
      bound := ⟨‖L₀‖ * ‖T‖ + 1, by positivity, fun h Q => by
        calc
          ‖b (h, Q)‖ ≤ ‖L₀‖ * ‖innerVecCLM (T h) Q‖ := L₀.le_opNorm _
          _ ≤ ‖L₀‖ * (‖T h‖ * ‖Q‖) :=
            mul_le_mul_of_nonneg_left (hInnerBound (T h) Q) (norm_nonneg L₀)
          _ ≤ ‖L₀‖ * ((‖T‖ * ‖h‖) * ‖Q‖) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right (T.le_opNorm h) (norm_nonneg Q)) (norm_nonneg L₀)
          _ = (‖L₀‖ * ‖T‖) * ‖h‖ * ‖Q‖ := by ring
          _ ≤ (‖L₀‖ * ‖T‖ + 1) * ‖h‖ * ‖Q‖ :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg h))
              (norm_nonneg Q)⟩ }
  exact hB.contDiff.contDiffAt.comp 0 (hf.prodMk hP)

private theorem clm_rhs_split {V Q : Type}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    (L : ((V →L[ℝ] ℝ) × Q) →L[ℝ] (V × Q))
    (a b c d : V →L[ℝ] ℝ) (x y : Q) :
    L (a - b - c + d, x + y) =
      (L.comp (ContinuousLinearMap.inl ℝ (V →L[ℝ] ℝ) Q)) a -
        (L.comp (ContinuousLinearMap.inl ℝ (V →L[ℝ] ℝ) Q)) b -
        (L.comp (ContinuousLinearMap.inl ℝ (V →L[ℝ] ℝ) Q)) c +
        (L.comp (ContinuousLinearMap.inl ℝ (V →L[ℝ] ℝ) Q)) d +
        (L.comp (ContinuousLinearMap.inr ℝ (V →L[ℝ] ℝ) Q)) x +
        (L.comp (ContinuousLinearMap.inr ℝ (V →L[ℝ] ℝ) Q)) y := by
  let e_mom := L.comp (ContinuousLinearMap.inl ℝ (V →L[ℝ] ℝ) Q)
  let e_div := L.comp (ContinuousLinearMap.inr ℝ (V →L[ℝ] ℝ) Q)
  have hSplit : (a - b - c + d, x + y) =
      (a - b - c + d, (0 : Q)) + ((0 : V →L[ℝ] ℝ), x + y) :=
    Prod.ext (add_zero _).symm (zero_add _).symm
  calc
    L (a - b - c + d, x + y) = L ((a - b - c + d, 0) + (0, x + y)) := congrArg L hSplit
    _ = e_mom (a - b - c + d) + e_div (x + y) := L.map_add _ _
    _ = (e_mom a - e_mom b - e_mom c + e_mom d) + (e_div x + e_div y) := by
        rw [e_mom.map_add, e_mom.map_sub, e_mom.map_sub, e_div.map_add]
    _ = _ := (add_assoc _ _ _).symm

private theorem clm_comp_prod_mom_split_of {V Q : Type}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    (L : ((V →L[ℝ] ℝ) × Q) →L[ℝ] (V × Q))
    {e_mom : (V →L[ℝ] ℝ) →L[ℝ] (V × Q)}
    (he_mom : e_mom = L.comp (ContinuousLinearMap.inl ℝ (V →L[ℝ] ℝ) Q))
    {e_div : Q →L[ℝ] (V × Q)}
    (he_div : e_div = L.comp (ContinuousLinearMap.inr ℝ (V →L[ℝ] ℝ) Q))
    {fstVQ : (V × Q) →L[ℝ] V} (hfst : fstVQ = ContinuousLinearMap.fst ℝ V Q)
    {sndVQ : (V × Q) →L[ℝ] Q} (hsnd : sndVQ = ContinuousLinearMap.snd ℝ V Q)
    (M₁ M₂ : V →L[ℝ] (V →L[ℝ] ℝ)) (M₃ : Q →L[ℝ] (V →L[ℝ] ℝ))
    (D : (V × Q) →L[ℝ] Q) :
    L.comp ((((M₁ + M₂).comp (ContinuousLinearMap.fst ℝ V Q)) +
        M₃.comp (ContinuousLinearMap.snd ℝ V Q)).prod D) =
      e_mom.comp (M₁.comp fstVQ) + e_mom.comp (M₂.comp fstVQ) +
        e_mom.comp (M₃.comp sndVQ) + e_div.comp D := by
  rw [he_mom, he_div, hfst, hsnd]
  exact clm_comp_prod_mom_split L M₁ M₂ M₃ D

private theorem clm_rhs_split_of {V Q : Type}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    (L : ((V →L[ℝ] ℝ) × Q) →L[ℝ] (V × Q))
    {e_mom : (V →L[ℝ] ℝ) →L[ℝ] (V × Q)}
    (he_mom : e_mom = L.comp (ContinuousLinearMap.inl ℝ (V →L[ℝ] ℝ) Q))
    {e_div : Q →L[ℝ] (V × Q)}
    (he_div : e_div = L.comp (ContinuousLinearMap.inr ℝ (V →L[ℝ] ℝ) Q))
    (a b c d : V →L[ℝ] ℝ) (x y : Q) :
    L (a - b - c + d, x + y) =
      e_mom a - e_mom b - e_mom c + e_mom d + e_div x + e_div y := by
  rw [he_mom, he_div]
  exact clm_rhs_split L a b c d x y

private noncomputable def capFstVQ (Ω : Set Cartesian) :
    CapMixedDomain Ω →L[ℝ] CapVelocity Ω :=
  ContinuousLinearMap.fst ℝ (CapVelocity Ω) (Lemma02ZeroTrace.ScalarLp Ω)

private noncomputable def capSndVQ (Ω : Set Cartesian) :
    CapMixedDomain Ω →L[ℝ] Lemma02ZeroTrace.ScalarLp Ω :=
  ContinuousLinearMap.snd ℝ (CapVelocity Ω) (Lemma02ZeroTrace.ScalarLp Ω)

private noncomputable def capEMom {Ω : Set Cartesian}
    (e₀ : CapMixedDomain Ω ≃L[ℝ] CapMixedCodomain Ω) :
    (CapVelocity Ω →L[ℝ] ℝ) →L[ℝ] CapMixedDomain Ω :=
  (e₀.symm : CapMixedCodomain Ω →L[ℝ] CapMixedDomain Ω).comp
    (ContinuousLinearMap.inl ℝ (CapVelocity Ω →L[ℝ] ℝ) (Lemma02ZeroTrace.ScalarLp Ω))

private noncomputable def capEDiv {Ω : Set Cartesian}
    (e₀ : CapMixedDomain Ω ≃L[ℝ] CapMixedCodomain Ω) :
    Lemma02ZeroTrace.ScalarLp Ω →L[ℝ] CapMixedDomain Ω :=
  (e₀.symm : CapMixedCodomain Ω →L[ℝ] CapMixedDomain Ω).comp
    (ContinuousLinearMap.inr ℝ (CapVelocity Ω →L[ℝ] ℝ) (Lemma02ZeroTrace.ScalarLp Ω))

private theorem capFstVQ_eq (Ω : Set Cartesian) :
    capFstVQ Ω = ContinuousLinearMap.fst ℝ (CapVelocity Ω) (Lemma02ZeroTrace.ScalarLp Ω) := rfl

private theorem capSndVQ_eq (Ω : Set Cartesian) :
    capSndVQ Ω = ContinuousLinearMap.snd ℝ (CapVelocity Ω) (Lemma02ZeroTrace.ScalarLp Ω) := rfl

private theorem capEMom_eq {Ω : Set Cartesian}
    (e₀ : CapMixedDomain Ω ≃L[ℝ] CapMixedCodomain Ω) :
    capEMom e₀ = (e₀.symm : CapMixedCodomain Ω →L[ℝ] CapMixedDomain Ω).comp
      (ContinuousLinearMap.inl ℝ (CapVelocity Ω →L[ℝ] ℝ) (Lemma02ZeroTrace.ScalarLp Ω)) := rfl

private theorem capEDiv_eq {Ω : Set Cartesian}
    (e₀ : CapMixedDomain Ω ≃L[ℝ] CapMixedCodomain Ω) :
    capEDiv e₀ = (e₀.symm : CapMixedCodomain Ω →L[ℝ] CapMixedDomain Ω).comp
      (ContinuousLinearMap.inr ℝ (CapVelocity Ω →L[ℝ] ℝ) (Lemma02ZeroTrace.ScalarLp Ω)) := rfl

private theorem solCont_T_eq {S : CapWeakSetup} (O : CapWeakOps S)
    (e₀ : CapMixedDomain (capOmega S) ≃L[ℝ] CapMixedCodomain (capOmega S)) (t : Transverse) :
    (e₀.symm : CapMixedCodomain (capOmega S) →L[ℝ] CapMixedDomain (capOmega S)).comp
        (O.mixedOp t) =
      (capEMom e₀).comp ((innerPairCLM_eval (O.strain_J t) (O.V_frob t)).comp
          (capFstVQ (capOmega S))) +
        (capEMom e₀).comp ((innerPairCLM_eval O.shift_op O.shift_op).comp
          (capFstVQ (capOmega S))) +
        (capEMom e₀).comp ((innerPairCLM_eval (O.pres_J t) (O.V_frob t)).comp
          (capSndVQ (capOmega S))) +
        (capEDiv e₀).comp ((divergenceOfCLM.compLpL 2 (volume.restrict (capOmega S))).comp
          ((O.B_op t).comp (capFstVQ (capOmega S)))) := by
  have hDivOp : O.divOp t =
      (divergenceOfCLM.compLpL 2 (volume.restrict (capOmega S))).comp
        ((O.B_op t).comp (capFstVQ (capOmega S))) :=
    (O.divOp_eq t).trans
      (congrArg ((divergenceOfCLM.compLpL 2 (volume.restrict (capOmega S))).comp)
        (congrArg ((O.B_op t).comp) (capFstVQ_eq (capOmega S)).symm))
  have hOp :=
    (O.mixedOp_eq_prod t).trans (congrArg₂ ContinuousLinearMap.prod (O.momOp_eq_sum t) hDivOp)
  exact (congrArg
      ((e₀.symm : CapMixedCodomain (capOmega S) →L[ℝ] CapMixedDomain (capOmega S)).comp) hOp).trans
    (clm_comp_prod_mom_split_of
      (e₀.symm : CapMixedCodomain (capOmega S) →L[ℝ] CapMixedDomain (capOmega S))
      (capEMom_eq e₀) (capEDiv_eq e₀) (capFstVQ_eq (capOmega S)) (capSndVQ_eq (capOmega S))
      _ _ _ _)

private theorem solCont_T_cd {S : CapWeakSetup} (O : CapWeakOps S)
    (e₀ : CapMixedDomain (capOmega S) ≃L[ℝ] CapMixedCodomain (capOmega S)) :
    ContDiffAt ℝ ∞
      (fun t => (e₀.symm : CapMixedCodomain (capOmega S) →L[ℝ] CapMixedDomain (capOmega S)).comp
        (O.mixedOp t)) 0 := by
  have h1 := contDiffAt_innerPair_comp (capFstVQ (capOmega S)) (capEMom e₀)
    O.hstrain_J_cd O.hV_frob_cd
  have h2 : ContDiffAt ℝ ∞ (fun _ : Transverse =>
      (capEMom e₀).comp ((innerPairCLM_eval O.shift_op O.shift_op).comp
        (capFstVQ (capOmega S)))) 0 := contDiffAt_const
  have h3 := contDiffAt_innerPair_comp (capSndVQ (capOmega S)) (capEMom e₀)
    O.hpres_J_cd O.hV_frob_cd
  have h4 := contDiffAt_postD (capEDiv e₀)
    (divergenceOfCLM.compLpL 2 (volume.restrict (capOmega S)))
    (Lemma05CapHilbert.operatorGradientProjection (capOmega S))
    (capFstVQ (capOmega S)) O.hB_top_cd
  exact contDiffAt_four_add (solCont_T_eq O e₀) h1 h2 h3 h4

private theorem solCont_rhs_eq {S : CapWeakSetup} (R : CapWeakRhs S)
    (e₀ : CapMixedDomain (capOmega S) ≃L[ℝ] CapMixedCodomain (capOmega S)) (t : Transverse) :
    e₀.symm (R.rhsMom t, R.rhsDiv t) =
      capEMom e₀ (innerVecCLM (lpTopToL2 R.O.C.hΩ_bnd (F := Cartesian) (R.O.f_top t))
          (Lemma05CapHilbert.velocityProjection (capOmega S))) -
        capEMom e₀ (innerVecCLM
            (lpTopToL2 R.O.C.hΩ_bnd (F := Lemma01ZeroTraceGraph.FrobeniusGradient) (R.O.Φ_top t))
            (R.O.V_frob t)) -
        capEMom e₀ R.rhsConst₁ + capEMom e₀ R.rhsConst₂ +
        capEDiv e₀ (lpTopToL2 R.O.C.hΩ_bnd (F := ℝ) (R.O.d_top t)) +
        capEDiv e₀ (R.div_err_mem.toLp _) := by
  have hPair : (R.rhsMom t, R.rhsDiv t) =
      (innerVecCLM (lpTopToL2 R.O.C.hΩ_bnd (F := Cartesian) (R.O.f_top t))
          (Lemma05CapHilbert.velocityProjection (capOmega S)) -
        innerVecCLM
          (lpTopToL2 R.O.C.hΩ_bnd (F := Lemma01ZeroTraceGraph.FrobeniusGradient) (R.O.Φ_top t))
          (R.O.V_frob t) -
        R.rhsConst₁ + R.rhsConst₂,
      lpTopToL2 R.O.C.hΩ_bnd (F := ℝ) (R.O.d_top t) + R.div_err_mem.toLp _) :=
    Prod.ext (R.rhsMom_eq t) (R.rhsDiv_eq t)
  exact (congrArg e₀.symm hPair).trans
    (clm_rhs_split_of
      (e₀.symm : CapMixedCodomain (capOmega S) →L[ℝ] CapMixedDomain (capOmega S))
      (capEMom_eq e₀) (capEDiv_eq e₀) _ _ _ _ _ _)

private theorem solCont_rhs_cd {S : CapWeakSetup} (R : CapWeakRhs S)
    (e₀ : CapMixedDomain (capOmega S) ≃L[ℝ] CapMixedCodomain (capOmega S)) :
    ContDiffAt ℝ ∞ (fun t => e₀.symm (R.rhsMom t, R.rhsDiv t)) 0 := by
  have hF_cd := contDiffAt_innerVec_left (capEMom e₀)
    (lpTopToL2 R.O.C.hΩ_bnd (F := Cartesian))
    (Lemma05CapHilbert.velocityProjection (capOmega S)) R.O.hf_top_cd
  have hΦ_cd := contDiffAt_innerVec_pair (capEMom e₀)
    (lpTopToL2 R.O.C.hΩ_bnd (F := Lemma01ZeroTraceGraph.FrobeniusGradient))
    R.O.hΦ_top_cd R.O.hV_frob_cd
  have hD_cd : ContDiffAt ℝ ∞ (fun t =>
      capEDiv e₀ (lpTopToL2 R.O.C.hΩ_bnd (F := ℝ) (R.O.d_top t))) 0 :=
    ((capEDiv e₀).comp (lpTopToL2 R.O.C.hΩ_bnd (F := ℝ))).contDiff.contDiffAt.comp 0
      R.O.hd_top_cd
  exact contDiffAt_six_terms _ _ _ (solCont_rhs_eq R e₀) hF_cd hΦ_cd hD_cd

private theorem solCont_of_cd {E G : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (e₀ : E ≃L[ℝ] G) (δ : ℝ) (hδ : 0 < δ)
    (M : Transverse → (E →L[ℝ] G))
    (hM0 : (e₀ : E →L[ℝ] G) = M 0)
    (hM_cd : ContDiffAt ℝ ∞ (fun t => (e₀.symm : G →L[ℝ] E).comp (M t)) 0)
    (r : Transverse → G)
    (hr_cd : ContDiffAt ℝ ∞ (fun t => e₀.symm (r t)) 0)
    (u : Transverse → E)
    (hEq : ∀ t ∈ ball (0 : Transverse) δ, M t (u t) = r t) :
    ContDiffAt ℝ ∞ u 0 := by
  let T : Transverse → (E →L[ℝ] E) := fun t => (e₀.symm : G →L[ℝ] E).comp (M t)
  have hT_zero : T 0 = ContinuousLinearMap.id ℝ E := by
    change (e₀.symm : G →L[ℝ] E).comp (M 0) = ContinuousLinearMap.id ℝ E
    rw [← hM0]
    exact ContinuousLinearMap.ext fun x => e₀.symm_apply_apply x
  have hT_inv0 : (T 0).IsInvertible := by
    rw [hT_zero]
    exact ⟨ContinuousLinearEquiv.refl ℝ E, rfl⟩
  have hUnit0 : IsUnit (T 0) := by rw [hT_zero]; exact isUnit_one
  have hUnit : ∀ᶠ t in 𝓝 (0 : Transverse), IsUnit (T t) :=
    hM_cd.continuousAt.eventually (Units.isOpen.mem_nhds hUnit0)
  have hBall : ∀ᶠ t in 𝓝 (0 : Transverse), t ∈ ball (0 : Transverse) δ :=
    isOpen_ball.mem_nhds (mem_ball_self hδ)
  have hEv : u =ᶠ[𝓝 (0 : Transverse)] fun t => (T t).inverse (e₀.symm (r t)) := by
    filter_upwards [hBall, hUnit] with t htB ⟨u₀, hu₀⟩
    have hU_inv : (T t).IsInvertible := by
      rw [← hu₀]
      exact ContinuousLinearMap.IsInvertible.of_inverse u₀.mul_inv u₀.inv_mul
    have hApply : T t (u t) = e₀.symm (r t) := by
      change e₀.symm (M t (u t)) = e₀.symm (r t)
      rw [hEq t htB]
    rw [← hApply, hU_inv.inverse_apply_self]
  have hInv_cont : ContDiffAt ℝ ∞ (fun t => (T t).inverse) 0 :=
    hT_inv0.contDiffAt_map_inverse.comp 0 hM_cd
  exact (hInv_cont.clm_apply hr_cd).congr_of_eventuallyEq hEv

private theorem solCont {S : CapWeakSetup} (R : CapWeakRhs S) :
    ContDiffAt ℝ ∞ (fun t => (R.sol_vel t, R.sol_pres t)) 0 := by
  rcases R.O.invZero with ⟨e₀, he₀⟩
  exact solCont_of_cd e₀ R.O.C.δ_t R.O.C.hδ_t R.O.mixedOp he₀
    (solCont_T_cd R.O e₀) (fun t => (R.rhsMom t, R.rhsDiv t))
    (solCont_rhs_cd R e₀) (fun t => (R.sol_vel t, R.sol_pres t)) R.mixedEq

end CapWeakRhs

noncomputable def CapWeakPack.build (S : CapWeakSetup) : CapWeakPack S :=
  let R := CapWeakRhs.build S
  let C := R.O.C
  { Ω_core := capOmega S
    hΩ_eq := rfl
    hΩ_open := C.hΩ_open
    hΩ_bnd := C.hΩ_bnd
    ζ := C.ζ
    hζ_cd := C.hζ_cd
    hζ_one := C.hζ_one
    hζ_supp := C.hζ_supp
    M_ζ := C.M_ζ
    hM_ζ := C.hM_ζ
    hM_ζ_pos := C.hM_ζ_pos
    δ_t := C.δ_t
    hδ_t := C.hδ_t
    hδ_bound := C.hδ_bound
    θ_flat := C.θ_flat
    hθ_flat_cd := C.hθ_cd
    hθ_flat_one := C.hθ_one
    hθ_flat_supp := C.hθ_supp
    θ_phys := C.θ_phys
    hθ_phys_eq := fun _ => rfl
    sol_vel := R.sol_vel
    sol_pres := R.sol_pres
    hSol_cont := R.solCont
    hSol_vel_ae := R.hSol_vel_ae
    hSol_grad_ae := R.hSol_grad_ae
    hSol_pres_ae := R.hSol_pres_ae }

end CapWeakExtension

end

end Section3

/-! ## Section 4: Tangential differentiation and normal iterative recovery -/

section TangentialAndNormalRegularity

open TangentialDiffeo CapWeakExtension

noncomputable section

private theorem horizVecL_norm (t : Transverse) : ‖horizVecL t‖ = ‖t‖ := by
  have hSq : ‖horizVecL t‖ ^ 2 = ‖t‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, Fin.sum_univ_two]
    simp [Real.norm_eq_abs, sq_abs]
  nlinarith [norm_nonneg (horizVecL t), norm_nonneg t]

private theorem tsupport_testDerivative_subset {W : Opens Cartesian} (i : Fin 3) (φ : 𝓓(W, ℝ)) :
    tsupport (testDerivative i φ : Cartesian → ℝ) ⊆ tsupport (φ : Cartesian → ℝ) := by
  refine closure_minimal ?_ isClosed_closure
  intro x hx
  by_contra hxNot
  have hEv : (φ : Cartesian → ℝ) =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp hxNot
  have hDerEv : fderiv ℝ (φ : Cartesian → ℝ) =ᶠ[𝓝 x] 0 :=
    (eventually_eventuallyEq_nhds.mpr hEv).mono fun y hy => by
      rw [hy.fderiv_eq]
      exact fderiv_const_apply (0 : ℝ)
  have hVal : (testDerivative i φ : Cartesian → ℝ) x = 0 := by
    simp [testDerivative_apply, hDerEv.eq_of_nhds]
  exact absurd hVal (Function.mem_support.mp hx)

private theorem fderiv_lipschitz_of_contDiff_compactSupport (φ : Cartesian → ℝ)
    (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ) :
    ∃ L : ℝ≥0, ∀ x y : Cartesian, ‖fderiv ℝ φ x - fderiv ℝ φ y‖ ≤ (L : ℝ) * ‖x - y‖ := by
  have hDF_cd : ContDiff ℝ ∞ (fderiv ℝ φ) := hφ.fderiv_right (by simp)
  have hDDF_cd : ContDiff ℝ ∞ (fderiv ℝ (fderiv ℝ φ)) := hDF_cd.fderiv_right (by simp)
  have hDF_supp : HasCompactSupport (fderiv ℝ φ) := hφc.fderiv ℝ
  have hDDF_supp : HasCompactSupport (fderiv ℝ (fderiv ℝ φ)) := hDF_supp.fderiv ℝ
  have hNormDDF : Continuous (fun x => ‖fderiv ℝ (fderiv ℝ φ) x‖) :=
    (continuous_norm (E := Cartesian →L[ℝ] Cartesian →L[ℝ] ℝ)).comp hDDF_cd.continuous
  obtain ⟨B, hB⟩ := hDDF_supp.isCompact.bddAbove_image hNormDDF.continuousOn
  let L : ℝ≥0 := Real.toNNReal (max B 0)
  have hLip : LipschitzWith L (fderiv ℝ φ) := by
    refine lipschitzWith_of_nnnorm_fderiv_le (hDF_cd.differentiable (by simp)) fun x => ?_
    change ‖fderiv ℝ (fderiv ℝ φ) x‖ ≤ (L : ℝ)
    rw [Real.coe_toNNReal _ (le_max_right B 0)]
    by_cases hx : x ∈ tsupport (fderiv ℝ (fderiv ℝ φ))
    · exact (hB ⟨x, hx, rfl⟩).trans (le_max_left B 0)
    · rw [image_eq_zero_of_notMem_tsupport hx]
      exact ContinuousLinearMap.opNorm_le_bound _ (le_max_right B 0) fun _ => by
        simp only [zero_apply, norm_zero]; positivity
  exact ⟨L, fun x y => by simpa only [dist_eq_norm] using hLip.norm_sub_le x y⟩

private noncomputable def shiftedTestIntegral (U : Set Cartesian) (φ g : Cartesian → ℝ)
    (t : Transverse) : ℝ :=
  ∫ z in U, φ (z - horizVecL t) * g z

private theorem integrableOn_shifted_mul {U : Set Cartesian} (hUbnd : Bornology.IsBounded U)
    {g : Cartesian → ℝ} (hg : MemLp g 2 (volume.restrict U))
    {ψ : Cartesian → ℝ} (hψ : Continuous ψ) (hψc : HasCompactSupport ψ) (t : Transverse) :
    Integrable (fun z => ψ (z - horizVecL t) * g z) (volume.restrict U) := by
  let _ : IsFiniteMeasure (volume.restrict U) :=
    isFiniteMeasure_restrict.mpr hUbnd.measure_lt_top.ne
  have hg1 : Integrable g (volume.restrict U) := hg.integrable one_le_two
  obtain ⟨B, hB⟩ := hψc.isCompact.bddAbove_image hψ.continuousOn.norm
  refine Integrable.mono' (hg1.norm.const_mul (max B 0))
    ((hψ.comp (continuous_id.sub continuous_const)).aestronglyMeasurable.mul
      hg.aestronglyMeasurable)
    (Eventually.of_forall fun z => ?_)
  rw [norm_mul]
  have hPz : ‖ψ (z - horizVecL t)‖ ≤ max B 0 := by
    by_cases hz : z - horizVecL t ∈ tsupport ψ
    · exact (hB ⟨_, hz, rfl⟩).trans (le_max_left _ _)
    · rw [image_eq_zero_of_notMem_tsupport hz, norm_zero]
      exact le_max_right _ _
  exact mul_le_mul_of_nonneg_right hPz (norm_nonneg _)

private theorem norm_sub_le_of_mem_segment_cart {x y u : Cartesian}
    (hu : u ∈ segment ℝ x y) : ‖u - x‖ ≤ ‖y - x‖ := by
  rcases (segment_eq_image ℝ x y ▸ hu) with ⟨θ, ⟨hθ0, hθ1⟩, rfl⟩
  have hEq : (fun θ => (1 - θ) • x + θ • y) θ - x = θ • (y - x) := by
    dsimp only
    module
  rw [hEq, norm_smul, Real.norm_eq_abs, abs_of_nonneg hθ0]
  exact mul_le_of_le_one_left (norm_nonneg _) hθ1

private theorem shiftedTestIntegral_hasFDerivAt {W : Opens Cartesian}
    (hWbnd : Bornology.IsBounded (W : Set Cartesian))
    {g : Cartesian → ℝ} (hg : MemLp g 2 (volume.restrict (W : Set Cartesian)))
    {r : ℝ} (hr : 0 < r) (φ : 𝓓(W, ℝ))
    (_hThick : thickening r (tsupport (φ : Cartesian → ℝ)) ⊆ (W : Set Cartesian))
    {t₀ : Transverse} (_ht₀ : t₀ ∈ ball (0 : Transverse) (r / 2)) :
    HasFDerivAt (shiftedTestIntegral (W : Set Cartesian) φ g)
      ((EuclideanSpace.proj (0 : Fin 2) : Transverse →L[ℝ] ℝ).smulRight
          (shiftedTestIntegral (W : Set Cartesian) (-testDerivative 0 φ : 𝓓(W, ℝ)) g t₀) +
        (EuclideanSpace.proj (1 : Fin 2) : Transverse →L[ℝ] ℝ).smulRight
          (shiftedTestIntegral (W : Set Cartesian) (-testDerivative 1 φ : 𝓓(W, ℝ)) g t₀)) t₀ := by
  let _ : IsFiniteMeasure (volume.restrict (W : Set Cartesian)) :=
    isFiniteMeasure_restrict.mpr hWbnd.measure_lt_top.ne
  have hg_int : Integrable g (volume.restrict (W : Set Cartesian)) := hg.integrable one_le_two
  obtain ⟨K_φ, hK_φ⟩ :=
    fderiv_lipschitz_of_contDiff_compactSupport (φ : Cartesian → ℝ) φ.contDiff φ.hasCompactSupport
  let L_t₀ : Transverse →L[ℝ] ℝ :=
    (EuclideanSpace.proj (0 : Fin 2) : Transverse →L[ℝ] ℝ).smulRight
        (shiftedTestIntegral (W : Set Cartesian) (-testDerivative 0 φ : 𝓓(W, ℝ)) g t₀) +
      (EuclideanSpace.proj (1 : Fin 2) : Transverse →L[ℝ] ℝ).smulRight
        (shiftedTestIntegral (W : Set Cartesian) (-testDerivative 1 φ : 𝓓(W, ℝ)) g t₀)
  have hLinEq (h : Transverse) :
      L_t₀ h = ∫ z in (W : Set Cartesian),
        (-fderiv ℝ (φ : Cartesian → ℝ) (z - horizVecL t₀) (horizVecL h)) * g z := by
    have hI0 : Integrable
        (fun z => (-testDerivative 0 φ : 𝓓(W, ℝ)) (z - horizVecL t₀) * g z)
        (volume.restrict (W : Set Cartesian)) :=
      integrableOn_shifted_mul hWbnd hg (-testDerivative 0 φ).continuous
        (-testDerivative 0 φ).hasCompactSupport t₀
    have hI1 : Integrable
        (fun z => (-testDerivative 1 φ : 𝓓(W, ℝ)) (z - horizVecL t₀) * g z)
        (volume.restrict (W : Set Cartesian)) :=
      integrableOn_shifted_mul hWbnd hg (-testDerivative 1 φ).continuous
        (-testDerivative 1 φ).hasCompactSupport t₀
    have hHoriz (z : Cartesian) :
        (-fderiv ℝ (φ : Cartesian → ℝ) (z - horizVecL t₀) (horizVecL h)) * g z =
          h 0 * ((-testDerivative 0 φ : 𝓓(W, ℝ)) (z - horizVecL t₀) * g z) +
            h 1 * ((-testDerivative 1 φ : 𝓓(W, ℝ)) (z - horizVecL t₀) * g z) := by
      have hHv : horizVecL h = h 0 • axis 0 + h 1 • axis 1 := by
        ext k; fin_cases k <;> simp [horizVecL, axis]
      rw [hHv, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      change -(h 0 * testDerivative 0 φ (z - horizVecL t₀) +
        h 1 * testDerivative 1 φ (z - horizVecL t₀)) * g z = _
      simp only [FunLike.coe_neg, Pi.neg_apply]
      ring
    simp_rw [hHoriz]
    rw [integral_add (hI0.const_mul (h 0)) (hI1.const_mul (h 1)), integral_const_mul,
      integral_const_mul]
    simp [L_t₀, shiftedTestIntegral, add_apply, ContinuousLinearMap.smulRight_apply, smul_eq_mul]
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro c hc
  let M : ℝ := (K_φ : ℝ) * ∫ z in (W : Set Cartesian), ‖g z‖
  have hM0 : 0 ≤ M := mul_nonneg K_φ.coe_nonneg (integral_nonneg fun _ => norm_nonneg _)
  let δ' : ℝ := min (r / 2) (c / (M + 1))
  have hδ' : 0 < δ' := lt_min (half_pos hr) (div_pos hc (by linarith))
  filter_upwards [Metric.ball_mem_nhds (0 : Transverse) hδ'] with h hh
  have hh_norm : ‖h‖ < δ' := by simpa only [mem_ball, dist_zero_right] using hh
  have hh_half : ‖h‖ < r / 2 := hh_norm.trans_le (min_le_left _ _)
  have hInt_th : Integrable
      (fun z => (φ : Cartesian → ℝ) (z - horizVecL (t₀ + h)) * g z)
      (volume.restrict (W : Set Cartesian)) :=
    integrableOn_shifted_mul hWbnd hg φ.continuous φ.hasCompactSupport (t₀ + h)
  have hInt_t0 : Integrable
      (fun z => (φ : Cartesian → ℝ) (z - horizVecL t₀) * g z)
      (volume.restrict (W : Set Cartesian)) :=
    integrableOn_shifted_mul hWbnd hg φ.continuous φ.hasCompactSupport t₀
  have hInt_L : Integrable
      (fun z => (-fderiv ℝ (φ : Cartesian → ℝ) (z - horizVecL t₀) (horizVecL h)) * g z)
      (volume.restrict (W : Set Cartesian)) := by
    have hI0 := integrableOn_shifted_mul hWbnd hg (-testDerivative 0 φ).continuous
      (-testDerivative 0 φ).hasCompactSupport t₀
    have hI1 := integrableOn_shifted_mul hWbnd hg (-testDerivative 1 φ).continuous
      (-testDerivative 1 φ).hasCompactSupport t₀
    refine ((hI0.const_mul (h 0)).add (hI1.const_mul (h 1))).congr (Eventually.of_forall fun z => ?_)
    have hHv : horizVecL h = h 0 • axis 0 + h 1 • axis 1 := by
      ext k; fin_cases k <;> simp [horizVecL, axis]
    dsimp only [Pi.add_apply]
    rw [hHv, ContinuousLinearMap.map_add, ContinuousLinearMap.map_smul,
      ContinuousLinearMap.map_smul, smul_eq_mul, smul_eq_mul]
    change _ = -(h 0 * testDerivative 0 φ (z - horizVecL t₀) +
      h 1 * testDerivative 1 φ (z - horizVecL t₀)) * g z
    simp only [FunLike.coe_neg, Pi.neg_apply]
    ring
  have hDiffEq :
      shiftedTestIntegral (W : Set Cartesian) φ g (t₀ + h) -
          shiftedTestIntegral (W : Set Cartesian) φ g t₀ - L_t₀ h =
        ∫ z in (W : Set Cartesian),
          ((φ : Cartesian → ℝ) (z - horizVecL (t₀ + h)) -
              (φ : Cartesian → ℝ) (z - horizVecL t₀) +
              fderiv ℝ (φ : Cartesian → ℝ) (z - horizVecL t₀) (horizVecL h)) * g z := by
    have hI_diff : Integrable
        (fun z => (φ : Cartesian → ℝ) (z - horizVecL (t₀ + h)) * g z -
          (φ : Cartesian → ℝ) (z - horizVecL t₀) * g z) (volume.restrict (W : Set Cartesian)) :=
      hInt_th.sub hInt_t0
    rw [shiftedTestIntegral, shiftedTestIntegral, hLinEq h, ← integral_sub hInt_th hInt_t0,
      ← integral_sub hI_diff hInt_L]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    dsimp only [Pi.sub_apply]
    ring
  have hPtBound : ∀ z : Cartesian,
      ‖((φ : Cartesian → ℝ) (z - horizVecL (t₀ + h)) -
          (φ : Cartesian → ℝ) (z - horizVecL t₀) +
          fderiv ℝ (φ : Cartesian → ℝ) (z - horizVecL t₀) (horizVecL h)) * g z‖ ≤
        ((K_φ : ℝ) * ‖h‖ ^ 2) * ‖g z‖ := by
    intro z
    rw [norm_mul]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    let x₀ := z - horizVecL t₀
    let d := horizVecL h
    have hx_eq : z - horizVecL (t₀ + h) = x₀ - d := by
      simp only [x₀, d, map_add]; abel
    have hMVT := (convex_segment x₀ (x₀ - d)).norm_image_sub_le_of_norm_fderiv_le'
      (f := (φ : Cartesian → ℝ)) (φ := fderiv ℝ (φ : Cartesian → ℝ) x₀)
      (fun u _ => φ.contDiff.differentiable (by simp) u)
      (fun u hu => (hK_φ u x₀).trans
        (mul_le_mul_of_nonneg_left (norm_sub_le_of_mem_segment_cart hu) K_φ.coe_nonneg))
      (left_mem_segment ℝ x₀ (x₀ - d)) (right_mem_segment ℝ x₀ (x₀ - d))
    have hLHS :
        (φ : Cartesian → ℝ) (z - horizVecL (t₀ + h)) - (φ : Cartesian → ℝ) (z - horizVecL t₀) +
            fderiv ℝ (φ : Cartesian → ℝ) (z - horizVecL t₀) (horizVecL h) =
          (φ : Cartesian → ℝ) (x₀ - d) - (φ : Cartesian → ℝ) x₀ -
            fderiv ℝ (φ : Cartesian → ℝ) x₀ ((x₀ - d) - x₀) := by
      have hSub : (x₀ - d) - x₀ = -d := by abel
      rw [hx_eq, hSub, map_neg, sub_neg_eq_add]
    have hSub : (x₀ - d) - x₀ = -d := by abel
    rw [hLHS]
    refine hMVT.trans_eq ?_
    rw [hSub, norm_neg, show ‖d‖ = ‖h‖ from horizVecL_norm h]
    ring
  rw [hDiffEq]
  calc
    ‖∫ z in (W : Set Cartesian), _‖
      ≤ ∫ z in (W : Set Cartesian), ((K_φ : ℝ) * ‖h‖ ^ 2) * ‖g z‖ := by
        refine (norm_integral_le_integral_norm _).trans (integral_mono_of_nonneg ?_ ?_ ?_)
        · exact Eventually.of_forall fun _ => norm_nonneg _
        · exact hg_int.norm.const_mul _
        · exact Eventually.of_forall hPtBound
    _ = ((K_φ : ℝ) * ‖h‖ ^ 2) * ∫ z in (W : Set Cartesian), ‖g z‖ := integral_const_mul _ _
    _ = M * ‖h‖ * ‖h‖ := by simp only [M]; ring
    _ ≤ (M + 1) * (c / (M + 1)) * ‖h‖ := by
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        have h1 : M * ‖h‖ ≤ (M + 1) * ‖h‖ :=
          mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
        have h2 : (M + 1) * ‖h‖ ≤ (M + 1) * (c / (M + 1)) :=
          mul_le_mul_of_nonneg_left (hh_norm.le.trans (min_le_right _ _)) (by linarith)
        exact h1.trans h2
    _ = c * ‖h‖ := by
        have hNe : M + 1 ≠ 0 := by linarith
        field_simp [hNe]

private theorem thickening_mono_set {s t : Set Cartesian} (h : s ⊆ t) (r : ℝ) :
    thickening r s ⊆ thickening r t := fun _ hx =>
  let ⟨y, hy, hxy⟩ := mem_thickening_iff.mp hx
  mem_thickening_iff.mpr ⟨y, h hy, hxy⟩

private theorem shiftedTestIntegral_contDiffOn {W : Opens Cartesian}
    (hWbnd : Bornology.IsBounded (W : Set Cartesian))
    {g : Cartesian → ℝ} (hg : MemLp g 2 (volume.restrict (W : Set Cartesian)))
    {r : ℝ} (hr : 0 < r) :
    ∀ (m : ℕ) (φ : 𝓓(W, ℝ)),
      thickening r (tsupport (φ : Cartesian → ℝ)) ⊆ (W : Set Cartesian) →
      ContDiffOn ℝ m (shiftedTestIntegral (W : Set Cartesian) φ g) (ball (0 : Transverse) (r / 2)) := by
  intro m
  induction m with
  | zero =>
      intro φ hThick
      rw [Nat.cast_zero, contDiffOn_zero]
      intro t ht
      exact (shiftedTestIntegral_hasFDerivAt hWbnd hg hr φ hThick ht).continuousAt.continuousWithinAt
  | succ m ih =>
      intro φ hThick
      rw [Nat.cast_add, Nat.cast_one, contDiffOn_succ_iff_fderiv_of_isOpen isOpen_ball]
      refine ⟨fun t ht => (shiftedTestIntegral_hasFDerivAt hWbnd hg hr φ hThick ht).differentiableAt.differentiableWithinAt,
        by simp, ?_⟩
      have hEq : Set.EqOn (fderiv ℝ (shiftedTestIntegral (W : Set Cartesian) φ g))
          (fun t =>
            (EuclideanSpace.proj (0 : Fin 2) : Transverse →L[ℝ] ℝ).smulRight
                (shiftedTestIntegral (W : Set Cartesian) (-testDerivative 0 φ : 𝓓(W, ℝ)) g t) +
              (EuclideanSpace.proj (1 : Fin 2) : Transverse →L[ℝ] ℝ).smulRight
                (shiftedTestIntegral (W : Set Cartesian) (-testDerivative 1 φ : 𝓓(W, ℝ)) g t))
          (ball (0 : Transverse) (r / 2)) :=
        fun t ht => (shiftedTestIntegral_hasFDerivAt hWbnd hg hr φ hThick ht).fderiv
      refine ContDiffOn.congr ?_ hEq
      have hT0 : thickening r (tsupport ((-testDerivative 0 φ : 𝓓(W, ℝ)) : Cartesian → ℝ)) ⊆
          (W : Set Cartesian) :=
        (thickening_mono_set (by
          rw [FunLike.coe_neg, tsupport_neg]
          exact tsupport_testDerivative_subset 0 φ) r).trans hThick
      have hT1 : thickening r (tsupport ((-testDerivative 1 φ : 𝓓(W, ℝ)) : Cartesian → ℝ)) ⊆
          (W : Set Cartesian) :=
        (thickening_mono_set (by
          rw [FunLike.coe_neg, tsupport_neg]
          exact tsupport_testDerivative_subset 1 φ) r).trans hThick
      let B₀ : ℝ →L[ℝ] (Transverse →L[ℝ] ℝ) :=
        (ContinuousLinearMap.smulRightL ℝ Transverse ℝ) (EuclideanSpace.proj (0 : Fin 2))
      let B₁ : ℝ →L[ℝ] (Transverse →L[ℝ] ℝ) :=
        (ContinuousLinearMap.smulRightL ℝ Transverse ℝ) (EuclideanSpace.proj (1 : Fin 2))
      have hS0 : ContDiffOn ℝ m (fun t => B₀ (shiftedTestIntegral (W : Set Cartesian)
          (-testDerivative 0 φ : 𝓓(W, ℝ)) g t)) (ball (0 : Transverse) (r / 2)) :=
        B₀.contDiff.comp_contDiffOn (ih (-testDerivative 0 φ) hT0)
      have hS1 : ContDiffOn ℝ m (fun t => B₁ (shiftedTestIntegral (W : Set Cartesian)
          (-testDerivative 1 φ : 𝓓(W, ℝ)) g t)) (ball (0 : Transverse) (r / 2)) :=
        B₁.contDiff.comp_contDiffOn (ih (-testDerivative 1 φ) hT1)
      refine (hS0.add hS1).congr fun t _ => ?_
      ext v
      simp [B₀, B₁]

private noncomputable def horizTestOp {W : Opens Cartesian} :
    List (Fin 2) → 𝓓(W, ℝ) →ₗ[ℝ] 𝓓(W, ℝ)
  | [] => LinearMap.id
  | i :: w => (-testDerivative i.castSucc).comp (horizTestOp w)

private theorem tsupport_horizTestOp_subset {W : Opens Cartesian} (w : List (Fin 2)) (φ : 𝓓(W, ℝ)) :
    tsupport ((horizTestOp w φ : 𝓓(W, ℝ)) : Cartesian → ℝ) ⊆ tsupport (φ : Cartesian → ℝ) := by
  induction w with
  | nil => exact Subset.rfl
  | cons i w ih =>
      change tsupport (((-(testDerivative i.castSucc (horizTestOp w φ)) : 𝓓(W, ℝ)) : 𝓓(W, ℝ)) :
        Cartesian → ℝ) ⊆ tsupport (φ : Cartesian → ℝ)
      rw [FunLike.coe_neg, tsupport_neg]
      exact (tsupport_testDerivative_subset i.castSucc _).trans ih

private theorem horizontalDerivatives_eq_horizTestOp {W : Opens Cartesian} (w : List (Fin 2))
    (T : TestFunctional W) (φ : 𝓓(W, ℝ)) :
    horizontalDerivatives w T φ = T (horizTestOp w φ) := by
  induction w generalizing T with
  | nil => rfl
  | cons i w ih =>
      rw [horizontalDerivatives_cons, ih (coordinateDerivative i.castSucc T),
        coordinateDerivative_apply, ← map_neg]
      rfl

private theorem iteratedFDeriv_shiftedTestIntegral {W : Opens Cartesian}
    (hWbnd : Bornology.IsBounded (W : Set Cartesian))
    {g : Cartesian → ℝ} (hg : MemLp g 2 (volume.restrict (W : Set Cartesian)))
    {r : ℝ} (hr : 0 < r) :
    ∀ (w : List (Fin 2)) (φ : 𝓓(W, ℝ)),
      thickening r (tsupport (φ : Cartesian → ℝ)) ⊆ (W : Set Cartesian) →
      ∀ t ∈ ball (0 : Transverse) (r / 2),
        iteratedFDeriv ℝ w.length (shiftedTestIntegral (W : Set Cartesian) φ g) t
            (fun j => EuclideanSpace.single (w.get j) 1) =
          shiftedTestIntegral (W : Set Cartesian) (horizTestOp w φ) g t := by
  intro w
  induction w with
  | nil =>
      intro φ _ t _
      simp [horizTestOp]
  | cons i w ih =>
      intro φ hThick t ht
      have hCd : ContDiffAt ℝ (w.length + 1)
          (shiftedTestIntegral (W : Set Cartesian) φ g) t :=
        (shiftedTestIntegral_contDiffOn hWbnd hg hr (w.length + 1) φ hThick).contDiffAt
          (isOpen_ball.mem_nhds ht)
      have hDiff : DifferentiableAt ℝ
          (iteratedFDeriv ℝ w.length (shiftedTestIntegral (W : Set Cartesian) φ g)) t :=
        hCd.differentiableAt_iteratedFDeriv (by norm_cast; exact Nat.lt_succ_self w.length)
      let v : Fin (w.length + 1) → Transverse := fun j =>
        EuclideanSpace.single ((i :: w).get (j.cast (List.length_cons (a := i) (as := w)).symm)) 1
      change iteratedFDeriv ℝ (w.length + 1) (shiftedTestIntegral (W : Set Cartesian) φ g) t v = _
      rw [hDiff.iteratedFDeriv_succ_apply_left']
      have hEq : (fun s => iteratedFDeriv ℝ w.length (shiftedTestIntegral (W : Set Cartesian) φ g) s
          (Fin.tail v)) =ᶠ[𝓝 t]
          shiftedTestIntegral (W : Set Cartesian) (horizTestOp w φ) g := by
        filter_upwards [isOpen_ball.mem_nhds ht] with s hs
        have hTail : Fin.tail v = fun j => EuclideanSpace.single (w.get j) 1 := by
          ext j k; rfl
        rw [hTail]
        exact ih φ hThick s hs
      rw [hEq.fderiv_eq]
      have hThickW : thickening r
          (tsupport ((horizTestOp w φ : 𝓓(W, ℝ)) : Cartesian → ℝ)) ⊆ (W : Set Cartesian) :=
        (thickening_mono_set (tsupport_horizTestOp_subset w φ) r).trans hThick
      have hF := shiftedTestIntegral_hasFDerivAt hWbnd hg hr (horizTestOp w φ) hThickW ht
      have hGet0 : v 0 = EuclideanSpace.single i (1 : ℝ) := rfl
      rw [hGet0, hF.fderiv]
      fin_cases i
      · simp [add_apply, ContinuousLinearMap.smulRight_apply, horizTestOp]
      · simp [add_apply, ContinuousLinearMap.smulRight_apply, horizTestOp]

private noncomputable abbrev capOmegaSub (S : CapWeakSetup) : Opens Cartesian :=
  ⟨shear S.a '' (S.U_core ∩ ball S.z₀ (S.R_cap / 16)),
    (shearHomeomorph S.ha).isOpenMap _ (S.hU_open.inter isOpen_ball)⟩

private noncomputable abbrev capFlatOpen (S : CapWeakSetup) : Opens Cartesian :=
  flatOpen S.ha (capOmegaSub S)

private theorem capFlatOpen_coe (S : CapWeakSetup) :
    (capFlatOpen S : Set Cartesian) = S.U_core ∩ ball S.z₀ (S.R_cap / 16) := by
  change shear S.a ⁻¹' (shear S.a '' (S.U_core ∩ ball S.z₀ (S.R_cap / 16))) = _
  exact (shearHomeomorph S.ha).injective.preimage_image _

private theorem capFlatOpen_bounded (S : CapWeakSetup) :
    Bornology.IsBounded (capFlatOpen S : Set Cartesian) := by
  rw [capFlatOpen_coe]
  exact S.hU_bnd.subset inter_subset_left

private theorem capOmegaSub_subset_core (S : CapWeakSetup) :
    (capOmegaSub S : Set Cartesian) ⊆ shear S.a '' S.U_core :=
  image_mono inter_subset_left

private theorem capOmegaSub_subset_mid (S : CapWeakSetup) :
    (capOmegaSub S : Set Cartesian) ⊆ shear S.a '' ball S.z₀ (S.R_cap / 2) :=
  image_mono (inter_subset_right.trans (ball_subset_ball (by linarith [S.hRcap])))

private theorem closure_capOmegaSub_subset_mid (S : CapWeakSetup) :
    closure (capOmegaSub S : Set Cartesian) ⊆ shear S.a '' ball S.z₀ (S.R_cap / 2) := by
  have hSub : (capOmegaSub S : Set Cartesian) ⊆ shear S.a '' ball S.z₀ (S.R_cap / 16) :=
    image_mono inter_subset_right
  have hCl : closure (shear S.a '' ball S.z₀ (S.R_cap / 16)) =
      shear S.a '' closedBall S.z₀ (S.R_cap / 16) := by
    have h1 : (shearHomeomorph S.ha) '' ball S.z₀ (S.R_cap / 16) =
        shear S.a '' ball S.z₀ (S.R_cap / 16) := rfl
    have h2 : (shearHomeomorph S.ha) '' closedBall S.z₀ (S.R_cap / 16) =
        shear S.a '' closedBall S.z₀ (S.R_cap / 16) := rfl
    rw [← h1, ← (shearHomeomorph S.ha).image_closure,
      closure_ball _ (by linarith [S.hRcap] : S.R_cap / 16 ≠ 0), h2]
  exact (closure_mono hSub).trans (hCl.subset.trans
    (image_mono (closedBall_subset_ball (by linarith [S.hRcap]))))

private theorem allHorizontalRepresentatives_of_capPack {S : CapWeakSetup} (P : CapWeakPack S)
    {g_phys : Cartesian → ℝ}
    (hg_mem : MemLp g_phys 2 (volume.restrict (capOmegaSub S : Set Cartesian)))
    {δ_sub : ℝ} (hδ_sub : 0 < δ_sub)
    (Φ_L2 : Transverse → Lp ℝ 2 (volume.restrict P.Ω_core))
    (hΦ_cd : ContDiffAt ℝ ∞ Φ_L2 0)
    (hΦ_ae : ∀ t ∈ ball (0 : Transverse) δ_sub,
      (Φ_L2 t : Cartesian → ℝ) =ᵐ[volume.restrict (capOmegaSub S : Set Cartesian)]
        fun y => g_phys (shear S.a (unshear S.a y + horizVecL t))) :
    AllHorizontalRepresentatives (chartRegular S.ha (capOmegaSub S) g_phys) := by
  have hRestLe : volume.restrict (capOmegaSub S : Set Cartesian) ≤ volume.restrict P.Ω_core := by
    rw [P.hΩ_eq]
    exact Measure.restrict_mono (capOmegaSub_subset_core S) le_rfl
  let g_flat : Cartesian → ℝ := g_phys ∘ shear S.a
  have hg_flat_mem : MemLp g_flat 2 (volume.restrict (capFlatOpen S : Set Cartesian)) :=
    hg_mem.comp_measurePreserving (chartMeasurePreserving S.ha (capOmegaSub S))
  intro w
  let v_w : Lp ℝ 2 (volume.restrict P.Ω_core) :=
    iteratedFDeriv ℝ w.length Φ_L2 0 (fun j => EuclideanSpace.single (w.get j) 1)
  have hv_mem : MemLp (fun z => (v_w : Cartesian → ℝ) (shear S.a z)) 2
      (volume.restrict (capFlatOpen S : Set Cartesian)) :=
    ((Lp.memLp v_w).mono_measure hRestLe).comp_measurePreserving
      (chartMeasurePreserving S.ha (capOmegaSub S))
  rw [hasL2Representative_iff_integral]
  refine ⟨fun z => (v_w : Cartesian → ℝ) (shear S.a z), hv_mem, fun φ => ?_⟩
  let ψ_fn : Cartesian → ℝ := fun y => (φ : Cartesian → ℝ) (unshear S.a y)
  have hψ_supp_sub : tsupport ψ_fn ⊆ (capOmegaSub S : Set Cartesian) := by
    have hPre : support ψ_fn ⊆ shear S.a '' tsupport (φ : Cartesian → ℝ) := by
      intro y hy
      refine ⟨unshear S.a y, subset_closure hy, shear_unshear S.a y⟩
    have hCpt : IsCompact (shear S.a '' tsupport (φ : Cartesian → ℝ)) :=
      φ.hasCompactSupport.image (contDiff_shear S.ha).continuous
    refine (closure_minimal hPre hCpt.isClosed).trans ?_
    refine (image_mono φ.tsupport_subset).trans ?_
    exact image_preimage_subset (shear S.a) (capOmegaSub S : Set Cartesian)
  have hψ_mem : MemLp ψ_fn 2 (volume.restrict P.Ω_core) := by
    let _ : IsFiniteMeasure (volume.restrict P.Ω_core) :=
      isFiniteMeasure_restrict.mpr P.hΩ_bnd.measure_lt_top.ne
    obtain ⟨B, hB⟩ := φ.hasCompactSupport.isCompact.bddAbove_image φ.continuous.continuousOn.norm
    exact MemLp.of_bound (φ.continuous.comp (contDiff_unshear S.ha).continuous).aestronglyMeasurable
      (max B 0) (Eventually.of_forall fun y => by
        by_cases hy : unshear S.a y ∈ tsupport (φ : Cartesian → ℝ)
        · exact (hB ⟨_, hy, rfl⟩).trans (le_max_left _ _)
        · dsimp only [ψ_fn]
          rw [image_eq_zero_of_notMem_tsupport hy, norm_zero]
          exact le_max_right _ _)
  let ψ_L2 : Lp ℝ 2 (volume.restrict P.Ω_core) := hψ_mem.toLp ψ_fn
  have hInner_L2 (F : Lp ℝ 2 (volume.restrict P.Ω_core)) :
      ⟪ψ_L2, F⟫_ℝ = ∫ z in (capFlatOpen S : Set Cartesian), (φ : Cartesian → ℝ) z *
        (F : Cartesian → ℝ) (shear S.a z) := by
    rw [L2.inner_def]
    have h1 : (∫ y in P.Ω_core, ⟪ψ_L2 y, F y⟫_ℝ) =
        ∫ y in P.Ω_core, ψ_fn y * (F : Cartesian → ℝ) y := by
      refine integral_congr_ae ?_
      filter_upwards [hψ_mem.coeFn_toLp] with y hy
      rw [hy, Real.inner_apply, mul_comm]
    have h2 : (∫ y in P.Ω_core, ψ_fn y * (F : Cartesian → ℝ) y) =
        ∫ y in (capOmegaSub S : Set Cartesian), ψ_fn y * (F : Cartesian → ℝ) y := by
      rw [← integral_indicator P.hΩ_open.measurableSet,
        ← integral_indicator (capOmegaSub S).isOpen.measurableSet]
      refine congrArg (integral volume) (funext fun y => ?_)
      by_cases hy : y ∈ (capOmegaSub S : Set Cartesian)
      · have hyP : y ∈ P.Ω_core := P.hΩ_eq ▸ capOmegaSub_subset_core S hy
        simp [hy, hyP]
      · have hyNot : y ∉ tsupport ψ_fn := fun hm => hy (hψ_supp_sub hm)
        have hZ : ψ_fn y = 0 := image_eq_zero_of_notMem_tsupport hyNot
        simp [hy, hZ]
    have hMP := chartMeasurePreserving S.ha (capOmegaSub S)
    have hEmb : MeasurableEmbedding (shear S.a) :=
      (shearHomeomorph S.ha).toMeasurableEquiv.measurableEmbedding
    rw [h1, h2, ← hMP.integral_comp hEmb fun y => ψ_fn y * (F : Cartesian → ℝ) y]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    dsimp only [ψ_fn]
    rw [unshear_shear]
  obtain ⟨r, hr, hThick⟩ :=
    φ.hasCompactSupport.exists_thickening_subset_open (capFlatOpen S).isOpen φ.tsupport_subset
  let δ_φ : ℝ := min (r / 2) δ_sub
  have hδ_φ : 0 < δ_φ := lt_min (half_pos hr) hδ_sub
  have hEvEq : (fun t => ⟪ψ_L2, Φ_L2 t⟫_ℝ) =ᶠ[𝓝 (0 : Transverse)]
      shiftedTestIntegral (capFlatOpen S : Set Cartesian) φ g_flat := by
    filter_upwards [Metric.ball_mem_nhds (0 : Transverse) hδ_φ] with t ht
    have ht_half : t ∈ ball (0 : Transverse) (r / 2) := ball_subset_ball (min_le_left _ _) ht
    have ht_sub : t ∈ ball (0 : Transverse) δ_sub := ball_subset_ball (min_le_right _ _) ht
    have ht_r : ‖t‖ < r := by
      have : ‖t‖ < r / 2 := by simpa only [mem_ball, dist_zero_right] using ht_half
      linarith
    rw [hInner_L2 (Φ_L2 t)]
    have hEq1 : (∫ z in (capFlatOpen S : Set Cartesian), (φ : Cartesian → ℝ) z *
          (Φ_L2 t : Cartesian → ℝ) (shear S.a z)) =
        ∫ z in (capFlatOpen S : Set Cartesian), (φ : Cartesian → ℝ) z *
          g_flat (z + horizVecL t) := by
      have hPhi_flat :
          (fun z => (Φ_L2 t : Cartesian → ℝ) (shear S.a z)) =ᵐ[
              volume.restrict (capFlatOpen S : Set Cartesian)]
            fun z => g_flat (z + horizVecL t) := by
        have hMP := chartMeasurePreserving S.ha (capOmegaSub S)
        filter_upwards [hMP.quasiMeasurePreserving.ae (hΦ_ae t ht_sub)] with z hz
        simpa only [g_flat, Function.comp_apply, unshear_shear] using hz
      refine integral_congr_ae ?_
      filter_upwards [hPhi_flat] with z hz
      rw [hz]
    have hEq2 : (∫ z in (capFlatOpen S : Set Cartesian), (φ : Cartesian → ℝ) z *
          g_flat (z + horizVecL t)) =
        shiftedTestIntegral (capFlatOpen S : Set Cartesian) φ g_flat t := by
      rw [← integral_indicator (capFlatOpen S).isOpen.measurableSet]
      have hInd1 :
          (capFlatOpen S : Set Cartesian).indicator
              (fun z => (φ : Cartesian → ℝ) z * g_flat (z + horizVecL t)) =
            fun z => (φ : Cartesian → ℝ) z *
              ((capFlatOpen S : Set Cartesian).indicator g_flat (z + horizVecL t)) := by
        funext z
        by_cases hz : z ∈ (capFlatOpen S : Set Cartesian)
        · rw [Set.indicator_of_mem hz]
          by_cases hzSupp : z ∈ tsupport (φ : Cartesian → ℝ)
          · have hIn : z + horizVecL t ∈ thickening r (tsupport (φ : Cartesian → ℝ)) := by
              rw [mem_thickening_iff]
              refine ⟨z, hzSupp, ?_⟩
              rw [dist_eq_norm, add_sub_cancel_left, horizVecL_norm]
              exact ht_r
            rw [Set.indicator_of_mem (hThick hIn)]
          · have hZ : (φ : Cartesian → ℝ) z = 0 := image_eq_zero_of_notMem_tsupport hzSupp
            simp [hZ]
        · rw [Set.indicator_of_notMem hz]
          have hzNot : z ∉ tsupport (φ : Cartesian → ℝ) := fun hm => hz (φ.tsupport_subset hm)
          have hZ : (φ : Cartesian → ℝ) z = 0 := image_eq_zero_of_notMem_tsupport hzNot
          simp [hZ]
      have hMP_add : MeasurePreserving (fun z : Cartesian => z + horizVecL t) volume volume :=
        measurePreserving_add_right volume (horizVecL t)
      have hEmb_add : MeasurableEmbedding (fun z : Cartesian => z + horizVecL t) :=
        (Homeomorph.addRight (horizVecL t)).toMeasurableEquiv.measurableEmbedding
      rw [hInd1]
      have hSubEq :
          (∫ z, (φ : Cartesian → ℝ) z *
              ((capFlatOpen S : Set Cartesian).indicator g_flat (z + horizVecL t))) =
            ∫ w, (φ : Cartesian → ℝ) (w - horizVecL t) *
              ((capFlatOpen S : Set Cartesian).indicator g_flat w) := by
        have hTmp :
            (∫ w, (φ : Cartesian → ℝ) (w - horizVecL t) *
                ((capFlatOpen S : Set Cartesian).indicator g_flat w)) =
              ∫ z, (φ : Cartesian → ℝ) z *
                ((capFlatOpen S : Set Cartesian).indicator g_flat (z + horizVecL t)) := by
          rw [← hMP_add.integral_comp hEmb_add]
          refine integral_congr_ae (Eventually.of_forall fun z => ?_)
          simp only [add_sub_cancel_right]
        exact hTmp.symm
      rw [hSubEq]
      have hInd2 :
          (fun w => (φ : Cartesian → ℝ) (w - horizVecL t) *
              ((capFlatOpen S : Set Cartesian).indicator g_flat w)) =
            (capFlatOpen S : Set Cartesian).indicator
              (fun w => (φ : Cartesian → ℝ) (w - horizVecL t) * g_flat w) := by
        funext w
        by_cases hw : w ∈ (capFlatOpen S : Set Cartesian) <;> simp [hw]
      rw [hInd2, integral_indicator (capFlatOpen S).isOpen.measurableSet]
      rfl
    exact hEq1.trans hEq2
  have hIter := (hEvEq.iteratedFDeriv ℝ w.length).eq_of_nhds
  have hComp := (innerSL ℝ ψ_L2).iteratedFDeriv_comp_left hΦ_cd (i := w.length)
    (WithTop.coe_le_coe.mpr (le_top : (w.length : ℕ∞) ≤ ⊤))
  have hL : iteratedFDeriv ℝ w.length (fun t => ⟪ψ_L2, Φ_L2 t⟫_ℝ) 0
      (fun j => EuclideanSpace.single (w.get j) 1) =
      ∫ z in (capFlatOpen S : Set Cartesian), (φ : Cartesian → ℝ) z *
        (v_w : Cartesian → ℝ) (shear S.a z) := by
    change iteratedFDeriv ℝ w.length ((innerSL ℝ ψ_L2) ∘ Φ_L2) 0
      (fun j => EuclideanSpace.single (w.get j) 1) = _
    rw [hComp]
    change ⟪ψ_L2, v_w⟫_ℝ = _
    exact hInner_L2 v_w
  have hR : iteratedFDeriv ℝ w.length (shiftedTestIntegral (capFlatOpen S : Set Cartesian) φ g_flat)
      0 (fun j => EuclideanSpace.single (w.get j) 1) =
      horizontalDerivatives w (chartRegular S.ha (capOmegaSub S) g_phys) φ := by
    rw [iteratedFDeriv_shiftedTestIntegral (capFlatOpen_bounded S) hg_flat_mem hr w φ hThick 0
        (mem_ball_self (half_pos hr)),
      horizontalDerivatives_eq_horizTestOp, chartRegular_apply S.ha hg_mem]
    simp [shiftedTestIntegral, g_flat]
  have hLR : horizontalDerivatives w (chartRegular S.ha (capOmegaSub S) g_phys) φ =
      ∫ z in (capFlatOpen S : Set Cartesian), (φ : Cartesian → ℝ) z *
        (v_w : Cartesian → ℝ) (shear S.a z) := by
    have := congrArg (fun M => M (fun j => EuclideanSpace.single (w.get j) 1)) hIter
    rw [hL, hR] at this
    exact this.symm
  dsimp only
  exact hLR

private theorem capPack_physShift_mem_thetaOne {S : CapWeakSetup} (P : CapWeakPack S)
    {t : Transverse} (ht : t ∈ ball (0 : Transverse) (min P.δ_t (S.R_cap / 32)))
    {y : Cartesian} (hy : y ∈ (capOmegaSub S : Set Cartesian)) :
    physShift S.a P.ζ t y = shear S.a (unshear S.a y + horizVecL t) ∧
      P.θ_phys (physShift S.a P.ζ t y) = 1 ∧
      fderiv ℝ P.θ_phys (physShift S.a P.ζ t y) = 0 := by
  rcases hy with ⟨z, hz, rfl⟩
  have hz16 : z ∈ ball S.z₀ (S.R_cap / 16) := hz.2
  have hZeta : P.ζ z = 1 := P.hζ_one z hz16
  have hShift : physShift S.a P.ζ t (shear S.a z) = shear S.a (z + horizVecL t) := by
    simp [physShift, flatShift, unshear_shear, hZeta]
  have ht32 : ‖t‖ < S.R_cap / 32 := by
    have : t ∈ ball (0 : Transverse) (S.R_cap / 32) := ball_subset_ball (min_le_right _ _) ht
    simpa only [mem_ball, dist_zero_right] using this
  have hz6 : z + horizVecL t ∈ ball S.z₀ (S.R_cap / 6) := by
    rw [mem_ball] at hz16 ⊢
    calc
      dist (z + horizVecL t) S.z₀ ≤ dist z S.z₀ + ‖horizVecL t‖ := by
        simpa only [dist_eq_norm, add_sub_right_comm] using norm_add_le (z - S.z₀) (horizVecL t)
      _ = dist z S.z₀ + ‖t‖ := by rw [horizVecL_norm]
      _ < S.R_cap / 16 + S.R_cap / 32 := add_lt_add hz16 ht32
      _ < S.R_cap / 6 := by linarith [S.hRcap]
  have hTheta1 : P.θ_phys (shear S.a (z + horizVecL t)) = 1 := by
    rw [P.hθ_phys_eq, unshear_shear]
    exact P.hθ_flat_one _ (ball_subset_closedBall hz6)
  have hThetaDeriv0 : fderiv ℝ P.θ_phys (shear S.a (z + horizVecL t)) = 0 := by
    have hEqTheta : P.θ_phys = fun w => P.θ_flat (unshear S.a w) := funext P.hθ_phys_eq
    rw [hEqTheta]
    exact fderiv_theta_phys_eq_zero_of_mem S P.hθ_flat_one ⟨z + horizVecL t, hz6, rfl⟩
  refine ⟨by simpa only [unshear_shear] using hShift, ?_, ?_⟩
  · simpa only [hShift] using hTheta1
  · simpa only [hShift] using hThetaDeriv0

private theorem allHorizontal_u {S : CapWeakSetup} (P : CapWeakPack S) (j : Fin 3) :
    AllHorizontalRepresentatives
      (chartRegular S.ha (capOmegaSub S) (fun y => S.u y j)) := by
  let δ_sub := min P.δ_t (S.R_cap / 32)
  have hδ_sub : 0 < δ_sub := lt_min P.hδ_t (div_pos S.hRcap (by norm_num))
  let Φ_u : Transverse → Lp ℝ 2 (volume.restrict P.Ω_core) :=
    fun t => ((EuclideanSpace.proj j : Cartesian →L[ℝ] ℝ).compLpL 2 (volume.restrict P.Ω_core))
      (Lemma05CapHilbert.velocityProjection P.Ω_core (P.sol_vel t))
  have hΦ_cd : ContDiffAt ℝ ∞ Φ_u 0 :=
    (((EuclideanSpace.proj j : Cartesian →L[ℝ] ℝ).compLpL 2 (volume.restrict P.Ω_core)).comp
      (Lemma05CapHilbert.velocityProjection P.Ω_core)).contDiff.contDiffAt.comp 0
      (contDiffAt_fst.comp 0 P.hSol_cont)
  have hu_mem : MemLp (fun y => S.u y j) 2 (volume.restrict (capOmegaSub S : Set Cartesian)) :=
    memLp_component (S.hu_lp.mono_measure (Measure.restrict_mono (capOmegaSub_subset_core S) le_rfl)) j
  refine allHorizontalRepresentatives_of_capPack P hu_mem hδ_sub Φ_u hΦ_cd fun t ht => ?_
  have ht_d : t ∈ ball (0 : Transverse) P.δ_t := ball_subset_ball (min_le_left _ _) ht
  have hVel := ae_restrict_of_ae_restrict_of_subset
    (P.hΩ_eq ▸ capOmegaSub_subset_core S) (P.hSol_vel_ae t ht_d)
  have hComp := ae_restrict_of_ae_restrict_of_subset
    (P.hΩ_eq ▸ capOmegaSub_subset_core S)
    ((EuclideanSpace.proj j : Cartesian →L[ℝ] ℝ).coeFn_compLpL
      (Lemma05CapHilbert.velocityProjection P.Ω_core (P.sol_vel t)))
  filter_upwards [ae_restrict_mem (capOmegaSub S).isOpen.measurableSet, hComp, hVel]
    with y hy h1 h2
  have hT := capPack_physShift_mem_thetaOne P ht hy
  change (((EuclideanSpace.proj j : Cartesian →L[ℝ] ℝ).compLpL 2 (volume.restrict P.Ω_core))
      (Lemma05CapHilbert.velocityProjection P.Ω_core (P.sol_vel t)) : Cartesian → ℝ) y = _
  rw [h1]
  change ((Lemma05CapHilbert.velocityProjection P.Ω_core (P.sol_vel t) : Cartesian → Cartesian) y) j = _
  rw [h2, PiLp.smul_apply, smul_eq_mul, hT.2.1, one_mul, hT.1]

private theorem allHorizontal_p {S : CapWeakSetup} (P : CapWeakPack S) :
    AllHorizontalRepresentatives (chartRegular S.ha (capOmegaSub S) S.p) := by
  let δ_sub := min P.δ_t (S.R_cap / 32)
  have hδ_sub : 0 < δ_sub := lt_min P.hδ_t (div_pos S.hRcap (by norm_num))
  have hΦ_cd : ContDiffAt ℝ ∞ (fun t => (P.sol_pres t : Lp ℝ 2 (volume.restrict P.Ω_core))) 0 :=
    contDiffAt_snd.comp 0 P.hSol_cont
  have hp_mem : MemLp S.p 2 (volume.restrict (capOmegaSub S : Set Cartesian)) :=
    S.hp_lp.mono_measure (Measure.restrict_mono (capOmegaSub_subset_core S) le_rfl)
  refine allHorizontalRepresentatives_of_capPack P hp_mem hδ_sub P.sol_pres hΦ_cd fun t ht => ?_
  have ht_d : t ∈ ball (0 : Transverse) P.δ_t := ball_subset_ball (min_le_left _ _) ht
  have hPres := ae_restrict_of_ae_restrict_of_subset
    (P.hΩ_eq ▸ capOmegaSub_subset_core S) (P.hSol_pres_ae t ht_d)
  filter_upwards [ae_restrict_mem (capOmegaSub S).isOpen.measurableSet, hPres] with y hy h1
  have hT := capPack_physShift_mem_thetaOne P ht hy
  rw [h1, hT.2.1, one_mul, hT.1]

private theorem capPack_invLin_contDiffOn {S : CapWeakSetup} (P : CapWeakPack S) :
    ContDiffOn ℝ ∞ (fun p : Transverse × Cartesian => physShiftInvLin S.a P.ζ p.1 p.2)
      ((ball (0 : Transverse) P.δ_t) ×ˢ (univ : Set Cartesian)) := by
  refine contDiffOn_physShiftInvLin S.ha P.hζ_cd fun p hp => ?_
  exact (lt_trans (by norm_num) (flatShiftDet_bounds P.hM_ζ (P.hδ_bound p.1 hp.1) _).1).ne'

private noncomputable def capPackBTop (S : CapWeakSetup) (P : CapWeakPack S) :
    Transverse → Lp Tensor ⊤ (volume.restrict P.Ω_core) :=
  letI : CompactSpace (closure P.Ω_core) :=
    isCompact_iff_compactSpace.mp P.hΩ_bnd.isCompact_closure
  fun t =>
    Lemma05CompactLinfty.continuousToLinfty P.Ω_core
      (curryCompact (closure P.Ω_core) (ball (0 : Transverse) P.δ_t) _
        (capPack_invLin_contDiffOn P).continuousOn t)

private theorem capPackBTop_contDiffAt (S : CapWeakSetup) (P : CapWeakPack S) :
    ContDiffAt ℝ ∞ (capPackBTop S P) 0 := by
  have : CompactSpace (closure P.Ω_core) :=
    isCompact_iff_compactSpace.mp P.hΩ_bnd.isCompact_closure
  exact capWeak_toLinfty_cd P.hδ_t _ (capPack_invLin_contDiffOn P)

private theorem capPackBTop_ae (S : CapWeakSetup) (P : CapWeakPack S)
    {t : Transverse} (ht : t ∈ ball (0 : Transverse) P.δ_t) :
    (capPackBTop S P t : Cartesian → Tensor) =ᵐ[volume.restrict P.Ω_core]
      fun x => physShiftInvLin S.a P.ζ t x := by
  have : CompactSpace (closure P.Ω_core) :=
    isCompact_iff_compactSpace.mp P.hΩ_bnd.isCompact_closure
  exact capWeak_toLinfty_ae _ (capPack_invLin_contDiffOn P).continuousOn ht

private noncomputable def clmG (j : Fin 3) : Tensor →L[ℝ] ℝ :=
  (EuclideanSpace.proj j : Cartesian →L[ℝ] ℝ).comp
    (ContinuousLinearMap.apply ℝ Cartesian (axis 2))

private noncomputable def capPackPhiG (S : CapWeakSetup) (P : CapWeakPack S) (j : Fin 3) :
    Transverse → Lp ℝ 2 (volume.restrict P.Ω_core) :=
  fun t =>
    ((clmG j).compLpL 2 (volume.restrict P.Ω_core))
      ((lpTopCompL2 (volume.restrict P.Ω_core) (capPackBTop S P t))
        (Lemma05CapHilbert.operatorGradientProjection P.Ω_core (P.sol_vel t)))

private theorem capPackPhiG_apply (S : CapWeakSetup) (P : CapWeakPack S) (j : Fin 3)
    (t : Transverse) :
    capPackPhiG S P j t =
      ((clmG j).compLpL 2 (volume.restrict P.Ω_core))
        ((lpTopCompL2 (volume.restrict P.Ω_core) (capPackBTop S P t))
          (Lemma05CapHilbert.operatorGradientProjection P.Ω_core (P.sol_vel t))) := rfl

private theorem capPackPhiG_contDiffAt (S : CapWeakSetup) (P : CapWeakPack S) (j : Fin 3) :
    ContDiffAt ℝ ∞ (capPackPhiG S P j) 0 := by
  let μ := volume.restrict P.Ω_core
  let fG : (Lp Tensor ⊤ μ) × (Lp Tensor 2 μ) → Lp ℝ 2 μ :=
    fun q => ((clmG j).compLpL 2 μ) ((lpTopCompL2 μ q.1) q.2)
  have hBilin : IsBoundedBilinearMap ℝ fG :=
    { add_left := fun B₁ B₂ G => by
        simp only [fG, map_add, add_apply]
      smul_left := fun c B G => by
        simp only [fG, map_smul, smul_apply]
      add_right := fun B G₁ G₂ => by
        simp only [fG, map_add]
      smul_right := fun c B G => by
        simp only [fG, map_smul]
      bound := ⟨‖(clmG j).compLpL 2 μ‖ + 1, by positivity, fun B G => by
        calc
          ‖fG (B, G)‖ ≤ ‖(clmG j).compLpL 2 μ‖ * ‖lpTopCompL2 μ B G‖ :=
            ((clmG j).compLpL 2 μ).le_opNorm _
          _ ≤ ‖(clmG j).compLpL 2 μ‖ * (‖B‖ * ‖G‖) :=
            mul_le_mul_of_nonneg_left (lpTopCompL2_apply_norm_le μ B G)
              (norm_nonneg ((clmG j).compLpL 2 μ))
          _ = ‖(clmG j).compLpL 2 μ‖ * ‖B‖ * ‖G‖ := by ring
          _ ≤ (‖(clmG j).compLpL 2 μ‖ + 1) * ‖B‖ * ‖G‖ :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg _))
              (norm_nonneg _)⟩ }
  have hGrad_cd : ContDiffAt ℝ ∞
      (fun t => Lemma05CapHilbert.operatorGradientProjection P.Ω_core (P.sol_vel t)) 0 :=
    (Lemma05CapHilbert.operatorGradientProjection P.Ω_core).contDiff.contDiffAt.comp 0
      (contDiffAt_fst.comp 0 P.hSol_cont)
  have hEq : capPackPhiG S P j = fun t =>
      fG (capPackBTop S P t,
        Lemma05CapHilbert.operatorGradientProjection P.Ω_core (P.sol_vel t)) := rfl
  rw [hEq]
  exact hBilin.contDiff.contDiffAt.comp 0 ((capPackBTop_contDiffAt S P).prodMk hGrad_cd)

private theorem allHorizontal_G_vert {S : CapWeakSetup} (P : CapWeakPack S) (j : Fin 3) :
    AllHorizontalRepresentatives
      (chartRegular S.ha (capOmegaSub S) (fieldEntry S.G j 2)) := by
  let δ_sub := min P.δ_t (S.R_cap / 32)
  have hδ_sub : 0 < δ_sub := lt_min P.hδ_t (div_pos S.hRcap (by norm_num))
  have hG_mem : MemLp (fieldEntry S.G j 2) 2 (volume.restrict (capOmegaSub S : Set Cartesian)) :=
    memLp_fieldEntry (S.hG_lp.mono_measure (Measure.restrict_mono (capOmegaSub_subset_core S) le_rfl)) j 2
  refine allHorizontalRepresentatives_of_capPack P hG_mem hδ_sub (capPackPhiG S P j)
    (capPackPhiG_contDiffAt S P j) fun t ht => ?_
  have ht_d : t ∈ ball (0 : Transverse) P.δ_t := ball_subset_ball (min_le_left _ _) ht
  have hM := P.hδ_bound t ht_d
  have hDetPos : ∀ x, physShiftDet S.a P.ζ t x ≠ 0 := fun x =>
    (lt_trans (by norm_num) (flatShiftDet_bounds P.hM_ζ hM _).1).ne'
  have hB_t := capPackBTop_ae S P ht_d
  have hBG_ae :
      (lpTopCompL2 (volume.restrict P.Ω_core) (capPackBTop S P t)
          (Lemma05CapHilbert.operatorGradientProjection P.Ω_core (P.sol_vel t)) :
          Cartesian → Tensor) =ᵐ[volume.restrict P.Ω_core]
        fun x => cutoffDerivative P.θ_phys S.u S.G (physShift S.a P.ζ t x) := by
    filter_upwards [lpTopCompL2_ae (volume.restrict P.Ω_core) (capPackBTop S P t)
        (Lemma05CapHilbert.operatorGradientProjection P.Ω_core (P.sol_vel t)),
      hB_t, P.hSol_grad_ae t ht_d] with x h1 h2 h3
    rw [h1, h3, h2, ContinuousLinearMap.comp_assoc, physShiftDeriv_comp_invLin S.ha (hDetPos x),
      ContinuousLinearMap.comp_id]
  have hBG_sub := ae_restrict_of_ae_restrict_of_subset
    (P.hΩ_eq ▸ capOmegaSub_subset_core S) hBG_ae
  have hCLM_sub := ae_restrict_of_ae_restrict_of_subset
    (P.hΩ_eq ▸ capOmegaSub_subset_core S)
    ((clmG j).coeFn_compLpL
      ((lpTopCompL2 (volume.restrict P.Ω_core) (capPackBTop S P t))
        (Lemma05CapHilbert.operatorGradientProjection P.Ω_core (P.sol_vel t))))
  filter_upwards [ae_restrict_mem (capOmegaSub S).isOpen.measurableSet, hCLM_sub, hBG_sub]
    with y hy h1 h2
  have hT := capPack_physShift_mem_thetaOne P ht hy
  rw [capPackPhiG_apply, h1, h2]
  dsimp only [clmG, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply,
    cutoffDerivative]
  rw [hT.2.1, hT.2.2, one_smul, ContinuousLinearMap.zero_smulRight, add_zero, hT.1]
  rfl

private theorem normalDerivative_add {Ω : Opens Cartesian} (S₁ S₂ : TestFunctional Ω) :
    normalDerivative (S₁ + S₂) = normalDerivative S₁ + normalDerivative S₂ := by
  apply LinearMap.ext; intro φ
  simp only [normalDerivative_apply, LinearMap.add_apply]
  ring

private theorem normalDerivative_smul {Ω : Opens Cartesian} (c : ℝ) (S : TestFunctional Ω) :
    normalDerivative (c • S) = c • normalDerivative S := by
  apply LinearMap.ext; intro φ
  simp only [normalDerivative_apply, LinearMap.smul_apply, smul_eq_mul]
  ring

private theorem normalDerivative_zero {Ω : Opens Cartesian} :
    normalDerivative (0 : TestFunctional Ω) = 0 := by
  apply LinearMap.ext; intro φ
  simp [normalDerivative_apply]

private theorem normalDerivative_iterate_add {Ω : Opens Cartesian} (n : ℕ)
    (S₁ S₂ : TestFunctional Ω) :
    normalDerivative^[n] (S₁ + S₂) = normalDerivative^[n] S₁ + normalDerivative^[n] S₂ := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
        Function.iterate_succ_apply', ih, normalDerivative_add]

private theorem normalDerivative_iterate_smul {Ω : Opens Cartesian} (n : ℕ)
    (c : ℝ) (S : TestFunctional Ω) :
    normalDerivative^[n] (c • S) = c • normalDerivative^[n] S := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, normalDerivative_smul]

private theorem normalDerivative_iterate_sum {Ω : Opens Cartesian} {ι : Type*}
    (n : ℕ) (s : Finset ι) (f : ι → TestFunctional Ω) :
    normalDerivative^[n] (∑ i ∈ s, f i) = ∑ i ∈ s, normalDerivative^[n] (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp only [Finset.sum_empty]
      induction n with
      | zero => rfl
      | succ n ih => rw [Function.iterate_succ_apply', ih, normalDerivative_zero]
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, normalDerivative_iterate_add, ih]

private theorem allHorizontal_normal_mul {Ω : Opens Cartesian}
    (hΩ : Bornology.IsBounded (Ω : Set Cartesian)) :
    ∀ (n : ℕ) (T : TestFunctional Ω) (g : Cartesian → ℝ) (hg : ContDiff ℝ ∞ g),
      (∀ k ≤ n, AllHorizontalRepresentatives (normalDerivative^[k] T)) →
      AllHorizontalRepresentatives (normalDerivative^[n] (mulDistribution hg T)) := by
  intro n
  induction n with
  | zero =>
      intro T g hg hT
      simpa only [Function.iterate_zero, id_eq] using (hT 0 (le_refl 0)).mul hΩ hg
  | succ n ih =>
      intro T g hg hT
      rw [Function.iterate_succ_apply, ← coordinateDerivative_two,
        coordinateDerivative_mulDistribution, normalDerivative_iterate_add, coordinateDerivative_two]
      refine (ih (normalDerivative T) g hg fun k hk => ?_).add
        (ih T (coefficientDerivative 2 g) (contDiff_coefficientDerivative 2 hg) fun k hk =>
          hT k (hk.trans (Nat.le_succ n)))
      rw [← Function.iterate_succ_apply]
      exact hT (k + 1) (Nat.succ_le_succ hk)

private theorem normalDerivative_commute_testDerivative {Ω : Opens Cartesian}
    (i : Fin 3) (T : TestFunctional Ω) :
    normalDerivative (T.comp (testDerivative i)) = (normalDerivative T).comp (testDerivative i) := by
  apply LinearMap.ext; intro φ
  have hN : ∀ ψ : 𝓓(Ω, ℝ), normalTestDerivative ψ = testDerivative 2 ψ := fun _ => rfl
  change -(T (testDerivative i (normalTestDerivative φ))) =
    -(T (normalTestDerivative (testDerivative i φ)))
  rw [hN, hN, testDerivative_commute 2 i φ]

private theorem normalDerivative_iterate_comp_testDerivative {Ω : Opens Cartesian}
    (n : ℕ) (i : Fin 3) (T : TestFunctional Ω) :
    normalDerivative^[n] (T.comp (testDerivative i)) =
      (normalDerivative^[n] T).comp (testDerivative i) := by
  induction n generalizing T with
  | zero => rfl
  | succ n ih =>
      rw [Function.iterate_succ_apply, normalDerivative_commute_testDerivative, ih]
      rfl

private theorem normalDerivative_iterate_comp_horizontalTestDerivative {Ω : Opens Cartesian}
    (n : ℕ) (i : Fin 3) (T : TestFunctional Ω) :
    normalDerivative^[n] (T.comp (horizontalTestDerivative i)) =
      (normalDerivative^[n] T).comp (horizontalTestDerivative i) := by
  rcases eq_or_ne i 2 with rfl | hi
  · have hZ : (T.comp (horizontalTestDerivative (2 : Fin 3))) = 0 := by
      apply LinearMap.ext; intro φ; simp [horizontalTestDerivative]
    have hZ2 : ((normalDerivative^[n] T).comp (horizontalTestDerivative (2 : Fin 3))) = 0 := by
      apply LinearMap.ext; intro φ; simp [horizontalTestDerivative]
    rw [hZ, hZ2]
    clear hZ hZ2
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply', ih]; apply LinearMap.ext; intro φ; simp
  · have hEq : ∀ S : TestFunctional Ω,
        S.comp (horizontalTestDerivative i) = S.comp (testDerivative i) := fun S => by
      apply LinearMap.ext; intro φ; simp [horizontalTestDerivative, hi]
    rw [hEq T, hEq (normalDerivative^[n] T)]
    exact normalDerivative_iterate_comp_testDerivative n i T

private theorem allHorizontal_comp_testDerivative {Ω : Opens Cartesian}
    (T : TestFunctional Ω) (i : Fin 3)
    (hT : AllHorizontalRepresentatives (if i = 2 then normalDerivative T else T)) :
    AllHorizontalRepresentatives (T.comp (testDerivative i)) := by
  fin_cases i
  · change AllHorizontalRepresentatives (T.comp (testDerivative 0))
    have hEq : T.comp (testDerivative 0) = (-1 : ℝ) • coordinateDerivative (0 : Fin 2).castSucc T := by
      apply LinearMap.ext; intro φ; simp [coordinateDerivative_apply]
    rw [hEq]
    exact (hT.horizontal 0).smul (-1)
  · change AllHorizontalRepresentatives (T.comp (testDerivative 1))
    have hEq : T.comp (testDerivative 1) = (-1 : ℝ) • coordinateDerivative (1 : Fin 2).castSucc T := by
      apply LinearMap.ext; intro φ; simp [coordinateDerivative_apply]
    rw [hEq]
    exact (hT.horizontal 1).smul (-1)
  · change AllHorizontalRepresentatives (T.comp (testDerivative 2))
    have hEq : T.comp (testDerivative 2) = (-1 : ℝ) • normalDerivative T := by
      apply LinearMap.ext; intro φ; simp [normalDerivative_apply]
    rw [hEq]
    exact hT.smul (-1)

private theorem allHorizontal_comp_horizontalTestDerivative {Ω : Opens Cartesian}
    (T : TestFunctional Ω) (i : Fin 3) (hT : AllHorizontalRepresentatives T) :
    AllHorizontalRepresentatives (T.comp (horizontalTestDerivative i)) := by
  rcases eq_or_ne i 2 with rfl | hi
  · have hZ : T.comp (horizontalTestDerivative (2 : Fin 3)) = 0 := by
      apply LinearMap.ext; intro φ; simp [horizontalTestDerivative]
    rw [hZ]; exact AllHorizontalRepresentatives.zero
  · have hEq : T.comp (horizontalTestDerivative i) = T.comp (testDerivative i) := by
      apply LinearMap.ext; intro φ; simp [horizontalTestDerivative, hi]
    rw [hEq]
    exact allHorizontal_comp_testDerivative T i (by simp [hi, hT])

private theorem allHorizontal_comp_lowerLaplacian {Ω : Opens Cartesian}
    (hΩ : Bornology.IsBounded (Ω : Set Cartesian)) {a : Transverse → ℝ} (ha : ContDiff ℝ ∞ a)
    (n : ℕ) (T : TestFunctional Ω)
    (hT : ∀ k ≤ n + 1, AllHorizontalRepresentatives (normalDerivative^[k] T)) :
    AllHorizontalRepresentatives (normalDerivative^[n] (T.comp (lowerLaplacianTest ha))) := by
  have hQ_smooth : ∀ i : Fin 3, ContDiff ℝ ∞ (fun x => -slope a i x) := fun i =>
    (((ha.fderiv_right (by simp)).clm_apply
      (contDiff_const (c := Lemma05NormalShear.horizontal (axis i)))).comp
      Lemma05NormalShear.horizontal.contDiff).neg
  have hG_smooth : ∀ i : Fin 3, ∃ (g : Cartesian → ℝ) (hg : ContDiff ℝ ∞ g),
      ∀ φ : 𝓓(Ω, ℝ), graphSlopeMultiplier ha i φ = mulTestOperator hg φ := by
    intro i
    rcases eq_or_ne i 2 with rfl | hi
    · refine ⟨0, contDiff_const, fun φ => ?_⟩
      ext x; simp [graphSlopeMultiplier]
    · refine ⟨(graphNormalField ha).coord i, (graphNormalField ha).smooth_coord i, fun φ => ?_⟩
      ext x; simp [graphSlopeMultiplier, hi]
  have hS_smooth : ∀ i : Fin 3, ∃ (s : Cartesian → ℝ) (hs : ContDiff ℝ ∞ s),
      ∀ φ : 𝓓(Ω, ℝ), slopeDerivativeMultiplier ha i i φ =
        mulTestOperator hs φ := by
    intro i
    rcases hG_smooth i with ⟨g, hg, hGeq⟩
    refine ⟨coefficientDerivative i g, contDiff_coefficientDerivative i hg, fun φ => ?_⟩
    ext x
    change (testDerivative i (graphSlopeMultiplier ha i φ) x -
        graphSlopeMultiplier ha i (testDerivative i φ) x) = _
    have hFun : (mulTestOperator hg φ : Cartesian → ℝ) = fun y => g y * φ y := by
      ext y; exact mulTestOperator_apply hg φ y
    rw [hGeq φ, hGeq (testDerivative i φ), testDerivative_apply, mulTestOperator_apply, hFun]
    have hMul : fderiv ℝ (fun y => g y * φ y) x =
        g x • fderiv ℝ (φ : Cartesian → ℝ) x + (φ x) • fderiv ℝ g x :=
      fderiv_fun_mul (hg.differentiable (by simp) x) (φ.contDiff.differentiable (by simp) x)
    rw [hMul]
    simp [testDerivative_apply, mulTestOperator_apply, coefficientDerivative, smul_eq_mul]
    ring
  rcases hG_smooth 0 with ⟨g0, hg0, hG0⟩
  rcases hG_smooth 1 with ⟨g1, hg1, hG1⟩
  rcases hS_smooth 0 with ⟨s0, hs0, hS0⟩
  rcases hS_smooth 1 with ⟨s1, hs1, hS1⟩
  have hDecomp : T.comp (lowerLaplacianTest ha) =
      (T.comp (testDerivative 0)).comp (testDerivative 0) +
      (T.comp (testDerivative 1)).comp (testDerivative 1) +
      (2 : ℝ) • (((mulDistribution hg0 T).comp (testDerivative 0)).comp (testDerivative 2)) +
      (2 : ℝ) • (((mulDistribution hg1 T).comp (testDerivative 1)).comp (testDerivative 2)) +
      (mulDistribution hs0 T).comp (testDerivative 2) +
      (mulDistribution hs1 T).comp (testDerivative 2) := by
    apply LinearMap.ext; intro φ
    change T (lowerLaplacianTest ha φ) = _
    simp only [lowerLaplacianTest, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.comp_apply,
      hG0, hG1, hS0, hS1, mulDistribution_apply, map_add, map_smul, smul_eq_mul]
    try ring
  rw [hDecomp]
  simp only [normalDerivative_iterate_add, normalDerivative_iterate_smul]
  have h00 : AllHorizontalRepresentatives
      (normalDerivative^[n] ((T.comp (testDerivative 0)).comp (testDerivative 0))) := by
    rw [normalDerivative_iterate_comp_testDerivative, normalDerivative_iterate_comp_testDerivative]
    exact allHorizontal_comp_testDerivative _ 0
      (allHorizontal_comp_testDerivative _ 0 (hT n (Nat.le_succ n)))
  have h11 : AllHorizontalRepresentatives
      (normalDerivative^[n] ((T.comp (testDerivative 1)).comp (testDerivative 1))) := by
    rw [normalDerivative_iterate_comp_testDerivative, normalDerivative_iterate_comp_testDerivative]
    exact allHorizontal_comp_testDerivative _ 1
      (allHorizontal_comp_testDerivative _ 1 (hT n (Nat.le_succ n)))
  have hG0T : AllHorizontalRepresentatives
      (normalDerivative^[n] (((mulDistribution hg0 T).comp (testDerivative 0)).comp
        (testDerivative 2))) := by
    rw [normalDerivative_iterate_comp_testDerivative, normalDerivative_iterate_comp_testDerivative]
    refine allHorizontal_comp_testDerivative _ 2 ?_
    simp only [↓reduceIte]
    rw [normalDerivative_commute_testDerivative,
      ← Function.iterate_succ_apply' normalDerivative n]
    refine allHorizontal_comp_testDerivative _ 0 ?_
    simp only [show ((0 : Fin 3) = 2) ↔ False from by decide, ↓reduceIte]
    exact allHorizontal_normal_mul hΩ (n + 1) T g0 hg0 fun k hk => hT k hk
  have hG1T : AllHorizontalRepresentatives
      (normalDerivative^[n] (((mulDistribution hg1 T).comp (testDerivative 1)).comp
        (testDerivative 2))) := by
    rw [normalDerivative_iterate_comp_testDerivative, normalDerivative_iterate_comp_testDerivative]
    refine allHorizontal_comp_testDerivative _ 2 ?_
    simp only [↓reduceIte]
    rw [normalDerivative_commute_testDerivative,
      ← Function.iterate_succ_apply' normalDerivative n]
    refine allHorizontal_comp_testDerivative _ 1 ?_
    simp only [show ((1 : Fin 3) = 2) ↔ False from by decide, ↓reduceIte]
    exact allHorizontal_normal_mul hΩ (n + 1) T g1 hg1 fun k hk => hT k hk
  have hS0T : AllHorizontalRepresentatives
      (normalDerivative^[n] ((mulDistribution hs0 T).comp (testDerivative 2))) := by
    rw [normalDerivative_iterate_comp_testDerivative]
    refine allHorizontal_comp_testDerivative _ 2 ?_
    simp only [↓reduceIte]
    rw [← Function.iterate_succ_apply' normalDerivative n]
    exact allHorizontal_normal_mul hΩ (n + 1) T s0 hs0 fun k hk => hT k hk
  have hS1T : AllHorizontalRepresentatives
      (normalDerivative^[n] ((mulDistribution hs1 T).comp (testDerivative 2))) := by
    rw [normalDerivative_iterate_comp_testDerivative]
    refine allHorizontal_comp_testDerivative _ 2 ?_
    simp only [↓reduceIte]
    rw [← Function.iterate_succ_apply' normalDerivative n]
    exact allHorizontal_normal_mul hΩ (n + 1) T s1 hs1 fun k hk => hT k hk
  exact ((((h00.add h11).add (hG0T.smul 2)).add (hG1T.smul 2)).add hS0T).add hS1T

private theorem contDiff_cutoffExtension {S : CapWeakSetup} (_P : CapWeakPack S)
    {g : Cartesian → ℝ} (hg : ContDiffOn ℝ ∞ g (ball S.z₀ (S.R_cap / 2))) :
    ∃ g_ext : Cartesian → ℝ, ContDiff ℝ ∞ g_ext ∧
      Set.EqOn g g_ext (capFlatOpen S : Set Cartesian) := by
  classical
  let χb : ContDiffBump S.z₀ := ⟨S.R_cap / 8, S.R_cap / 4,
    by linarith [S.hRcap], by linarith [S.hRcap]⟩
  let χ : Cartesian → ℝ := χb
  have hχ_cd : ContDiff ℝ ∞ χ := χb.contDiff
  have hχ_one : ∀ z ∈ ball S.z₀ (S.R_cap / 8), χ z = 1 := fun z hz =>
    χb.one_of_mem_closedBall (ball_subset_closedBall hz)
  have hχ_supp : tsupport χ ⊆ ball S.z₀ (S.R_cap / 2) := by
    rw [χb.tsupport_eq]
    intro z hz
    change z ∈ closedBall S.z₀ (S.R_cap / 4) at hz
    exact mem_ball.mpr ((mem_closedBall.mp hz).trans_lt (by linarith [S.hRcap]))
  let g_ext : Cartesian → ℝ := fun z => if z ∈ ball S.z₀ (S.R_cap / 2) then χ z * g z else 0
  refine ⟨g_ext, contDiff_iff_contDiffAt.mpr fun z => ?_, fun z hz => ?_⟩
  · by_cases hzB : z ∈ ball S.z₀ (S.R_cap / 2)
    · have hEv : g_ext =ᶠ[𝓝 z] fun w => χ w * g w := by
        filter_upwards [isOpen_ball.mem_nhds hzB] with w hw
        dsimp only [g_ext]
        split_ifs
        rfl
      exact (hχ_cd.contDiffAt.mul (hg.contDiffAt (isOpen_ball.mem_nhds hzB))).congr_of_eventuallyEq
        hEv
    · have hzNot : z ∉ tsupport χ := fun hm => hzB (hχ_supp hm)
      have hEvχ : χ =ᶠ[𝓝 z] 0 := notMem_tsupport_iff_eventuallyEq.mp hzNot
      have hEv : g_ext =ᶠ[𝓝 z] 0 := by
        filter_upwards [hEvχ] with w hw
        dsimp only [g_ext, Pi.zero_apply] at hw ⊢
        split_ifs
        · rw [hw, zero_mul]
        · rfl
      exact contDiffAt_const.congr_of_eventuallyEq hEv
  · rw [capFlatOpen_coe] at hz
    have hz8 : z ∈ ball S.z₀ (S.R_cap / 8) := ball_subset_ball (by linarith [S.hRcap]) hz.2
    have hz2 : z ∈ ball S.z₀ (S.R_cap / 2) := ball_subset_ball (by linarith [S.hRcap]) hz.2
    dsimp only [g_ext]
    split_ifs
    rw [hχ_one z hz8, one_mul]

private theorem smoothData_allNormalHoriz {S : CapWeakSetup} (_P : CapWeakPack S)
    {g : Cartesian → ℝ} (hg : ContDiffOn ℝ ∞ g (shear S.a '' ball S.z₀ (S.R_cap / 2))) :
    ∀ n : ℕ, AllHorizontalRepresentatives (normalDerivative^[n] (chartRegular S.ha (capOmegaSub S) g)) := by
  have hg_flat : ContDiffOn ℝ ∞ (g ∘ shear S.a) (ball S.z₀ (S.R_cap / 2)) :=
    hg.comp (contDiff_shear S.ha).contDiffOn (fun z hz => mem_image_of_mem _ hz)
  obtain ⟨g_ext, hg_ext_cd, hg_eq⟩ := contDiff_cutoffExtension _P hg_flat
  have hRegEq : chartRegular S.ha (capOmegaSub S) g =
      (regular (W := capFlatOpen S) g_ext) := by
    apply LinearMap.ext; intro φ
    have hg_mem : MemLp (g ∘ shear S.a) 2 (volume.restrict (capFlatOpen S : Set Cartesian)) := by
      let _ : IsFiniteMeasure (volume.restrict (capFlatOpen S : Set Cartesian)) :=
        isFiniteMeasure_restrict.mpr (capFlatOpen_bounded S).measure_lt_top.ne
      have hCont : ContinuousOn g (closure (capOmegaSub S : Set Cartesian)) :=
        hg.continuousOn.mono (closure_capOmegaSub_subset_mid S)
      have hCpt : IsCompact (closure (capOmegaSub S : Set Cartesian)) := by
        have hSub : (capOmegaSub S : Set Cartesian) ⊆ shear S.a '' closedBall S.z₀ (S.R_cap / 16) :=
          (image_mono inter_subset_right).trans (image_mono ball_subset_closedBall)
        exact ((isCompact_closedBall S.z₀ (S.R_cap / 16)).image
          (contDiff_shear S.ha).continuous).of_isClosed_subset isClosed_closure
          (closure_minimal hSub ((isCompact_closedBall _ _).image (contDiff_shear S.ha).continuous).isClosed)
      obtain ⟨B, hB⟩ := hCpt.bddAbove_image hCont.norm
      refine MemLp.of_bound ((hg.continuousOn.comp (contDiff_shear S.ha).continuous.continuousOn
          (fun z hz => mem_image_of_mem _ (ball_subset_ball (by linarith [S.hRcap])
            ((capFlatOpen_coe S ▸ hz).2)))).aestronglyMeasurable (capFlatOpen S).isOpen.measurableSet)
        B ((ae_restrict_mem (capFlatOpen S).isOpen.measurableSet).mono fun z hz => ?_)
      have hzS : shear S.a z ∈ closure (capOmegaSub S : Set Cartesian) :=
        subset_closure (by change z ∈ (capFlatOpen S : Set Cartesian) at hz; rw [capFlatOpen_coe] at hz; exact ⟨z, hz, rfl⟩)
      exact hB ⟨shear S.a z, hzS, rfl⟩
    have hExt_mem : MemLp g_ext 2 (volume.restrict (capFlatOpen S : Set Cartesian)) := by
      let _ : IsFiniteMeasure (volume.restrict (capFlatOpen S : Set Cartesian)) :=
        isFiniteMeasure_restrict.mpr (capFlatOpen_bounded S).measure_lt_top.ne
      obtain ⟨B, hB⟩ := ((isCompact_closedBall S.z₀ (S.R_cap / 16)).bddAbove_image
        hg_ext_cd.continuous.continuousOn.norm)
      refine MemLp.of_bound hg_ext_cd.continuous.aestronglyMeasurable B
        ((ae_restrict_mem (capFlatOpen S).isOpen.measurableSet).mono fun z hz => ?_)
      rw [capFlatOpen_coe] at hz
      exact hB ⟨z, ball_subset_closedBall hz.2, rfl⟩
    change regular (W := capFlatOpen S) (g ∘ shear S.a) φ = regular (W := capFlatOpen S) g_ext φ
    rw [regular_apply hg_mem, regular_apply hExt_mem]
    refine integral_congr_ae ((ae_restrict_mem (capFlatOpen S).isOpen.measurableSet).mono fun z hz => ?_)
    dsimp only
    rw [hg_eq hz]
  intro n w
  rw [hRegEq, horizontalDerivatives]
  have hIt : ∀ (n : ℕ) (T : TestFunctional (capFlatOpen S)),
      normalDerivative^[n] T = coordinateDerivatives (List.replicate n (2 : Fin 3)) T := by
    intro k T
    induction k generalizing T with
    | zero => rfl
    | succ k ih =>
        rw [Function.iterate_succ_apply, List.replicate_succ, coordinateDerivatives,
          LinearMap.comp_apply, ih, ← coordinateDerivative_two]
  rw [hIt]
  have hCompose : ∀ (w₁ w₂ : List (Fin 3)) (T : TestFunctional (capFlatOpen S)),
      coordinateDerivatives w₁ (coordinateDerivatives w₂ T) = coordinateDerivatives (w₂ ++ w₁) T := by
    intro w₁ w₂
    induction w₂ with
    | nil => intro T; rfl
    | cons a w₂ ih =>
        intro T
        simp only [List.cons_append, coordinateDerivatives, LinearMap.comp_apply]
        exact ih (coordinateDerivative a T)
  rw [hCompose]
  exact smooth_coordinateDerivatives_hasL2Representative hg_ext_cd (capFlatOpen_bounded S) _

private theorem allHorizontal_physicalDerivative {S : CapWeakSetup}
    (n : ℕ) (i : Fin 3) (T : TestFunctional (capFlatOpen S))
    (hT : ∀ k : ℕ, AllHorizontalRepresentatives (normalDerivative^[k] T)) :
    AllHorizontalRepresentatives (normalDerivative^[n] (physicalDerivative (physicalTestDerivative S.ha i) T)) := by
  have hEq : physicalDerivative (physicalTestDerivative S.ha i) T =
      (-1 : ℝ) • T.comp (horizontalTestDerivative i) +
      normalDerivative (mulDistribution ((graphNormalField S.ha).smooth_coord i) T) := by
    apply LinearMap.ext; intro φ
    rw [physicalDerivative_apply, physicalTestDerivative_eq_horizontal_add_normal S.ha i φ,
      map_add, LinearMap.add_apply, LinearMap.smul_apply,
      LinearMap.comp_apply, normalDerivative_apply, smul_eq_mul]
    have hCoord : (graphNormalField S.ha).coordTest i φ =
        mulTestOperator ((graphNormalField S.ha).smooth_coord i) φ := rfl
    have hCommN : normalTestDerivative (mulTestOperator ((graphNormalField S.ha).smooth_coord i) φ) =
        mulTestOperator ((graphNormalField S.ha).smooth_coord i) (normalTestDerivative φ) := by
      ext x
      have hFun : (mulTestOperator ((graphNormalField S.ha).smooth_coord i) φ : Cartesian → ℝ) =
          fun y => (graphNormalField S.ha).coord i y * φ y := by
        ext y; exact mulTestOperator_apply _ φ y
      change testDerivative 2 (mulTestOperator ((graphNormalField S.ha).smooth_coord i) φ) x = _
      rw [testDerivative_apply, mulTestOperator_apply, hFun,
        fderiv_fun_mul (((graphNormalField S.ha).smooth_coord i).differentiable (by simp) x)
          (φ.contDiff.differentiable (by simp) x),
        add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
        graphNormalField_verticalDerivative S.ha i x, mul_zero, add_zero]
      rfl
    rw [hCoord, hCommN, ← mulDistribution_apply]
    ring
  rw [hEq, normalDerivative_iterate_add, normalDerivative_iterate_smul]
  have h1 : AllHorizontalRepresentatives
      (normalDerivative^[n] (T.comp (horizontalTestDerivative i))) := by
    rw [normalDerivative_iterate_comp_horizontalTestDerivative]
    exact allHorizontal_comp_horizontalTestDerivative _ i (hT n)
  have h2 : AllHorizontalRepresentatives
      (normalDerivative^[n] (normalDerivative (mulDistribution ((graphNormalField S.ha).smooth_coord i) T))) := by
    rw [← Function.iterate_succ_apply normalDerivative n]
    exact allHorizontal_normal_mul (capFlatOpen_bounded S) (n + 1) T
      ((graphNormalField S.ha).coord i) ((graphNormalField S.ha).smooth_coord i)
      fun k _ => hT k
  exact (h1.smul (-1)).add h2

private theorem hasL2Representative_of_allNormalAndHoriz {Ω : Opens Cartesian}
    (w : List (Fin 3)) :
    ∀ T : TestFunctional Ω,
      (∀ n : ℕ, AllHorizontalRepresentatives (normalDerivative^[n] T)) →
      HasL2Representative (coordinateDerivatives w T) := by
  induction w with
  | nil => intro T hT; exact (hT 0).hasL2Representative
  | cons i w ih =>
      intro T hT
      have hComm : ∀ (j : Fin 3) (n : ℕ) (S : TestFunctional Ω),
          normalDerivative^[n] (coordinateDerivative j S) =
            coordinateDerivative j (normalDerivative^[n] S) := by
        intro j n S
        induction n generalizing S with
        | zero => rfl
        | succ n ih' =>
            rw [Function.iterate_succ_apply, Function.iterate_succ_apply,
              ← coordinateDerivative_two, coordinateDerivative_commutes 2 j,
              coordinateDerivative_two, ih']
      fin_cases i
      · refine ih (coordinateDerivative 0 T) fun n => ?_
        rw [hComm]
        exact (hT n).horizontal 0
      · refine ih (coordinateDerivative 1 T) fun n => ?_
        rw [hComm]
        exact (hT n).horizontal 1
      · refine ih (normalDerivative T) fun n => ?_
        rw [← Function.iterate_succ_apply]
        exact hT (n + 1)

private theorem allCoordinateDerivatives_hasL2_capPack {S : CapWeakSetup} (P : CapWeakPack S) :
    (∀ (j : Fin 3) (w : List (Fin 3)),
      HasL2Representative (coordinateDerivatives w
        (regular (W := capFlatOpen S) (fun z => S.u (shear S.a z) j)))) ∧
    (∀ w : List (Fin 3),
      HasL2Representative (coordinateDerivatives w
        (regular (W := capFlatOpen S) (fun z => S.p (shear S.a z))))) := by
  let Ωs := capOmegaSub S
  let W := flatOpen S.ha Ωs
  let L_op : Fin 3 → TestOperator W := fun i => physicalTestDerivative S.ha i
  have hL : IsPhysicalTestDerivative S.ha Ωs L_op := fun i φ x =>
    physicalTestDerivative_unshear S.ha i φ x
  have hRestSub : volume.restrict (Ωs : Set Cartesian) ≤ volume.restrict (shear S.a '' S.U_core) :=
    Measure.restrict_mono (capOmegaSub_subset_core S) le_rfl
  have hu_lp : MemLp S.u 2 (volume.restrict (Ωs : Set Cartesian)) := S.hu_lp.mono_measure hRestSub
  have hG_lp : MemLp S.G 2 (volume.restrict (Ωs : Set Cartesian)) := S.hG_lp.mono_measure hRestSub
  have hp_lp : MemLp S.p 2 (volume.restrict (Ωs : Set Cartesian)) := S.hp_lp.mono_measure hRestSub
  have hCptCl : IsCompact (closure (Ωs : Set Cartesian)) := by
    have hSub : (Ωs : Set Cartesian) ⊆ shear S.a '' closedBall S.z₀ (S.R_cap / 16) :=
      (image_mono inter_subset_right).trans (image_mono ball_subset_closedBall)
    exact ((isCompact_closedBall S.z₀ (S.R_cap / 16)).image
      (contDiff_shear S.ha).continuous).of_isClosed_subset isClosed_closure
      (closure_minimal hSub ((isCompact_closedBall _ _).image (contDiff_shear S.ha).continuous).isClosed)
  have hMemLp_smooth {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
      {g : Cartesian → F} (hg : ContDiffOn ℝ ∞ g (shear S.a '' ball S.z₀ (S.R_cap / 2))) :
      MemLp g 2 (volume.restrict (Ωs : Set Cartesian)) := by
    let _ : IsFiniteMeasure (volume.restrict (Ωs : Set Cartesian)) :=
      isFiniteMeasure_restrict.mpr ((hCptCl.isBounded.subset subset_closure).measure_lt_top.ne)
    obtain ⟨B, hB⟩ := hCptCl.bddAbove_image (hg.continuousOn.mono (closure_capOmegaSub_subset_mid S)).norm
    refine MemLp.of_bound ((hg.continuousOn.mono (capOmegaSub_subset_mid S)).aestronglyMeasurable
      Ωs.isOpen.measurableSet) B ((ae_restrict_mem Ωs.isOpen.measurableSet).mono fun y hy => ?_)
    exact hB ⟨y, subset_closure hy, rfl⟩
  have hd_lp : MemLp S.d 2 (volume.restrict (Ωs : Set Cartesian)) := hMemLp_smooth S.hd_cd
  have hf_lp : MemLp S.f_eff 2 (volume.restrict (Ωs : Set Cartesian)) := hMemLp_smooth S.hf_cd
  have hΦ_lp : MemLp S.Φ_eff 2 (volume.restrict (Ωs : Set Cartesian)) := hMemLp_smooth S.hΦ_cd
  have hWeak_sub : WeakDerivative volume (Ωs : Set Cartesian) S.u S.G :=
    weakDerivative_restrict_open Ωs.isOpen (capOmegaSub_subset_core S) S.hWeak
  have hDiv_sub : ∀ᵐ y ∂(volume.restrict (Ωs : Set Cartesian)), divergenceOf (S.G y) = S.d y :=
    ae_restrict_of_ae_restrict_of_subset (capOmegaSub_subset_core S) S.hDiv
  have hMom_sub : ∀ ψ : Cartesian → Cartesian, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      tsupport ψ ⊆ (Ωs : Set Cartesian) →
      (∫ y in (Ωs : Set Cartesian),
          frobeniusPairing (stress S.η (S.p y) (S.G y) + S.Φ_eff y) (fderiv ℝ ψ y)) =
        ∫ y in (Ωs : Set Cartesian), ⟪S.f_eff y, ψ y⟫_ℝ := by
    intro ψ hψ hψc hψS
    have hCore := S.hMom ψ hψ hψc (hψS.trans (capOmegaSub_subset_mid S))
    have hL : (∫ y in shear S.a '' S.U_core,
          frobeniusPairing (stress S.η (S.p y) (S.G y) + S.Φ_eff y) (fderiv ℝ ψ y)) =
        ∫ y in (Ωs : Set Cartesian),
          frobeniusPairing (stress S.η (S.p y) (S.G y) + S.Φ_eff y) (fderiv ℝ ψ y) := by
      refine setIntegral_eq_of_support_subset Ωs.isOpen (capOmegaSub_subset_core S) fun y hy => ?_
      have hNot : y ∉ tsupport ψ := fun hm => hy (hψS hm)
      have hEv : ψ =ᶠ[𝓝 y] 0 := notMem_tsupport_iff_eventuallyEq.mp hNot
      have hZ : fderiv ℝ ψ y = 0 := by rw [hEv.fderiv_eq]; exact fderiv_const_apply (0 : Cartesian)
      have hP0 : ∀ M : Tensor, frobeniusPairing M (0 : Tensor) = 0 := fun M => by
        have hEq : frobeniusPairing M (0 : Tensor) =
            ∑ k : Fin 3, ⟪M (EuclideanSpace.single k 1), (0 : Cartesian)⟫_ℝ := rfl
        rw [hEq]; simp
      rw [hZ, hP0]
    have hR : (∫ y in shear S.a '' S.U_core, ⟪S.f_eff y, ψ y⟫_ℝ) =
        ∫ y in (Ωs : Set Cartesian), ⟪S.f_eff y, ψ y⟫_ℝ := by
      refine setIntegral_eq_of_support_subset Ωs.isOpen (capOmegaSub_subset_core S) fun y hy => ?_
      have hNot : y ∉ tsupport ψ := fun hm => hy (hψS hm)
      rw [image_eq_zero_of_notMem_tsupport hNot, inner_zero_right]
    rw [← hL, ← hR]
    exact hCore
  obtain ⟨hVelocity, hDiv, hStress⟩ := chart_weak_stress S.ha hL hu_lp hG_lp hp_lp hd_lp
    hf_lp hΦ_lp hWeak_sub hDiv_sub hMom_sub
  let U (j : Fin 3) := chartRegular S.ha Ωs (fun y => S.u y j)
  let V (j i : Fin 3) := chartRegular S.ha Ωs (fieldEntry S.G j i)
  let P_dist := chartRegular S.ha Ωs S.p
  let d_dist := chartRegular S.ha Ωs S.d
  let force (j : Fin 3) := chartRegular S.ha Ωs (fun y => S.f_eff y j)
  let flux (j i : Fin 3) := chartRegular S.ha Ωs (fieldEntry S.Φ_eff j i)
  let N := graphNormalField S.ha
  have hCoeff : ∀ i x, fderiv ℝ (N.coord i) x (EuclideanSpace.single (2 : Fin 3) 1) = 0 :=
    graphNormalField_verticalDerivative S.ha
  have hComm : ∀ i j φ, L_op i (L_op j φ) = L_op j (L_op i φ) :=
    physicalTestDerivative_commute S.ha
  have hFirst : ∀ i φ, L_op i φ = horizontalTestDerivative i φ + normalTestDerivative (N.coordTest i φ) :=
    physicalTestDerivative_eq_horizontal_add_normal S.ha
  have hSecond : ∀ φ, (∑ i, L_op i (L_op i φ)) =
      N.normSqTest (normalTestDerivative (normalTestDerivative φ)) + lowerLaplacianTest S.ha φ :=
    sum_physicalTestDerivative_sq S.ha
  obtain ⟨hSysDiv, hSysMom⟩ := normal_system_of_weak_stress hCoeff hComm hFirst hSecond
    hVelocity hDiv hStress
  have hForceSmooth : ∀ (j : Fin 3) (n : ℕ),
      AllHorizontalRepresentatives (normalDerivative^[n] (force j)) := fun j =>
    smoothData_allNormalHoriz P ((EuclideanSpace.proj j : Cartesian →L[ℝ] ℝ).contDiff.comp_contDiffOn S.hf_cd)
  have hdSmooth : ∀ n : ℕ, AllHorizontalRepresentatives (normalDerivative^[n] d_dist) :=
    smoothData_allNormalHoriz P S.hd_cd
  have hFluxSmooth : ∀ (j i : Fin 3) (n : ℕ),
      AllHorizontalRepresentatives (normalDerivative^[n] (flux j i)) := fun j i =>
    smoothData_allNormalHoriz P
      (((EuclideanSpace.proj j : Cartesian →L[ℝ] ℝ).comp
        (ContinuousLinearMap.apply ℝ Cartesian (axis i))).contDiff.comp_contDiffOn S.hΦ_cd)
  have hVertEq (j : Fin 3) : normalDerivative (U j) = V j 2 := by
    apply LinearMap.ext; intro φ
    rw [hVelocity j 2 φ, physicalDerivative_apply, hFirst 2 φ]
    have hH2 : horizontalTestDerivative (2 : Fin 3) φ = 0 := by
      ext x; simp [horizontalTestDerivative]
    have hC2 : N.coordTest 2 φ = φ := by
      ext x
      rw [N.coordTest_apply]
      change N.coeff x 2 * φ x = φ x
      rw [N.vertical, one_mul]
    rw [hH2, hC2, zero_add, normalDerivative_apply]
  have hInv : ∀ n : ℕ,
      (∀ k ≤ n, AllHorizontalRepresentatives (normalDerivative^[k] P_dist)) ∧
      (∀ k ≤ n + 1, ∀ j : Fin 3, AllHorizontalRepresentatives (normalDerivative^[k] (U j))) := by
    intro n
    induction n with
    | zero =>
        refine ⟨fun k hk => ?_, fun k hk j => ?_⟩
        · obtain rfl : k = 0 := Nat.le_zero.mp hk
          exact allHorizontal_p P
        · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hk with rfl | rfl
          · exact allHorizontal_u P j
          · rw [Function.iterate_one, hVertEq j]
            exact allHorizontal_G_vert P j
    | succ n ih =>
        obtain ⟨hP_ih, hU_ih⟩ := ih
        let D_div := normalDivergenceData horizontalTestDerivative U d_dist
        let K_mom := normalMomentumData S.η L_op horizontalTestDerivative (lowerLaplacianTest S.ha)
          U force P_dist d_dist flux
        have hD_hor : AllHorizontalRepresentatives (normalDerivative^[n] D_div) := by
          change AllHorizontalRepresentatives (normalDerivative^[n]
            (normalDerivative (d_dist + ∑ i, (U i).comp (horizontalTestDerivative i))))
          rw [← Function.iterate_succ_apply, normalDerivative_iterate_add,
            normalDerivative_iterate_sum]
          refine (hdSmooth (n + 1)).add (AllHorizontalRepresentatives.sum Finset.univ fun i _ => ?_)
          rw [normalDerivative_iterate_comp_horizontalTestDerivative]
          exact allHorizontal_comp_horizontalTestDerivative _ i (hU_ih (n + 1) (le_refl _) i)
        have hK_hor (j : Fin 3) : AllHorizontalRepresentatives (normalDerivative^[n] (K_mom j)) := by
          change AllHorizontalRepresentatives (normalDerivative^[n]
            (momentumForcing S.η L_op force d_dist flux j +
              S.η • (U j).comp (lowerLaplacianTest S.ha) + P_dist.comp (horizontalTestDerivative j)))
          simp only [momentumForcing, normalDerivative_iterate_add, normalDerivative_iterate_smul,
            normalDerivative_iterate_sum]
          refine ((((hForceSmooth j n).add
              ((allHorizontal_physicalDerivative n j d_dist hdSmooth).smul S.η)).add
            (AllHorizontalRepresentatives.sum Finset.univ fun i _ =>
              allHorizontal_physicalDerivative n i (flux j i) (hFluxSmooth j i))).add
            ((allHorizontal_comp_lowerLaplacian (capFlatOpen_bounded S) S.ha n (U j)
              fun k hk => hU_ih k hk j).smul S.η)).add ?_
          rw [normalDerivative_iterate_comp_horizontalTestDerivative]
          exact allHorizontal_comp_horizontalTestDerivative _ j (hP_ih n (le_refl n))
        obtain ⟨hSolveP, hSolveU⟩ := solve_iterated_normal_system (ne_of_gt S.hη) hCoeff
          hSysDiv hSysMom n
        have hP_next : AllHorizontalRepresentatives (normalDerivative^[n + 1] P_dist) := by
          have hEqP : normalDerivative^[n + 1] P_dist =
              (∑ i, mulDistribution (N.smooth_coord i)
                (mulDistribution N.smooth_invNormSq (normalDerivative^[n] (K_mom i)))) +
              S.η • normalDerivative^[n] D_div := by
            apply LinearMap.ext; intro φ
            rw [Function.iterate_succ_apply]
            have hR_eq :
                ((∑ i, mulDistribution (N.smooth_coord i)
                    (mulDistribution N.smooth_invNormSq (normalDerivative^[n] (K_mom i)))) +
                  S.η • normalDerivative^[n] D_div) φ =
                  ∑ i, (normalDerivative^[n] (K_mom i)) (N.invNormSqTest (N.coordTest i φ)) +
                    S.η * (normalDerivative^[n] D_div) φ := by
              simp only [LinearMap.add_apply, LinearMap.sum_apply, LinearMap.smul_apply,
                smul_eq_mul, mulDistribution_apply]
              try rfl
            rw [hR_eq]
            exact hSolveP φ
          rw [hEqP]
          refine (AllHorizontalRepresentatives.sum Finset.univ fun i _ => ?_).add
            (hD_hor.smul S.η)
          exact ((hK_hor i).mul (capFlatOpen_bounded S) N.smooth_invNormSq).mul
            (capFlatOpen_bounded S) (N.smooth_coord i)
        have hU_next (j : Fin 3) :
            AllHorizontalRepresentatives (normalDerivative^[n + 2] (U j)) := by
          have hEqU : normalDerivative^[n + 2] (U j) =
              S.η⁻¹ • (mulDistribution (N.smooth_coord j)
                  (mulDistribution N.smooth_invNormSq (normalDerivative^[n + 1] P_dist)) -
                mulDistribution N.smooth_invNormSq (normalDerivative^[n] (K_mom j))) := by
            apply LinearMap.ext; intro φ
            rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
            have hR_eq :
                (S.η⁻¹ • (mulDistribution (N.smooth_coord j)
                    (mulDistribution N.smooth_invNormSq (normalDerivative^[n + 1] P_dist)) -
                  mulDistribution N.smooth_invNormSq (normalDerivative^[n] (K_mom j)))) φ =
                  S.η⁻¹ *
                    ((normalDerivative^[n] (normalDerivative P_dist))
                        (N.invNormSqTest (N.coordTest j φ)) -
                      (normalDerivative^[n] (K_mom j)) (N.invNormSqTest φ)) := by
              simp only [LinearMap.smul_apply, LinearMap.sub_apply, smul_eq_mul,
                mulDistribution_apply, Function.iterate_succ_apply]
              try rfl
            rw [hR_eq]
            exact hSolveU j φ
          rw [hEqU]
          exact (((hP_next.mul (capFlatOpen_bounded S) N.smooth_invNormSq).mul
            (capFlatOpen_bounded S) (N.smooth_coord j)).sub
            ((hK_hor j).mul (capFlatOpen_bounded S) N.smooth_invNormSq)).smul S.η⁻¹
        refine ⟨fun k hk => ?_, fun k hk j => ?_⟩
        · rcases Nat.le_succ_iff.mp hk with hk | rfl
          · exact hP_ih k hk
          · exact hP_next
        · rcases Nat.le_succ_iff.mp hk with hk | rfl
          · exact hU_ih k hk j
          · exact hU_next j
  refine ⟨fun j w => hasL2Representative_of_allNormalAndHoriz w (U j) fun n => (hInv n).2 n (Nat.le_succ n) j,
    fun w => hasL2Representative_of_allNormalAndHoriz w P_dist fun n => (hInv n).1 n (le_refl n)⟩

private noncomputable def extendTest {W₁ W₂ : Opens Cartesian}
    (hSub : (W₁ : Set Cartesian) ⊆ (W₂ : Set Cartesian)) (φ : 𝓓(W₁, ℝ)) : 𝓓(W₂, ℝ) where
  toFun := φ
  contDiff' := φ.contDiff
  hasCompactSupport' := φ.hasCompactSupport
  tsupport_subset' := φ.tsupport_subset.trans hSub

private theorem extendTest_testDerivative {W₁ W₂ : Opens Cartesian}
    (hSub : (W₁ : Set Cartesian) ⊆ (W₂ : Set Cartesian)) (i : Fin 3) (φ : 𝓓(W₁, ℝ)) :
    testDerivative i (extendTest hSub φ) = extendTest hSub (testDerivative i φ) := by
  ext x
  change testDerivative i (extendTest hSub φ) x = testDerivative i φ x
  rw [testDerivative_apply, testDerivative_apply]
  rfl

private theorem coordinateDerivatives_commute_single {Ω : Opens Cartesian}
    (i : Fin 3) (w : List (Fin 3)) (S : TestFunctional Ω) :
    coordinateDerivatives w (Lemma05NormalJetClosure.coordinateDerivative i S) =
      Lemma05NormalJetClosure.coordinateDerivative i (coordinateDerivatives w S) := by
  induction w generalizing S with
  | nil => rfl
  | cons j w ih =>
      simp only [coordinateDerivatives, LinearMap.comp_apply]
      rw [Lemma05NormalJetClosure.coordinateDerivative_commutes j i S, ih _]

private theorem coordinateDerivatives_restrict_hasL2 {W₁ W₂ : Opens Cartesian}
    (hSub : (W₁ : Set Cartesian) ⊆ (W₂ : Set Cartesian))
    {v : Cartesian → ℝ} (hv : MemLp v 2 (volume.restrict (W₂ : Set Cartesian))) :
    ∀ (w : List (Fin 3)) (rep : Cartesian → ℝ),
      MemLp rep 2 (volume.restrict (W₂ : Set Cartesian)) →
      coordinateDerivatives w (regular (W := W₂) v) = regular (W := W₂) rep →
      coordinateDerivatives w (regular (W := W₁) v) = regular (W := W₁) rep := by
  intro w rep hRepMem hEq
  have hRest : volume.restrict (W₁ : Set Cartesian) ≤ volume.restrict (W₂ : Set Cartesian) :=
    Measure.restrict_mono hSub le_rfl
  have hv₁ : MemLp v 2 (volume.restrict (W₁ : Set Cartesian)) := hv.mono_measure hRest
  have hRep₁ : MemLp rep 2 (volume.restrict (W₁ : Set Cartesian)) := hRepMem.mono_measure hRest
  have hPair : ∀ (w' : List (Fin 3)) (g : Cartesian → ℝ)
      (hg₂ : MemLp g 2 (volume.restrict (W₂ : Set Cartesian))) (φ : 𝓓(W₁, ℝ)),
      coordinateDerivatives w' (regular (W := W₁) g) φ =
        coordinateDerivatives w' (regular (W := W₂) g) (extendTest hSub φ) := by
    intro w'
    induction w' with
    | nil =>
        intro g hg₂ φ
        have hg₁ := hg₂.mono_measure hRest
        change regular (W := W₁) g φ = regular (W := W₂) g (extendTest hSub φ)
        rw [regular_apply hg₁, regular_apply hg₂]
        refine setIntegral_eq_of_support_subset W₁.isOpen hSub (fun x hx => ?_) |>.symm
        have hNot : x ∉ tsupport (φ : Cartesian → ℝ) := fun hm => hx (φ.tsupport_subset hm)
        change extendTest hSub φ x * g x = 0
        have hZ : extendTest hSub φ x = 0 := image_eq_zero_of_notMem_tsupport hNot
        rw [hZ, zero_mul]
    | cons i w' ih =>
        intro g hg₂ φ
        simp only [coordinateDerivatives, LinearMap.comp_apply]
        rw [coordinateDerivatives_commute_single i w' (regular (W := W₁) g),
          coordinateDerivatives_commute_single i w' (regular (W := W₂) g),
          coordinateDerivative_apply, coordinateDerivative_apply,
          extendTest_testDerivative, ih g hg₂ (testDerivative i φ)]
  apply LinearMap.ext; intro φ
  rw [hPair w v hv φ, hEq]
  exact (hPair [] rep hRepMem φ).symm

end

end TangentialAndNormalRegularity

section SobolevToSmooth

open Filter MeasureTheory Set Metric TopologicalSpace
open Lemma03LocalMollify Lemma05NormalShear Lemma05NormalJetClosure
  Lemma05NormalMomentumPhysical Lemma05Statement
open RigidNormalization WallFTCAbsorption TangentialDiffeo CapWeakExtension
open scoped ContDiff ENNReal NNReal InnerProductSpace BigOperators

noncomputable section

private theorem cartesian_sum_axis (v : Cartesian) :
    (∑ j : Fin 3, (v j) • axis j) = v := by
  ext k
  fin_cases k <;> simp [axis, Fin.sum_univ_three]

private theorem shear_zero_eq (z : Cartesian) :
    shear (0 : Transverse → ℝ) z = z := by
  ext k
  fin_cases k <;> simp [shear, axis]

private theorem shear_zero_image (s : Set Cartesian) :
    shear (0 : Transverse → ℝ) '' s = s := by
  ext z
  constructor
  · rintro ⟨w, hw, rfl⟩
    simpa only [shear_zero_eq] using hw
  · intro hz
    exact ⟨z, hz, shear_zero_eq z⟩

private theorem volume_plane_two_eq_zero :
    (volume : Measure Cartesian) {z : Cartesian | z 2 = 0} = 0 := by
  let L : Cartesian →ₗ[ℝ] ℝ := (EuclideanSpace.proj (2 : Fin 3) : Cartesian →L[ℝ] ℝ).toLinearMap
  let ker₂ : Submodule ℝ Cartesian := LinearMap.ker L
  have hNeTop : ker₂ ≠ ⊤ := by
    intro hTop
    have hMem : axis (2 : Fin 3) ∈ ker₂ := hTop ▸ Submodule.mem_top
    have hZero : (axis (2 : Fin 3) : Cartesian) 2 = 0 := by
      simpa [ker₂, L] using hMem
    simp [axis] at hZero
  change (volume : Measure Cartesian) (ker₂ : Set Cartesian) = 0
  exact Measure.addHaar_submodule volume ker₂ hNeTop

private theorem volume_closedBall_half_ae_eq (z₀ : Cartesian) (r : ℝ) :
    (closedBall z₀ r ∩ {z : Cartesian | 0 < z 2} : Set Cartesian) =ᵐ[volume]
      (closedBall z₀ r ∩ {z : Cartesian | 0 ≤ z 2} : Set Cartesian) := by
  show (volume : Measure Cartesian)
      {z : Cartesian |
        (z ∈ (closedBall z₀ r ∩ {z : Cartesian | 0 < z 2} : Set Cartesian)) ≠
          (z ∈ (closedBall z₀ r ∩ {z : Cartesian | 0 ≤ z 2} : Set Cartesian))} = 0
  refine measure_mono_null (fun z hz => ?_) volume_plane_two_eq_zero
  change z 2 = 0
  by_contra hNe
  have hSame : (z ∈ (closedBall z₀ r ∩ {z : Cartesian | 0 < z 2} : Set Cartesian)) ↔
      (z ∈ (closedBall z₀ r ∩ {z : Cartesian | 0 ≤ z 2} : Set Cartesian)) := by
    simp only [mem_inter_iff, mem_ofPred_eq]
    constructor
    · rintro ⟨hB, hPos⟩; exact ⟨hB, le_of_lt hPos⟩
    · rintro ⟨hB, hNonneg⟩; exact ⟨hB, lt_of_le_of_ne hNonneg (Ne.symm hNe)⟩
  exact hz (propext hSame)

private theorem norm_sub_lt_of_coord_abs_lt {x y : Cartesian} {c₀ c₁ c₂ R : ℝ}
    (hR : 0 < R) (h0 : |x 0 - y 0| < c₀) (h1 : |x 1 - y 1| < c₁) (h2 : |x 2 - y 2| < c₂)
    (hSq : c₀ ^ 2 + c₁ ^ 2 + c₂ ^ 2 ≤ R ^ 2) : dist x y < R := by
  rw [dist_eq_norm, EuclideanSpace.norm_eq, Fin.sum_univ_three]
  refine (Real.sqrt_lt' hR).mpr ?_
  simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
  have ha0 : (x 0 - y 0) ^ 2 < c₀ ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg (x 0 - y 0)]
  have ha1 : (x 1 - y 1) ^ 2 < c₁ ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg (x 1 - y 1)]
  have ha2 : (x 2 - y 2) ^ 2 < c₂ ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg (x 2 - y 2)]
  linarith

private structure BoxPatch (v₀ : Cartesian → ℝ) (K H_pos : Set Cartesian) (m : ℕ) (q : Cartesian) where
  G : Set Cartesian
  B : Set Cartesian
  v : Cartesian → ℝ
  hG_open : IsOpen G
  hqG : q ∈ G
  hB_open : IsOpen B
  hGB_eq : G ∩ H_pos = B
  hGK_sub : G ∩ K ⊆ closure B
  hv_cd : ContDiffOn ℝ m v (closure B)
  hv_ae : v₀ =ᵐ[volume.restrict B] v

private theorem box_smooth_of_hasL2 {S : CapWeakSetup} (m : ℕ)
    {v₀ : Cartesian → ℝ} (hv₀ : MemLp v₀ 2 (volume.restrict (capFlatOpen S : Set Cartesian)))
    (hAll : ∀ w : List (Fin 3),
      HasL2Representative (coordinateDerivatives w (regular (W := capFlatOpen S) v₀)))
    (a₀ b₀ a₁ b₁ : Fin 3 → ℝ) (hab₀ : ∀ i, a₀ i < b₀ i)
    (h0Lo : a₁ 0 < a₀ 0) (h0Hi : b₀ 0 < b₁ 0)
    (h1Lo : a₁ 1 < a₀ 1) (h1Hi : b₀ 1 < b₁ 1)
    (h2Lo : a₁ 2 ≤ a₀ 2) (h2Hi : b₀ 2 < b₁ 2)
    (hBoxSub : boxSet a₁ b₁ ⊆ (capFlatOpen S : Set Cartesian)) :
    ∃ v_sm, ContDiffOn ℝ m v_sm (closure (boxSet a₀ b₀)) ∧
      ∀ᵐ z ∂(volume.restrict (boxSet a₀ b₀)), v₀ z = v_sm z := by
  classical
  let W₁ : Opens Cartesian := ⟨boxSet a₁ b₁, isOpen_boxSet a₁ b₁⟩
  let rep : ∀ w : List (Fin 3), w.length ≤ m + 3 → Cartesian → ℝ := fun w _ =>
    match w with
    | [] => v₀
    | i :: w' => (hAll (i :: w')).choose
  have hRepMem : ∀ w (hw : w.length ≤ m + 3),
      MemLp (rep w hw) 2 (volume.restrict (boxSet a₁ b₁)) := by
    intro w hw
    cases w with
    | nil => exact hv₀.mono_measure (Measure.restrict_mono hBoxSub le_rfl)
    | cons i w' =>
        exact (hAll (i :: w')).choose_spec.1.mono_measure (Measure.restrict_mono hBoxSub le_rfl)
  have hRepEq : ∀ w (hw : w.length ≤ m + 3),
      coordinateDerivatives w (regular (W := W₁) v₀) = regular (W := W₁) (rep w hw) := by
    intro w hw
    cases w with
    | nil => rfl
    | cons i w' =>
        exact coordinateDerivatives_restrict_hasL2 hBoxSub hv₀ (i :: w') _
          (hAll (i :: w')).choose_spec.1 (hAll (i :: w')).choose_spec.2
  exact contDiffOn_of_mixedL2_box m a₀ b₀ a₁ b₁ hab₀ h0Lo h0Hi h1Lo h1Hi h2Lo h2Hi
    (hv₀.mono_measure (Measure.restrict_mono hBoxSub le_rfl)) rep hRepMem rfl hRepEq

private theorem glue_smooth_of_patches (m : ℕ) (K H_pos : Set Cartesian)
    (hK_cpt : IsCompact K) (hH_open : IsOpen H_pos)
    (hDense : ∀ {U : Set Cartesian}, IsOpen U → ∀ y ∈ K, y ∈ U → y ∈ closure (U ∩ H_pos))
    (v₀ : Cartesian → ℝ) (patch : ∀ q ∈ K, BoxPatch v₀ K H_pos m q) :
    ∃ v_sm : Cartesian → ℝ,
      ContDiffOn ℝ m v_sm K ∧ v_sm =ᵐ[volume.restrict (K ∩ H_pos)] v₀ := by
  classical
  have hOverlap : ∀ (x : Cartesian) (hx : x ∈ K) (y : Cartesian) (hy : y ∈ K),
      y ∈ (patch x hx).G → (patch y hy).v y = (patch x hx).v y := by
    intro x hx y hy hyGx
    let Px := patch x hx
    let Py := patch y hy
    let W := Px.G ∩ Py.G ∩ H_pos
    have hW_open : IsOpen W := (Px.hG_open.inter Py.hG_open).inter hH_open
    have hW_eq : W = Px.B ∩ Py.B := by
      ext z
      simp only [W, mem_inter_iff]
      rw [← Px.hGB_eq, ← Py.hGB_eq]
      simp only [mem_inter_iff]
      tauto
    have hW_sub_x : W ⊆ closure Px.B := (hW_eq ▸ inter_subset_left).trans subset_closure
    have hW_sub_y : W ⊆ closure Py.B := (hW_eq ▸ inter_subset_right).trans subset_closure
    have hx_ae : Px.v =ᵐ[volume.restrict W] v₀ :=
      EventuallyEq.symm (ae_restrict_of_ae_restrict_of_subset (hW_eq ▸ inter_subset_left) Px.hv_ae)
    have hy_ae : v₀ =ᵐ[volume.restrict W] Py.v :=
      ae_restrict_of_ae_restrict_of_subset (hW_eq ▸ inter_subset_right) Py.hv_ae
    have hEqW : EqOn Px.v Py.v W :=
      Measure.eqOn_open_of_ae_eq (hx_ae.trans hy_ae) hW_open
        (Px.hv_cd.continuousOn.mono hW_sub_x) (Py.hv_cd.continuousOn.mono hW_sub_y)
    have hyW : y ∈ closure W := hDense (Px.hG_open.inter Py.hG_open) y hy ⟨hyGx, Py.hqG⟩
    have : (𝓝[W] y).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hyW
    have hTx : Tendsto Px.v (𝓝[W] y) (𝓝 (Px.v y)) :=
      (Px.hv_cd.continuousOn.continuousWithinAt (Px.hGK_sub ⟨hyGx, hy⟩)).mono_left
        (nhdsWithin_mono _ hW_sub_x)
    have hTy : Tendsto Py.v (𝓝[W] y) (𝓝 (Py.v y)) :=
      (Py.hv_cd.continuousOn.continuousWithinAt (Py.hGK_sub ⟨Py.hqG, hy⟩)).mono_left
        (nhdsWithin_mono _ hW_sub_y)
    exact tendsto_nhds_unique (hTy.congr' (eventuallyEq_of_mem self_mem_nhdsWithin fun _ hz =>
      (hEqW hz).symm)) hTx
  let v_sm : Cartesian → ℝ := fun z => if hz : z ∈ K then (patch z hz).v z else 0
  refine ⟨v_sm, ?_, ?_⟩
  · intro x hx
    let Px := patch x hx
    have hCx : ContDiffWithinAt ℝ m Px.v (Px.G ∩ K) x :=
      (Px.hv_cd.mono Px.hGK_sub).contDiffWithinAt ⟨Px.hqG, hx⟩
    have hCxK : ContDiffWithinAt ℝ m Px.v K x :=
      (contDiffWithinAt_inter (Px.hG_open.mem_nhds Px.hqG)).mp
        (by simpa only [inter_comm] using hCx)
    have hEv : v_sm =ᶠ[𝓝[K] x] Px.v := by
      filter_upwards [inter_mem_nhdsWithin K (Px.hG_open.mem_nhds Px.hqG)] with y hy
      dsimp only [v_sm]
      split_ifs with h
      · exact hOverlap x hx y hy.1 hy.2
      · exact absurd hy.1 h
    have hAt : v_sm x = Px.v x := by
      dsimp only [v_sm]
      split_ifs
      rfl
    exact hCxK.congr_of_eventuallyEq hEv hAt
  · obtain ⟨t, ht⟩ := hK_cpt.elim_finite_subcover (fun q : K => (patch q.1 q.2).G)
      (fun q => (patch q.1 q.2).hG_open) (fun x hx => mem_iUnion.mpr ⟨⟨x, hx⟩, (patch x hx).hqG⟩)
    have hCov : K ∩ H_pos ⊆ ⋃ q ∈ t, (K ∩ (patch q.1 q.2).B) := by
      intro z hz
      rcases mem_iUnion₂.mp (ht hz.1) with ⟨q, hq, hzG⟩
      refine mem_iUnion₂.mpr ⟨q, hq, hz.1, ?_⟩
      rw [← (patch q.1 q.2).hGB_eq]
      exact ⟨hzG, hz.2⟩
    refine ae_restrict_of_ae_restrict_of_subset hCov ?_
    change v_sm =ᵐ[volume.restrict (⋃ q ∈ t, (K ∩ (patch q.1 q.2).B))] v₀
    rw [ae_eq_restrict_biUnion_finset_iff]
    intro q _
    have hAE_q : v₀ =ᵐ[volume.restrict (K ∩ (patch q.1 q.2).B)] (patch q.1 q.2).v :=
      ae_restrict_of_ae_restrict_of_subset inter_subset_right (patch q.1 q.2).hv_ae
    have hMeas_q : MeasurableSet (K ∩ (patch q.1 q.2).B) :=
      hK_cpt.isClosed.measurableSet.inter (patch q.1 q.2).hB_open.measurableSet
    have hEq_q : v_sm =ᵐ[volume.restrict (K ∩ (patch q.1 q.2).B)] (patch q.1 q.2).v := by
      refine (ae_restrict_mem hMeas_q).mono fun z hz => ?_
      have hzG : z ∈ (patch q.1 q.2).G := by
        have hzB := hz.2
        rw [← (patch q.1 q.2).hGB_eq] at hzB
        exact hzB.1
      dsimp only [v_sm]
      split_ifs with h
      · exact hOverlap q.1 q.2 z hz.1 hzG
      · exact absurd hz.1 h
    exact hEq_q.trans (EventuallyEq.symm hAE_q)

private theorem capPack_scalar_smooth_ball (S : CapWeakSetup) (m : ℕ)
    (hBallSub : ball S.z₀ (S.R_cap / 16) ⊆ S.U_core) {r : ℝ} (hr : r ≤ S.R_cap / 32)
    (v₀ : Cartesian → ℝ) (hv₀ : MemLp v₀ 2 (volume.restrict (capFlatOpen S : Set Cartesian)))
    (hAll : ∀ w : List (Fin 3),
      HasL2Representative (coordinateDerivatives w (regular (W := capFlatOpen S) v₀))) :
    ∃ v_sm : Cartesian → ℝ,
      ContDiffOn ℝ m v_sm (closedBall S.z₀ r) ∧
      v_sm =ᵐ[volume.restrict (closedBall S.z₀ r)] v₀ := by
  let K : Set Cartesian := closedBall S.z₀ r
  let δ : ℝ := S.R_cap / 256
  have hδ : 0 < δ := div_pos S.hRcap (by norm_num)
  have hPatch : ∀ q ∈ K, BoxPatch v₀ K (univ : Set Cartesian) m q := by
    intro q hq
    let a₀ : Fin 3 → ℝ := ![q 0 - δ, q 1 - δ, q 2 - δ]
    let b₀ : Fin 3 → ℝ := ![q 0 + δ, q 1 + δ, q 2 + δ]
    let a₁ : Fin 3 → ℝ := ![q 0 - 2 * δ, q 1 - 2 * δ, q 2 - 2 * δ]
    let b₁ : Fin 3 → ℝ := ![q 0 + 2 * δ, q 1 + 2 * δ, q 2 + 2 * δ]
    have hab₀ : ∀ i, a₀ i < b₀ i := fun i => by fin_cases i <;> simp [a₀, b₀] <;> linarith
    have hBoxSub : boxSet a₁ b₁ ⊆ (capFlatOpen S : Set Cartesian) := by
      intro z hz
      have hzq : dist z q < 4 * δ := by
        have hz0l : a₁ 0 < z 0 := hz.1.1
        have hz0r : z 0 < b₁ 0 := hz.1.2
        have hz1l : a₁ 1 < z 1 := hz.2.1.1
        have hz1r : z 1 < b₁ 1 := hz.2.1.2
        have hz2l : a₁ 2 < z 2 := hz.2.2.1
        have hz2r : z 2 < b₁ 2 := hz.2.2.2
        simp [a₁, b₁] at hz0l hz0r hz1l hz1r hz2l hz2r
        refine norm_sub_lt_of_coord_abs_lt (c₀ := 2 * δ) (c₁ := 2 * δ) (c₂ := 2 * δ) (R := 4 * δ)
          (by positivity) ?_ ?_ ?_ (by nlinarith)
        · exact abs_sub_lt_iff.mpr ⟨by linarith, by linarith⟩
        · exact abs_sub_lt_iff.mpr ⟨by linarith, by linarith⟩
        · exact abs_sub_lt_iff.mpr ⟨by linarith, by linarith⟩
      have hzBall : z ∈ ball S.z₀ (S.R_cap / 16) := by
        rw [mem_ball]
        have hqz₀ : dist q S.z₀ ≤ S.R_cap / 32 := (mem_closedBall.mp hq).trans hr
        calc
          dist z S.z₀ ≤ dist z q + dist q S.z₀ := dist_triangle z q S.z₀
          _ < 4 * δ + S.R_cap / 32 := add_lt_add_of_lt_of_le hzq hqz₀
          _ < S.R_cap / 16 := by dsimp only [δ]; linarith [S.hRcap]
      rw [capFlatOpen_coe]
      exact ⟨hBallSub hzBall, hzBall⟩
    let hv_ex := box_smooth_of_hasL2 m hv₀ hAll a₀ b₀ a₁ b₁ hab₀
      (by simp [a₀, a₁]; linarith) (by simp [b₀, b₁]; linarith)
      (by simp [a₀, a₁]; linarith) (by simp [b₀, b₁]; linarith)
      (by simp [a₀, a₁]; linarith) (by simp [b₀, b₁]; linarith) hBoxSub
    refine
      { G := boxSet a₀ b₀
        B := boxSet a₀ b₀
        v := hv_ex.choose
        hG_open := isOpen_boxSet a₀ b₀
        hqG := ⟨⟨by simp [a₀]; linarith, by simp [b₀]; linarith⟩,
          ⟨by simp [a₀]; linarith, by simp [b₀]; linarith⟩,
          ⟨by simp [a₀]; linarith, by simp [b₀]; linarith⟩⟩
        hB_open := isOpen_boxSet a₀ b₀
        hGB_eq := inter_univ _
        hGK_sub := inter_subset_left.trans subset_closure
        hv_cd := hv_ex.choose_spec.1
        hv_ae := hv_ex.choose_spec.2 }
  obtain ⟨v_sm, hv_cd, hv_ae⟩ := glue_smooth_of_patches m K univ (isCompact_closedBall S.z₀ r)
    isOpen_univ (fun _ _ _ hyU => subset_closure (by simpa only [inter_univ] using hyU)) v₀ hPatch
  exact ⟨v_sm, hv_cd, by simpa only [inter_univ] using hv_ae⟩

private theorem capPack_scalar_smooth_halfBall (S : CapWeakSetup) (m : ℕ)
    (hHalfSub : ball S.z₀ (S.R_cap / 16) ∩ {z : Cartesian | 0 < z 2} ⊆ S.U_core)
    {r : ℝ} (hr : r ≤ S.R_cap / 32)
    (v₀ : Cartesian → ℝ) (hv₀ : MemLp v₀ 2 (volume.restrict (capFlatOpen S : Set Cartesian)))
    (hAll : ∀ w : List (Fin 3),
      HasL2Representative (coordinateDerivatives w (regular (W := capFlatOpen S) v₀))) :
    ∃ v_sm : Cartesian → ℝ,
      ContDiffOn ℝ m v_sm (closedBall S.z₀ r ∩ {z : Cartesian | 0 ≤ z 2}) ∧
      v_sm =ᵐ[volume.restrict (closedBall S.z₀ r ∩ {z : Cartesian | 0 ≤ z 2})] v₀ := by
  let H_pos : Set Cartesian := {z : Cartesian | 0 < z 2}
  let H_nonneg : Set Cartesian := {z : Cartesian | 0 ≤ z 2}
  let K : Set Cartesian := closedBall S.z₀ r ∩ H_nonneg
  have hH_open : IsOpen H_pos :=
    isOpen_lt continuous_const (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 2)
  have hH_closed : IsClosed H_nonneg :=
    isClosed_le continuous_const (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 2)
  have hK_cpt : IsCompact K := (isCompact_closedBall S.z₀ r).inter_right hH_closed
  let δ : ℝ := S.R_cap / 256
  have hδ : 0 < δ := div_pos S.hRcap (by norm_num)
  have hPatch : ∀ q ∈ K, BoxPatch v₀ K H_pos m q := by
    intro q hq
    have hqz₀ : dist q S.z₀ ≤ S.R_cap / 32 := (mem_closedBall.mp hq.1).trans hr
    have hq2 : 0 ≤ q 2 := hq.2
    by_cases hLow : q 2 < δ
    · let a₀ : Fin 3 → ℝ := ![q 0 - δ, q 1 - δ, 0]
      let b₀ : Fin 3 → ℝ := ![q 0 + δ, q 1 + δ, 2 * δ]
      let a₁ : Fin 3 → ℝ := ![q 0 - 2 * δ, q 1 - 2 * δ, 0]
      let b₁ : Fin 3 → ℝ := ![q 0 + 2 * δ, q 1 + 2 * δ, 3 * δ]
      have hab₀ : ∀ i, a₀ i < b₀ i := fun i => by fin_cases i <;> simp [a₀, b₀] <;> linarith
      have hBoxSub : boxSet a₁ b₁ ⊆ (capFlatOpen S : Set Cartesian) := by
        intro z hz
        have hzq : dist z q < 5 * δ := by
          have hz0l : a₁ 0 < z 0 := hz.1.1
          have hz0r : z 0 < b₁ 0 := hz.1.2
          have hz1l : a₁ 1 < z 1 := hz.2.1.1
          have hz1r : z 1 < b₁ 1 := hz.2.1.2
          have hz2l : a₁ 2 < z 2 := hz.2.2.1
          have hz2r : z 2 < b₁ 2 := hz.2.2.2
          simp [a₁, b₁] at hz0l hz0r hz1l hz1r hz2l hz2r
          refine norm_sub_lt_of_coord_abs_lt (c₀ := 2 * δ) (c₁ := 2 * δ) (c₂ := 3 * δ) (R := 5 * δ)
            (by positivity) ?_ ?_ ?_ (by nlinarith)
          · exact abs_sub_lt_iff.mpr ⟨by linarith, by linarith⟩
          · exact abs_sub_lt_iff.mpr ⟨by linarith, by linarith⟩
          · exact abs_sub_lt_iff.mpr ⟨by linarith [hz2r, hq2], by linarith [hz2l, hLow, hδ]⟩
        have hzBall : z ∈ ball S.z₀ (S.R_cap / 16) := by
          rw [mem_ball]
          calc
            dist z S.z₀ ≤ dist z q + dist q S.z₀ := dist_triangle z q S.z₀
            _ < 5 * δ + S.R_cap / 32 := add_lt_add_of_lt_of_le hzq hqz₀
            _ < S.R_cap / 16 := by dsimp only [δ]; linarith [S.hRcap]
        have hzPos : z ∈ H_pos := hz.2.2.1
        rw [capFlatOpen_coe]
        exact ⟨hHalfSub ⟨hzBall, hzPos⟩, hzBall⟩
      let hv_ex := box_smooth_of_hasL2 m hv₀ hAll a₀ b₀ a₁ b₁ hab₀
        (by simp [a₀, a₁]; linarith) (by simp [b₀, b₁]; linarith)
        (by simp [a₀, a₁]; linarith) (by simp [b₀, b₁]; linarith)
        (by simp [a₀, a₁]) (by simp [b₀, b₁]; linarith) hBoxSub
      let G : Set Cartesian :=
        {z : Cartesian | z 0 ∈ Ioo (q 0 - δ) (q 0 + δ) ∧
          z 1 ∈ Ioo (q 1 - δ) (q 1 + δ) ∧ z 2 < 2 * δ}
      have hG_open : IsOpen G :=
        ((isOpen_Ioo.preimage (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 0)).inter
          ((isOpen_Ioo.preimage (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 1)).inter
            (isOpen_Iio.preimage (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 2))))
      have hqG : q ∈ G := ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, by linarith⟩
      have hGB_eq : G ∩ H_pos = boxSet a₀ b₀ := by
        ext z
        simp only [G, H_pos, boxSet, mem_inter_iff, mem_ofPred_eq, mem_Ioo, a₀, b₀,
          Matrix.cons_val_zero, Matrix.cons_val_one]
        constructor
        · rintro ⟨⟨h0, h1, h2⟩, hpos⟩
          exact ⟨h0, h1, hpos, h2⟩
        · rintro ⟨h0, h1, hpos, h2⟩
          exact ⟨⟨h0, h1, h2⟩, hpos⟩
      have hGK_sub : G ∩ K ⊆ closure (boxSet a₀ b₀) := by
        intro z hz
        rw [Metric.mem_closure_iff]
        intro ε hε
        let t : ℝ := (min ε (2 * δ - z 2)) / 2
        have ht_pos : 0 < t := div_pos (lt_min hε (sub_pos.mpr hz.1.2.2)) (by norm_num)
        have ht_eps : t < ε := (div_lt_self (lt_min hε (sub_pos.mpr hz.1.2.2)) (by norm_num)).trans_le
          (min_le_left _ _)
        have ht_top : t < 2 * δ - z 2 :=
          (div_lt_self (lt_min hε (sub_pos.mpr hz.1.2.2)) (by norm_num)).trans_le (min_le_right _ _)
        refine ⟨z + t • axis 2, ?_, ?_⟩
        · refine ⟨?_, ?_, ?_⟩
          · have hz0eq : (z + t • axis 2) 0 = z 0 := by simp [axis]
            have ha00 : a₀ 0 = q 0 - δ := by simp [a₀]
            have hb00 : b₀ 0 = q 0 + δ := by simp [b₀]
            rw [hz0eq, ha00, hb00]
            exact hz.1.1
          · have hz1eq : (z + t • axis 2) 1 = z 1 := by simp [axis]
            have ha01 : a₀ 1 = q 1 - δ := by simp [a₀]
            have hb01 : b₀ 1 = q 1 + δ := by simp [b₀]
            rw [hz1eq, ha01, hb01]
            exact hz.1.2.1
          · have hz2eq : (z + t • axis 2) 2 = z 2 + t := by simp [axis]
            have ha02 : a₀ 2 = 0 := by simp [a₀]
            have hb02 : b₀ 2 = 2 * δ := by simp [b₀]
            have hz2_nonneg : 0 ≤ z 2 := hz.2.2
            rw [mem_Ioo, hz2eq, ha02, hb02]
            exact ⟨by linarith, by linarith⟩
        · rw [dist_eq_norm, sub_add_cancel_left, norm_neg, norm_smul, Real.norm_eq_abs,
            abs_of_pos ht_pos, show ‖axis (2 : Fin 3)‖ = 1 by simp [axis, PiLp.norm_single], mul_one]
          exact ht_eps
      exact
        { G := G
          B := boxSet a₀ b₀
          v := hv_ex.choose
          hG_open := hG_open
          hqG := hqG
          hB_open := isOpen_boxSet a₀ b₀
          hGB_eq := hGB_eq
          hGK_sub := hGK_sub
          hv_cd := hv_ex.choose_spec.1
          hv_ae := hv_ex.choose_spec.2 }
    · have hq2_ge : δ ≤ q 2 := le_of_not_gt hLow
      let a₀ : Fin 3 → ℝ := ![q 0 - δ / 4, q 1 - δ / 4, q 2 - δ / 4]
      let b₀ : Fin 3 → ℝ := ![q 0 + δ / 4, q 1 + δ / 4, q 2 + δ / 4]
      let a₁ : Fin 3 → ℝ := ![q 0 - δ / 2, q 1 - δ / 2, q 2 - δ / 2]
      let b₁ : Fin 3 → ℝ := ![q 0 + δ / 2, q 1 + δ / 2, q 2 + δ / 2]
      have hab₀ : ∀ i, a₀ i < b₀ i := fun i => by fin_cases i <;> simp [a₀, b₀] <;> linarith
      have hBoxSub : boxSet a₁ b₁ ⊆ (capFlatOpen S : Set Cartesian) := by
        intro z hz
        have hzq : dist z q < δ := by
          have hz0l : a₁ 0 < z 0 := hz.1.1
          have hz0r : z 0 < b₁ 0 := hz.1.2
          have hz1l : a₁ 1 < z 1 := hz.2.1.1
          have hz1r : z 1 < b₁ 1 := hz.2.1.2
          have hz2l : a₁ 2 < z 2 := hz.2.2.1
          have hz2r : z 2 < b₁ 2 := hz.2.2.2
          simp [a₁, b₁] at hz0l hz0r hz1l hz1r hz2l hz2r
          refine norm_sub_lt_of_coord_abs_lt (c₀ := δ / 2) (c₁ := δ / 2) (c₂ := δ / 2) (R := δ)
            hδ ?_ ?_ ?_ (by nlinarith)
          · exact abs_sub_lt_iff.mpr ⟨by linarith, by linarith⟩
          · exact abs_sub_lt_iff.mpr ⟨by linarith, by linarith⟩
          · exact abs_sub_lt_iff.mpr ⟨by linarith, by linarith⟩
        have hzBall : z ∈ ball S.z₀ (S.R_cap / 16) := by
          rw [mem_ball]
          calc
            dist z S.z₀ ≤ dist z q + dist q S.z₀ := dist_triangle z q S.z₀
            _ < δ + S.R_cap / 32 := add_lt_add_of_lt_of_le hzq hqz₀
            _ < S.R_cap / 16 := by dsimp only [δ]; linarith [S.hRcap]
        have hzPos : z ∈ H_pos := by
          have hz2 : a₁ 2 < z 2 := hz.2.2.1
          change q 2 - δ / 2 < z 2 at hz2
          change 0 < z 2
          linarith
        rw [capFlatOpen_coe]
        exact ⟨hHalfSub ⟨hzBall, hzPos⟩, hzBall⟩
      let hv_ex := box_smooth_of_hasL2 m hv₀ hAll a₀ b₀ a₁ b₁ hab₀
        (by simp [a₀, a₁]; linarith) (by simp [b₀, b₁]; linarith)
        (by simp [a₀, a₁]; linarith) (by simp [b₀, b₁]; linarith)
        (by simp [a₀, a₁]; linarith) (by simp [b₀, b₁]; linarith) hBoxSub
      have hGB_eq : boxSet a₀ b₀ ∩ H_pos = boxSet a₀ b₀ := by
        refine inter_eq_left.mpr fun z hz => ?_
        have hz2 : a₀ 2 < z 2 := hz.2.2.1
        change q 2 - δ / 4 < z 2 at hz2
        change 0 < z 2
        linarith
      exact
        { G := boxSet a₀ b₀
          B := boxSet a₀ b₀
          v := hv_ex.choose
          hG_open := isOpen_boxSet a₀ b₀
          hqG := ⟨⟨by simp [a₀]; linarith, by simp [b₀]; linarith⟩,
            ⟨by simp [a₀]; linarith, by simp [b₀]; linarith⟩,
            ⟨by simp [a₀]; linarith, by simp [b₀]; linarith⟩⟩
          hB_open := isOpen_boxSet a₀ b₀
          hGB_eq := hGB_eq
          hGK_sub := inter_subset_left.trans subset_closure
          hv_cd := hv_ex.choose_spec.1
          hv_ae := hv_ex.choose_spec.2 }
  have hDense : ∀ {U : Set Cartesian}, IsOpen U → ∀ y ∈ K, y ∈ U → y ∈ closure (U ∩ H_pos) := by
    intro U hUo y hyK hyU
    rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨ρ, hρ, hyBall⟩ := Metric.isOpen_iff.mp hUo y hyU
    let t : ℝ := (min ε ρ) / 2
    have ht_pos : 0 < t := div_pos (lt_min hε hρ) (by norm_num)
    have ht_eps : t < ε := (div_lt_self (lt_min hε hρ) (by norm_num)).trans_le (min_le_left _ _)
    have ht_rho : t < ρ := (div_lt_self (lt_min hε hρ) (by norm_num)).trans_le (min_le_right _ _)
    refine ⟨y + t • axis 2, ⟨hyBall ?_, ?_⟩, ?_⟩
    · rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_of_pos ht_pos, show ‖axis (2 : Fin 3)‖ = 1 by simp [axis, PiLp.norm_single], mul_one]
      exact ht_rho
    · change 0 < (y + t • axis 2) 2
      have hEq : (y + t • axis 2) 2 = y 2 + t := by simp [axis]
      have hy2 : 0 ≤ y 2 := hyK.2
      rw [hEq]
      linarith
    · rw [dist_eq_norm, sub_add_cancel_left, norm_neg, norm_smul, Real.norm_eq_abs,
        abs_of_pos ht_pos, show ‖axis (2 : Fin 3)‖ = 1 by simp [axis, PiLp.norm_single], mul_one]
      exact ht_eps
  obtain ⟨v_sm, hv_cd, hv_ae⟩ := glue_smooth_of_patches m K H_pos hK_cpt hH_open hDense v₀ hPatch
  have hSetAE : (K ∩ H_pos : Set Cartesian) =ᵐ[volume] (K : Set Cartesian) := by
    have hEq : K ∩ H_pos = closedBall S.z₀ r ∩ H_pos := by
      ext z
      simp only [K, H_pos, H_nonneg, mem_inter_iff, mem_ofPred_eq]
      constructor
      · rintro ⟨⟨hB, _⟩, hpos⟩; exact ⟨hB, hpos⟩
      · rintro ⟨hB, hpos⟩; exact ⟨⟨hB, le_of_lt hpos⟩, hpos⟩
    rw [hEq]
    exact volume_closedBall_half_ae_eq S.z₀ r
  exact ⟨v_sm, hv_cd, ae_restrict_of_ae_eq_of_ae_restrict hSetAE hv_ae⟩

private theorem capPack_smooth_ball (S : CapWeakSetup) (m : ℕ)
    (hBallSub : ball S.z₀ (S.R_cap / 16) ⊆ S.U_core) {r : ℝ} (hr : r ≤ S.R_cap / 32) :
    let K_phys : Set Cartesian := shear S.a '' closedBall S.z₀ r
    ∃ (u_sm : Cartesian → Cartesian) (p_sm : Cartesian → ℝ),
      ContDiffOn ℝ m u_sm K_phys ∧ ContDiffOn ℝ m p_sm K_phys ∧
      u_sm =ᵐ[volume.restrict K_phys] S.u ∧ p_sm =ᵐ[volume.restrict K_phys] S.p := by
  let P := CapWeakPack.build S
  obtain ⟨huAll, hpAll⟩ := allCoordinateDerivatives_hasL2_capPack P
  have hRest : volume.restrict (capOmegaSub S : Set Cartesian) ≤ volume.restrict (shear S.a '' S.U_core) :=
    Measure.restrict_mono (capOmegaSub_subset_core S) le_rfl
  have hp_mem : MemLp (fun z => S.p (shear S.a z)) 2 (volume.restrict (capFlatOpen S : Set Cartesian)) :=
    (S.hp_lp.mono_measure hRest).comp_measurePreserving (chartMeasurePreserving S.ha (capOmegaSub S))
  have hu_mem (j : Fin 3) :
      MemLp (fun z => S.u (shear S.a z) j) 2 (volume.restrict (capFlatOpen S : Set Cartesian)) :=
    (memLp_component (S.hu_lp.mono_measure hRest) j).comp_measurePreserving
      (chartMeasurePreserving S.ha (capOmegaSub S))
  obtain ⟨p_flat, hp_cd, hp_ae⟩ :=
    capPack_scalar_smooth_ball S m hBallSub hr (fun z => S.p (shear S.a z)) hp_mem hpAll
  have hU_comp : ∀ j : Fin 3, ∃ u_j : Cartesian → ℝ,
      ContDiffOn ℝ m u_j (closedBall S.z₀ r) ∧
      u_j =ᵐ[volume.restrict (closedBall S.z₀ r)] (fun z => S.u (shear S.a z) j) :=
    fun j => capPack_scalar_smooth_ball S m hBallSub hr (fun z => S.u (shear S.a z) j)
      (hu_mem j) (huAll j)
  choose u_flat hu_cd hu_ae using hU_comp
  let u_flat_vec : Cartesian → Cartesian := fun z => ∑ j : Fin 3, u_flat j z • axis j
  have hu_vec_cd : ContDiffOn ℝ m u_flat_vec (closedBall S.z₀ r) :=
    ContDiffOn.sum fun j _ => (hu_cd j).smul contDiffOn_const
  have hu_vec_ae :
      u_flat_vec =ᵐ[volume.restrict (closedBall S.z₀ r)] (fun z => S.u (shear S.a z)) := by
    filter_upwards [ae_all_iff.mpr hu_ae] with z hz
    dsimp only [u_flat_vec]
    simp_rw [hz]
    exact cartesian_sum_axis (S.u (shear S.a z))
  let u_sm : Cartesian → Cartesian := fun y => u_flat_vec (unshear S.a y)
  let p_sm : Cartesian → ℝ := fun y => p_flat (unshear S.a y)
  have hMap : MapsTo (unshear S.a) (shear S.a '' closedBall S.z₀ r) (closedBall S.z₀ r) := by
    rintro y ⟨z, hz, rfl⟩
    simpa only [unshear_shear] using hz
  have hMP := (measurePreserving_unshear S.ha (closedBall S.z₀ r)).quasiMeasurePreserving
  refine ⟨u_sm, p_sm,
    hu_vec_cd.comp ((contDiff_unshear S.ha).of_le (WithTop.coe_le_coe.mpr le_top)).contDiffOn hMap,
    hp_cd.comp ((contDiff_unshear S.ha).of_le (WithTop.coe_le_coe.mpr le_top)).contDiffOn hMap, ?_, ?_⟩
  · filter_upwards [hMP.ae hu_vec_ae] with y hy
    simpa only [u_sm, shear_unshear] using hy
  · filter_upwards [hMP.ae hp_ae] with y hy
    simpa only [p_sm, shear_unshear] using hy

private theorem capPack_smooth_halfBall (S : CapWeakSetup) (m : ℕ)
    (hHalfSub : ball S.z₀ (S.R_cap / 16) ∩ {z : Cartesian | 0 < z 2} ⊆ S.U_core)
    {r : ℝ} (hr : r ≤ S.R_cap / 32) :
    let K_phys : Set Cartesian := shear S.a '' (closedBall S.z₀ r ∩ {z : Cartesian | 0 ≤ z 2})
    ∃ (u_sm : Cartesian → Cartesian) (p_sm : Cartesian → ℝ),
      ContDiffOn ℝ m u_sm K_phys ∧ ContDiffOn ℝ m p_sm K_phys ∧
      u_sm =ᵐ[volume.restrict K_phys] S.u ∧ p_sm =ᵐ[volume.restrict K_phys] S.p := by
  let P := CapWeakPack.build S
  obtain ⟨huAll, hpAll⟩ := allCoordinateDerivatives_hasL2_capPack P
  have hRest : volume.restrict (capOmegaSub S : Set Cartesian) ≤ volume.restrict (shear S.a '' S.U_core) :=
    Measure.restrict_mono (capOmegaSub_subset_core S) le_rfl
  have hp_mem : MemLp (fun z => S.p (shear S.a z)) 2 (volume.restrict (capFlatOpen S : Set Cartesian)) :=
    (S.hp_lp.mono_measure hRest).comp_measurePreserving (chartMeasurePreserving S.ha (capOmegaSub S))
  have hu_mem (j : Fin 3) :
      MemLp (fun z => S.u (shear S.a z) j) 2 (volume.restrict (capFlatOpen S : Set Cartesian)) :=
    (memLp_component (S.hu_lp.mono_measure hRest) j).comp_measurePreserving
      (chartMeasurePreserving S.ha (capOmegaSub S))
  let K_flat : Set Cartesian := closedBall S.z₀ r ∩ {z : Cartesian | 0 ≤ z 2}
  obtain ⟨p_flat, hp_cd, hp_ae⟩ :=
    capPack_scalar_smooth_halfBall S m hHalfSub hr (fun z => S.p (shear S.a z)) hp_mem hpAll
  have hU_comp : ∀ j : Fin 3, ∃ u_j : Cartesian → ℝ,
      ContDiffOn ℝ m u_j K_flat ∧ u_j =ᵐ[volume.restrict K_flat] (fun z => S.u (shear S.a z) j) :=
    fun j => capPack_scalar_smooth_halfBall S m hHalfSub hr (fun z => S.u (shear S.a z) j)
      (hu_mem j) (huAll j)
  choose u_flat hu_cd hu_ae using hU_comp
  let u_flat_vec : Cartesian → Cartesian := fun z => ∑ j : Fin 3, u_flat j z • axis j
  have hu_vec_cd : ContDiffOn ℝ m u_flat_vec K_flat :=
    ContDiffOn.sum fun j _ => (hu_cd j).smul contDiffOn_const
  have hu_vec_ae :
      u_flat_vec =ᵐ[volume.restrict K_flat] (fun z => S.u (shear S.a z)) := by
    filter_upwards [ae_all_iff.mpr hu_ae] with z hz
    dsimp only [u_flat_vec]
    simp_rw [hz]
    exact cartesian_sum_axis (S.u (shear S.a z))
  let u_sm : Cartesian → Cartesian := fun y => u_flat_vec (unshear S.a y)
  let p_sm : Cartesian → ℝ := fun y => p_flat (unshear S.a y)
  have hMap : MapsTo (unshear S.a) (shear S.a '' K_flat) K_flat := by
    rintro y ⟨z, hz, rfl⟩
    simpa only [unshear_shear] using hz
  have hMP := (measurePreserving_unshear S.ha K_flat).quasiMeasurePreserving
  refine ⟨u_sm, p_sm,
    hu_vec_cd.comp ((contDiff_unshear S.ha).of_le (WithTop.coe_le_coe.mpr le_top)).contDiffOn hMap,
    hp_cd.comp ((contDiff_unshear S.ha).of_le (WithTop.coe_le_coe.mpr le_top)).contDiffOn hMap, ?_, ?_⟩
  · filter_upwards [hMP.ae hu_vec_ae] with y hy
    simpa only [u_sm, shear_unshear] using hy
  · filter_upwards [hMP.ae hp_ae] with y hy
    simpa only [p_sm, shear_unshear] using hy

/-- Interior Sobolev-to-smooth upgrade on a concentric sub-ball of radius `r ≤ R_int / 32`. -/
theorem sobolevToSmooth_interiorBall {η : ℝ} (hη : 0 < η) {Q T : Set Cartesian}
    {wall : (Cartesian → Cartesian) → (Cartesian → Cartesian) → ℝ}
    {u : Cartesian → Cartesian} {G : Cartesian → Tensor} {p : Cartesian → ℝ}
    {f : Cartesian → Cartesian} {Φ : Cartesian → Tensor} {d : Cartesian → ℝ}
    {b : Cartesian → Cartesian}
    (hSol : LocalWeakSolution η Q T wall u G p f Φ d b)
    {x₀ : Cartesian} {R_int r : ℝ} (hRint : 0 < R_int) (hr : r ≤ R_int / 32)
    (hxQ : ball x₀ R_int ⊆ Q) (hxT : ball x₀ (R_int / 2) ⊆ T)
    (hWall : ∀ ψ : Cartesian → Cartesian, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      tsupport ψ ⊆ ball x₀ (R_int / 2) → wall b ψ = 0)
    (hf : ContDiffOn ℝ ∞ f (ball x₀ (R_int / 2)))
    (hΦ : ContDiffOn ℝ ∞ Φ (ball x₀ (R_int / 2)))
    (hd : ContDiffOn ℝ ∞ d (ball x₀ (R_int / 2))) (m : ℕ) :
    ∃ (u_sm : Cartesian → Cartesian) (p_sm : Cartesian → ℝ),
      ContDiffOn ℝ m u_sm (closedBall x₀ r) ∧ ContDiffOn ℝ m p_sm (closedBall x₀ r) ∧
      u_sm =ᵐ[volume.restrict (closedBall x₀ r)] u ∧
      p_sm =ᵐ[volume.restrict (closedBall x₀ r)] p := by
  let S := CapWeakSetup.ofInterior hη hSol hRint hxQ hxT hWall hf hΦ hd
  have hBallSub : ball S.z₀ (S.R_cap / 16) ⊆ S.U_core :=
    ball_subset_ball (by change R_int / 16 ≤ R_int; linarith)
  have hRes := capPack_smooth_ball S m hBallSub hr
  simpa only [show S.a = 0 from rfl, show S.z₀ = x₀ from rfl, shear_zero_image,
    show S.u = u from rfl, show S.p = p from rfl] using hRes

/-- Normalized boundary-cap Sobolev-to-smooth upgrade up to the smooth graph wall. -/
theorem sobolevToSmooth_normalizedBoundaryCap {η R : ℝ} (hη : 0 < η)
    {a : Transverse → ℝ} (ha : ContDiff ℝ ∞ a)
    {u : Cartesian → Cartesian} {G : Cartesian → Tensor} {p : Cartesian → ℝ}
    {f : Cartesian → Cartesian} {Φ : Cartesian → Tensor} {d : Cartesian → ℝ}
    {b : Cartesian → Cartesian}
    (hSol : LocalWeakSolution η
      {y : Cartesian | y ∈ ball 0 R ∧ a (Lemma05NormalShear.horizontal y) < y 2}
      (ball 0 R) (canonicalWallPairing a R) u G p f Φ d b)
    (hf : ContDiffOn ℝ ∞ f (ball 0 R)) (hΦ : ContDiffOn ℝ ∞ Φ (ball 0 R))
    (hd : ContDiffOn ℝ ∞ d (ball 0 R)) (hb : ContDiffOn ℝ ∞ b (ball 0 R))
    {z₀ : Cartesian} (hz₀ : z₀ 2 = 0) {R_cap r : ℝ} (hRcap : 0 < R_cap)
    (hCap : shear a '' closedBall z₀ R_cap ⊆ ball 0 R)
    (hr : r ≤ R_cap / 32) (m : ℕ) :
    let K_cap : Set Cartesian := shear a '' (closedBall z₀ r ∩ {z : Cartesian | 0 ≤ z 2})
    ∃ (u_sm : Cartesian → Cartesian) (p_sm : Cartesian → ℝ),
      ContDiffOn ℝ m u_sm K_cap ∧ ContDiffOn ℝ m p_sm K_cap ∧
      u_sm =ᵐ[volume.restrict K_cap] u ∧ p_sm =ᵐ[volume.restrict K_cap] p := by
  let S := CapWeakSetup.ofNormalizedBoundary hη ha hSol hf hΦ hd hb hz₀ hRcap hCap
  have hHalfSub : ball S.z₀ (S.R_cap / 16) ∩ {z : Cartesian | 0 < z 2} ⊆ S.U_core :=
    fun z hz => ⟨ball_subset_ball (by change R_cap / 16 ≤ R_cap; linarith) hz.1, hz.2⟩
  exact capPack_smooth_halfBall S m hHalfSub hr

private theorem measurePreserving_physToChart (c : Cartesian) (e : Cartesian ≃ₗᵢ[ℝ] Cartesian) :
    MeasurePreserving (physToChart c e) volume volume := by
  have hEq : physToChart c e = (fun y => e y) ∘ fun x => x + (-c) := by
    ext x i
    simp [physToChart, sub_eq_add_neg]
  rw [hEq]
  exact e.measurePreserving.comp (measurePreserving_add_right volume (-c))

/-- Physical-coordinate boundary-cap Sobolev-to-smooth upgrade for a smooth `BoundaryChart`. -/
theorem sobolevToSmooth_boundaryChartCap {η : ℝ} (hη : 0 < η)
    {U : Set Cartesian} {c : Cartesian} {R : ℝ} {j : ℕ} {β K_bnd : ℝ}
    (χ : BoundaryChart U c R j β K_bnd) (ha : ContDiff ℝ ∞ χ.a)
    {u : Cartesian → Cartesian} {G : Cartesian → Tensor} {p : Cartesian → ℝ}
    {f : Cartesian → Cartesian} {Φ : Cartesian → Tensor} {d : Cartesian → ℝ}
    {b : Cartesian → Cartesian}
    (hSol : LocalWeakSolution η (U ∩ ball c R) (ball c R) χ.wallPairing u G p f Φ d b)
    (hf : ContDiffOn ℝ ∞ f (ball c R)) (hΦ : ContDiffOn ℝ ∞ Φ (ball c R))
    (hd : ContDiffOn ℝ ∞ d (ball c R)) (hb : ContDiffOn ℝ ∞ b (ball c R))
    {z₀ : Cartesian} (hz₀ : z₀ 2 = 0) {R_cap r : ℝ} (hRcap : 0 < R_cap)
    (hCap : shear χ.a '' closedBall z₀ R_cap ⊆ ball 0 R)
    (hr : r ≤ R_cap / 32) (m : ℕ) :
    let K_cap : Set Cartesian :=
      chartToPhys c χ.e '' (shear χ.a '' (closedBall z₀ r ∩ {z : Cartesian | 0 ≤ z 2}))
    ∃ (u_sm : Cartesian → Cartesian) (p_sm : Cartesian → ℝ),
      ContDiffOn ℝ m u_sm K_cap ∧ ContDiffOn ℝ m p_sm K_cap ∧
      u_sm =ᵐ[volume.restrict K_cap] u ∧ p_sm =ᵐ[volume.restrict K_cap] p := by
  have hSolNorm := localWeakSolution_boundaryChart_normalize χ hSol
  have hMaps : MapsTo (chartToPhys c χ.e) (ball 0 R) (ball c R) := by
    intro y hy
    rw [mem_ball, dist_eq_norm, chartToPhys, add_sub_cancel_left, LinearIsometryEquiv.norm_map]
    simpa only [mem_ball, dist_zero_right] using hy
  let eL : Cartesian →L[ℝ] Cartesian := χ.e.toContinuousLinearEquiv.toContinuousLinearMap
  let eInvL : Cartesian →L[ℝ] Cartesian := χ.e.symm.toContinuousLinearEquiv.toContinuousLinearMap
  let conjL : Tensor →L[ℝ] Tensor :=
    (ContinuousLinearMap.compL ℝ Cartesian Cartesian Cartesian eL).comp
      ((ContinuousLinearMap.compL ℝ Cartesian Cartesian Cartesian).flip eInvL)
  have hfN : ContDiffOn ℝ ∞ (fun y => χ.e (f (chartToPhys c χ.e y))) (ball 0 R) :=
    eL.contDiff.comp_contDiffOn (hf.comp (contDiff_chartToPhys c χ.e).contDiffOn hMaps)
  have hΦN : ContDiffOn ℝ ∞ (fun y => conjCLM χ.e (Φ (chartToPhys c χ.e y))) (ball 0 R) :=
    conjL.contDiff.comp_contDiffOn (hΦ.comp (contDiff_chartToPhys c χ.e).contDiffOn hMaps)
  have hdN : ContDiffOn ℝ ∞ (fun y => d (chartToPhys c χ.e y)) (ball 0 R) :=
    hd.comp (contDiff_chartToPhys c χ.e).contDiffOn hMaps
  have hbN : ContDiffOn ℝ ∞ (fun y => χ.e (b (chartToPhys c χ.e y))) (ball 0 R) :=
    eL.contDiff.comp_contDiffOn (hb.comp (contDiff_chartToPhys c χ.e).contDiffOn hMaps)
  obtain ⟨uN_sm, pN_sm, huN_cd, hpN_cd, huN_ae, hpN_ae⟩ :=
    sobolevToSmooth_normalizedBoundaryCap hη ha hSolNorm hfN hΦN hdN hbN hz₀ hRcap hCap hr m
  let K_norm : Set Cartesian := shear χ.a '' (closedBall z₀ r ∩ {z : Cartesian | 0 ≤ z 2})
  let K_cap : Set Cartesian := chartToPhys c χ.e '' K_norm
  let u_sm : Cartesian → Cartesian := fun x => χ.e.symm (uN_sm (physToChart c χ.e x))
  let p_sm : Cartesian → ℝ := fun x => pN_sm (physToChart c χ.e x)
  have hMapsInv : MapsTo (physToChart c χ.e) K_cap K_norm := by
    rintro x ⟨y, hy, rfl⟩
    simpa only [physToChart_chartToPhys] using hy
  have hPre : physToChart c χ.e ⁻¹' K_norm = K_cap := by
    ext x
    constructor
    · intro hx; exact ⟨physToChart c χ.e x, hx, chartToPhys_physToChart c χ.e x⟩
    · rintro ⟨y, hy, rfl⟩; simpa only [mem_preimage, physToChart_chartToPhys] using hy
  let emb : MeasurableEmbedding (physToChart c χ.e) :=
    (chartToPhysHomeo c χ.e).symm.toMeasurableEquiv.measurableEmbedding
  have hMP : MeasurePreserving (physToChart c χ.e)
      (volume.restrict K_cap) (volume.restrict K_norm) := by
    simpa only [hPre] using (measurePreserving_physToChart c χ.e).restrict_preimage_emb emb K_norm
  refine ⟨u_sm, p_sm,
    eInvL.contDiff.comp_contDiffOn (huN_cd.comp
      ((contDiff_physToChart c χ.e).of_le (WithTop.coe_le_coe.mpr le_top)).contDiffOn hMapsInv),
    hpN_cd.comp
      ((contDiff_physToChart c χ.e).of_le (WithTop.coe_le_coe.mpr le_top)).contDiffOn hMapsInv, ?_, ?_⟩
  · filter_upwards [hMP.quasiMeasurePreserving.ae huN_ae] with x hx
    have hx' : uN_sm (physToChart c χ.e x) = χ.e (u x) := by
      simpa only [chartToPhys_physToChart] using hx
    dsimp only [u_sm]
    rw [hx', χ.e.symm_apply_apply]
  · filter_upwards [hMP.quasiMeasurePreserving.ae hpN_ae] with x hx
    simpa only [p_sm, chartToPhys_physToChart] using hx

/-- Full concentric-ball interior Sobolev-to-smooth upgrade for any `0 < r < R`. -/
theorem sobolevToSmooth_interiorFull {η : ℝ} (hη : 0 < η) {U : Set Cartesian}
    {c : Cartesian} {r R : ℝ} (hr : 0 < r) (hrR : r < R) (hInt : ball c R ⊆ U)
    {wall : (Cartesian → Cartesian) → (Cartesian → Cartesian) → ℝ}
    {u : Cartesian → Cartesian} {G : Cartesian → Tensor} {p : Cartesian → ℝ}
    {f : Cartesian → Cartesian} {Φ : Cartesian → Tensor} {d : Cartesian → ℝ}
    {b : Cartesian → Cartesian}
    (hSol : LocalWeakSolution η (U ∩ ball c R) (ball c R) wall u G p f Φ d b)
    (hWall : ∀ ψ : Cartesian → Cartesian, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      tsupport ψ ⊆ ball c R → wall b ψ = 0)
    (hf : ContDiffOn ℝ ∞ f (ball c R)) (hΦ : ContDiffOn ℝ ∞ Φ (ball c R))
    (hd : ContDiffOn ℝ ∞ d (ball c R)) (m : ℕ) :
    ∃ (u_sm : Cartesian → Cartesian) (p_sm : Cartesian → ℝ),
      ContDiffOn ℝ m u_sm (closedBall c r) ∧ ContDiffOn ℝ m p_sm (closedBall c r) ∧
      u_sm =ᵐ[volume.restrict (closedBall c r)] u ∧
      p_sm =ᵐ[volume.restrict (closedBall c r)] p := by
  have _ := hr
  let R_int : ℝ := R - r
  have hRint : 0 < R_int := sub_pos.mpr hrR
  have hPatchOf (v₀ : Cartesian → ℝ)
      (hv₀ : ∀ q ∈ closedBall c r, ∃ v_q : Cartesian → ℝ,
        ContDiffOn ℝ m v_q (closedBall q (R_int / 32)) ∧
        v_q =ᵐ[volume.restrict (closedBall q (R_int / 32))] v₀) :
      ∀ q ∈ closedBall c r, BoxPatch v₀ (closedBall c r) univ m q := by
    intro q hq
    let v_q := (hv₀ q hq).choose
    have hvq_cd := (hv₀ q hq).choose_spec.1
    have hvq_ae := (hv₀ q hq).choose_spec.2
    have hCl : closure (ball q (R_int / 32)) = closedBall q (R_int / 32) :=
      closure_ball q (by positivity)
    exact
      { G := ball q (R_int / 32)
        B := ball q (R_int / 32)
        v := v_q
        hG_open := isOpen_ball
        hqG := mem_ball_self (by positivity)
        hB_open := isOpen_ball
        hGB_eq := inter_univ _
        hGK_sub := inter_subset_left.trans subset_closure
        hv_cd := hCl ▸ hvq_cd
        hv_ae := EventuallyEq.symm (ae_restrict_of_ae_restrict_of_subset ball_subset_closedBall hvq_ae) }
  have hBallSub (q : Cartesian) (hq : q ∈ closedBall c r) : ball q R_int ⊆ U ∩ ball c R := by
    intro x hx
    have hxBall : x ∈ ball c R := by
      rw [mem_ball]
      calc
        dist x c ≤ dist x q + dist q c := dist_triangle x q c
        _ < R_int + r := add_lt_add_of_lt_of_le (mem_ball.mp hx) (mem_closedBall.mp hq)
        _ = R := sub_add_cancel R r
    exact ⟨hInt hxBall, hxBall⟩
  have hLoc (q : Cartesian) (hq : q ∈ closedBall c r) :
      ∃ (u_q : Cartesian → Cartesian) (p_q : Cartesian → ℝ),
        ContDiffOn ℝ m u_q (closedBall q (R_int / 32)) ∧
        ContDiffOn ℝ m p_q (closedBall q (R_int / 32)) ∧
        u_q =ᵐ[volume.restrict (closedBall q (R_int / 32))] u ∧
        p_q =ᵐ[volume.restrict (closedBall q (R_int / 32))] p := by
    have hxT : ball q (R_int / 2) ⊆ ball c R :=
      (ball_subset_ball (by linarith)).trans ((hBallSub q hq).trans inter_subset_right)
    exact sobolevToSmooth_interiorBall hη hSol hRint (le_refl _) (hBallSub q hq) hxT
      (fun ψ hψ hψc hψS => hWall ψ hψ hψc (hψS.trans hxT))
      (hf.mono hxT) (hΦ.mono hxT) (hd.mono hxT) m
  obtain ⟨p_sm, hp_cd, hp_ae⟩ := glue_smooth_of_patches m (closedBall c r) univ
    (isCompact_closedBall c r) isOpen_univ
    (fun _ _ _ hyU => subset_closure (by simpa only [inter_univ] using hyU))
    p (hPatchOf p fun q hq => let ⟨_, p_q, _, hpq_cd, _, hpq_ae⟩ := hLoc q hq; ⟨p_q, hpq_cd, hpq_ae⟩)
  have hU_comp : ∀ j : Fin 3, ∃ u_j : Cartesian → ℝ,
      ContDiffOn ℝ m u_j (closedBall c r) ∧
      u_j =ᵐ[volume.restrict (closedBall c r)] (fun x => u x j) := by
    intro j
    let projJ : Cartesian →L[ℝ] ℝ := EuclideanSpace.proj j
    obtain ⟨u_j, huj_cd, huj_ae⟩ := glue_smooth_of_patches m (closedBall c r) univ
      (isCompact_closedBall c r) isOpen_univ
      (fun _ _ _ hyU => subset_closure (by simpa only [inter_univ] using hyU))
      (fun x => u x j) (hPatchOf (fun x => u x j) fun q hq => by
        obtain ⟨u_q, _, huq_cd, _, huq_ae, _⟩ := hLoc q hq
        refine ⟨fun x => u_q x j, projJ.contDiff.comp_contDiffOn huq_cd, ?_⟩
        exact huq_ae.mono fun x hx => by simp [hx])
    exact ⟨u_j, huj_cd, by simpa only [inter_univ] using huj_ae⟩
  choose u_comp hu_cd hu_ae using hU_comp
  let u_sm : Cartesian → Cartesian := fun x => ∑ j : Fin 3, u_comp j x • axis j
  have hu_sm_cd : ContDiffOn ℝ m u_sm (closedBall c r) :=
    ContDiffOn.sum fun j _ => (hu_cd j).smul contDiffOn_const
  have hu_sm_ae : u_sm =ᵐ[volume.restrict (closedBall c r)] u := by
    filter_upwards [ae_all_iff.mpr hu_ae] with x hx
    dsimp only [u_sm]
    simp_rw [hx]
    exact cartesian_sum_axis (u x)
  exact ⟨u_sm, p_sm, hu_sm_cd, hp_cd, hu_sm_ae, by simpa only [inter_univ] using hp_ae⟩

private theorem horizontal_shear (a : Transverse → ℝ) (z : Cartesian) :
    Lemma05NormalShear.horizontal (shear a z) = Lemma05NormalShear.horizontal z := by
  ext i
  fin_cases i <;> simp [Lemma05NormalShear.horizontal, shear, axis]

private theorem shear_apply_two (a : Transverse → ℝ) (z : Cartesian) :
    (shear a z) 2 = z 2 + a (Lemma05NormalShear.horizontal z) := by
  simp [shear, axis]

private theorem normalizedBoundary_interiorPatch {η R : ℝ} (hη : 0 < η)
    {a : Transverse → ℝ}
    {u : Cartesian → Cartesian} {G : Cartesian → Tensor} {p : Cartesian → ℝ}
    {f : Cartesian → Cartesian} {Φ : Cartesian → Tensor} {d : Cartesian → ℝ}
    {b : Cartesian → Cartesian}
    (hQ_open : IsOpen {y : Cartesian | y ∈ ball 0 R ∧ a (Lemma05NormalShear.horizontal y) < y 2})
    (hSol : LocalWeakSolution η
      {y : Cartesian | y ∈ ball 0 R ∧ a (Lemma05NormalShear.horizontal y) < y 2}
      (ball 0 R) (canonicalWallPairing a R) u G p f Φ d b)
    (hf : ContDiffOn ℝ ∞ f (ball 0 R)) (hΦ : ContDiffOn ℝ ∞ Φ (ball 0 R))
    (hd : ContDiffOn ℝ ∞ d (ball 0 R)) {r : ℝ} (hrR : r < R) (m : ℕ)
    {q : Cartesian} (hq1 : q ∈ closedBall 0 r)
    (hStrict : a (Lemma05NormalShear.horizontal q) < q 2) :
    let Q_norm : Set Cartesian :=
      {y : Cartesian | y ∈ ball 0 R ∧ a (Lemma05NormalShear.horizontal y) < y 2}
    let K_norm : Set Cartesian :=
      closedBall 0 r ∩ {y : Cartesian | a (Lemma05NormalShear.horizontal y) ≤ y 2}
    ∃ (G_q B_q : Set Cartesian) (u_q : Cartesian → Cartesian) (p_q : Cartesian → ℝ),
      IsOpen G_q ∧ q ∈ G_q ∧ IsOpen B_q ∧ G_q ∩ Q_norm = B_q ∧
      G_q ∩ K_norm ⊆ closure B_q ∧ ContDiffOn ℝ m u_q (closure B_q) ∧
      ContDiffOn ℝ m p_q (closure B_q) ∧
      u_q =ᵐ[volume.restrict B_q] u ∧ p_q =ᵐ[volume.restrict B_q] p := by
  intro Q_norm K_norm
  obtain ⟨R_q, hRq, hBallQ⟩ :=
    Metric.isOpen_iff.mp hQ_open q ⟨closedBall_subset_ball hrR hq1, hStrict⟩
  have hxT : ball q (R_q / 2) ⊆ ball 0 R :=
    (ball_subset_ball (by linarith)).trans (hBallQ.trans inter_subset_left)
  have hWall : ∀ ψ : Cartesian → Cartesian, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      tsupport ψ ⊆ ball q (R_q / 2) → canonicalWallPairing a R b ψ = 0 := by
    intro ψ _ _ hψS
    simp only [canonicalWallPairing]
    refine integral_eq_zero_of_ae (Eventually.of_forall fun w => ?_)
    dsimp only [Pi.zero_apply]
    by_cases hw : canonicalGraphPoint a w ∈ tsupport ψ
    · have hIn : canonicalGraphPoint a w ∈ ball q R_q := ball_subset_ball (by linarith) (hψS hw)
      have hSpec := (hBallQ hIn).2
      have hHor : Lemma05NormalShear.horizontal (canonicalGraphPoint a w) = w := by
        ext i; fin_cases i <;> rfl
      have h2 : canonicalGraphPoint a w 2 = a w := rfl
      rw [hHor, h2] at hSpec
      exact False.elim (lt_irrefl _ hSpec)
    · rw [image_eq_zero_of_notMem_tsupport hw, inner_zero_right, zero_mul]
  obtain ⟨u_q, p_q, hu_cd, hp_cd, hu_ae, hp_ae⟩ :=
    sobolevToSmooth_interiorBall hη hSol hRq (le_refl _) hBallQ hxT hWall
      (hf.mono hxT) (hΦ.mono hxT) (hd.mono hxT) m
  have hCl : closure (ball q (R_q / 32)) = closedBall q (R_q / 32) :=
    closure_ball q (by positivity)
  have hGQ : ball q (R_q / 32) ∩ Q_norm = ball q (R_q / 32) :=
    inter_eq_left.mpr ((ball_subset_ball (by linarith)).trans hBallQ)
  refine ⟨ball q (R_q / 32), ball q (R_q / 32), u_q, p_q, isOpen_ball,
    mem_ball_self (by positivity), isOpen_ball, hGQ,
    inter_subset_left.trans subset_closure, hCl ▸ hu_cd, hCl ▸ hp_cd, ?_, ?_⟩
  · exact ae_restrict_of_ae_restrict_of_subset ball_subset_closedBall hu_ae
  · exact ae_restrict_of_ae_restrict_of_subset ball_subset_closedBall hp_ae

private theorem normalizedBoundary_wallPatch {η R : ℝ} (hη : 0 < η)
    {a : Transverse → ℝ} (ha : ContDiff ℝ ∞ a)
    {u : Cartesian → Cartesian} {G : Cartesian → Tensor} {p : Cartesian → ℝ}
    {f : Cartesian → Cartesian} {Φ : Cartesian → Tensor} {d : Cartesian → ℝ}
    {b : Cartesian → Cartesian}
    (hSol : LocalWeakSolution η
      {y : Cartesian | y ∈ ball 0 R ∧ a (Lemma05NormalShear.horizontal y) < y 2}
      (ball 0 R) (canonicalWallPairing a R) u G p f Φ d b)
    (hf : ContDiffOn ℝ ∞ f (ball 0 R)) (hΦ : ContDiffOn ℝ ∞ Φ (ball 0 R))
    (hd : ContDiffOn ℝ ∞ d (ball 0 R)) (hb : ContDiffOn ℝ ∞ b (ball 0 R))
    {r : ℝ} (hrR : r < R) (m : ℕ)
    {q : Cartesian} (hq1 : q ∈ closedBall 0 r)
    (hEq : a (Lemma05NormalShear.horizontal q) = q 2) :
    let Q_norm : Set Cartesian :=
      {y : Cartesian | y ∈ ball 0 R ∧ a (Lemma05NormalShear.horizontal y) < y 2}
    let K_norm : Set Cartesian :=
      closedBall 0 r ∩ {y : Cartesian | a (Lemma05NormalShear.horizontal y) ≤ y 2}
    ∃ (G_q B_q : Set Cartesian) (u_q : Cartesian → Cartesian) (p_q : Cartesian → ℝ),
      IsOpen G_q ∧ q ∈ G_q ∧ IsOpen B_q ∧ G_q ∩ Q_norm = B_q ∧
      G_q ∩ K_norm ⊆ closure B_q ∧ ContDiffOn ℝ m u_q (closure B_q) ∧
      ContDiffOn ℝ m p_q (closure B_q) ∧
      u_q =ᵐ[volume.restrict B_q] u ∧ p_q =ᵐ[volume.restrict B_q] p := by
  intro Q_norm K_norm
  let z_q : Cartesian := withThird (Lemma05NormalShear.horizontal q) 0
  have hz_q2 : z_q 2 = 0 := rfl
  have hShear_zq : shear a z_q = q := by
    rw [shear_withThird, add_zero, hEq, withThird_horizontal]
  have hz_pre : z_q ∈ shear a ⁻¹' ball 0 R := by
    rw [mem_preimage, hShear_zq]
    exact closedBall_subset_ball hrR hq1
  obtain ⟨ρ, hρ, hBallPre⟩ := Metric.isOpen_iff.mp
    (isOpen_ball.preimage (contDiff_shear ha).continuous) z_q hz_pre
  let R_cap : ℝ := ρ / 2
  have hRcap : 0 < R_cap := half_pos hρ
  have hCap : shear a '' closedBall z_q R_cap ⊆ ball 0 R := by
    rintro y ⟨z, hz, rfl⟩
    exact hBallPre (closedBall_subset_ball (show R_cap < ρ by dsimp only [R_cap]; linarith) hz)
  obtain ⟨u_q, p_q, hu_cd, hp_cd, hu_ae, hp_ae⟩ :=
    sobolevToSmooth_normalizedBoundaryCap hη ha hSol hf hΦ hd hb hz_q2 hRcap hCap
      (le_refl _) m
  let r_cap : ℝ := R_cap / 32
  have hr_cap : 0 < r_cap := by positivity
  let G_q : Set Cartesian := shear a '' ball z_q r_cap
  let B_q : Set Cartesian := shear a '' (ball z_q r_cap ∩ {z : Cartesian | 0 < z 2})
  let K_cap : Set Cartesian := shear a '' (closedBall z_q r_cap ∩ {z : Cartesian | 0 ≤ z 2})
  have hG_open : IsOpen G_q := (shearHomeomorph ha).isOpenMap _ isOpen_ball
  have hB_open : IsOpen B_q := (shearHomeomorph ha).isOpenMap _
    (isOpen_ball.inter (isOpen_lt continuous_const (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 2)))
  have hqG : q ∈ G_q := ⟨z_q, mem_ball_self hr_cap, hShear_zq⟩
  have hGB_eq : G_q ∩ Q_norm = B_q := by
    ext y
    constructor
    · rintro ⟨⟨z, hz, rfl⟩, _, hyGt⟩
      refine ⟨z, ⟨hz, ?_⟩, rfl⟩
      rw [horizontal_shear, shear_apply_two] at hyGt
      change 0 < z 2
      linarith
    · rintro ⟨z, ⟨hz, hzPos⟩, rfl⟩
      refine ⟨⟨z, hz, rfl⟩,
        hCap ⟨z, ball_subset_closedBall (ball_subset_ball (show r_cap ≤ R_cap by dsimp only [r_cap]; linarith) hz), rfl⟩,
        ?_⟩
      rw [horizontal_shear, shear_apply_two]
      linarith [show (0 : ℝ) < z 2 from hzPos]
  have hK_cap_closed : IsClosed K_cap := by
    have hCptFlat : IsCompact (closedBall z_q r_cap ∩ {z : Cartesian | 0 ≤ z 2}) :=
      (isCompact_closedBall z_q r_cap).inter_right
        (isClosed_le continuous_const (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 2))
    exact (hCptFlat.image (contDiff_shear ha).continuous).isClosed
  have hB_sub_Kcap : B_q ⊆ K_cap :=
    image_mono fun z hz => ⟨ball_subset_closedBall hz.1, le_of_lt (show (0 : ℝ) < z 2 from hz.2)⟩
  have hClB_sub : closure B_q ⊆ K_cap := closure_minimal hB_sub_Kcap hK_cap_closed
  have hGK_sub : G_q ∩ K_norm ⊆ closure B_q := by
    rintro y ⟨⟨z, hz, rfl⟩, _, hyGe⟩
    have hyGe' : a (Lemma05NormalShear.horizontal (shear a z)) ≤ (shear a z) 2 := hyGe
    rw [horizontal_shear, shear_apply_two] at hyGe'
    have hzNonneg : 0 ≤ z 2 := by linarith
    have hzCl : z ∈ closure (ball z_q r_cap ∩ {w : Cartesian | 0 < w 2}) := by
      rw [Metric.mem_closure_iff]
      intro ε hε
      obtain ⟨δ, hδ, hzBall⟩ := Metric.isOpen_iff.mp isOpen_ball z hz
      let t : ℝ := (min ε δ) / 2
      have ht_pos : 0 < t := div_pos (lt_min hε hδ) (by norm_num)
      have ht_eps : t < ε := (div_lt_self (lt_min hε hδ) (by norm_num)).trans_le (min_le_left _ _)
      have ht_del : t < δ := (div_lt_self (lt_min hε hδ) (by norm_num)).trans_le (min_le_right _ _)
      refine ⟨z + t • axis 2, ⟨hzBall ?_, ?_⟩, ?_⟩
      · rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
          abs_of_pos ht_pos, show ‖axis (2 : Fin 3)‖ = 1 by simp [axis, PiLp.norm_single], mul_one]
        exact ht_del
      · have hEq2 : (z + t • axis 2) 2 = z 2 + t := by simp [axis]
        change 0 < (z + t • axis 2) 2
        rw [hEq2]
        linarith
      · rw [dist_eq_norm, sub_add_cancel_left, norm_neg, norm_smul, Real.norm_eq_abs,
          abs_of_pos ht_pos, show ‖axis (2 : Fin 3)‖ = 1 by simp [axis, PiLp.norm_single], mul_one]
        exact ht_eps
    have hImg : (shearHomeomorph ha) '' closure (ball z_q r_cap ∩ {w : Cartesian | 0 < w 2}) =
        closure B_q :=
      (shearHomeomorph ha).image_closure _
    rw [← hImg]
    exact ⟨z, hzCl, rfl⟩
  refine ⟨G_q, B_q, u_q, p_q, hG_open, hqG, hB_open, hGB_eq, hGK_sub,
    hu_cd.mono hClB_sub, hp_cd.mono hClB_sub, ?_, ?_⟩
  · exact ae_restrict_of_ae_restrict_of_subset hB_sub_Kcap hu_ae
  · exact ae_restrict_of_ae_restrict_of_subset hB_sub_Kcap hp_ae

/-- Full concentric normalized boundary Sobolev-to-smooth upgrade for any `0 < r < R`. -/
theorem sobolevToSmooth_normalizedBoundaryFull {η R : ℝ} (hη : 0 < η)
    {a : Transverse → ℝ} (ha : ContDiff ℝ ∞ a)
    {u : Cartesian → Cartesian} {G : Cartesian → Tensor} {p : Cartesian → ℝ}
    {f : Cartesian → Cartesian} {Φ : Cartesian → Tensor} {d : Cartesian → ℝ}
    {b : Cartesian → Cartesian}
    (hSol : LocalWeakSolution η
      {y : Cartesian | y ∈ ball 0 R ∧ a (Lemma05NormalShear.horizontal y) < y 2}
      (ball 0 R) (canonicalWallPairing a R) u G p f Φ d b)
    (hf : ContDiffOn ℝ ∞ f (ball 0 R)) (hΦ : ContDiffOn ℝ ∞ Φ (ball 0 R))
    (hd : ContDiffOn ℝ ∞ d (ball 0 R)) (hb : ContDiffOn ℝ ∞ b (ball 0 R))
    {r : ℝ} (hr : 0 < r) (hrR : r < R) (m : ℕ) :
    let K_norm : Set Cartesian :=
      closedBall 0 r ∩ {y : Cartesian | a (Lemma05NormalShear.horizontal y) ≤ y 2}
    let Q_r : Set Cartesian :=
      {y : Cartesian | y ∈ ball 0 r ∧ a (Lemma05NormalShear.horizontal y) < y 2}
    ∃ (u_sm : Cartesian → Cartesian) (p_sm : Cartesian → ℝ),
      ContDiffOn ℝ m u_sm K_norm ∧ ContDiffOn ℝ m p_sm K_norm ∧
      u_sm =ᵐ[volume.restrict Q_r] u ∧ p_sm =ᵐ[volume.restrict Q_r] p := by
  have _ := hr
  let Q_norm : Set Cartesian :=
    {y : Cartesian | y ∈ ball 0 R ∧ a (Lemma05NormalShear.horizontal y) < y 2}
  let K_norm : Set Cartesian :=
    closedBall 0 r ∩ {y : Cartesian | a (Lemma05NormalShear.horizontal y) ≤ y 2}
  let Q_r : Set Cartesian :=
    {y : Cartesian | y ∈ ball 0 r ∧ a (Lemma05NormalShear.horizontal y) < y 2}
  have hQ_open : IsOpen Q_norm :=
    isOpen_ball.inter (isOpen_lt (ha.continuous.comp Lemma05NormalShear.horizontal.continuous)
      (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 2))
  have hK_closed_half : IsClosed {y : Cartesian | a (Lemma05NormalShear.horizontal y) ≤ y 2} :=
    isClosed_le (ha.continuous.comp Lemma05NormalShear.horizontal.continuous)
      (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 2)
  have hK_cpt : IsCompact K_norm := (isCompact_closedBall 0 r).inter_right hK_closed_half
  have hDense : ∀ {U : Set Cartesian}, IsOpen U → ∀ y ∈ K_norm, y ∈ U → y ∈ closure (U ∩ Q_norm) := by
    intro U hUo y hyK hyU
    have hyBall : y ∈ ball 0 R := closedBall_subset_ball hrR hyK.1
    rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨ρ, hρ, hyB⟩ := Metric.isOpen_iff.mp (hUo.inter isOpen_ball) y ⟨hyU, hyBall⟩
    let t : ℝ := (min ε ρ) / 2
    have ht_pos : 0 < t := div_pos (lt_min hε hρ) (by norm_num)
    have ht_eps : t < ε := (div_lt_self (lt_min hε hρ) (by norm_num)).trans_le (min_le_left _ _)
    have ht_rho : t < ρ := (div_lt_self (lt_min hε hρ) (by norm_num)).trans_le (min_le_right _ _)
    have hIn : y + t • axis 2 ∈ U ∩ ball 0 R := by
      refine hyB ?_
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_of_pos ht_pos, show ‖axis (2 : Fin 3)‖ = 1 by simp [axis, PiLp.norm_single], mul_one]
      exact ht_rho
    have hHor : Lemma05NormalShear.horizontal (y + t • axis 2) = Lemma05NormalShear.horizontal y := by
      ext i; fin_cases i <;> simp [Lemma05NormalShear.horizontal, axis]
    have hGt : a (Lemma05NormalShear.horizontal (y + t • axis 2)) < (y + t • axis 2) 2 := by
      rw [hHor]
      have hEq : (y + t • axis 2) 2 = y 2 + t := by simp [axis]
      have hy2 : a (Lemma05NormalShear.horizontal y) ≤ y 2 := hyK.2
      rw [hEq]
      linarith
    refine ⟨y + t • axis 2, ⟨hIn.1, hIn.2, hGt⟩, ?_⟩
    rw [dist_eq_norm, sub_add_cancel_left, norm_neg, norm_smul, Real.norm_eq_abs,
      abs_of_pos ht_pos, show ‖axis (2 : Fin 3)‖ = 1 by simp [axis, PiLp.norm_single], mul_one]
    exact ht_eps
  have hLocData : ∀ q ∈ K_norm, ∃ (G_q B_q : Set Cartesian) (u_q : Cartesian → Cartesian)
      (p_q : Cartesian → ℝ), IsOpen G_q ∧ q ∈ G_q ∧ IsOpen B_q ∧ G_q ∩ Q_norm = B_q ∧
      G_q ∩ K_norm ⊆ closure B_q ∧ ContDiffOn ℝ m u_q (closure B_q) ∧
      ContDiffOn ℝ m p_q (closure B_q) ∧
      u_q =ᵐ[volume.restrict B_q] u ∧ p_q =ᵐ[volume.restrict B_q] p := by
    intro q hq
    have hq2 : a (Lemma05NormalShear.horizontal q) ≤ q 2 := hq.2
    rcases lt_or_eq_of_le hq2 with hStrict | hEq
    · exact normalizedBoundary_interiorPatch hη hQ_open hSol hf hΦ hd hrR m hq.1 hStrict
    · exact normalizedBoundary_wallPatch hη ha hSol hf hΦ hd hb hrR m hq.1 hEq
  let buildPatch (v₀ : Cartesian → ℝ)
      (hS : ∀ q ∈ K_norm, ∃ (G_q B_q : Set Cartesian) (v_q : Cartesian → ℝ),
        IsOpen G_q ∧ q ∈ G_q ∧ IsOpen B_q ∧ G_q ∩ Q_norm = B_q ∧ G_q ∩ K_norm ⊆ closure B_q ∧
        ContDiffOn ℝ m v_q (closure B_q) ∧ v_q =ᵐ[volume.restrict B_q] v₀) :
      ∀ q ∈ K_norm, BoxPatch v₀ K_norm Q_norm m q := fun q hq =>
    let D := hS q hq
    { G := D.choose
      B := D.choose_spec.choose
      v := D.choose_spec.choose_spec.choose
      hG_open := D.choose_spec.choose_spec.choose_spec.1
      hqG := D.choose_spec.choose_spec.choose_spec.2.1
      hB_open := D.choose_spec.choose_spec.choose_spec.2.2.1
      hGB_eq := D.choose_spec.choose_spec.choose_spec.2.2.2.1
      hGK_sub := D.choose_spec.choose_spec.choose_spec.2.2.2.2.1
      hv_cd := D.choose_spec.choose_spec.choose_spec.2.2.2.2.2.1
      hv_ae := D.choose_spec.choose_spec.choose_spec.2.2.2.2.2.2.symm }
  obtain ⟨p_sm, hp_cd, hp_ae⟩ := glue_smooth_of_patches m K_norm Q_norm hK_cpt hQ_open hDense p
    (buildPatch p fun q hq =>
      let ⟨G_q, B_q, _, p_q, h1, h2, h3, h4, h5, _, hp1, _, hp2⟩ := hLocData q hq
      ⟨G_q, B_q, p_q, h1, h2, h3, h4, h5, hp1, hp2⟩)
  have hU_comp : ∀ j : Fin 3, ∃ u_j : Cartesian → ℝ,
      ContDiffOn ℝ m u_j K_norm ∧ u_j =ᵐ[volume.restrict (K_norm ∩ Q_norm)] (fun x => u x j) := by
    intro j
    let projJ : Cartesian →L[ℝ] ℝ := EuclideanSpace.proj j
    exact glue_smooth_of_patches m K_norm Q_norm hK_cpt hQ_open hDense (fun x => u x j)
      (buildPatch (fun x => u x j) fun q hq =>
        let ⟨G_q, B_q, u_q, _, h1, h2, h3, h4, h5, hu1, _, hu2, _⟩ := hLocData q hq
        ⟨G_q, B_q, fun x => u_q x j, h1, h2, h3, h4, h5, projJ.contDiff.comp_contDiffOn hu1,
          hu2.mono fun x hx => by simp [hx]⟩)
  choose u_comp hu_cd hu_ae using hU_comp
  let u_sm : Cartesian → Cartesian := fun x => ∑ j : Fin 3, u_comp j x • axis j
  have hu_sm_cd : ContDiffOn ℝ m u_sm K_norm :=
    ContDiffOn.sum fun j _ => (hu_cd j).smul contDiffOn_const
  have hQr_sub : Q_r ⊆ K_norm ∩ Q_norm := fun y ⟨hyB, hyGt⟩ =>
    ⟨⟨ball_subset_closedBall hyB, le_of_lt hyGt⟩, ball_subset_ball hrR.le hyB, hyGt⟩
  have hu_sm_ae : u_sm =ᵐ[volume.restrict Q_r] u := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hQr_sub (ae_all_iff.mpr hu_ae)] with x hx
    dsimp only [u_sm]
    simp_rw [hx]
    exact cartesian_sum_axis (u x)
  exact ⟨u_sm, p_sm, hu_sm_cd, hp_cd, hu_sm_ae, ae_restrict_of_ae_restrict_of_subset hQr_sub hp_ae⟩

/-- Chart-level Sobolev-to-smooth upgrade for any `LocalChart`: for smooth chart `a` (when boundary)
and smooth data on `ball c R`, a `LocalWeakSolution` upgrades to `ContDiffOn ℝ (k + 2)` on
`closure (U ∩ ball c r)` for every `0 < r < R`. -/
theorem sobolevToSmooth_localChart {η : ℝ} (hη : 0 < η) {U : Set Cartesian} {c : Cartesian}
    {r R : ℝ} (hr : 0 < r) (hrR : r < R) {j : ℕ} {β K_bnd : ℝ}
    (lc : LocalChart U c R j β K_bnd)
    (hBndSmooth : ∀ χ : BoundaryChart U c R j β K_bnd, ContDiff ℝ ∞ χ.a)
    {u : Cartesian → Cartesian} {G : Cartesian → Tensor} {p : Cartesian → ℝ}
    {f : Cartesian → Cartesian} {Φ : Cartesian → Tensor} {d : Cartesian → ℝ}
    {b : Cartesian → Cartesian}
    (hSol : LocalWeakSolution η (U ∩ ball c R) (ball c R) lc.wallPairing u G p f Φ d b)
    (hf : ContDiffOn ℝ ∞ f (ball c R)) (hΦ : ContDiffOn ℝ ∞ Φ (ball c R))
    (hd : ContDiffOn ℝ ∞ d (ball c R)) (hb : ContDiffOn ℝ ∞ b (ball c R)) (k : ℕ) :
    ∃ (u_sm : Cartesian → Cartesian) (p_sm : Cartesian → ℝ),
      ContDiffOn ℝ (k + 2) u_sm (closure (U ∩ ball c r)) ∧
      ContDiffOn ℝ (k + 2) p_sm (closure (U ∩ ball c r)) ∧
      u_sm =ᵐ[volume.restrict (U ∩ ball c r)] u ∧
      p_sm =ᵐ[volume.restrict (U ∩ ball c r)] p := by
  cases lc with
  | interior hInt =>
      have hWall : ∀ ψ : Cartesian → Cartesian, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
          tsupport ψ ⊆ ball c R → (LocalChart.interior (j := j) (β := β) (K := K_bnd) hInt).wallPairing b ψ = 0 :=
        fun _ _ _ _ => rfl
      obtain ⟨u_sm, p_sm, hu_cd, hp_cd, hu_ae, hp_ae⟩ :=
        sobolevToSmooth_interiorFull hη hr hrR hInt hSol hWall hf hΦ hd (k + 2)
      have hEq : U ∩ ball c r = ball c r :=
        inter_eq_right.mpr ((ball_subset_ball hrR.le).trans hInt)
      rw [hEq, closure_ball c hr.ne']
      exact ⟨u_sm, p_sm, hu_cd, hp_cd,
        ae_restrict_of_ae_restrict_of_subset ball_subset_closedBall hu_ae,
        ae_restrict_of_ae_restrict_of_subset ball_subset_closedBall hp_ae⟩
  | boundary χ =>
      have ha := hBndSmooth χ
      have hSolNorm := localWeakSolution_boundaryChart_normalize χ hSol
      have hMaps : MapsTo (chartToPhys c χ.e) (ball 0 R) (ball c R) := by
        intro y hy
        rw [mem_ball, dist_eq_norm, chartToPhys, add_sub_cancel_left, LinearIsometryEquiv.norm_map]
        simpa only [mem_ball, dist_zero_right] using hy
      let eL : Cartesian →L[ℝ] Cartesian := χ.e.toContinuousLinearEquiv.toContinuousLinearMap
      let eInvL : Cartesian →L[ℝ] Cartesian := χ.e.symm.toContinuousLinearEquiv.toContinuousLinearMap
      let conjL : Tensor →L[ℝ] Tensor :=
        (ContinuousLinearMap.compL ℝ Cartesian Cartesian Cartesian eL).comp
          ((ContinuousLinearMap.compL ℝ Cartesian Cartesian Cartesian).flip eInvL)
      have hfN : ContDiffOn ℝ ∞ (fun y => χ.e (f (chartToPhys c χ.e y))) (ball 0 R) :=
        eL.contDiff.comp_contDiffOn (hf.comp (contDiff_chartToPhys c χ.e).contDiffOn hMaps)
      have hΦN : ContDiffOn ℝ ∞ (fun y => conjCLM χ.e (Φ (chartToPhys c χ.e y))) (ball 0 R) :=
        conjL.contDiff.comp_contDiffOn (hΦ.comp (contDiff_chartToPhys c χ.e).contDiffOn hMaps)
      have hdN : ContDiffOn ℝ ∞ (fun y => d (chartToPhys c χ.e y)) (ball 0 R) :=
        hd.comp (contDiff_chartToPhys c χ.e).contDiffOn hMaps
      have hbN : ContDiffOn ℝ ∞ (fun y => χ.e (b (chartToPhys c χ.e y))) (ball 0 R) :=
        eL.contDiff.comp_contDiffOn (hb.comp (contDiff_chartToPhys c χ.e).contDiffOn hMaps)
      obtain ⟨uN_sm, pN_sm, huN_cd, hpN_cd, huN_ae, hpN_ae⟩ :=
        sobolevToSmooth_normalizedBoundaryFull hη ha hSolNorm hfN hΦN hdN hbN hr hrR (k + 2)
      let K_norm : Set Cartesian :=
        closedBall 0 r ∩ {y : Cartesian | χ.a (Lemma05NormalShear.horizontal y) ≤ y 2}
      let Q_r : Set Cartesian :=
        {y : Cartesian | y ∈ ball 0 r ∧ χ.a (Lemma05NormalShear.horizontal y) < y 2}
      let K_phys : Set Cartesian := chartToPhys c χ.e '' K_norm
      have hUrEq : U ∩ ball c r = chartToPhys c χ.e '' Q_r := by
        ext x
        have hxR : x ∈ ball c r → x ∈ ball c R := fun hx => ball_subset_ball hrR.le hx
        constructor
        · rintro ⟨hxU, hxr⟩
          have hxDom := (χ.domain ▸ ⟨hxU, hxR hxr⟩ :
            x ∈ {x | x ∈ ball c R ∧ χ.a (Lemma05Statement.horizontal (χ.e (x - c))) < (χ.e (x - c)) 2})
          refine ⟨physToChart c χ.e x, ⟨?_, ?_⟩, chartToPhys_physToChart c χ.e x⟩
          · rw [mem_ball, dist_zero_right, physToChart, LinearIsometryEquiv.norm_map, ← dist_eq_norm]
            exact mem_ball.mp hxr
          · simpa only [physToChart, horizontal_statement_eq] using hxDom.2
        · rintro ⟨y, ⟨hyr, hyGt⟩, rfl⟩
          have hyR : chartToPhys c χ.e y ∈ ball c R := hMaps (ball_subset_ball hrR.le hyr)
          have hyr_phys : chartToPhys c χ.e y ∈ ball c r := by
            rw [mem_ball, dist_eq_norm, chartToPhys, add_sub_cancel_left, LinearIsometryEquiv.norm_map]
            simpa only [mem_ball, dist_zero_right] using hyr
          have hyU : chartToPhys c χ.e y ∈ U := by
            have hIn : chartToPhys c χ.e y ∈ U ∩ ball c R := by
              rw [χ.domain]
              refine ⟨hyR, ?_⟩
              simpa only [chartToPhys, add_sub_cancel_left, χ.e.apply_symm_apply,
                horizontal_statement_eq] using hyGt
            exact hIn.1
          exact ⟨hyU, hyr_phys⟩
      have hK_phys_closed : IsClosed K_phys := by
        have hCpt : IsCompact K_norm := (isCompact_closedBall 0 r).inter_right
          (isClosed_le (ha.continuous.comp Lemma05NormalShear.horizontal.continuous)
            (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 2))
        exact (hCpt.image (contDiff_chartToPhys c χ.e).continuous).isClosed
      have hUr_sub_Kphys : U ∩ ball c r ⊆ K_phys := by
        rw [hUrEq]
        exact image_mono fun y ⟨hyB, hyGt⟩ => ⟨ball_subset_closedBall hyB, le_of_lt hyGt⟩
      have hClosSub : closure (U ∩ ball c r) ⊆ K_phys := closure_minimal hUr_sub_Kphys hK_phys_closed
      let u_sm : Cartesian → Cartesian := fun x => χ.e.symm (uN_sm (physToChart c χ.e x))
      let p_sm : Cartesian → ℝ := fun x => pN_sm (physToChart c χ.e x)
      have hMapsInv : MapsTo (physToChart c χ.e) K_phys K_norm := by
        rintro x ⟨y, hy, rfl⟩
        simpa only [physToChart_chartToPhys] using hy
      have hPre : physToChart c χ.e ⁻¹' Q_r = U ∩ ball c r := by
        rw [hUrEq]
        ext x
        constructor
        · intro hx; exact ⟨physToChart c χ.e x, hx, chartToPhys_physToChart c χ.e x⟩
        · rintro ⟨y, hy, rfl⟩; simpa only [mem_preimage, physToChart_chartToPhys] using hy
      let emb : MeasurableEmbedding (physToChart c χ.e) :=
        (chartToPhysHomeo c χ.e).symm.toMeasurableEquiv.measurableEmbedding
      have hMP : MeasurePreserving (physToChart c χ.e)
          (volume.restrict (U ∩ ball c r)) (volume.restrict Q_r) := by
        simpa only [hPre] using (measurePreserving_physToChart c χ.e).restrict_preimage_emb emb Q_r
      refine ⟨u_sm, p_sm,
        (eInvL.contDiff.comp_contDiffOn
          (huN_cd.comp ((contDiff_physToChart c χ.e).of_le
            (WithTop.coe_le_coe.mpr le_top)).contDiffOn hMapsInv)).mono hClosSub,
        (hpN_cd.comp ((contDiff_physToChart c χ.e).of_le
          (WithTop.coe_le_coe.mpr le_top)).contDiffOn hMapsInv).mono hClosSub, ?_, ?_⟩
      · filter_upwards [hMP.quasiMeasurePreserving.ae huN_ae] with x hx
        have hx' : uN_sm (physToChart c χ.e x) = χ.e (u x) := by
          simpa only [chartToPhys_physToChart] using hx
        dsimp only [u_sm]
        rw [hx', χ.e.symm_apply_apply]
      · filter_upwards [hMP.quasiMeasurePreserving.ae hpN_ae] with x hx
        simpa only [p_sm, chartToPhys_physToChart] using hx

end

end SobolevToSmooth

end DropFormation.Manuscript.AppA.Lemma05SobolevToSmooth
