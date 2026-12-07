import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.ContinuousMap.Compact

/-!
# Smooth parameter dependence on compact patches

A joint derivative gives a continuous family of pointwise derivative
operators. The mean-value inequality bounds the remainder uniformly over
the compact patch.
-/

namespace DropFormation.Manuscript.AppA.Lemma05CompactCurry

open Filter Metric Set
open scoped ContDiff Topology

noncomputable section

universe u

section Operators

variable {K P F : Type u} [TopologicalSpace K] [CompactSpace K]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

private def applyOnCompact (D : C(K, P →L[ℝ] F)) (v : P) : C(K, F) :=
  ⟨fun x => D x v, (ContinuousLinearMap.apply ℝ F v).continuous.comp D.continuous⟩

private theorem norm_applyOnCompact_le (D : C(K, P →L[ℝ] F)) (v : P) :
    ‖applyOnCompact D v‖ ≤ ‖D‖ * ‖v‖ := by
  refine (ContinuousMap.norm_le (applyOnCompact D v)
    (mul_nonneg (norm_nonneg D) (norm_nonneg v))).2 fun x => ?_
  exact ((D x).le_opNorm v).trans
    (mul_le_mul_of_nonneg_right (D.norm_coe_le_norm x) (norm_nonneg v))

private def derivativeOnCompact (D : C(K, P →L[ℝ] F)) : P →L[ℝ] C(K, F) :=
  LinearMap.mkContinuous
    { toFun := applyOnCompact D
      map_add' := fun v w => by ext x; exact map_add (D x) v w
      map_smul' := fun c v => by ext x; exact map_smul (D x) c v }
    ‖D‖ (norm_applyOnCompact_le D)

private def curryDerivativeLinear : C(K, P →L[ℝ] F) →ₗ[ℝ] P →L[ℝ] C(K, F) where
  toFun := derivativeOnCompact
  map_add' A B := by ext v x; rfl
  map_smul' c A := by ext v x; rfl

/-- View a continuous family of pointwise derivatives as one derivative
taking values in the space with the supremum norm. -/
def curryDerivative : C(K, P →L[ℝ] F) →L[ℝ] P →L[ℝ] C(K, F) where
  toLinearMap := curryDerivativeLinear (K := K) (P := P) (F := F)
  cont := by
    apply ContinuousLinearMap.continuous_of_continuous_uncurry
    apply ContinuousMap.continuous_of_continuous_uncurry
    change Continuous fun p : (C(K, P →L[ℝ] F) × P) × K => p.1.1 p.2 p.1.2
    have hEvalK : Continuous fun q : (C(K, P →L[ℝ] F) × P) × K => q.1.1 q.2 :=
      (continuous_eval : Continuous fun p : C(K, P →L[ℝ] F) × K => p.1 p.2).comp
        ((continuous_fst.comp continuous_fst).prodMk continuous_snd)
    have hPair : Continuous fun q : (C(K, P →L[ℝ] F) × P) × K => (q.1.1 q.2, q.1.2) :=
      hEvalK.prodMk (continuous_snd.comp continuous_fst)
    exact (ContinuousLinearMap.continuous₂ (ContinuousLinearMap.id ℝ (P →L[ℝ] F))).comp hPair

@[simp] theorem curryDerivative_apply (D : C(K, P →L[ℝ] F)) (v : P) (x : K) :
    curryDerivative D v x = D x v := rfl

/-- Continuity in the supremum norm of the pointwise derivative curve
gives a Fréchet derivative of the curve of continuous maps. -/
theorem hasFDerivAt_of_pointwise {f : P → C(K, F)} {D : P → C(K, P →L[ℝ] F)}
    {t : P} (hD : ContinuousAt D t)
    (hpoint : ∀ᶠ y in 𝓝 t, ∀ x : K, HasFDerivAt (fun z => f z x) (D y x) y) :
    HasFDerivAt f (curryDerivative (D t)) t := by
  rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  have hNear : ∀ᶠ z in 𝓝 t, dist (D z) (D t) < ε :=
    (Metric.continuousAt_iff'.1 hD) ε hε
  obtain ⟨r, hr, hBall⟩ := Metric.mem_nhds_iff.1 (hNear.and hpoint)
  filter_upwards [ball_mem_nhds t hr] with y hy
  refine (ContinuousMap.norm_le _ (mul_nonneg hε.le (norm_nonneg _))).2 fun x => ?_
  have hNorm (z : P) (hz : z ∈ ball t r) : ‖D z x - D t x‖ ≤ ε := by
    have hz' : ‖D z - D t‖ < ε := (dist_eq_norm (D z) (D t)).symm.trans_lt (hBall hz).1
    exact ((D z - D t).norm_coe_le_norm x).trans hz'.le
  simp only [ContinuousMap.sub_apply, curryDerivative_apply]
  exact Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le'
    (fun z hz => ((hBall hz).2 x).hasFDerivWithinAt) hNorm (convex_ball t r)
    (mem_ball_self hr) hy

end Operators

section Curry

variable {P X : Type u} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup X] [NormedSpace ℝ X] {K : Set X}

variable {F : Type u} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Restrict a jointly continuous function to a fixed spatial patch and
curry its parameter. -/
def curryOnCompact (f : P × X → F) (hf : Continuous f) (t : P) : C(K, F) :=
  ⟨fun x => f (t, x.val), hf.comp (continuous_const.prodMk continuous_subtype_val)⟩

omit [NormedSpace ℝ P] [NormedSpace ℝ X] [NormedSpace ℝ F] in
@[simp] theorem curryOnCompact_apply (f : P × X → F) (hf : Continuous f) (t : P) (x : K) :
    curryOnCompact f hf t x = f (t, x.val) := rfl

omit [NormedSpace ℝ P] [NormedSpace ℝ X] [NormedSpace ℝ F] in
theorem continuous_curryOnCompact (f : P × X → F) (hf : Continuous f) :
    Continuous (curryOnCompact (K := K) f hf) :=
  ContinuousMap.continuous_of_continuous_uncurry _
    (hf.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)))

/-- The derivative in the parameter variable of a joint field. -/
def parameterDerivative (f : P × X → F) (z : P × X) : P →L[ℝ] F :=
  (fderiv ℝ f z).comp (ContinuousLinearMap.inl ℝ P X)

theorem contDiff_parameterDerivative {m n : ℕ∞ω} {f : P × X → F}
    (hf : ContDiff ℝ n f) (hmn : m + 1 ≤ n) :
    ContDiff ℝ m (parameterDerivative f) :=
  (hf.fderiv_right hmn).clm_comp contDiff_const

variable [CompactSpace K]

theorem hasFDerivAt_curryOnCompact (f : P × X → F) (hf : Continuous f)
    (hDiff : Differentiable ℝ f) (hDeriv : Continuous (parameterDerivative f)) (t : P) :
    HasFDerivAt (curryOnCompact (K := K) f hf)
      (curryDerivative (curryOnCompact (parameterDerivative f) hDeriv t)) t := by
  apply hasFDerivAt_of_pointwise (continuous_curryOnCompact _ hDeriv).continuousAt
  exact Eventually.of_forall fun y x =>
    (hDiff (y, x.val)).hasFDerivAt.comp y (hasFDerivAt_prodMk_left y x.val)

/-- A jointly (C^n) field gives (C^n) dependence in the supremum norm
when the spatial argument is restricted to a fixed compact patch. -/
theorem contDiff_nat_curryOnCompact (n : ℕ) :
    ∀ {G : Type u} [NormedAddCommGroup G] [NormedSpace ℝ G]
      {f : P × X → G} (hf : ContDiff ℝ n f),
      ContDiff ℝ n (curryOnCompact (K := K) f hf.continuous) := by
  induction n with
  | zero =>
    intro G _ _ f hf
    exact contDiff_zero.2 (continuous_curryOnCompact f hf.continuous)
  | succ n ih =>
    intro G _ _ f hf
    have hPartial : ContDiff ℝ n (parameterDerivative f) :=
      contDiff_parameterDerivative hf (by simp)
    have hNorm : ContDiff ℝ n (fun t =>
        curryDerivative (curryOnCompact (K := K) (parameterDerivative f) hPartial.continuous t)) := by
      let D : C(K, P →L[ℝ] G) →L[ℝ] P →L[ℝ] C(K, G) := curryDerivative
      change ContDiff ℝ n (D ∘ curryOnCompact (K := K) (parameterDerivative f) hPartial.continuous)
      exact D.contDiff.comp (ih hPartial)
    exact contDiff_succ_iff_hasFDerivAt.2 ⟨_, hNorm, fun t =>
      hasFDerivAt_curryOnCompact f hf.continuous (hf.differentiable (by simp)) hPartial.continuous t⟩

theorem contDiff_infty_curryOnCompact {f : P × X → F} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (curryOnCompact (K := K) f hf.continuous) :=
  contDiff_infty.2 fun n => contDiff_nat_curryOnCompact n (contDiff_infty.1 hf n)

end Curry

end

end DropFormation.Manuscript.AppA.Lemma05CompactCurry
