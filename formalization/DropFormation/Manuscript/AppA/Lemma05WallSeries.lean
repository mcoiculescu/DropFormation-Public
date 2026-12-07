import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith

/-!
# Differentiating the flat-wall series through the boundary

Uniformly summable derivative bounds identify the Fréchet jets of the
reconstruction on a convex closed half-space, including at wall points.
-/

open Filter Set
open scoped ContDiff Topology

namespace DropFormation.Manuscript.AppA.Lemma05WallSeries

noncomputable section

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Convexity permits the uniform derivative limit argument on the physical side
of the wall. The limiting derivative is a derivative within the domain. -/
theorem hasFDerivWithinAt_of_uniform_limits {s : Set E} (hs : Convex ℝ s)
    {f : ℕ → E → F} {df : ℕ → E → E →L[ℝ] F} {g : E → F} {dg : E → E →L[ℝ] F}
    (hdf : ∀ n x, x ∈ s → HasFDerivWithinAt (f n) (df n x) s x)
    (hg : ∀ x ∈ s, Tendsto (fun n => f n x) atTop (𝓝 (g x)))
    (hdg : TendstoUniformlyOn df dg atTop s)
    (hdgCont : ContinuousOn dg s) {x : E} (hx : x ∈ s) : HasFDerivWithinAt g (dg x) s x := by
  rw [hasFDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  have hε₂ : 0 < ε / 2 := half_pos hε
  have hNear : ∀ᶠ z in 𝓝[s] x, dist (dg z) (dg x) < ε / 2 :=
    Metric.tendsto_nhds.mp (hdgCont x hx) _ hε₂
  obtain ⟨δ, hδ, hBall⟩ := Metric.mem_nhdsWithin_iff.mp hNear
  let t := Metric.ball x δ ∩ s
  have ht : Convex ℝ t := (convex_ball x δ).inter hs
  have hxt : x ∈ t := ⟨Metric.mem_ball_self hδ, hx⟩
  have htMem : t ∈ 𝓝[s] x :=
    inter_mem (mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds x hδ)) self_mem_nhdsWithin
  filter_upwards [htMem] with y hy
  have hBound : ∀ᶠ n in atTop,
        ‖f n y - f n x - dg x (y - x)‖ ≤ ε * ‖y - x‖ := by
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp hdg (ε / 2) hε₂] with n hn
    have hD (z : E) (hz : z ∈ t) :
        HasFDerivWithinAt (fun z => f n z - dg x z) (df n z - dg x) t z :=
      ((hdf n z hz.2).sub (dg x).hasFDerivAt.hasFDerivWithinAt).mono inter_subset_right
    have hNorm (z : E) (hz : z ∈ t) : ‖df n z - dg x‖ ≤ ε := by
      have hFirst : ‖df n z - dg z‖ < ε / 2 := by
        simpa only [dist_comm, dist_eq_norm] using hn z hz.2
      have hDist : dist (dg z) (dg x) < ε / 2 := hBall hz
      have hSecond : ‖dg z - dg x‖ < ε / 2 := by simpa only [dist_eq_norm] using hDist
      have hTriangle : ‖df n z - dg x‖ ≤ ‖df n z - dg z‖ + ‖dg z - dg x‖ := by
        simpa only [dist_eq_norm] using dist_triangle (df n z) (dg z) (dg x)
      linarith
    have hMean := ht.norm_image_sub_le_of_norm_hasFDerivWithin_le hD hNorm hxt hy
    have hRearrange :
        (f n y - dg x y) - (f n x - dg x x) = f n y - f n x - dg x (y - x) := by
      rw [map_sub]
      abel
    rwa [hRearrange] at hMean
  exact le_of_tendsto (((hg y hy.2).sub (hg x hx)).sub tendsto_const_nhds).norm hBound

variable [CompleteSpace F]

/-- A series with summable derivative majorants and continuous block
derivatives differentiates termwise within the convex domain. -/
theorem hasFDerivWithinAt_tsum {s : Set E} (hs : Convex ℝ s)
    {f : ℕ → E → F} {df : ℕ → E → E →L[ℝ] F} {M D : ℕ → ℝ}
    (hf : ∀ n x, x ∈ s → HasFDerivWithinAt (f n) (df n x) s x)
    (hcont : ∀ n, ContinuousOn (df n) s)
    (hM : Summable M) (hD : Summable D)
    (hm : ∀ n x, x ∈ s → ‖f n x‖ ≤ M n)
    (hd : ∀ n x, x ∈ s → ‖df n x‖ ≤ D n) {x : E} (hx : x ∈ s) :
    HasFDerivWithinAt (fun x => ∑' n, f n x) (∑' n, df n x) s x := by
  let fsum (N : ℕ) (x : E) := ∑ n ∈ Finset.range N, f n x
  let dsum (N : ℕ) (x : E) := ∑ n ∈ Finset.range N, df n x
  have hdlim : TendstoUniformlyOn dsum (fun x => ∑' n, df n x) atTop s :=
    tendstoUniformlyOn_tsum_nat hD hd
  apply hasFDerivWithinAt_of_uniform_limits hs (f := fsum) (df := dsum) _ _ hdlim _ hx
  · exact fun N x hx => HasFDerivWithinAt.fun_sum fun n _ => hf n x hx
  · intro y hy
    exact (tendstoUniformlyOn_tsum_nat hM hm).tendsto_at hy
  · exact hdlim.continuousOn (Filter.Eventually.of_forall fun N =>
      continuousOn_finsetSum (Finset.range N) (fun n _ => hcont n)).frequently

/-- Summable block jets reconstruct all actual iterated derivatives within
the convex domain up to and including the highest controlled order. -/
theorem contDiffOn_tsum_iteratedFDerivWithin {s : Set E} (hs : Convex ℝ s)
    (hsUnique : UniqueDiffOn ℝ s) {k : ℕ} {f : ℕ → E → F} {M : ℕ → ℕ → ℝ}
    (hf : ∀ n, ContDiffOn ℝ k (f n) s) (hM : ∀ j ≤ k, Summable (M j))
    (hm : ∀ j ≤ k, ∀ n x, x ∈ s → ‖iteratedFDerivWithin ℝ j (f n) s x‖ ≤ M j n) :
    ContDiffOn ℝ k (fun x => ∑' n, f n x) s ∧
      ∀ j ≤ k, EqOn (iteratedFDerivWithin ℝ j (fun x => ∑' n, f n x) s)
        (fun x => ∑' n, iteratedFDerivWithin ℝ j (f n) s x) s := by
  have hDer (j : ℕ) (hj : j < k) (x : E) (hx : x ∈ s) :
      HasFDerivWithinAt (fun x => ∑' n, iteratedFDerivWithin ℝ j (f n) s x)
        (∑' n, fderivWithin ℝ (iteratedFDerivWithin ℝ j (f n) s) s x) s x := by
    apply hasFDerivWithinAt_tsum hs (M := M j) (D := M (j + 1))
    · exact fun n x hx => (((hf n).differentiableOn_iteratedFDerivWithin
        (by exact_mod_cast hj) hsUnique) x hx).hasFDerivWithinAt
    · intro n
      rw [fderivWithin_iteratedFDerivWithin]
      exact (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j + 1) => E) F).continuous.comp_continuousOn
        ((hf n).continuousOn_iteratedFDerivWithin (by exact_mod_cast Nat.succ_le_of_lt hj) hsUnique)
    · exact hM j hj.le
    · exact hM (j + 1) (Nat.succ_le_of_lt hj)
    · exact hm j hj.le
    · intro n z hz
      rw [norm_fderivWithin_iteratedFDerivWithin]
      exact hm (j + 1) (Nat.succ_le_of_lt hj) n z hz
    · exact hx
  have hJets : ∀ j ≤ k, EqOn (iteratedFDerivWithin ℝ j (fun x => ∑' n, f n x) s)
      (fun x => ∑' n, iteratedFDerivWithin ℝ j (f n) s x) s := by
    intro j
    induction j with
    | zero =>
      intro _ x _
      simp_rw [iteratedFDerivWithin_zero_eq_comp, Function.comp_apply]
      exact (continuousMultilinearCurryFin0 ℝ E F).symm.toContinuousLinearEquiv.map_tsum
    | succ j ih =>
      intro hj x hx
      have hj' : j < k := hj
      rw [iteratedFDerivWithin_succ_eq_comp_left, Function.comp_apply,
        fderivWithin_congr' (ih hj'.le) hx, (hDer j hj' x hx).fderivWithin (hsUnique x hx)]
      simp_rw [iteratedFDerivWithin_succ_eq_comp_left, Function.comp_apply]
      exact (continuousMultilinearCurryLeftEquiv ℝ
        (fun _ : Fin (j + 1) => E) F).symm.toContinuousLinearEquiv.map_tsum
  refine ⟨(contDiffOn_nat_iff_continuousOn_differentiableOn hsUnique).mpr ⟨?_, ?_⟩, hJets⟩
  · intro j hj
    have hu := tendstoUniformlyOn_tsum_nat (hM j hj) (hm j hj)
    exact (hu.continuousOn (Filter.Eventually.of_forall fun N =>
      continuousOn_finsetSum (Finset.range N)
        (fun n _ => (hf n).continuousOn_iteratedFDerivWithin (by exact_mod_cast hj) hsUnique)).frequently).congr
        (hJets j hj)
  · intro j hj
    have hDiff : DifferentiableOn ℝ (fun x => ∑' n, iteratedFDerivWithin ℝ j (f n) s x) s :=
      fun x hx => (hDer j hj x hx).differentiableWithinAt
    exact hDiff.congr (hJets j hj.le)

end

end DropFormation.Manuscript.AppA.Lemma05WallSeries
