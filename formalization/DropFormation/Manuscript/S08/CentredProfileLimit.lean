import DropFormation.Definitions.SimilarityProfile
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Order.Filter.AtTopBot.Field
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Topology.UniformSpace.LocallyUniformConvergence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Transfer from the moving minimum to the fixed singular label
-/

namespace DropFormation.Manuscript.S08.CentredProfileLimit

open Asymptotics Filter Set
open scoped Topology

/-- A small translation preserves local uniform convergence to a continuous profile. -/
theorem tendstoUniformlyOn_translate {ι : Type*} {l : Filter ι} {F : ι → ℝ → ℝ}
    {g : ℝ → ℝ} {shift : ι → ℝ} (hg : Continuous g)
    (hF : ∀ K : ℝ, 0 < K → TendstoUniformlyOn F g l (Icc (-K) K))
    (hshift : Tendsto shift l (𝓝 0)) (K : ℝ) (hK : 0 < K) :
    TendstoUniformlyOn (fun t x => F t (x + shift t)) g l (Icc (-K) K) := by
  let R := K + 1
  let B := Icc (-R) R
  have hR : 0 < R := by dsimp only [R]; linarith
  have hUC := isCompact_Icc.uniformContinuousOn_of_continuous
    (hg.continuousOn (s := B))
  rw [Metric.uniformContinuousOn_iff] at hUC
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  obtain ⟨d, hd, hClose⟩ := hUC (ε / 2) (half_pos hε)
  have hAdmissible : ∀ᶠ t in l, |shift t| < min d 1 := by
    have hBall := hshift.eventually (Metric.ball_mem_nhds (0 : ℝ) (lt_min hd zero_lt_one))
    exact hBall.mono fun _ ht => by simpa only [Metric.mem_ball, Real.dist_eq, sub_zero] using ht
  have hUniform := (Metric.tendstoUniformlyOn_iff.mp (hF R hR)) (ε / 2) (half_pos hε)
  filter_upwards [hAdmissible, hUniform] with t hShift hNear x hx
  have hSmall : |shift t| < 1 := hShift.trans_le (min_le_right _ _)
  have hShiftBounds := abs_lt.mp hSmall
  have hxB : x ∈ B := ⟨by dsimp only [R]; linarith [hx.1], by dsimp only [R]; linarith [hx.2]⟩
  have hShiftB : x + shift t ∈ B :=
    ⟨by dsimp only [R]; linarith [hx.1, hShiftBounds.1],
     by dsimp only [R]; linarith [hx.2, hShiftBounds.2]⟩
  have hdXY : dist x (x + shift t) < d := by
    rw [Real.dist_eq, show x - (x + shift t) = -shift t by ring, abs_neg]
    exact hShift.trans_le (min_le_left _ _)
  exact (dist_triangle _ (g (x + shift t)) _).trans_lt
    (by linarith only [hClose x hxB (x + shift t) hShiftB hdXY, hNear (x + shift t) hShiftB])

/-- The normalized radius about the fixed label has the same limit as about the moving minimum. -/
theorem tendstoUniformlyOn_fixedLabelProfile {ι : Type*} {l : Filter ι} {δ : ℝ}
    (hδ : 2 < δ) {H : ι → ℝ → ℝ} {m ell centre : ι → ℝ} {sStar : ℝ}
    (hEll : ∀ᶠ t in l, 0 < ell t)
    (hShift : Tendsto (fun t => (sStar - centre t) / ell t) l (𝓝 0))
    (hMoving : ∀ K : ℝ, 0 < K → TendstoUniformlyOn
      (fun t y => H t (centre t + ell t * y) / m t) (Similarity.profile δ hδ) l (Icc (-K) K))
    (K : ℝ) (hK : 0 < K) :
    TendstoUniformlyOn (fun t y => H t (sStar + ell t * y) / m t)
      (Similarity.profile δ hδ) l (Icc (-K) K) := by
  apply (tendstoUniformlyOn_translate (Similarity.continuous_profile δ hδ) hMoving hShift K hK).congr
  filter_upwards [hEll] with t ht y _
  change H t (centre t + ell t * (y + (sStar - centre t) / ell t)) / m t =
    H t (sStar + ell t * y) / m t
  have h : centre t + ell t * (y + (sStar - centre t) / ell t) = sStar + ell t * y := by
    rw [mul_add, ← mul_div_assoc, mul_div_cancel_left₀ _ ht.ne']
    ring
  rw [h]

/-- The exponentially small modulation drift is negligible in the label scale. -/
theorem relativeCentre_tendsto_zero {centre ell : ℝ → ℝ} {sStar κ : ℝ}
    (hκ : 0 < κ) (hEll : ∀ᶠ σ in atTop, 0 < ell σ)
    (hDrift : (fun σ => centre σ - sStar) =O[atTop] fun σ => ell σ * Real.exp (-κ * σ)) :
    Tendsto (fun σ => (sStar - centre σ) / ell σ) atTop (𝓝 0) := by
  have hExp : Tendsto (fun σ : ℝ => Real.exp (-κ * σ)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp ((tendsto_const_mul_atBot_of_neg (neg_lt_zero.mpr hκ)).mpr tendsto_id)
  have hNonzero : ∀ᶠ σ in atTop, ell σ ≠ 0 := hEll.mono fun _ h => h.ne'
  have hSmall : (fun σ => ell σ * Real.exp (-κ * σ)) =o[atTop] ell := by
    apply isLittleO_of_tendsto' (hNonzero.mono fun _ h hz => False.elim (h hz))
    exact hExp.congr' (hNonzero.mono fun _ h => (mul_div_cancel_left₀ _ h).symm)
  have hRatio := (isLittleO_iff_tendsto' (hNonzero.mono fun _ h hz => False.elim (h hz))).mp
    (hDrift.trans_isLittleO hSmall)
  simpa only [Pi.neg_apply, neg_zero, ← neg_div, neg_sub] using hRatio.neg

/-- Bounded label intervals suffice for local uniform convergence after changing time. -/
theorem tendstoLocallyUniformly_comp_logTime {ι : Type*} {l : Filter ι}
    {F : ℝ → ℝ → ℝ} {g : ℝ → ℝ} {clock : ι → ℝ}
    (hClock : Tendsto clock l atTop)
    (hF : ∀ K : ℝ, 0 < K → TendstoUniformlyOn F g atTop (Icc (-K) K)) :
    TendstoLocallyUniformly (fun t y => F (clock t) y) g l := by
  apply tendstoLocallyUniformly_iff_forall_isCompact.mpr
  intro A hA
  obtain ⟨a, ha⟩ := hA.bddBelow
  obtain ⟨b, hb⟩ := hA.bddAbove
  let K := max (max |a| |b|) 1
  have hK : 0 < K := zero_lt_one.trans_le (le_max_right _ _)
  have hSub : A ⊆ Icc (-K) K := by
    intro x hx
    have hAx : a ≤ x := ha hx
    have hBx : x ≤ b := hb hx
    have hKa : |a| ≤ K := (le_max_left _ _).trans (le_max_left _ _)
    have hKb : |b| ≤ K := (le_max_right _ _).trans (le_max_left _ _)
    exact ⟨by linarith only [hKa, neg_abs_le a, hAx], hBx.trans ((le_abs_self b).trans hKb)⟩
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have hNear := hClock.eventually ((Metric.tendstoUniformlyOn_iff.mp (hF K hK)) ε hε)
  exact hNear.mono fun _ ht x hx => ht x (hSub hx)

end DropFormation.Manuscript.S08.CentredProfileLimit
