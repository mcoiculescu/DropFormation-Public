import DropFormation.Manuscript.S08.Prop01ChartBridge
import DropFormation.Manuscript.S08.BootstrapSignedImprovement
import DropFormation.Manuscript.S08.BootstrapSignedEntry
import DropFormation.Manuscript.S08.BootstrapSignedForcing
import DropFormation.Manuscript.S08.BootstrapSignedProfileJets
import DropFormation.Manuscript.S08.BootstrapPointwiseJets
import DropFormation.Manuscript.S04.Prop02ForcingCoordinates
import DropFormation.Manuscript.AppF.Lemma04Statement
import DropFormation.Manuscript.AppF.Lemma05Statement

/-!
# Signed-chart bootstrap bridge for Proposition 8.1

This module establishes the signed-chart inverse bounds in
`Prop01Bootstrap.ImprovedBounds` along fixed-label characteristics:
1. Near the neck core `|y| ≤ ζc / 16`, once `X^(3), X^(4)` satisfy `|X^(j)| ≤ xStarTarget`
   on `[-ζc, ζc]` and `ζc ≤ ζ₀`, the inverse slope satisfies `2 / 3 ≤ S'(y) ≤ 3 / 2`,
   and at the core entry `|y| = ζc / 16` the signed jets `S^(1..4)(y)` are bounded by
   a constant `N_core(ζc)` independent of `V, ε`.
2. Along any fixed-label characteristic `[a, u₀]` entering from `t = 0` or `|y| = ζc / 16`
   where `|Λ| ≥ ζc / 16`, `BootstrapSignedImprovement.signed_estimates_on_segment` and
   `BootstrapSignedForcing.weighted_signed_forcing_jet_le_of_ordinary` propagate the
   weighted signed-jet bounds to `y₀` at time `t₀`.
-/

noncomputable section

namespace DropFormation.Manuscript.S08.Prop01SignedBridge

open Filter Function Set MeasureTheory
open scoped BigOperators ContDiff Topology
open DropFormation.Similarity
open DropFormation.Manuscript.S02.Prop01 (tension)
open DropFormation.Manuscript.S03.Prop01
open DropFormation.Manuscript.S04.Prop02
open DropFormation.Manuscript.S04.Prop02Selected
open DropFormation.Manuscript.S04.Prop02ForcingCoordinates
open DropFormation.Manuscript.S08.Prop01Bootstrap (xStarTarget)
open DropFormation.Manuscript.S08.Prop01ChartBridge
open DropFormation.Manuscript.S08.TerminalMass
open DropFormation.Manuscript.S08.BootstrapContinuation
open DropFormation.Manuscript.S08.BootstrapNeckDecay
open DropFormation.Manuscript.S08.BootstrapScalarParameters
open DropFormation.Manuscript.S08.BootstrapCoreSources
open DropFormation.Manuscript.S08.BootstrapSignedWeightedEquation
open DropFormation.Manuscript.S08.BootstrapSignedImprovement
open DropFormation.Manuscript.S08.BootstrapSignedEntry
open DropFormation.Manuscript.S08.BootstrapSignedForcing
open DropFormation.Manuscript.S08.BootstrapSignedProfileJets
open DropFormation.Manuscript.S06.Prop01Tension (labelBracket coordinatePowerConstant)
open DropFormation.Manuscript.AppF.Lemma04Statement
open DropFormation.Manuscript.AppF.Lemma05Statement
open DropFormation.Manuscript.AppF.Lemma05BootstrapClock
open DropFormation.Manuscript.AppF.Lemma05BootstrapFields
open DropFormation.Manuscript.AppF.Lemma05BootstrapMinimum
open DropFormation.Manuscript.AppF.Lemma05BootstrapNeck
open DropFormation.Manuscript.AppF.Lemma05BootstrapPeriod
open DropFormation.Manuscript.AppF.Lemma05SpatialJets

section CoreSlopeAndEntry

private lemma profile_contDiff_four :
    ContDiff ℝ 4 (profile deltaZero two_lt_deltaZero) := by
  have hInf : ContDiff ℝ (⊤ : ℕ∞) (profile deltaZero two_lt_deltaZero) :=
    contDiff_iff_contDiffAt.mpr fun x => (analyticAt_profile deltaZero two_lt_deltaZero x).contDiffAt
  exact hInf.of_le (by simp)

private lemma exists_profile_jet_bound_core :
    ∃ Mp ≥ (0 : ℝ), ∀ k ≤ 4, ∀ y ∈ Icc (-1 / 16 : ℝ) (1 / 16),
      |iteratedDeriv k (profile deltaZero two_lt_deltaZero) y| ≤ Mp := by
  have hCd := profile_contDiff_four
  have hBd : ∀ k : ℕ, ∃ M ≥ (0 : ℝ), k ≤ 4 → ∀ y ∈ Icc (-1 / 16 : ℝ) (1 / 16),
      |iteratedDeriv k (profile deltaZero two_lt_deltaZero) y| ≤ M := by
    intro k
    by_cases hk : k ≤ 4
    · have hCont : ContinuousOn (fun y => iteratedDeriv k (profile deltaZero two_lt_deltaZero) y)
          (Icc (-1 / 16 : ℝ) (1 / 16)) :=
        (hCd.continuous_iteratedDeriv k (by exact_mod_cast hk)).continuousOn
      obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hCont
      refine ⟨max M 0, le_max_right _ _, fun _ y hy => ?_⟩
      simpa only [Real.norm_eq_abs] using (hM y hy).trans (le_max_left _ _)
    · exact ⟨0, le_rfl, fun h => False.elim (hk h)⟩
  choose M hM_nn hM_bd using hBd
  refine ⟨max (M 0) (max (M 1) (max (M 2) (max (M 3) (M 4)))),
    (hM_nn 0).trans (le_max_left _ _), fun k hk y hy => ?_⟩
  rcases Nat.le_succ_iff.mp hk with hk3 | rfl
  · rcases Nat.le_succ_iff.mp hk3 with hk2 | rfl
    · rcases Nat.le_succ_iff.mp hk2 with hk1 | rfl
      · rcases Nat.le_succ_iff.mp hk1 with hk0 | rfl
        · have hk_eq : k = 0 := by omega
          subst hk_eq
          exact (hM_bd 0 (by norm_num) y hy).trans (le_max_left _ _)
        · exact (hM_bd 1 (by norm_num) y hy).trans
            ((le_max_left _ _).trans (le_max_right _ _))
      · exact (hM_bd 2 (by norm_num) y hy).trans
          ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
    · exact (hM_bd 3 (by norm_num) y hy).trans
        ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))))
  · exact (hM_bd 4 (by norm_num) y hy).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))))

private lemma quadratic_sandwiches_of_deriv2_bounds
    {f : ℝ → ℝ} {R κ₀ K : ℝ}
    (hf : ContDiff ℝ 4 f) (hR : 0 < R) (hκ₀ : 0 < κ₀) (hK : 0 ≤ K) (hKR : K * R ≤ κ₀ / 32)
    (hf0 : f 0 = 1) (hf1 : deriv f 0 = 0) (hf2 : iteratedDeriv 2 f 0 = κ₀)
    (hf3 : ∀ x ∈ Icc (-R) R, |iteratedDeriv 3 f x| ≤ K) :
    (∀ x ∈ Icc (-R) R, (31 / 32 : ℝ) * κ₀ ≤ iteratedDeriv 2 f x ∧ iteratedDeriv 2 f x ≤ (33 / 32 : ℝ) * κ₀) ∧
    (∀ x ∈ Icc (-R) R, (31 / 32 : ℝ) * κ₀ * |x| ≤ |deriv f x| ∧ |deriv f x| ≤ (33 / 32 : ℝ) * κ₀ * |x|) ∧
    (∀ x ∈ Icc (-R) R, (31 / 64 : ℝ) * κ₀ * x ^ 2 ≤ f x - 1 ∧ f x - 1 ≤ (33 / 64 : ℝ) * κ₀ * x ^ 2) := by
  have hf_diff1 : Differentiable ℝ f := hf.differentiable (by norm_num)
  have hf_diff2 : Differentiable ℝ (deriv f) := by
    simpa only [← iteratedDeriv_one] using
      hf.differentiable_iteratedDeriv 1 (by norm_num : ((1 : ℕ) : WithTop ℕ∞) < 4)
  have hf_diff3 : Differentiable ℝ (iteratedDeriv 2 f) :=
    hf.differentiable_iteratedDeriv 2 (by norm_num : ((2 : ℕ) : WithTop ℕ∞) < 4)
  have h2_bd : ∀ x ∈ Icc (-R) R,
      (31 / 32 : ℝ) * κ₀ ≤ iteratedDeriv 2 f x ∧ iteratedDeriv 2 f x ≤ (33 / 32 : ℝ) * κ₀ := by
    intro x hx
    have hLip : ‖iteratedDeriv 2 f x - iteratedDeriv 2 f 0‖ ≤ K * ‖x - 0‖ := by
      refine (convex_Icc (-R) R).norm_image_sub_le_of_norm_deriv_le
        (fun z _ => hf_diff3 z)
        (fun z hz => by
          rw [Real.norm_eq_abs, ← iteratedDeriv_succ]
          exact hf3 z hz)
        ⟨by linarith only [hR], hR.le⟩ hx
    rw [Real.norm_eq_abs, Real.norm_eq_abs, sub_zero, hf2] at hLip
    have hx_abs : |x| ≤ R := abs_le.mpr hx
    have hDiff : |iteratedDeriv 2 f x - κ₀| ≤ κ₀ / 32 :=
      hLip.trans ((mul_le_mul_of_nonneg_left hx_abs hK).trans hKR)
    have hAbs := abs_le.mp hDiff
    exact ⟨by linarith only [hAbs.1], by linarith only [hAbs.2]⟩
  have h1_signed : (∀ x ∈ Icc (0 : ℝ) R,
        (31 / 32 : ℝ) * κ₀ * x ≤ deriv f x ∧ deriv f x ≤ (33 / 32 : ℝ) * κ₀ * x) ∧
      (∀ x ∈ Icc (-R) 0,
        (33 / 32 : ℝ) * κ₀ * x ≤ deriv f x ∧ deriv f x ≤ (31 / 32 : ℝ) * κ₀ * x) := by
    have hLo_pos : MonotoneOn (fun t => deriv f t - (31 / 32 : ℝ) * κ₀ * t) (Icc 0 R) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 R)
        (hf_diff2.continuous.sub (continuous_const.mul continuous_id)).continuousOn
        (fun t _ => ((hf_diff2 t).sub ((hasDerivAt_id t).const_mul _).differentiableAt).differentiableWithinAt)
        fun t ht => ?_
      have ht_mem : t ∈ Icc (-R) R := ⟨by linarith only [(interior_subset ht).1, hR], (interior_subset ht).2⟩
      have hd : HasDerivAt (fun z => deriv f z - (31 / 32 : ℝ) * κ₀ * z)
          (iteratedDeriv 2 f t - (31 / 32 : ℝ) * κ₀) t := by
        have h2d : HasDerivAt (deriv f) (iteratedDeriv 2 f t) t := by
          rw [iteratedDeriv_succ, iteratedDeriv_one]
          exact (hf_diff2 t).hasDerivAt
        have hLin : HasDerivAt (fun z : ℝ => (31 / 32 : ℝ) * κ₀ * z) ((31 / 32 : ℝ) * κ₀) t := by
          simpa using (hasDerivAt_id t).const_mul ((31 / 32 : ℝ) * κ₀)
        exact h2d.sub hLin
      rw [hd.deriv]
      linarith only [(h2_bd t ht_mem).1]
    have hHi_pos : MonotoneOn (fun t => (33 / 32 : ℝ) * κ₀ * t - deriv f t) (Icc 0 R) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 R)
        ((continuous_const.mul continuous_id).sub hf_diff2.continuous).continuousOn
        (fun t _ => (((hasDerivAt_id t).const_mul _).differentiableAt.sub (hf_diff2 t)).differentiableWithinAt)
        fun t ht => ?_
      have ht_mem : t ∈ Icc (-R) R := ⟨by linarith only [(interior_subset ht).1, hR], (interior_subset ht).2⟩
      have hd : HasDerivAt (fun z => (33 / 32 : ℝ) * κ₀ * z - deriv f z)
          ((33 / 32 : ℝ) * κ₀ - iteratedDeriv 2 f t) t := by
        have h2d : HasDerivAt (deriv f) (iteratedDeriv 2 f t) t := by
          rw [iteratedDeriv_succ, iteratedDeriv_one]
          exact (hf_diff2 t).hasDerivAt
        have hLin : HasDerivAt (fun z : ℝ => (33 / 32 : ℝ) * κ₀ * z) ((33 / 32 : ℝ) * κ₀) t := by
          simpa using (hasDerivAt_id t).const_mul ((33 / 32 : ℝ) * κ₀)
        exact hLin.sub h2d
      rw [hd.deriv]
      linarith only [(h2_bd t ht_mem).2]
    have hLo_neg : MonotoneOn (fun t => deriv f t - (31 / 32 : ℝ) * κ₀ * t) (Icc (-R) 0) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc (-R) 0)
        (hf_diff2.continuous.sub (continuous_const.mul continuous_id)).continuousOn
        (fun t _ => ((hf_diff2 t).sub ((hasDerivAt_id t).const_mul _).differentiableAt).differentiableWithinAt)
        fun t ht => ?_
      have ht_mem : t ∈ Icc (-R) R := ⟨(interior_subset ht).1, by linarith only [(interior_subset ht).2, hR]⟩
      have hd : HasDerivAt (fun z => deriv f z - (31 / 32 : ℝ) * κ₀ * z)
          (iteratedDeriv 2 f t - (31 / 32 : ℝ) * κ₀) t := by
        have h2d : HasDerivAt (deriv f) (iteratedDeriv 2 f t) t := by
          rw [iteratedDeriv_succ, iteratedDeriv_one]
          exact (hf_diff2 t).hasDerivAt
        have hLin : HasDerivAt (fun z : ℝ => (31 / 32 : ℝ) * κ₀ * z) ((31 / 32 : ℝ) * κ₀) t := by
          simpa using (hasDerivAt_id t).const_mul ((31 / 32 : ℝ) * κ₀)
        exact h2d.sub hLin
      rw [hd.deriv]
      linarith only [(h2_bd t ht_mem).1]
    have hHi_neg : MonotoneOn (fun t => (33 / 32 : ℝ) * κ₀ * t - deriv f t) (Icc (-R) 0) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc (-R) 0)
        ((continuous_const.mul continuous_id).sub hf_diff2.continuous).continuousOn
        (fun t _ => (((hasDerivAt_id t).const_mul _).differentiableAt.sub (hf_diff2 t)).differentiableWithinAt)
        fun t ht => ?_
      have ht_mem : t ∈ Icc (-R) R := ⟨(interior_subset ht).1, by linarith only [(interior_subset ht).2, hR]⟩
      have hd : HasDerivAt (fun z => (33 / 32 : ℝ) * κ₀ * z - deriv f z)
          ((33 / 32 : ℝ) * κ₀ - iteratedDeriv 2 f t) t := by
        have h2d : HasDerivAt (deriv f) (iteratedDeriv 2 f t) t := by
          rw [iteratedDeriv_succ, iteratedDeriv_one]
          exact (hf_diff2 t).hasDerivAt
        have hLin : HasDerivAt (fun z : ℝ => (33 / 32 : ℝ) * κ₀ * z) ((33 / 32 : ℝ) * κ₀) t := by
          simpa using (hasDerivAt_id t).const_mul ((33 / 32 : ℝ) * κ₀)
        exact hLin.sub h2d
      rw [hd.deriv]
      linarith only [(h2_bd t ht_mem).2]
    refine ⟨fun x hx => ?_, fun x hx => ?_⟩
    · have h0_mem : (0 : ℝ) ∈ Icc 0 R := ⟨le_rfl, hR.le⟩
      have ha := hLo_pos h0_mem hx hx.1
      have hb := hHi_pos h0_mem hx hx.1
      simp only [hf1, mul_zero, sub_zero] at ha hb
      exact ⟨by linarith only [ha], by linarith only [hb]⟩
    · have h0_mem : (0 : ℝ) ∈ Icc (-R) 0 := ⟨by linarith only [hR], le_rfl⟩
      have ha := hLo_neg hx h0_mem hx.2
      have hb := hHi_neg hx h0_mem hx.2
      simp only [hf1, mul_zero, sub_zero] at ha hb
      exact ⟨by linarith only [hb], by linarith only [ha]⟩
  have h1_bd : ∀ x ∈ Icc (-R) R,
      (31 / 32 : ℝ) * κ₀ * |x| ≤ |deriv f x| ∧ |deriv f x| ≤ (33 / 32 : ℝ) * κ₀ * |x| := by
    intro x hx
    rcases le_or_gt 0 x with hx0 | hx0
    · obtain ⟨hlo, hhi⟩ := h1_signed.1 x ⟨hx0, hx.2⟩
      have hd0 : 0 ≤ deriv f x := (mul_nonneg (mul_nonneg (by norm_num) hκ₀.le) hx0).trans hlo
      rw [abs_of_nonneg hx0, abs_of_nonneg hd0]
      exact ⟨hlo, hhi⟩
    · obtain ⟨hlo, hhi⟩ := h1_signed.2 x ⟨hx.1, hx0.le⟩
      have hd0 : deriv f x ≤ 0 := hhi.trans (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (by norm_num) hκ₀.le) hx0.le)
      rw [abs_of_neg hx0, abs_of_nonpos hd0]
      exact ⟨by linarith only [hhi], by linarith only [hlo]⟩
  have h0_bd : ∀ x ∈ Icc (-R) R,
      (31 / 64 : ℝ) * κ₀ * x ^ 2 ≤ f x - 1 ∧ f x - 1 ≤ (33 / 64 : ℝ) * κ₀ * x ^ 2 := by
    have hg1_pos : MonotoneOn (fun t => f t - 1 - (31 / 64 : ℝ) * κ₀ * t ^ 2) (Icc 0 R) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 R)
        ((hf_diff1.continuous.sub continuous_const).sub (continuous_const.mul (continuous_pow 2))).continuousOn
        (fun t _ => (((hf_diff1 t).sub (differentiableAt_const _)).sub
          (((hasDerivAt_id t).pow 2).const_mul _).differentiableAt).differentiableWithinAt)
        fun t ht => ?_
      have hd : HasDerivAt (fun z => f z - 1 - (31 / 64 : ℝ) * κ₀ * z ^ 2)
          (deriv f t - (31 / 32 : ℝ) * κ₀ * t) t := by
        have hq : HasDerivAt (fun z : ℝ => (31 / 64 : ℝ) * κ₀ * z ^ 2) ((31 / 32 : ℝ) * κ₀ * t) t := by
          have := ((hasDerivAt_id t).pow 2).const_mul ((31 / 64 : ℝ) * κ₀)
          refine this.congr_deriv ?_
          simp only [id_eq, Nat.cast_ofNat, Nat.reduceSub, pow_one]
          ring
        exact ((hf_diff1 t).hasDerivAt.sub_const 1).fun_sub hq
      rw [hd.deriv]
      have ht_mem : t ∈ Icc (0 : ℝ) R := interior_subset ht
      linarith only [(h1_signed.1 t ht_mem).1]
    have hg1_neg : AntitoneOn (fun t => f t - 1 - (31 / 64 : ℝ) * κ₀ * t ^ 2) (Icc (-R) 0) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc (-R) 0)
        ((hf_diff1.continuous.sub continuous_const).sub (continuous_const.mul (continuous_pow 2))).continuousOn
        (fun t _ => (((hf_diff1 t).sub (differentiableAt_const _)).sub
          (((hasDerivAt_id t).pow 2).const_mul _).differentiableAt).differentiableWithinAt)
        fun t ht => ?_
      have hd : HasDerivAt (fun z => f z - 1 - (31 / 64 : ℝ) * κ₀ * z ^ 2)
          (deriv f t - (31 / 32 : ℝ) * κ₀ * t) t := by
        have hq : HasDerivAt (fun z : ℝ => (31 / 64 : ℝ) * κ₀ * z ^ 2) ((31 / 32 : ℝ) * κ₀ * t) t := by
          have := ((hasDerivAt_id t).pow 2).const_mul ((31 / 64 : ℝ) * κ₀)
          refine this.congr_deriv ?_
          simp only [id_eq, Nat.cast_ofNat, Nat.reduceSub, pow_one]
          ring
        exact ((hf_diff1 t).hasDerivAt.sub_const 1).fun_sub hq
      rw [hd.deriv]
      have ht_mem : t ∈ Icc (-R) 0 := interior_subset ht
      linarith only [(h1_signed.2 t ht_mem).2]
    have hg2_pos : MonotoneOn (fun t => (33 / 64 : ℝ) * κ₀ * t ^ 2 - (f t - 1)) (Icc 0 R) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 R)
        ((continuous_const.mul (continuous_pow 2)).sub (hf_diff1.continuous.sub continuous_const)).continuousOn
        (fun t _ => ((((hasDerivAt_id t).pow 2).const_mul _).differentiableAt.sub
          ((hf_diff1 t).sub (differentiableAt_const _))).differentiableWithinAt)
        fun t ht => ?_
      have hd : HasDerivAt (fun z => (33 / 64 : ℝ) * κ₀ * z ^ 2 - (f z - 1))
          ((33 / 32 : ℝ) * κ₀ * t - deriv f t) t := by
        have hq : HasDerivAt (fun z : ℝ => (33 / 64 : ℝ) * κ₀ * z ^ 2) ((33 / 32 : ℝ) * κ₀ * t) t := by
          have := ((hasDerivAt_id t).pow 2).const_mul ((33 / 64 : ℝ) * κ₀)
          refine this.congr_deriv ?_
          simp only [id_eq, Nat.cast_ofNat, Nat.reduceSub, pow_one]
          ring
        exact hq.fun_sub ((hf_diff1 t).hasDerivAt.sub_const 1)
      rw [hd.deriv]
      have ht_mem : t ∈ Icc (0 : ℝ) R := interior_subset ht
      linarith only [(h1_signed.1 t ht_mem).2]
    have hg2_neg : AntitoneOn (fun t => (33 / 64 : ℝ) * κ₀ * t ^ 2 - (f t - 1)) (Icc (-R) 0) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc (-R) 0)
        ((continuous_const.mul (continuous_pow 2)).sub (hf_diff1.continuous.sub continuous_const)).continuousOn
        (fun t _ => ((((hasDerivAt_id t).pow 2).const_mul _).differentiableAt.sub
          ((hf_diff1 t).sub (differentiableAt_const _))).differentiableWithinAt)
        fun t ht => ?_
      have hd : HasDerivAt (fun z => (33 / 64 : ℝ) * κ₀ * z ^ 2 - (f z - 1))
          ((33 / 32 : ℝ) * κ₀ * t - deriv f t) t := by
        have hq : HasDerivAt (fun z : ℝ => (33 / 64 : ℝ) * κ₀ * z ^ 2) ((33 / 32 : ℝ) * κ₀ * t) t := by
          have := ((hasDerivAt_id t).pow 2).const_mul ((33 / 64 : ℝ) * κ₀)
          refine this.congr_deriv ?_
          simp only [id_eq, Nat.cast_ofNat, Nat.reduceSub, pow_one]
          ring
        exact hq.fun_sub ((hf_diff1 t).hasDerivAt.sub_const 1)
      rw [hd.deriv]
      have ht_mem : t ∈ Icc (-R) 0 := interior_subset ht
      linarith only [(h1_signed.2 t ht_mem).1]
    intro x hx
    rcases le_or_gt 0 x with hx0 | hx0
    · have h0m : (0 : ℝ) ∈ Icc 0 R := ⟨le_rfl, hR.le⟩
      have hxm : x ∈ Icc 0 R := ⟨hx0, hx.2⟩
      have ha := hg1_pos h0m hxm hx0
      have hb := hg2_pos h0m hxm hx0
      simp only [hf0, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero] at ha hb
      exact ⟨by linarith only [ha], by linarith only [hb]⟩
    · have h0m : (0 : ℝ) ∈ Icc (-R) 0 := ⟨by linarith only [hR], le_rfl⟩
      have hxm : x ∈ Icc (-R) 0 := ⟨hx.1, hx0.le⟩
      have ha := hg1_neg hxm h0m hx0.le
      have hb := hg2_neg hxm h0m hx0.le
      simp only [hf0, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero] at ha hb
      exact ⟨by linarith only [ha], by linarith only [hb]⟩
  exact ⟨h2_bd, h1_bd, h0_bd⟩

private lemma hasDerivAt_iteratedDeriv_eventually
    {g : ℝ → ℝ} {x₀ : ℝ} (hg : ContDiffAt ℝ 4 g x₀) (k : ℕ) (hk : k ≤ 3) :
    ∀ᶠ w in nhds x₀, HasDerivAt (iteratedDeriv k g) (iteratedDeriv (k + 1) g w) w := by
  obtain ⟨U, hU_mem, hU_cd⟩ := hg.contDiffOn (by norm_num : (4 : WithTop ℕ∞) ≤ 4) (by norm_num)
  let V := interior U
  have hV_open : IsOpen V := isOpen_interior
  have hV_mem : V ∈ nhds x₀ := interior_mem_nhds.mpr hU_mem
  have hV_cd : ContDiffOn ℝ 4 g V := hU_cd.mono interior_subset
  have hk4 : ((k : ℕ) : WithTop ℕ∞) < 4 := by exact_mod_cast Nat.lt_succ_of_le hk
  have hDiffOn : DifferentiableOn ℝ (iteratedDerivWithin k g V) V :=
    hV_cd.differentiableOn_iteratedDerivWithin hk4 hV_open.uniqueDiffOn
  filter_upwards [hV_mem] with w hw
  have hV_nhds : V ∈ nhds w := hV_open.mem_nhds hw
  have hD_within : DifferentiableAt ℝ (iteratedDerivWithin k g V) w :=
    (hDiffOn w hw).differentiableAt hV_nhds
  have hEq : iteratedDerivWithin k g V =ᶠ[nhds w] iteratedDeriv k g :=
    Filter.eventuallyEq_of_mem hV_nhds (iteratedDerivWithin_of_isOpen hV_open)
  have hD : DifferentiableAt ℝ (iteratedDeriv k g) w := hD_within.congr_of_eventuallyEq hEq.symm
  rw [iteratedDeriv_succ]
  exact hD.hasDerivAt

private lemma inverse_comp_higher_derivs
    {X S P : ℝ → ℝ} {y : ℝ}
    (hX : ContDiffAt ℝ 4 X (S y)) (hS : ContDiffAt ℝ 4 S y)
    (hComp : ∀ᶠ z in nhds y, X (S z) = P z) :
    deriv X (S y) * deriv S y = deriv P y ∧
    deriv X (S y) * iteratedDeriv 2 S y + iteratedDeriv 2 X (S y) * deriv S y ^ 2 = iteratedDeriv 2 P y ∧
    deriv X (S y) * iteratedDeriv 3 S y +
        3 * iteratedDeriv 2 X (S y) * deriv S y * iteratedDeriv 2 S y +
        iteratedDeriv 3 X (S y) * deriv S y ^ 3 = iteratedDeriv 3 P y ∧
    deriv X (S y) * iteratedDeriv 4 S y +
        iteratedDeriv 2 X (S y) * (4 * deriv S y * iteratedDeriv 3 S y + 3 * iteratedDeriv 2 S y ^ 2) +
        6 * iteratedDeriv 3 X (S y) * deriv S y ^ 2 * iteratedDeriv 2 S y +
        iteratedDeriv 4 X (S y) * deriv S y ^ 4 = iteratedDeriv 4 P y := by
  have hS_cont : ContinuousAt S y := hS.continuousAt
  have hXd0 : ∀ᶠ w in nhds (S y), HasDerivAt X (deriv X w) w := by
    simpa only [iteratedDeriv_zero, zero_add, iteratedDeriv_one] using
      hasDerivAt_iteratedDeriv_eventually hX 0 (by norm_num)
  have hXd1 : ∀ᶠ w in nhds (S y), HasDerivAt (deriv X) (iteratedDeriv 2 X w) w := by
    simpa only [iteratedDeriv_one] using
      hasDerivAt_iteratedDeriv_eventually hX 1 (by norm_num)
  have hXd2 : ∀ᶠ w in nhds (S y), HasDerivAt (iteratedDeriv 2 X) (iteratedDeriv 3 X w) w :=
    hasDerivAt_iteratedDeriv_eventually hX 2 (by norm_num)
  have hXd3 : ∀ᶠ w in nhds (S y), HasDerivAt (iteratedDeriv 3 X) (iteratedDeriv 4 X w) w :=
    hasDerivAt_iteratedDeriv_eventually hX 3 (by norm_num)
  have hSd0 : ∀ᶠ z in nhds y, HasDerivAt S (deriv S z) z := by
    simpa only [iteratedDeriv_zero, zero_add, iteratedDeriv_one] using
      hasDerivAt_iteratedDeriv_eventually hS 0 (by norm_num)
  have hSd1 : ∀ᶠ z in nhds y, HasDerivAt (deriv S) (iteratedDeriv 2 S z) z := by
    simpa only [iteratedDeriv_one] using
      hasDerivAt_iteratedDeriv_eventually hS 1 (by norm_num)
  have hSd2 : ∀ᶠ z in nhds y, HasDerivAt (iteratedDeriv 2 S) (iteratedDeriv 3 S z) z :=
    hasDerivAt_iteratedDeriv_eventually hS 2 (by norm_num)
  have hSd3 : ∀ᶠ z in nhds y, HasDerivAt (iteratedDeriv 3 S) (iteratedDeriv 4 S z) z :=
    hasDerivAt_iteratedDeriv_eventually hS 3 (by norm_num)
  have hd_eq : ∀ᶠ z in nhds y, deriv X (S z) * deriv S z = deriv P z := by
    filter_upwards [eventually_eventually_nhds.mpr hComp, hS_cont.eventually hXd0, hSd0]
      with z hz_eq hXz hSz
    exact ((hXz.comp z hSz).congr_of_eventuallyEq (hz_eq.mono fun _ h => h.symm)).deriv.symm
  have h1 : deriv X (S y) * deriv S y = deriv P y := hd_eq.self_of_nhds
  have hd2_ev : ∀ᶠ z in nhds y,
      HasDerivAt (fun w => deriv X (S w) * deriv S w)
        (deriv X (S z) * iteratedDeriv 2 S z + iteratedDeriv 2 X (S z) * deriv S z ^ 2) z := by
    filter_upwards [hS_cont.eventually hXd1, hSd0, hSd1] with z hX1z hS0z hS1z
    refine ((hX1z.comp z hS0z).mul hS1z).congr_deriv ?_
    dsimp only [Function.comp_apply, Pi.mul_apply, Pi.pow_apply]
    ring
  have h2_eq : ∀ᶠ z in nhds y,
      deriv X (S z) * iteratedDeriv 2 S z + iteratedDeriv 2 X (S z) * deriv S z ^ 2 = iteratedDeriv 2 P z := by
    filter_upwards [hd2_ev, eventually_eventually_nhds.mpr hd_eq] with z hz1 hz_eq
    conv_rhs => rw [iteratedDeriv_succ, iteratedDeriv_one]
    exact ((hz1.congr_of_eventuallyEq (hz_eq.mono fun _ h => h.symm)).deriv).symm
  have h2 : deriv X (S y) * iteratedDeriv 2 S y + iteratedDeriv 2 X (S y) * deriv S y ^ 2 =
      iteratedDeriv 2 P y := h2_eq.self_of_nhds
  have hd3_ev : ∀ᶠ z in nhds y,
      HasDerivAt (fun w => deriv X (S w) * iteratedDeriv 2 S w + iteratedDeriv 2 X (S w) * deriv S w ^ 2)
        (deriv X (S z) * iteratedDeriv 3 S z +
          3 * iteratedDeriv 2 X (S z) * deriv S z * iteratedDeriv 2 S z +
          iteratedDeriv 3 X (S z) * deriv S z ^ 3) z := by
    filter_upwards [hS_cont.eventually hXd1, hS_cont.eventually hXd2, hSd0, hSd1, hSd2]
      with z hX1z hX2z hS0z hS1z hS2z
    have hA := (hX1z.comp z hS0z).mul hS2z
    have hB := (hX2z.comp z hS0z).mul (hS1z.pow 2)
    refine (hA.add hB).congr_deriv ?_
    simp only [Function.comp_apply, Pi.pow_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one]
    ring
  have h3_eq : ∀ᶠ z in nhds y,
      deriv X (S z) * iteratedDeriv 3 S z +
          3 * iteratedDeriv 2 X (S z) * deriv S z * iteratedDeriv 2 S z +
          iteratedDeriv 3 X (S z) * deriv S z ^ 3 = iteratedDeriv 3 P z := by
    filter_upwards [hd3_ev, eventually_eventually_nhds.mpr h2_eq] with z hz1 hz_eq
    conv_rhs => rw [iteratedDeriv_succ]
    exact ((hz1.congr_of_eventuallyEq (hz_eq.mono fun _ h => h.symm)).deriv).symm
  have h3 : deriv X (S y) * iteratedDeriv 3 S y +
      3 * iteratedDeriv 2 X (S y) * deriv S y * iteratedDeriv 2 S y +
      iteratedDeriv 3 X (S y) * deriv S y ^ 3 = iteratedDeriv 3 P y := h3_eq.self_of_nhds
  have hd4 : HasDerivAt
      (fun w => deriv X (S w) * iteratedDeriv 3 S w +
        3 * iteratedDeriv 2 X (S w) * deriv S w * iteratedDeriv 2 S w +
        iteratedDeriv 3 X (S w) * deriv S w ^ 3)
      (deriv X (S y) * iteratedDeriv 4 S y +
        iteratedDeriv 2 X (S y) * (4 * deriv S y * iteratedDeriv 3 S y + 3 * iteratedDeriv 2 S y ^ 2) +
        6 * iteratedDeriv 3 X (S y) * deriv S y ^ 2 * iteratedDeriv 2 S y +
        iteratedDeriv 4 X (S y) * deriv S y ^ 4) y := by
    have hA := ((hXd1.self_of_nhds.comp y hSd0.self_of_nhds).mul hSd3.self_of_nhds)
    have hB1 := ((hXd2.self_of_nhds.comp y hSd0.self_of_nhds).const_mul 3).mul hSd1.self_of_nhds
    have hB := hB1.mul hSd2.self_of_nhds
    have hC := (hXd3.self_of_nhds.comp y hSd0.self_of_nhds).mul (hSd1.self_of_nhds.pow 3)
    refine ((hA.add hB).add hC).congr_deriv ?_
    simp only [Function.comp_apply, Pi.mul_apply, Pi.pow_apply, Nat.cast_ofNat, Nat.reduceSub]
    ring
  have h4 : deriv X (S y) * iteratedDeriv 4 S y +
      iteratedDeriv 2 X (S y) * (4 * deriv S y * iteratedDeriv 3 S y + 3 * iteratedDeriv 2 S y ^ 2) +
      6 * iteratedDeriv 3 X (S y) * deriv S y ^ 2 * iteratedDeriv 2 S y +
      iteratedDeriv 4 X (S y) * deriv S y ^ 4 = iteratedDeriv 4 P y := by
    conv_rhs => rw [iteratedDeriv_succ]
    exact ((hd4.congr_of_eventuallyEq (h3_eq.mono fun _ h => h.symm)).deriv).symm
  exact ⟨h1, h2, h3, h4⟩

/-- Near the origin `|y| ≤ ζc / 16` (`ζc ≤ ζ₀`), `X^(3), X^(4) ≤ xStarTarget` on `[-ζc, ζc]`
forces the inverse slope `S'(y) ∈ [2/3, 3/2]` everywhere in `[-ζc / 16, ζc / 16]` and yields a
core-entry jet bound `|S^(j)(y)| ≤ N_core(ζc)` at `|y| = ζc / 16` for `1 ≤ j ≤ 4`. -/
theorem exists_signed_core_slope_and_entry :
    ∃ ζ₀ ∈ Ioc (0 : ℝ) 1,
      ∀ ζc ∈ Ioc 0 ζ₀,
        ∃ N_core ≥ (1 : ℝ),
          ∀ {Lf Rf : ℝ} {X S : ℝ → ℝ},
            Lf < 0 → 0 < Rf → ζc / 16 < min (-Lf) Rf →
            ContDiff ℝ 4 X →
            (∀ y ∈ Icc Lf Rf, ContDiffAt ℝ 4 S y) →
            X 0 = 1 → deriv X 0 = 0 → iteratedDeriv 2 X 0 = selectedCurvature →
            (∀ x ∈ Icc (-ζc) ζc, |iteratedDeriv 3 X x| ≤ xStarTarget ∧ |iteratedDeriv 4 X x| ≤ xStarTarget) →
            S 0 = 0 → deriv S 0 = 1 → (∀ y ∈ Icc Lf Rf, 0 < deriv S y) →
            (∀ y ∈ Icc Lf Rf, X (S y) = profile deltaZero two_lt_deltaZero y) →
            (∀ y ∈ Icc (-ζc / 16) (ζc / 16), 2 / 3 ≤ deriv S y ∧ deriv S y ≤ 3 / 2) ∧
            (∀ y ∈ Icc (-ζc / 16) (ζc / 16), |y| = ζc / 16 →
              ∀ j ∈ Icc 1 4, |iteratedDeriv j S y| ≤ N_core) := by
  obtain ⟨Mp, hMp_nn, hMp_bd⟩ := exists_profile_jet_bound_core
  have hCurv_pos : 0 < selectedCurvature := by
    have h := (profile_deriv_two_zero_pos_and_forcingFactor two_lt_deltaZero).1
    simpa only [selectedCurvature, iteratedDeriv_succ, iteratedDeriv_one, iteratedDeriv_zero] using h
  have hxStar_nn : 0 ≤ xStarTarget := by
    unfold xStarTarget BootstrapCoreSources.target
    linarith only [selectedReferenceJetNorm_nonneg, sq_nonneg selectedCurvature]
  let K : ℝ := max xStarTarget Mp
  have hK_nn : 0 ≤ K := le_max_of_le_left hxStar_nn
  let ζ₀ : ℝ := min (1 : ℝ) (selectedCurvature / (32 * (K + 1)))
  have hζ₀_pos : 0 < ζ₀ := lt_min one_pos (div_pos hCurv_pos (mul_pos (by norm_num) (by linarith only [hK_nn])))
  refine ⟨ζ₀, ⟨hζ₀_pos, min_le_left _ _⟩, fun ζc ⟨hζc_pos, hζc_le⟩ => ?_⟩
  have hζc_le1 : ζc ≤ 1 := hζc_le.trans (min_le_left _ _)
  have hK_ζc : K * ζc ≤ selectedCurvature / 32 := by
    have hle : ζc ≤ selectedCurvature / (32 * (K + 1)) := hζc_le.trans (min_le_right _ _)
    calc K * ζc ≤ (K + 1) * ζc := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hζc_pos.le
      _ ≤ (K + 1) * (selectedCurvature / (32 * (K + 1))) := mul_le_mul_of_nonneg_left hle (by linarith only [hK_nn])
      _ = selectedCurvature / 32 := by field_simp [(by linarith only [hK_nn] : K + 1 ≠ 0)]
  have hK_ζc16 : K * (ζc / 16) ≤ selectedCurvature / 32 :=
    (mul_le_mul_of_nonneg_left (by linarith only [hζc_pos]) hK_nn).trans hK_ζc
  let η_lo : ℝ := (31 / 32 : ℝ) * selectedCurvature * (Real.sqrt (31 / 33) * (ζc / 16))
  have hη_pos : 0 < η_lo :=
    mul_pos (mul_pos (by norm_num) hCurv_pos)
      (mul_pos (Real.sqrt_pos.mpr (by norm_num)) (div_pos hζc_pos (by norm_num)))
  let M_X2 : ℝ := (33 / 32 : ℝ) * selectedCurvature
  let M_p234 : ℝ := Mp + 1
  let B₂ : ℝ := (M_p234 + M_X2 * (3 / 2 : ℝ) ^ 2) / η_lo
  let B₃ : ℝ := (M_p234 + 3 * M_X2 * (3 / 2 : ℝ) * B₂ + K * (3 / 2 : ℝ) ^ 3) / η_lo
  let B₄ : ℝ := (M_p234 + M_X2 * (4 * (3 / 2 : ℝ) * B₃ + 3 * B₂ ^ 2) +
    6 * K * (3 / 2 : ℝ) ^ 2 * B₂ + K * (3 / 2 : ℝ) ^ 4) / η_lo
  let N_core : ℝ := max (3 / 2 : ℝ) (max B₂ (max B₃ B₄))
  refine ⟨N_core, le_trans (by norm_num) (le_max_left _ _), fun {Lf Rf X S}
      hLf hRf hCollar hX_cd hS_cd hX0 hX1 hX2 hX34 hS0 hS1 hS_pos hComp => ?_⟩
  have hProf_sand := quadratic_sandwiches_of_deriv2_bounds profile_contDiff_four
    (div_pos hζc_pos (by norm_num)) hCurv_pos hK_nn hK_ζc16
    (profile_zero deltaZero two_lt_deltaZero) (profile_deriv_zero two_lt_deltaZero)
    rfl
    (fun y hy => (hMp_bd 3 (by norm_num) y
      ⟨by linarith only [hy.1, hζc_le1], by linarith only [hy.2, hζc_le1]⟩).trans (le_max_right _ _))
  have hX_sand := quadratic_sandwiches_of_deriv2_bounds hX_cd hζc_pos hCurv_pos hK_nn hK_ζc
    hX0 hX1 hX2 (fun x hx => (hX34 x hx).1.trans (le_max_left _ _))
  have hSub_collar : Icc (-ζc / 16) (ζc / 16) ⊆ Icc Lf Rf := fun y hy => by
    have h1 := lt_min_iff.mp hCollar
    exact ⟨by linarith only [hy.1, h1.1], by linarith only [hy.2, h1.2]⟩
  have hS_mono : StrictMonoOn S (Icc Lf Rf) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc Lf Rf)
      (fun y hy => (hS_cd y hy).continuousAt.continuousWithinAt)
      (fun y hy => hS_pos y (interior_subset hy))
  have hS_in_core : ∀ y ∈ Icc (-ζc / 16) (ζc / 16), |S y| ≤ ζc := by
    intro y hy
    have h_quad_contra : ∀ z ∈ Icc (-ζc / 16) (ζc / 16), |S z| ≠ ζc := by
      intro z hz hEq
      have hz_col : z ∈ Icc Lf Rf := hSub_collar hz
      have hProf_z := hProf_sand.2.2 z ⟨by linarith only [hz.1], by linarith only [hz.2]⟩
      have hX_z := hX_sand.2.2 (S z) (abs_le.mp hEq.le)
      have hEq_val : X (S z) = profile deltaZero two_lt_deltaZero z := hComp z hz_col
      have hSq_z : (S z) ^ 2 = ζc ^ 2 := by rw [← sq_abs (S z), hEq]
      have hz_sq : z ^ 2 ≤ (ζc / 16) ^ 2 := by
        rw [← sq_abs z]
        exact pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr ⟨by linarith only [hz.1], by linarith only [hz.2]⟩) 2
      have hLo : (31 / 64 : ℝ) * selectedCurvature * ζc ^ 2 ≤
          (33 / 64 : ℝ) * selectedCurvature * (ζc / 16) ^ 2 := by
        calc (31 / 64 : ℝ) * selectedCurvature * ζc ^ 2
            = (31 / 64 : ℝ) * selectedCurvature * (S z) ^ 2 := by rw [hSq_z]
          _ ≤ X (S z) - 1 := hX_z.1
          _ = profile deltaZero two_lt_deltaZero z - 1 := by rw [hEq_val]
          _ ≤ (33 / 64 : ℝ) * selectedCurvature * z ^ 2 := hProf_z.2
          _ ≤ (33 / 64 : ℝ) * selectedCurvature * (ζc / 16) ^ 2 :=
              mul_le_mul_of_nonneg_left hz_sq (mul_nonneg (by norm_num) hCurv_pos.le)
      have hPos_c : 0 < selectedCurvature * ζc ^ 2 := mul_pos hCurv_pos (sq_pos_of_pos hζc_pos)
      have hRel : (31 / 64 : ℝ) * (selectedCurvature * ζc ^ 2) ≤
          (33 / 16384 : ℝ) * (selectedCurvature * ζc ^ 2) := by
        linarith only [hLo]
      nlinarith only [hRel, hPos_c]
    by_contra hBig
    push Not at hBig
    have hCont_S : ContinuousOn (fun z => |S z|) (Icc (-ζc / 16) (ζc / 16)) :=
      ContinuousOn.abs fun z hz => (hS_cd z (hSub_collar hz)).continuousAt.continuousWithinAt
    have h0_mem : (0 : ℝ) ∈ Icc (-ζc / 16) (ζc / 16) := ⟨by linarith only [hζc_pos], by linarith only [hζc_pos]⟩
    have hConn := isPreconnected_Icc.image (fun z => |S z|) hCont_S
    rcases le_or_gt 0 y with hy0 | hy0
    · have hIVT := (isPreconnected_Icc (a := (0 : ℝ)) (b := y)).image (fun z => |S z|)
        (hCont_S.mono (fun z hz => ⟨by linarith only [hz.1, hζc_pos], hz.2.trans hy.2⟩))
      have h0_img : (0 : ℝ) ∈ (fun z => |S z|) '' Icc 0 y := ⟨0, ⟨le_rfl, hy0⟩, by simp [hS0]⟩
      have hy_img : |S y| ∈ (fun z => |S z|) '' Icc 0 y := ⟨y, ⟨hy0, le_rfl⟩, rfl⟩
      have hIcc_img := hIVT.Icc_subset h0_img hy_img
      obtain ⟨z, hz, hz_eq⟩ := hIcc_img ⟨hζc_pos.le, hBig.le⟩
      exact h_quad_contra z ⟨by linarith only [hz.1, hζc_pos], hz.2.trans hy.2⟩ hz_eq
    · have hIVT := (isPreconnected_Icc (a := y) (b := (0 : ℝ))).image (fun z => |S z|)
        (hCont_S.mono (fun z hz => ⟨hy.1.trans hz.1, by linarith only [hz.2, hζc_pos]⟩))
      have h0_img : (0 : ℝ) ∈ (fun z => |S z|) '' Icc y 0 := ⟨0, ⟨hy0.le, le_rfl⟩, by simp [hS0]⟩
      have hy_img : |S y| ∈ (fun z => |S z|) '' Icc y 0 := ⟨y, ⟨le_rfl, hy0.le⟩, rfl⟩
      have hIcc_img := hIVT.Icc_subset h0_img hy_img
      obtain ⟨z, hz, hz_eq⟩ := hIcc_img ⟨hζc_pos.le, hBig.le⟩
      exact h_quad_contra z ⟨hy.1.trans hz.1, by linarith only [hz.2, hζc_pos]⟩ hz_eq
  have hS_ratio : ∀ y ∈ Icc (-ζc / 16) (ζc / 16),
      Real.sqrt (31 / 33) * |y| ≤ |S y| ∧ |S y| ≤ Real.sqrt (33 / 31) * |y| := by
    intro y hy
    have hy' : y ∈ Icc (-(ζc / 16)) (ζc / 16) := ⟨by linarith only [hy.1], hy.2⟩
    have hProf := hProf_sand.2.2 y hy'
    have hX := hX_sand.2.2 (S y) (abs_le.mp (hS_in_core y hy))
    have hEq := hComp y (hSub_collar hy)
    have hLo_sq : (31 / 64 : ℝ) * selectedCurvature * (S y) ^ 2 ≤ (33 / 64 : ℝ) * selectedCurvature * y ^ 2 := by
      calc (31 / 64 : ℝ) * selectedCurvature * (S y) ^ 2
          ≤ X (S y) - 1 := hX.1
        _ = profile deltaZero two_lt_deltaZero y - 1 := by rw [hEq]
        _ ≤ (33 / 64 : ℝ) * selectedCurvature * y ^ 2 := hProf.2
    have hHi_sq : (31 / 64 : ℝ) * selectedCurvature * y ^ 2 ≤ (33 / 64 : ℝ) * selectedCurvature * (S y) ^ 2 := by
      calc (31 / 64 : ℝ) * selectedCurvature * y ^ 2
          ≤ profile deltaZero two_lt_deltaZero y - 1 := hProf.1
        _ = X (S y) - 1 := by rw [hEq]
        _ ≤ (33 / 64 : ℝ) * selectedCurvature * (S y) ^ 2 := hX.2
    have hSq1 : (31 / 33 : ℝ) * y ^ 2 ≤ (S y) ^ 2 := by
      have hMul : (33 / 64 : ℝ) * selectedCurvature * ((31 / 33 : ℝ) * y ^ 2) ≤
          (33 / 64 : ℝ) * selectedCurvature * (S y) ^ 2 := by
        calc (33 / 64 : ℝ) * selectedCurvature * ((31 / 33 : ℝ) * y ^ 2)
            = (31 / 64 : ℝ) * selectedCurvature * y ^ 2 := by ring
          _ ≤ (33 / 64 : ℝ) * selectedCurvature * (S y) ^ 2 := hHi_sq
      exact le_of_mul_le_mul_left hMul (mul_pos (by norm_num) hCurv_pos)
    have hSq2 : (S y) ^ 2 ≤ (33 / 31 : ℝ) * y ^ 2 := by
      have hMul : (31 / 64 : ℝ) * selectedCurvature * (S y) ^ 2 ≤
          (31 / 64 : ℝ) * selectedCurvature * ((33 / 31 : ℝ) * y ^ 2) := by
        calc (31 / 64 : ℝ) * selectedCurvature * (S y) ^ 2
            ≤ (33 / 64 : ℝ) * selectedCurvature * y ^ 2 := hLo_sq
          _ = (31 / 64 : ℝ) * selectedCurvature * ((33 / 31 : ℝ) * y ^ 2) := by ring
      exact le_of_mul_le_mul_left hMul (mul_pos (by norm_num) hCurv_pos)
    constructor
    · calc Real.sqrt (31 / 33) * |y|
          = Real.sqrt (31 / 33) * Real.sqrt (y ^ 2) := by rw [Real.sqrt_sq_eq_abs]
        _ = Real.sqrt ((31 / 33 : ℝ) * y ^ 2) := (Real.sqrt_mul (by norm_num) _).symm
        _ ≤ Real.sqrt ((S y) ^ 2) := Real.sqrt_le_sqrt hSq1
        _ = |S y| := Real.sqrt_sq_eq_abs _
    · calc |S y| = Real.sqrt ((S y) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
        _ ≤ Real.sqrt ((33 / 31 : ℝ) * y ^ 2) := Real.sqrt_le_sqrt hSq2
        _ = Real.sqrt (33 / 31) * Real.sqrt (y ^ 2) := Real.sqrt_mul (by norm_num) _
        _ = Real.sqrt (33 / 31) * |y| := by rw [Real.sqrt_sq_eq_abs]
  have hSlope_bd : ∀ y ∈ Icc (-ζc / 16) (ζc / 16), 2 / 3 ≤ deriv S y ∧ deriv S y ≤ 3 / 2 := by
    intro y hy
    rcases eq_or_ne y 0 with rfl | hy0
    · rw [hS1]; norm_num
    · have hCol_lt := lt_min_iff.mp hCollar
      have hy_col : y ∈ Ioo Lf Rf := ⟨by linarith only [hy.1, hCol_lt.1], by linarith only [hy.2, hCol_lt.2]⟩
      have hEv_col : Icc Lf Rf ∈ nhds y := Icc_mem_nhds hy_col.1 hy_col.2
      have hComp_nhds : ∀ᶠ z in nhds y, X (S z) = profile deltaZero two_lt_deltaZero z :=
        Filter.eventually_of_mem hEv_col hComp
      have hChain := (inverse_comp_higher_derivs (hX_cd.contDiffAt.of_le le_rfl)
        (hS_cd y (hSub_collar hy)) hComp_nhds).1
      have hSy_mem : S y ∈ Icc (-ζc) ζc := abs_le.mp (hS_in_core y hy)
      have hX'_bd := hX_sand.1 (S y) hSy_mem
      have hX'_abs := hX_sand.2.1 (S y) hSy_mem
      have hP'_abs := hProf_sand.2.1 y ⟨by linarith only [hy.1], hy.2⟩
      have hS'_pos : 0 < deriv S y := hS_pos y (hSub_collar hy)
      have hS_nz : S y ≠ 0 := fun hs0 => by
        have := (hS_ratio y hy).1
        rw [hs0, abs_zero] at this
        have hP : 0 < Real.sqrt (31 / 33) * |y| :=
          mul_pos (Real.sqrt_pos.mpr (by norm_num)) (abs_pos.mpr hy0)
        linarith only [this, hP]
      have hX'_pos : 0 < |deriv X (S y)| :=
        lt_of_lt_of_le (mul_pos (mul_pos (by norm_num) hCurv_pos) (abs_pos.mpr hS_nz)) hX'_abs.1
      have hAbs_eq : |deriv X (S y)| * deriv S y = |deriv (profile deltaZero two_lt_deltaZero) y| := by
        calc |deriv X (S y)| * deriv S y
            = |deriv X (S y)| * |deriv S y| := by rw [abs_of_pos hS'_pos]
          _ = |deriv X (S y) * deriv S y| := (abs_mul _ _).symm
          _ = |deriv (profile deltaZero two_lt_deltaZero) y| := by rw [hChain]
      have hDiv_eq : deriv S y = |deriv (profile deltaZero two_lt_deltaZero) y| / |deriv X (S y)| := by
        rw [← hAbs_eq, mul_div_cancel_left₀ _ hX'_pos.ne']
      have hS'_upper : deriv S y ≤ 3 / 2 := by
        rw [hDiv_eq]
        have hDen_lo : (31 / 32 : ℝ) * selectedCurvature * (Real.sqrt (31 / 33) * |y|) ≤ |deriv X (S y)| :=
          (mul_le_mul_of_nonneg_left (hS_ratio y hy).1 (mul_nonneg (by norm_num) hCurv_pos.le)).trans hX'_abs.1
        have hDen_pos : 0 < (31 / 32 : ℝ) * selectedCurvature * (Real.sqrt (31 / 33) * |y|) :=
          mul_pos (mul_pos (by norm_num) hCurv_pos) (mul_pos (Real.sqrt_pos.mpr (by norm_num)) (abs_pos.mpr hy0))
        calc |deriv (profile deltaZero two_lt_deltaZero) y| / |deriv X (S y)|
            ≤ ((33 / 32 : ℝ) * selectedCurvature * |y|) / |deriv X (S y)| :=
              div_le_div_of_nonneg_right hP'_abs.2 hX'_pos.le
          _ ≤ ((33 / 32 : ℝ) * selectedCurvature * |y|) /
                ((31 / 32 : ℝ) * selectedCurvature * (Real.sqrt (31 / 33) * |y|)) :=
              div_le_div_of_nonneg_left
                (mul_nonneg (mul_nonneg (by norm_num) hCurv_pos.le) (abs_nonneg y)) hDen_pos hDen_lo
          _ = (33 / 31 : ℝ) / Real.sqrt (31 / 33) := by
              field_simp [hCurv_pos.ne', (abs_pos.mpr hy0).ne']
          _ ≤ 3 / 2 := by
              rw [div_le_iff₀ (Real.sqrt_pos.mpr (by norm_num))]
              have hSq : (22 / 31 : ℝ) ^ 2 ≤ 31 / 33 := by norm_num
              have hSqrt : (22 / 31 : ℝ) ≤ Real.sqrt (31 / 33) :=
                Real.le_sqrt_of_sq_le hSq
              nlinarith only [hSqrt]
      have hS'_lower : 2 / 3 ≤ deriv S y := by
        rw [hDiv_eq]
        have hDen_hi : |deriv X (S y)| ≤ (33 / 32 : ℝ) * selectedCurvature * (Real.sqrt (33 / 31) * |y|) :=
          hX'_abs.2.trans (mul_le_mul_of_nonneg_left (hS_ratio y hy).2 (mul_nonneg (by norm_num) hCurv_pos.le))
        have hDen_pos : 0 < |deriv X (S y)| := hX'_pos
        calc (2 / 3 : ℝ)
            ≤ (31 / 33 : ℝ) / Real.sqrt (33 / 31) := by
              rw [le_div_iff₀ (Real.sqrt_pos.mpr (by norm_num))]
              have hSq : (33 / 31 : ℝ) ≤ (93 / 66 : ℝ) ^ 2 := by norm_num
              have hSqrt : Real.sqrt (33 / 31) ≤ 93 / 66 := Real.sqrt_le_iff.mpr ⟨by norm_num, hSq⟩
              nlinarith only [hSqrt]
          _ = ((31 / 32 : ℝ) * selectedCurvature * |y|) /
                ((33 / 32 : ℝ) * selectedCurvature * (Real.sqrt (33 / 31) * |y|)) := by
              field_simp [hCurv_pos.ne', (abs_pos.mpr hy0).ne']
          _ ≤ ((31 / 32 : ℝ) * selectedCurvature * |y|) / |deriv X (S y)| :=
              div_le_div_of_nonneg_left
                (mul_nonneg (mul_nonneg (by norm_num) hCurv_pos.le) (abs_nonneg y)) hDen_pos hDen_hi
          _ ≤ |deriv (profile deltaZero two_lt_deltaZero) y| / |deriv X (S y)| :=
              div_le_div_of_nonneg_right hP'_abs.1 hDen_pos.le
      exact ⟨hS'_lower, hS'_upper⟩
  refine ⟨hSlope_bd, ?_⟩
  intro y hy hy_bd j hj
  have hCol_lt := lt_min_iff.mp hCollar
  have hy_col : y ∈ Ioo Lf Rf := ⟨by linarith only [hy.1, hCol_lt.1], by linarith only [hy.2, hCol_lt.2]⟩
  have hComp_nhds : ∀ᶠ z in nhds y, X (S z) = profile deltaZero two_lt_deltaZero z :=
    Filter.eventually_of_mem (Icc_mem_nhds hy_col.1 hy_col.2) hComp
  have hCh := inverse_comp_higher_derivs (hX_cd.contDiffAt.of_le le_rfl)
    (hS_cd y (hSub_collar hy)) hComp_nhds
  have hS_nz_mem : S y ∈ Icc (-ζc) ζc := abs_le.mp (hS_in_core y hy)
  have hX'_lo : η_lo ≤ |deriv X (S y)| := by
    have h1 := (hX_sand.2.1 (S y) hS_nz_mem).1
    have h2 : Real.sqrt (31 / 33) * (ζc / 16) ≤ |S y| := by
      have := (hS_ratio y hy).1
      rwa [hy_bd] at this
    exact (mul_le_mul_of_nonneg_left h2 (mul_nonneg (by norm_num) hCurv_pos.le)).trans h1
  have hS'_bd : |deriv S y| ≤ 3 / 2 := by
    rw [abs_of_pos (hS_pos y (hSub_collar hy))]
    exact (hSlope_bd y hy).2
  have hX2_bd : |iteratedDeriv 2 X (S y)| ≤ M_X2 := by
    have h := hX_sand.1 (S y) hS_nz_mem
    dsimp only [M_X2]
    exact abs_le.mpr ⟨by linarith only [h.1, hCurv_pos.le], h.2⟩
  have hX3_bd : |iteratedDeriv 3 X (S y)| ≤ K := (hX34 (S y) hS_nz_mem).1.trans (le_max_left _ _)
  have hX4_bd : |iteratedDeriv 4 X (S y)| ≤ K := (hX34 (S y) hS_nz_mem).2.trans (le_max_left _ _)
  have hy16 : y ∈ Icc (-1 / 16 : ℝ) (1 / 16) :=
    ⟨by linarith only [hy.1, hζc_le1], by linarith only [hy.2, hζc_le1]⟩
  have hP2_bd : |iteratedDeriv 2 (profile deltaZero two_lt_deltaZero) y| ≤ M_p234 :=
    (hMp_bd 2 (by norm_num) y hy16).trans (le_add_of_nonneg_right zero_le_one)
  have hP3_bd : |iteratedDeriv 3 (profile deltaZero two_lt_deltaZero) y| ≤ M_p234 :=
    (hMp_bd 3 (by norm_num) y hy16).trans (le_add_of_nonneg_right zero_le_one)
  have hP4_bd : |iteratedDeriv 4 (profile deltaZero two_lt_deltaZero) y| ≤ M_p234 :=
    (hMp_bd 4 (by norm_num) y hy16).trans (le_add_of_nonneg_right zero_le_one)
  have hB2_bd : |iteratedDeriv 2 S y| ≤ B₂ := by
    have hEq : deriv X (S y) * iteratedDeriv 2 S y =
        iteratedDeriv 2 (profile deltaZero two_lt_deltaZero) y - iteratedDeriv 2 X (S y) * deriv S y ^ 2 := by
      linarith only [hCh.2.1]
    have hNum : |deriv X (S y) * iteratedDeriv 2 S y| ≤ M_p234 + M_X2 * (3 / 2 : ℝ) ^ 2 := by
      rw [hEq]
      refine (abs_sub _ _).trans (add_le_add hP2_bd ?_)
      rw [abs_mul, abs_pow]
      exact mul_le_mul hX2_bd (pow_le_pow_left₀ (abs_nonneg _) hS'_bd 2) (sq_nonneg _) (by positivity)
    rw [abs_mul] at hNum
    calc |iteratedDeriv 2 S y|
        = (|deriv X (S y)| * |iteratedDeriv 2 S y|) / |deriv X (S y)| := by
            rw [mul_div_cancel_left₀ _ (lt_of_lt_of_le hη_pos hX'_lo).ne']
      _ ≤ (M_p234 + M_X2 * (3 / 2 : ℝ) ^ 2) / η_lo :=
          div_le_div₀ (by positivity) hNum hη_pos hX'_lo
  have hB3_bd : |iteratedDeriv 3 S y| ≤ B₃ := by
    have hEq : deriv X (S y) * iteratedDeriv 3 S y =
        iteratedDeriv 3 (profile deltaZero two_lt_deltaZero) y -
          3 * iteratedDeriv 2 X (S y) * deriv S y * iteratedDeriv 2 S y -
          iteratedDeriv 3 X (S y) * deriv S y ^ 3 := by
      linarith only [hCh.2.2.1]
    have hNum : |deriv X (S y) * iteratedDeriv 3 S y| ≤
        M_p234 + 3 * M_X2 * (3 / 2 : ℝ) * B₂ + K * (3 / 2 : ℝ) ^ 3 := by
      rw [hEq]
      refine (abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add hP3_bd ?_)) ?_)
      · rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
        exact mul_le_mul
          (mul_le_mul (mul_le_mul_of_nonneg_left hX2_bd (by norm_num)) hS'_bd (abs_nonneg _) (by positivity))
          hB2_bd (abs_nonneg _) (by positivity)
      · rw [abs_mul, abs_pow]
        exact mul_le_mul hX3_bd (pow_le_pow_left₀ (abs_nonneg _) hS'_bd 3) (pow_nonneg (abs_nonneg _) 3) hK_nn
    rw [abs_mul] at hNum
    calc |iteratedDeriv 3 S y|
        = (|deriv X (S y)| * |iteratedDeriv 3 S y|) / |deriv X (S y)| := by
            rw [mul_div_cancel_left₀ _ (lt_of_lt_of_le hη_pos hX'_lo).ne']
      _ ≤ (M_p234 + 3 * M_X2 * (3 / 2 : ℝ) * B₂ + K * (3 / 2 : ℝ) ^ 3) / η_lo :=
          div_le_div₀ (by positivity) hNum hη_pos hX'_lo
  have hB4_bd : |iteratedDeriv 4 S y| ≤ B₄ := by
    have hEq : deriv X (S y) * iteratedDeriv 4 S y =
        iteratedDeriv 4 (profile deltaZero two_lt_deltaZero) y -
          iteratedDeriv 2 X (S y) * (4 * deriv S y * iteratedDeriv 3 S y + 3 * iteratedDeriv 2 S y ^ 2) -
          6 * iteratedDeriv 3 X (S y) * deriv S y ^ 2 * iteratedDeriv 2 S y -
          iteratedDeriv 4 X (S y) * deriv S y ^ 4 := by
      linarith only [hCh.2.2.2]
    have hNum : |deriv X (S y) * iteratedDeriv 4 S y| ≤
        M_p234 + M_X2 * (4 * (3 / 2 : ℝ) * B₃ + 3 * B₂ ^ 2) +
          6 * K * (3 / 2 : ℝ) ^ 2 * B₂ + K * (3 / 2 : ℝ) ^ 4 := by
      rw [hEq]
      refine (abs_sub _ _).trans (add_le_add
        ((abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add hP4_bd ?_)) ?_)) ?_)
      · rw [abs_mul]
        refine mul_le_mul hX2_bd ?_ (abs_nonneg _) (by positivity)
        refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
          exact mul_le_mul (mul_le_mul_of_nonneg_left hS'_bd (by norm_num)) hB3_bd (abs_nonneg _) (by norm_num)
        · rw [abs_mul, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hB2_bd 2) (by norm_num)
      · rw [abs_mul, abs_mul, abs_mul, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 6)]
        exact mul_le_mul
          (mul_le_mul (mul_le_mul_of_nonneg_left hX3_bd (by norm_num))
            (pow_le_pow_left₀ (abs_nonneg _) hS'_bd 2) (pow_nonneg (abs_nonneg _) 2) (by positivity))
          hB2_bd (abs_nonneg _) (by positivity)
      · rw [abs_mul, abs_pow]
        exact mul_le_mul hX4_bd (pow_le_pow_left₀ (abs_nonneg _) hS'_bd 4) (pow_nonneg (abs_nonneg _) 4) hK_nn
    rw [abs_mul] at hNum
    calc |iteratedDeriv 4 S y|
        = (|deriv X (S y)| * |iteratedDeriv 4 S y|) / |deriv X (S y)| := by
            rw [mul_div_cancel_left₀ _ (lt_of_lt_of_le hη_pos hX'_lo).ne']
      _ ≤ (M_p234 + M_X2 * (4 * (3 / 2 : ℝ) * B₃ + 3 * B₂ ^ 2) +
            6 * K * (3 / 2 : ℝ) ^ 2 * B₂ + K * (3 / 2 : ℝ) ^ 4) / η_lo :=
          div_le_div₀ (by positivity) hNum hη_pos hX'_lo
  rcases hj with ⟨hj1, hj4⟩
  interval_cases j
  · simpa only [iteratedDeriv_one] using hS'_bd.trans (le_max_left _ _)
  · exact hB2_bd.trans ((le_max_left _ _).trans (le_max_right _ _))
  · exact hB3_bd.trans ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  · exact hB4_bd.trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))

end CoreSlopeAndEntry

section InitialAndClock

private lemma hasDerivWithinAt_inverseMinimumClock_full
    {T : WithTop ℝ} {m : ℝ → ℝ} {tb : ℝ}
    (htb : tb ∈ lifespan T) (hm : ContinuousOn m (lifespan T))
    (hPos : ∀ t ∈ lifespan T, 0 < m t) :
    ∀ u ∈ Icc (0 : ℝ) (logarithmicTime m tb),
      HasDerivWithinAt (inverseMinimumClock T m) (6 * m (inverseMinimumClock T m u))
        (Icc 0 (logarithmicTime m tb)) u := by
  let σ := logarithmicTime m
  let τ := inverseMinimumClock T m
  have hClock := inverseMinimumClock_deriv_on_prefix htb hm hPos
  have hK : Icc (0 : ℝ) tb ⊆ lifespan T := fun _ hv => ⟨hv.1, (WithTop.coe_le_coe.mpr hv.2).trans_lt htb.2⟩
  rcases eq_or_lt_of_le htb.1 with htb0 | htb_pos
  · intro u hu
    have hσ0 : logarithmicTime m tb = 0 := by
      dsimp only [logarithmicTime]
      rw [← htb0, intervalIntegral.integral_same]
    have hu0 : u = 0 := by
      rw [hσ0] at hu
      exact le_antisymm hu.2 hu.1
    subst hu0
    have hτ0 : τ 0 = 0 := hClock.2.2.2.2.2.2.2.1
    change HasDerivWithinAt τ (6 * m (τ 0)) (Icc 0 (logarithmicTime m tb)) 0
    rw [hσ0, hτ0, hasDerivWithinAt_iff_tendsto_slope]
    have hEmp : Icc (0 : ℝ) 0 \ {0} = ∅ := by ext x; simp
    rw [hEmp, nhdsWithin_empty]
    exact tendsto_bot
  · have hClockDer : ∀ t ∈ Icc (0 : ℝ) tb, HasDerivWithinAt σ ((6 * m t)⁻¹) (Icc 0 tb) t := by
      intro t ht
      have hCont : ContinuousOn (fun v => (6 * m v)⁻¹) (Icc 0 tb) :=
        ContinuousOn.inv₀ (continuousOn_const.mul (hm.mono hK)) fun v hv =>
          (mul_pos (by norm_num) (hPos v (hK hv))).ne'
      have hInt : IntervalIntegrable (fun v => (6 * m v)⁻¹) volume 0 t :=
        (hCont.mono (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1
      have : Fact (t ∈ Icc (0 : ℝ) tb) := ⟨ht⟩
      have hMeas : StronglyMeasurableAtFilter (fun v => (6 * m v)⁻¹) (𝓝[Icc 0 tb] t) volume :=
        ⟨Icc 0 tb, self_mem_nhdsWithin, hCont.aestronglyMeasurable measurableSet_Icc⟩
      exact intervalIntegral.integral_hasDerivWithinAt_right hInt hMeas (hCont.continuousWithinAt ht)
    intro u hu
    have hτu : τ u ∈ Icc 0 tb := hClock.2.2.2.2.1 hu
    have hσ_der := hClockDer (τ u) hτu
    have hm_pos : 0 < 6 * m (τ u) := mul_pos (by norm_num) (hPos (τ u) (hK hτu))
    have hSlope_σ : Tendsto (slope σ (τ u)) (𝓝[Icc 0 tb \ {τ u}] (τ u)) (𝓝 ((6 * m (τ u))⁻¹)) :=
      hasDerivWithinAt_iff_tendsto_slope.mp hσ_der
    have hτ_cont : ContinuousWithinAt τ (Icc 0 (σ tb)) u := hClock.2.2.1 u hu
    have hMaps_ne : Tendsto τ (𝓝[Icc 0 (σ tb) \ {u}] u) (𝓝[Icc 0 tb \ {τ u}] (τ u)) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨(hτ_cont.mono Set.sdiff_subset), ?_⟩
      filter_upwards [self_mem_nhdsWithin] with v ⟨hv_mem, hv_ne⟩
      refine ⟨hClock.2.2.2.2.1 hv_mem, fun hEq => hv_ne ?_⟩
      have h1 : σ (τ v) = v := hClock.2.2.2.2.2.2.1 v hv_mem
      have h2 : σ (τ u) = u := hClock.2.2.2.2.2.2.1 u hu
      exact mem_singleton_iff.mpr (by rw [← h1, ← h2, hEq])
    have hInv_tend : Tendsto (fun v => (slope σ (τ u) (τ v))⁻¹)
        (𝓝[Icc 0 (σ tb) \ {u}] u) (𝓝 (6 * m (τ u))) := by
      have h1 := (hSlope_σ.comp hMaps_ne).inv₀ (inv_ne_zero hm_pos.ne')
      simpa only [Function.comp_def, inv_inv] using h1
    refine hasDerivWithinAt_iff_tendsto_slope.mpr (hInv_tend.congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with v ⟨hv_mem, _hv_ne⟩
    have h1 : σ (τ v) = v := hClock.2.2.2.2.2.2.1 v hv_mem
    have h2 : σ (τ u) = u := hClock.2.2.2.2.2.2.1 u hu
    rw [slope_def_field, slope_def_field, h1, h2, inv_div]

private lemma initial_signed_neck_identities
    {L₁ L ε s c κ b d Bd CF cLambda CLambda bEnd BEnd ηp stage dStar S_per a b' r : ℝ}
    [Fact (0 < L)]
    {f : AppF.PositiveInitialNeckClass L s c κ (-(L / 2)) (-b) (-d) d b (L / 2)}
    {e : ℝ ≃o ℝ}
    (hs : 23 / 2 < s) (_hc : 0 < c)
    (hInitB : AppF.Prop01.InitialBounds (L₁ := L₁) (AppF.modelScalarParameters weight S04.Prop02Selected.weight_spec.2.1)
      f e ε Bd CF cLambda CLambda bEnd BEnd ηp stage dStar)
    {T : WithTop ℝ} {h : ℝ → AddCircle L → ℝ} {u' : ℝ → DropFormation.Velocity L}
    {π : ℝ → DropFormation.Pressure L} {A_red Z : ℝ → ℝ → ℝ}
    (hRed : S02.Prop01.VolumeLabelReduction 1 1 (lifespan T) 0 h u' π A_red Z)
    (hEv0 : h 0 = f.val.val.continuousProfile)
    {origin tb : ℝ} (htb : 0 ≤ tb) (htb_life : tb ∈ lifespan T)
    (hS_per : S_per = volumePeriod h 0) (hS_pos : 0 < S_per)
    (hb_gap : b' - a < S_per / 4) (hr : 0 < r) (hrS : r < S_per / 8)
    {center : ℝ → ℝ}
    (hInitNeck : Prop01Bootstrap.IsInitialSublevelNeck (labelHeight h Z 0) c
      origin S_per a b')
    (hm_eq : ∀ t ∈ Icc 0 tb, minimumHeight h Z center t = labelHeight h Z t (center t))
    (hH_jets : AppF.JointSpatialJets 10 (fun t : Icc (0 : ℝ) tb => labelHeight h Z t))
    (hPos : ∀ t ∈ Icc 0 tb, ∀ x : ℝ, 0 < labelHeight h Z t x)
    (hMin : ∀ t ∈ Icc 0 tb, ∀ x : ℝ, labelHeight h Z t (center t) ≤ labelHeight h Z t x)
    (hReg : RegularNeck (Icc 0 tb) (labelHeight h Z) center a b')
    (hReg_col : RegularNeck (Icc 0 tb) (labelHeight h Z) center (a - r) (b' + r)) :
    let H := labelHeight h Z
    let m := minimumHeight h Z center
    let ℓ := curvatureLength deltaZero two_lt_deltaZero H center m
    let L₀ := heightCoordinate deltaZero (c / f.val.minHeight)
    signedLeft deltaZero H center m a 0 = -L₀ ∧
    signedRight deltaZero H center m b' 0 = L₀ ∧
    ∀ y ∈ Icc (-L₀) L₀,
      normalizedNeckInverse deltaZero H center m ℓ (a - r) (b' + r) 0 y = e.symm y := by
  intro H m ℓ L₀
  have h0_Icc : (0 : ℝ) ∈ Icc 0 tb := ⟨le_rfl, htb⟩
  have h0_T : (0 : ℝ) ∈ lifespan T := ⟨le_rfl, (WithTop.coe_le_coe.mpr htb).trans_lt htb_life.2⟩
  have hMin_m : ∀ t ∈ Icc 0 tb, m t = H t (center t) := hm_eq
  have hCol := collar_neck_identities htb hS_pos hb_gap hr hrS hH_jets hPos hMin hMin_m hReg hReg_col
  have hInitNeck_vol : Prop01Bootstrap.IsInitialSublevelNeck (labelHeight h Z 0) c
      origin (volumePeriod h 0) a b' := hS_per ▸ hInitNeck
  have hAlign := initial_neck_alignment_uncond f hs hRed hEv0 h0_T hInitNeck_vol
    (hReg.interior 0 h0_Icc) (hReg.uniqueMinimum 0 h0_Icc)
  obtain ⟨shift, _hLabel_eq, ha_shift, hb_shift, hc_shift, hm0_eq, hℓ0_eq, hNorm_eq, hL_res, hR_res⟩ :=
    hAlign.2
  have hm0_pos : 0 < m 0 := by dsimp only [m]; rw [hm_eq 0 h0_Icc]; exact hPos 0 h0_Icc (center 0)
  have hℓ0_pos : 0 < ℓ 0 := (hCol.2.2.2.1 0 h0_Icc).2
  have hL_eq : (a - center 0) / ℓ 0 = f.rescaledLeft deltaZero two_lt_deltaZero := by
    simpa [m, ℓ, hm_eq 0 h0_Icc] using hL_res
  have hR_eq : (b' - center 0) / ℓ 0 = f.rescaledRight deltaZero two_lt_deltaZero := by
    simpa [m, ℓ, hm_eq 0 h0_Icc] using hR_res
  have hm0_min : m 0 = f.val.minHeight := by dsimp only [m]; rw [hm_eq 0 h0_Icc]; exact hm0_eq
  have hFwd_eq : ∀ x ∈ Icc (f.rescaledLeft deltaZero two_lt_deltaZero)
      (f.rescaledRight deltaZero two_lt_deltaZero),
      signedForward deltaZero H center m 0 (center 0 + ℓ 0 * x) = e x := by
    intro x hx
    have hH_val : H 0 (center 0 + ℓ 0 * x) / m 0 =
        f.normalizedHeight deltaZero two_lt_deltaZero x := by
      dsimp only [m]
      rw [hm_eq 0 h0_Icc]
      simpa only [m, ℓ, hm_eq 0 h0_Icc] using hNorm_eq x
    have hLt_iff : center 0 + ℓ 0 * x < center 0 ↔ x < 0 := by
      constructor
      · intro hlt; nlinarith only [hlt, hℓ0_pos]
      · intro hlt; nlinarith only [hlt, hℓ0_pos]
    dsimp only [signedForward, AppF.Lemma06ChartLimit.signedChart]
    rw [hH_val, hInitB.signed_geometry.forward_eq hx]
    dsimp only [AppF.Lemma06ChartLimit.signedChart]
    by_cases hx0 : x < 0 <;> simp [hLt_iff, hx0]
  have ha_eq : center 0 + ℓ 0 * f.rescaledLeft deltaZero two_lt_deltaZero = a := by
    rw [← hL_eq]; field_simp [hℓ0_pos.ne']; ring
  have hb_eq : center 0 + ℓ 0 * f.rescaledRight deltaZero two_lt_deltaZero = b' := by
    rw [← hR_eq]; field_simp [hℓ0_pos.ne']; ring
  have hLeft_eq : signedLeft deltaZero H center m a 0 = -L₀ := by
    dsimp only [signedLeft]
    rw [← ha_eq, hFwd_eq _ (Set.left_mem_Icc.mpr
      ((hInitB.signed_geometry.left_neg).trans hInitB.signed_geometry.right_pos).le),
      hInitB.signed_geometry.left_signed]
  have hRight_eq : signedRight deltaZero H center m b' 0 = L₀ := by
    dsimp only [signedRight]
    rw [← hb_eq, hFwd_eq _ (Set.right_mem_Icc.mpr
      ((hInitB.signed_geometry.left_neg).trans hInitB.signed_geometry.right_pos).le),
      hInitB.signed_geometry.right_signed]
  refine ⟨hLeft_eq, hRight_eq, fun y hy => ?_⟩
  have hS_eq : normalizedNeckInverse deltaZero H center m ℓ (a - r) (b' + r) 0 y =
      normalizedNeckInverse deltaZero H center m ℓ a b' 0 y := by
    dsimp only [normalizedNeckInverse]
    have hRaw := (hCol.2.2.2.2.2.2.2.2.2.1 0 h0_Icc y (by rw [hLeft_eq, hRight_eq]; exact hy)).2.2.2.1
    rw [hRaw]
  rw [hS_eq]
  let x := e.symm y
  have hx_mem : x ∈ Icc (f.rescaledLeft deltaZero two_lt_deltaZero)
      (f.rescaledRight deltaZero two_lt_deltaZero) := by
    rw [← hInitB.signed_geometry.inverse_image]
    exact ⟨y, hy, rfl⟩
  let s := center 0 + ℓ 0 * x
  have hs_mem : s ∈ Icc a b' := by
    have h1 := hx_mem.1; have h2 := hx_mem.2
    rw [← ha_eq, ← hb_eq]
    exact ⟨by nlinarith only [h1, hℓ0_pos], by nlinarith only [h2, hℓ0_pos]⟩
  have hFwd_s : signedForward deltaZero H center m 0 s = y := by
    rw [hFwd_eq x hx_mem]
    exact e.apply_symm_apply y
  have hMono : StrictMonoOn (signedForward deltaZero H center m 0) (Icc a b') := by
    have hCol_ab := hCol.2.2.2.2.2.2.2.1
    have hMono_ext := hCol_ab.strictMono 0 h0_Icc
    exact hMono_ext.mono (Icc_subset_Icc (by linarith only [hr]) (by linarith only [hr]))
  have hRaw_s : rawNeckInverse deltaZero H center m a b' 0 y = s := by
    rw [← hFwd_s]
    exact hMono.injOn.leftInvOn_invFunOn hs_mem
  dsimp only [normalizedNeckInverse]
  rw [hRaw_s]
  dsimp only [s]
  field_simp [hℓ0_pos.ne']
  ring

end InitialAndClock

section MainBridge

private lemma forcingFactor_contDiff_four :
    ContDiff ℝ 4 (forcingFactor deltaZero two_lt_deltaZero) := by
  have hProf : ContDiff ℝ 4 (profile deltaZero two_lt_deltaZero) := profile_contDiff_four
  have hPos : ∀ y : ℝ, 0 < profile deltaZero two_lt_deltaZero y + (2 * deltaZero - 1) := by
    intro y
    have h1 := one_le_profile deltaZero two_lt_deltaZero y
    have h2 := two_lt_deltaZero
    linarith only [h1, h2]
  exact contDiff_iff_contDiffAt.mpr fun y =>
    (contDiffAt_const (c := deltaZero)).mul
      (((hProf.contDiffAt (x := y)).add contDiffAt_const).rpow contDiffAt_const (hPos y).ne')

private lemma hasDerivWithinAt_fixedLabelFlow_within
    {δ p m R : ℝ} (hδ : 2 < δ) (hm : 0 < m)
    {I : Set ℝ} {L : ℝ → ℝ} {t : ℝ}
    (hU : UniqueDiffWithinAt ℝ I t)
    (hLt_ne : L t ≠ 0) (hL_diff : DifferentiableWithinAt ℝ L I t)
    (hComp : HasDerivWithinAt (fun v => profile δ hδ (L v))
      ((qOfDelta δ + p - 1) * profile δ hδ (L t) + 1 - (qOfDelta δ + p) / profile δ hδ (L t) +
        R / (m * profile δ hδ (L t))) I t) :
    HasDerivWithinAt L
      (responseRate δ * L t + p * L t * (1 + responseModulation δ hδ (L t)) +
        R / (m * profile δ hδ (L t) * deriv (profile δ hδ) (L t))) I t := by
  have hP_inf : ContDiff ℝ (⊤ : ℕ∞) (profile δ hδ) :=
    contDiff_iff_contDiffAt.mpr fun x => (analyticAt_profile δ hδ x).contDiffAt
  have hP_cd2 : ContDiff ℝ 2 (profile δ hδ) := hP_inf.of_le (by simp)
  have hP_der : HasDerivAt (profile δ hδ) (deriv (profile δ hδ) (L t)) (L t) :=
    (hP_cd2.differentiable (by norm_num) (L t)).hasDerivAt
  have hChain : HasDerivWithinAt (fun v => profile δ hδ (L v))
      (deriv (profile δ hδ) (L t) * derivWithin L I t) I t :=
    hP_der.comp_hasDerivWithinAt t hL_diff.hasDerivWithinAt
  have hEq_der : deriv (profile δ hδ) (L t) * derivWithin L I t =
      (qOfDelta δ + p - 1) * profile δ hδ (L t) + 1 - (qOfDelta δ + p) / profile δ hδ (L t) +
        R / (m * profile δ hδ (L t)) :=
    (hChain.derivWithin hU).symm.trans (hComp.derivWithin hU)
  let l' := derivWithin L I t
  let L_lin : ℝ → ℝ := fun v => L t + (v - t) * l'
  have hL_lin_t : L_lin t = L t := by dsimp only [L_lin]; ring
  have hL_lin_der : HasDerivAt L_lin l' t := by
    have h1 : HasDerivAt (fun v => (v - t) * l') l' t :=
      (((hasDerivAt_id t).sub_const t).mul_const l').congr_deriv (by simp)
    exact ((hasDerivAt_const t (L t)).add h1).congr_deriv (by simp)
  have hComp_lin : HasDerivAt (fun v => profile δ hδ (L_lin v))
      ((qOfDelta δ + p - 1) * profile δ hδ (L_lin t) + 1 - (qOfDelta δ + p) / profile δ hδ (L_lin t) +
        R / (m * profile δ hδ (L_lin t))) t := by
    rw [hL_lin_t, ← hEq_der]
    have hP_der' : HasDerivAt (profile δ hδ) (deriv (profile δ hδ) (L t)) (L_lin t) := by
      rwa [hL_lin_t]
    exact hP_der'.comp t hL_lin_der
  have hOut := hasDerivAt_fixedLabelFlow hδ hm (L := L_lin) (by rwa [hL_lin_t])
    hL_lin_der.differentiableAt hComp_lin
  have hl'_eq : l' = responseRate δ * L t + p * L t * (1 + responseModulation δ hδ (L t)) +
      R / (m * profile δ hδ (L t) * deriv (profile δ hδ) (L t)) := by
    have := hL_lin_der.unique hOut
    rwa [hL_lin_t] at this
  simpa only [← hl'_eq] using hL_diff.hasDerivWithinAt

private lemma continuousOn_jointSpatialJet_pullback
    {n : ℕ} {tb : ℝ} {E : ℝ → ℝ → ℝ}
    (hE : ContinuousSpatialJetsOn n (fun t : Icc (0 : ℝ) tb => E t) univ)
    {D_u : Set ℝ} {τ g : ℝ → ℝ}
    (hτ : ContinuousOn τ D_u) (hMaps : MapsTo τ D_u (Icc 0 tb))
    (hg : ContinuousOn g D_u) {k : ℕ} (hk : k ≤ n) :
    ContinuousOn (fun u => iteratedDeriv k (E (τ u)) (g u)) D_u := by
  have hJk : Continuous (fun p : (Icc (0 : ℝ) tb) × ℝ => iteratedDeriv k (E p.1.1) p.2) :=
    continuousOn_univ.mp (hE.2 k hk)
  have hτ_sub : Continuous (fun u : D_u => (⟨τ u.1, hMaps u.2⟩ : Icc (0 : ℝ) tb)) :=
    (continuousOn_iff_continuous_domRestrict.mp hτ).subtype_mk _
  have hg_sub : Continuous (fun u : D_u => g u.1) :=
    continuousOn_iff_continuous_domRestrict.mp hg
  exact continuousOn_iff_continuous_domRestrict.mpr (hJk.comp (hτ_sub.prodMk hg_sub))

private lemma local_signed_forcing_continuous
    {tb S_per a b' r c ε CF : ℝ} {T : WithTop ℝ}
    {L₁ : ℝ} (_hL₁ : 0 < L₁) (_hε : 0 < ε)
    {h : ℝ → AddCircle (L₁ / ε) → ℝ} {u' : ℝ → DropFormation.Velocity (L₁ / ε)}
    {π : ℝ → DropFormation.Pressure (L₁ / ε)} {Z : ℝ → ℝ → ℝ}
    (htb : 0 ≤ tb) (hS_pos : 0 < S_per) (hb_gap : b' - a < S_per / 4) (hr : 0 < r) (hrS : r < S_per / 8)
    (htb_life : tb ∈ lifespan T)
    (center : ℝ → ℝ)
    (hmC_life : ContinuousOn (minimumHeight h Z center) (lifespan T))
    (hmPos_life : ∀ t ∈ lifespan T, 0 < minimumHeight h Z center t)
    (hm_eq : ∀ t ∈ Icc 0 tb, minimumHeight h Z center t = labelHeight h Z t (center t))
    (hH_jets : AppF.JointSpatialJets 10 (fun t : Icc (0 : ℝ) tb => labelHeight h Z t))
    (hE_jets : AppF.JointSpatialJets 8 (fun t : Icc (0 : ℝ) tb => labelError 1 1 h u' π Z t))
    (hPos : ∀ t ∈ Icc 0 tb, ∀ s : ℝ, 0 < labelHeight h Z t s)
    (hMin : ∀ t ∈ Icc 0 tb, ∀ s : ℝ, labelHeight h Z t (center t) ≤ labelHeight h Z t s)
    (hReg : RegularNeck (Icc 0 tb) (labelHeight h Z) center a b')
    (hReg_col : RegularNeck (Icc 0 tb) (labelHeight h Z) center (a - r) (b' + r))
    {a_ent u₀ s₀ cut : ℝ} (ha_nn : 0 ≤ a_ent) (_hau : a_ent < u₀)
    (hu₀_le : u₀ ≤ logarithmicTime (minimumHeight h Z center) tb)
    (hcut : 0 < cut) (hs₀ : s₀ ∈ Icc a b')
    (hΛ_bd : ∀ u ∈ Icc a_ent u₀,
      cut ≤ |signedForward deltaZero (labelHeight h Z) center (minimumHeight h Z center)
        (inverseMinimumClock T (minimumHeight h Z center) u) s₀|) :
    let phys := physicalChart T h u' π Z center S_per a b' r c ε CF
    let clamp : ℝ → ℝ := fun u => max a_ent (min u₀ u)
    let W_seg : ℝ → ℝ → ℝ := fun u z => chartSignedForcing phys (clamp u) z
    let L_seg : ℝ → ℝ → ℝ := fun u s =>
      signedForward deltaZero (labelHeight h Z) center (minimumHeight h Z center)
        (inverseMinimumClock T (minimumHeight h Z center) (clamp u)) s
    (∀ u ∈ Icc a_ent u₀, ContDiffAt ℝ 4 (W_seg u) (L_seg u s₀)) ∧
    (∀ j ≤ 4, ContinuousOn (fun u => iteratedDeriv j (W_seg u) (L_seg u s₀)) (Icc a_ent u₀)) := by
  intro phys clamp W_seg L_seg
  let H := labelHeight h Z
  let E := labelError 1 1 h u' π Z
  let m := minimumHeight h Z center
  let ℓ := curvatureLength deltaZero two_lt_deltaZero H center m
  let τ := inverseMinimumClock T m
  have hClock := inverseMinimumClock_deriv_on_prefix htb_life hmC_life hmPos_life
  have hCol := collar_neck_identities htb hS_pos hb_gap hr hrS hH_jets hPos hMin hm_eq hReg hReg_col
  have hJets_col := hCol.2.2.2.2.2.2.2.1
  let Lf := signedLeft deltaZero H center m a
  let Rf := signedRight deltaZero H center m b'
  let Lf' := signedLeft deltaZero H center m (a - r)
  let Rf' := signedRight deltaZero H center m (b' + r)
  let S_norm := normalizedNeckInverse deltaZero H center m ℓ (a - r) (b' + r)
  have hIcc_sub : Icc a_ent u₀ ⊆ Icc 0 (logarithmicTime m tb) := fun u hu =>
    ⟨ha_nn.trans hu.1, hu.2.trans hu₀_le⟩
  have hMaps_τ : MapsTo τ (Icc a_ent u₀) (Icc 0 tb) := fun u hu => hClock.2.2.2.2.1 (hIcc_sub hu)
  have hτ_cont : ContinuousOn τ (Icc a_ent u₀) := hClock.2.2.1.mono hIcc_sub
  have hS_inv_eq : ∀ u ∈ Icc a_ent u₀, ∀ z, phys.S u z = S_norm (τ u) z := fun _ _ _ => rfl
  have hCoord_eq : ∀ u ∈ Icc a_ent u₀, ∀ z,
      phys.coordinate u z = center (τ u) + ℓ (τ u) * S_norm (τ u) z := fun _ _ _ => rfl
  have hL_in_interior : ∀ u ∈ Icc a_ent u₀,
      L_seg u s₀ ∈ Ioo (Lf' (τ u)) (Rf' (τ u)) ∧ L_seg u s₀ ≠ 0 := by
    intro u hu
    have hcl : clamp u = u := by dsimp only [clamp]; rw [min_eq_right hu.2, max_eq_right hu.1]
    have ht : τ u ∈ Icc 0 tb := hMaps_τ hu
    have hL_eq : L_seg u s₀ = signedForward deltaZero H center m (τ u) s₀ := by
      dsimp only [L_seg]; rw [hcl]
    have hCol_t := hCol.2.2.2.2.2.2.2.2.1 (τ u) ht
    have hReg_int := hReg.interior (τ u) ht
    have hLo : Lf (τ u) ≤ L_seg u s₀ := by
      rw [hL_eq]
      rcases eq_or_lt_of_le hs₀.1 with h_eq | h_lt
      · rw [← h_eq]; rfl
      · exact (hJets_col.strictMono (τ u) ht
          ⟨by linarith only [hReg_int.1, hReg_int.2, hr], by linarith only [hReg_int.1, hReg_int.2, hr]⟩
          ⟨by linarith only [hs₀.1, hr], by linarith only [hs₀.2, hr]⟩ h_lt).le
    have hHi : L_seg u s₀ ≤ Rf (τ u) := by
      rw [hL_eq]
      rcases eq_or_lt_of_le hs₀.2 with h_eq | h_lt
      · rw [h_eq]; rfl
      · exact (hJets_col.strictMono (τ u) ht
          ⟨by linarith only [hs₀.1, hr], by linarith only [hs₀.2, hr]⟩
          ⟨by linarith only [hReg_int.1, hReg_int.2, hr], by linarith only [hReg_int.1, hReg_int.2, hr]⟩ h_lt).le
    have hNz : L_seg u s₀ ≠ 0 := by
      intro h0
      have := hΛ_bd u hu
      rw [← hL_eq, h0, abs_zero] at this
      linarith only [hcut, this]
    exact ⟨⟨lt_of_lt_of_le hCol_t.1 hLo, lt_of_le_of_lt hHi hCol_t.2.2.2⟩, hNz⟩
  have hE_joint : ContinuousSpatialJetsOn 4
      (fun t : Icc (0 : ℝ) tb => E t) univ := by
    have h8 : ContinuousSpatialJetsOn 8 (fun t : Icc (0 : ℝ) tb => E t) univ :=
      ContinuousSpatialJetsOn.of_joint hE_jets
    exact h8.of_le (by norm_num)
  let G_inner : ℝ → ℝ → ℝ := fun t z => center t + ℓ t * S_norm t z
  let F_outer : ℝ → ℝ → ℝ := fun t x => (E t x - E t (center t)) / m t
  let Q_fun : ℝ → ℝ → ℝ := fun t z =>
    (forcingFactor deltaZero two_lt_deltaZero z / z) * F_outer t (G_inner t z)
  have hW_ev : ∀ u ∈ Icc a_ent u₀, ∀ᶠ z in nhds (L_seg u s₀), W_seg u z = Q_fun (τ u) z := by
    intro u hu
    have hcl : clamp u = u := by dsimp only [clamp]; rw [min_eq_right hu.2, max_eq_right hu.1]
    obtain ⟨hInt, hNz⟩ := hL_in_interior u hu
    have hU : Ioo (Lf' (τ u)) (Rf' (τ u)) \ {0} ∈ nhds (L_seg u s₀) :=
      (isOpen_Ioo.sdiff isClosed_singleton).mem_nhds ⟨hInt, hNz⟩
    filter_upwards [hU] with z hz
    have ht : τ u ∈ Icc 0 tb := hMaps_τ hu
    have hS0 : S_norm (τ u) 0 = 0 := by
      have hRaw0 : rawNeckInverse deltaZero H center m (a - r) (b' + r) (τ u) 0 = center (τ u) := by
        have hFwd0 : signedForward deltaZero H center m (τ u) (center (τ u)) = 0 := by
          dsimp only [signedForward, H]
          rw [← hm_eq (τ u) ht, div_self (hCol.2.2.2.1 (τ u) ht).1.ne',
            AppF.Lemma06ChartLimit.signedChart_at_minimum]
        rw [← hFwd0]
        exact hJets_col.rawLeftInverse (τ u) ht
          ⟨by linarith only [(hCol.2.2.2.2.2.2.1.centerInterior (τ u) ht).1],
           by linarith only [(hCol.2.2.2.2.2.2.1.centerInterior (τ u) ht).2]⟩
      dsimp only [S_norm, normalizedNeckInverse]
      rw [hRaw0, sub_self, zero_div]
    have hW_eq : W_seg u z = chartSignedForcing phys u z := by dsimp only [W_seg]; rw [hcl]
    rw [hW_eq]
    dsimp only [chartSignedForcing, signedForcing, chartForcingInput, Q_fun, F_outer, G_inner,
      phys, physicalChart]
    rw [dslope_of_ne _ hz.2, slope_def_field, sub_zero]
    change forcingFactor deltaZero two_lt_deltaZero z *
        ((E (τ u) (center (τ u) + ℓ (τ u) * S_norm (τ u) z) / m (τ u) -
          E (τ u) (center (τ u) + ℓ (τ u) * S_norm (τ u) 0) / m (τ u)) / z) =
      forcingFactor deltaZero two_lt_deltaZero z / z *
        ((E (τ u) (center (τ u) + ℓ (τ u) * S_norm (τ u) z) - E (τ u) (center (τ u))) / m (τ u))
    rw [hS0, mul_zero, add_zero]
    ring
  have hQ_cd : ∀ u ∈ Icc a_ent u₀, ContDiffAt ℝ 4 (Q_fun (τ u)) (L_seg u s₀) := by
    intro u hu
    have ht : τ u ∈ Icc 0 tb := hMaps_τ hu
    obtain ⟨hInt, hNz⟩ := hL_in_interior u hu
    have hF1 : ContDiffAt ℝ 4 (fun z => forcingFactor deltaZero two_lt_deltaZero z / z) (L_seg u s₀) :=
      forcingFactor_contDiff_four.contDiffAt.div contDiffAt_id hNz
    have hS_cd : ContDiffAt ℝ 4 (S_norm (τ u)) (L_seg u s₀) :=
      (hJets_col.rawContDiff (τ u) ht |>.sub contDiffOn_const |>.div_const _).contDiffAt
        (Icc_mem_nhds hInt.1 hInt.2)
    have hG_cd : ContDiffAt ℝ 4 (G_inner (τ u)) (L_seg u s₀) :=
      contDiffAt_const.add (contDiffAt_const.mul hS_cd)
    have hE_at : ContDiffAt ℝ 4 (E (τ u)) (G_inner (τ u) (L_seg u s₀)) :=
      hE_joint.1 ⟨⟨τ u, ht⟩, G_inner (τ u) (L_seg u s₀)⟩ (mem_univ _)
    have hF2 : ContDiffAt ℝ 4 (F_outer (τ u)) (G_inner (τ u) (L_seg u s₀)) :=
      (hE_at.sub contDiffAt_const).div_const _
    exact hF1.mul (hF2.comp (L_seg u s₀) hG_cd)
  refine ⟨fun u hu => (hQ_cd u hu).congr_of_eventuallyEq (hW_ev u hu), fun j hj => ?_⟩
  have hEq_deriv : ∀ u ∈ Icc a_ent u₀,
      iteratedDeriv j (W_seg u) (L_seg u s₀) = iteratedDeriv j (Q_fun (τ u)) (L_seg u s₀) :=
    fun u hu => Filter.EventuallyEq.iteratedDeriv_eq j (hW_ev u hu)
  refine ContinuousOn.congr ?_ (fun u hu => hEq_deriv u hu)
  have hL_cont : ContinuousOn (fun u => L_seg u s₀) (Icc a_ent u₀) := by
    intro u₁ hu₁
    have ht₁ : τ u₁ ∈ Icc 0 tb := hMaps_τ hu₁
    have hcl₁ : clamp u₁ = u₁ := by dsimp only [clamp]; rw [min_eq_right hu₁.2, max_eq_right hu₁.1]
    have hc_tend : Tendsto (fun u => center (τ u)) (𝓝[Icc a_ent u₀] u₁) (𝓝 (center (τ u₁))) :=
      (hCol.1.continuousWithinAt ht₁).comp (hτ_cont u₁ hu₁) hMaps_τ
    have hH_sub : Continuous (fun p : (Icc (0 : ℝ) tb) × ℝ => H p.1.1 p.2) :=
      continuousOn_univ.mp (ContinuousSpatialJetsOn.of_joint hH_jets).continuousOn
    have hτ_sub : Continuous (fun u : Icc a_ent u₀ => (⟨τ u.1, hMaps_τ u.2⟩ : Icc (0 : ℝ) tb)) :=
      ((continuousOn_iff_continuous_domRestrict.mp hτ_cont).subtype_mk _)
    have hHs_cont : ContinuousOn (fun u => H (τ u) s₀) (Icc a_ent u₀) := by
      refine continuousOn_iff_continuous_domRestrict.mpr ?_
      change Continuous (fun u : Icc a_ent u₀ => H (τ u.1) s₀)
      exact hH_sub.comp (hτ_sub.prodMk continuous_const)
    have hm_cont : ContinuousOn (fun u => m (τ u)) (Icc a_ent u₀) :=
      hCol.2.1.comp hτ_cont hMaps_τ
    have hx_tend : Tendsto (fun u => H (τ u) s₀ / m (τ u)) (𝓝[Icc a_ent u₀] u₁)
        (𝓝 (H (τ u₁) s₀ / m (τ u₁))) :=
      (hHs_cont.div hm_cont fun u hu => (hCol.2.2.2.1 _ (hMaps_τ hu)).1.ne') u₁ hu₁
    have hCenter_eq : s₀ = center (τ u₁) → H (τ u₁) s₀ / m (τ u₁) = 1 := fun hEq => by
      dsimp only [H, m]
      rw [hEq, ← hm_eq (τ u₁) ht₁, div_self (hCol.2.2.2.1 _ ht₁).1.ne']
    have hNonneg : ∀ᶠ u in 𝓝[Icc a_ent u₀] u₁, 1 ≤ H (τ u) s₀ / m (τ u) := by
      filter_upwards [self_mem_nhdsWithin] with u hu
      have ht : τ u ∈ Icc 0 tb := hMaps_τ hu
      exact (one_le_div (hCol.2.2.2.1 _ ht).1).mpr (by rw [hm_eq _ ht]; exact hMin _ ht s₀)
    have hT := AppF.Lemma06ChartLimit.tendsto_signedChart two_lt_deltaZero hc_tend hx_tend
      hCenter_eq hNonneg
    change Tendsto (fun u => L_seg u s₀) (𝓝[Icc a_ent u₀] u₁)
      (𝓝 (signedForward deltaZero H center m (τ (clamp u₁)) s₀))
    rw [hcl₁]
    refine hT.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with u hu
    have hcl : clamp u = u := by dsimp only [clamp]; rw [min_eq_right hu.2, max_eq_right hu.1]
    change AppF.Lemma06ChartLimit.signedChart deltaZero (center (τ u)) (H (τ u) s₀ / m (τ u)) s₀ =
      signedForward deltaZero H center m (τ (clamp u)) s₀
    rw [hcl]
    rfl
  let f₁ : ℝ → ℝ := fun z => forcingFactor deltaZero two_lt_deltaZero z / z
  let f₂ : ℝ → ℝ → ℝ := fun t z => F_outer t (G_inner t z)
  have hf₁_cont : ∀ i ≤ 4, ContinuousOn (fun u => iteratedDeriv i f₁ (L_seg u s₀)) (Icc a_ent u₀) := by
    intro i hi
    have hf₁_on : ContDiffOn ℝ 4 f₁ {z : ℝ | z ≠ 0} :=
      forcingFactor_contDiff_four.contDiffOn.div contDiffOn_id fun _ hz => hz
    have hOpen : IsOpen ({z : ℝ | z ≠ 0}) := isOpen_ne
    have hW_cont : ContinuousOn (iteratedDerivWithin i f₁ {z : ℝ | z ≠ 0}) {z : ℝ | z ≠ 0} :=
      hf₁_on.continuousOn_iteratedDerivWithin (by exact_mod_cast hi) hOpen.uniqueDiffOn
    have hI_cont : ContinuousOn (iteratedDeriv i f₁) {z : ℝ | z ≠ 0} :=
      hW_cont.congr fun z hz => (iteratedDerivWithin_of_isOpen hOpen hz).symm
    exact hI_cont.comp hL_cont fun u hu => (hL_in_interior u hu).2
  have hS_cont : ∀ p ≤ 4, ContinuousOn (fun u => iteratedDeriv p (S_norm (τ u)) (L_seg u s₀))
      (Icc a_ent u₀) := by
    intro p hp
    have hMaps_graph : MapsTo (fun u => (τ u, L_seg u s₀)) (Icc a_ent u₀)
        (BootstrapContinuationChart.chartGraph (Icc 0 tb) Lf' Rf') := fun u hu =>
      ⟨hMaps_τ hu, Ioo_subset_Icc_self (hL_in_interior u hu).1⟩
    have hJet_cont : ContinuousOn (fun u => signedInverseJet deltaZero H center m ℓ (a - r) (b' + r) p
        (τ u, L_seg u s₀)) (Icc a_ent u₀) :=
      (hJets_col.normalizedJetsContinuous p hp).comp (hτ_cont.prodMk hL_cont) hMaps_graph
    refine hJet_cont.congr fun u hu => ?_
    have ht : τ u ∈ Icc 0 tb := hMaps_τ hu
    have hInt := (hL_in_interior u hu).1
    have hS_cd : ContDiffAt ℝ 4 (S_norm (τ u)) (L_seg u s₀) :=
      (hJets_col.rawContDiff (τ u) ht |>.sub contDiffOn_const |>.div_const _).contDiffAt
        (Icc_mem_nhds hInt.1 hInt.2)
    have hUd : UniqueDiffOn ℝ (Icc (Lf' (τ u)) (Rf' (τ u))) :=
      uniqueDiffOn_Icc (hInt.1.trans hInt.2)
    exact (iteratedDerivWithin_eq_iteratedDeriv hUd
      (hS_cd.of_le (by exact_mod_cast hp)) (Ioo_subset_Icc_self hInt)).symm
  have hG_cont : ∀ p ≤ 4, ContinuousOn (fun u => iteratedDeriv p (G_inner (τ u)) (L_seg u s₀))
      (Icc a_ent u₀) := by
    intro p hp
    rcases Nat.eq_zero_or_pos p with rfl | hp_pos
    · have h0 := ((hCol.1.comp hτ_cont hMaps_τ).add
        ((hCol.2.2.1.comp hτ_cont hMaps_τ).mul (hS_cont 0 (by norm_num))))
      refine h0.congr fun u _ => ?_
      change center (τ u) + ℓ (τ u) * iteratedDeriv 0 (S_norm (τ u)) (L_seg u s₀) =
        iteratedDeriv 0 (G_inner (τ u)) (L_seg u s₀)
      simp only [iteratedDeriv_zero, G_inner]
    · have hp_cont : ContinuousOn (fun u => ℓ (τ u) * iteratedDeriv p (S_norm (τ u)) (L_seg u s₀))
          (Icc a_ent u₀) :=
        (hCol.2.2.1.comp hτ_cont hMaps_τ).mul (hS_cont p hp)
      refine hp_cont.congr fun u hu => ?_
      have ht : τ u ∈ Icc 0 tb := hMaps_τ hu
      have hInt := (hL_in_interior u hu).1
      have hS_cd : ContDiffAt ℝ p (S_norm (τ u)) (L_seg u s₀) :=
        ((hJets_col.rawContDiff (τ u) ht |>.sub contDiffOn_const |>.div_const _).contDiffAt
          (Icc_mem_nhds hInt.1 hInt.2)).of_le (by exact_mod_cast hp)
      rw [show G_inner (τ u) = fun z => center (τ u) + ℓ (τ u) * S_norm (τ u) z from rfl,
        iteratedDeriv_const_add hp_pos, iteratedDeriv_const_mul (ℓ (τ u)) hS_cd]
  have hG0_cont : ContinuousOn (fun u => G_inner (τ u) (L_seg u s₀)) (Icc a_ent u₀) := by
    simpa only [iteratedDeriv_zero] using hG_cont 0 (by norm_num)
  have hF_cont : ∀ r ≤ 4, ContinuousOn
      (fun u => iteratedDeriv r (F_outer (τ u)) (G_inner (τ u) (L_seg u s₀))) (Icc a_ent u₀) := by
    intro r hr_le
    have hE_sub : ∀ k ≤ 4, ContinuousOn
        (fun u => iteratedDeriv k (E (τ u)) (G_inner (τ u) (L_seg u s₀))) (Icc a_ent u₀) := fun k hk =>
      continuousOn_jointSpatialJet_pullback hE_joint hτ_cont hMaps_τ hG0_cont hk
    rcases Nat.eq_zero_or_pos r with rfl | hr_pos
    · have hEc_sub : ContinuousOn (fun u => E (τ u) (center (τ u))) (Icc a_ent u₀) := by
        refine (continuousOn_jointSpatialJet_pullback hE_joint hτ_cont hMaps_τ
          (hCol.1.comp hτ_cont hMaps_τ) (k := 0) (by norm_num)).congr fun u _ => ?_
        simp only [iteratedDeriv_zero]
        rfl
      have hm_cont : ContinuousOn (fun u => m (τ u)) (Icc a_ent u₀) := hCol.2.1.comp hτ_cont hMaps_τ
      have h0 := ((hE_sub 0 (by norm_num)).sub hEc_sub).div hm_cont fun u hu =>
        (hCol.2.2.2.1 _ (hMaps_τ hu)).1.ne'
      refine h0.congr fun u _ => ?_
      change iteratedDeriv 0 (F_outer (τ u)) (G_inner (τ u) (L_seg u s₀)) =
        (iteratedDeriv 0 (E (τ u)) (G_inner (τ u) (L_seg u s₀)) - E (τ u) (center (τ u))) / m (τ u)
      simp only [iteratedDeriv_zero, F_outer]
    · have hm_inv : ContinuousOn (fun u => (m (τ u))⁻¹) (Icc a_ent u₀) :=
        (hCol.2.1.comp hτ_cont hMaps_τ).inv₀ fun u hu => (hCol.2.2.2.1 _ (hMaps_τ hu)).1.ne'
      have h_res := hm_inv.mul (hE_sub r hr_le)
      refine h_res.congr fun u hu => ?_
      change iteratedDeriv r (F_outer (τ u)) (G_inner (τ u) (L_seg u s₀)) =
        (m (τ u))⁻¹ * iteratedDeriv r (E (τ u)) (G_inner (τ u) (L_seg u s₀))
      have ht : τ u ∈ Icc 0 tb := hMaps_τ hu
      have hE_at : ContDiffAt ℝ r (E (τ u)) (G_inner (τ u) (L_seg u s₀)) :=
        (hE_joint.1 ⟨⟨τ u, ht⟩, G_inner (τ u) (L_seg u s₀)⟩ (mem_univ _)).of_le
          (by exact_mod_cast hr_le)
      have hF_fun : F_outer (τ u) = fun x => (m (τ u))⁻¹ * E (τ u) x - E (τ u) (center (τ u)) / m (τ u) := by
        ext x; dsimp only [F_outer]; ring
      rw [hF_fun, iteratedDeriv_fun_sub (contDiffAt_const.mul hE_at) contDiffAt_const,
        iteratedDeriv_const_mul (m (τ u))⁻¹ hE_at]
      have hC0 : iteratedDeriv r (fun _ : ℝ => E (τ u) (center (τ u)) / m (τ u))
          (G_inner (τ u) (L_seg u s₀)) = 0 := by
        obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr_pos.ne'
        have hConst0 : ∀ (n : ℕ) (z : ℝ),
            iteratedDeriv (n + 1) (fun _ : ℝ => E (τ u) (center (τ u)) / m (τ u)) z = 0 := by
          intro n z
          induction n generalizing z with
          | zero => simp [iteratedDeriv_one]
          | succ n ih =>
            rw [iteratedDeriv_succ]
            have hFun : iteratedDeriv (n + 1) (fun _ : ℝ => E (τ u) (center (τ u)) / m (τ u)) = 0 := by
              ext w; exact ih w
            rw [hFun]
            simp
        exact hConst0 k _
      rw [hC0, sub_zero]
  have hf₂_cont : ∀ k ≤ 4, ContinuousOn (fun u => iteratedDeriv k (f₂ (τ u)) (L_seg u s₀))
      (Icc a_ent u₀) := by
    intro k hk
    have hSum : ContinuousOn (fun u => ∑ c : OrderedFinpartition k,
        iteratedDeriv c.length (F_outer (τ u)) (G_inner (τ u) (L_seg u s₀)) *
          ∏ idx : Fin c.length, iteratedDeriv (c.partSize idx) (G_inner (τ u)) (L_seg u s₀))
        (Icc a_ent u₀) := by
      refine continuousOn_finsetSum Finset.univ fun c _ => ?_
      refine (hF_cont c.length (c.length_le.trans hk)).mul ?_
      exact continuousOn_finsetProd Finset.univ fun idx _ =>
        hG_cont (c.partSize idx) ((c.partSize_le idx).trans hk)
    refine hSum.congr fun u hu => ?_
    have ht : τ u ∈ Icc 0 tb := hMaps_τ hu
    have hInt := (hL_in_interior u hu).1
    have hS_cd : ContDiffAt ℝ 4 (S_norm (τ u)) (L_seg u s₀) :=
      (hJets_col.rawContDiff (τ u) ht |>.sub contDiffOn_const |>.div_const _).contDiffAt
        (Icc_mem_nhds hInt.1 hInt.2)
    have hG_cd : ContDiffAt ℝ 4 (G_inner (τ u)) (L_seg u s₀) :=
      contDiffAt_const.add (contDiffAt_const.mul hS_cd)
    have hE_at : ContDiffAt ℝ 4 (E (τ u)) (G_inner (τ u) (L_seg u s₀)) :=
      hE_joint.1 ⟨⟨τ u, ht⟩, G_inner (τ u) (L_seg u s₀)⟩ (mem_univ _)
    have hF2 : ContDiffAt ℝ 4 (F_outer (τ u)) (G_inner (τ u) (L_seg u s₀)) :=
      (hE_at.sub contDiffAt_const).div_const _
    exact iteratedDeriv_comp_eq_sum_orderedFinpartition hF2 hG_cd (by exact_mod_cast hk)
  have hQ_sum : ContinuousOn (fun u => ∑ i ∈ Finset.range (j + 1),
      ((j.choose i : ℝ) * iteratedDeriv i f₁ (L_seg u s₀)) *
        iteratedDeriv (j - i) (f₂ (τ u)) (L_seg u s₀)) (Icc a_ent u₀) := by
    refine continuousOn_finsetSum (Finset.range (j + 1)) fun i hi => ?_
    have hi_le : i ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    exact (continuousOn_const.mul (hf₁_cont i (hi_le.trans hj))).mul
      (hf₂_cont (j - i) ((Nat.sub_le j i).trans hj))
  refine hQ_sum.congr fun u hu => ?_
  have ht : τ u ∈ Icc 0 tb := hMaps_τ hu
  have hInt := (hL_in_interior u hu).1
  have hNz := (hL_in_interior u hu).2
  have hF1 : ContDiffAt ℝ j f₁ (L_seg u s₀) :=
    (forcingFactor_contDiff_four.contDiffAt.div contDiffAt_id hNz).of_le (by exact_mod_cast hj)
  have hS_cd : ContDiffAt ℝ 4 (S_norm (τ u)) (L_seg u s₀) :=
    (hJets_col.rawContDiff (τ u) ht |>.sub contDiffOn_const |>.div_const _).contDiffAt
      (Icc_mem_nhds hInt.1 hInt.2)
  have hG_cd : ContDiffAt ℝ 4 (G_inner (τ u)) (L_seg u s₀) :=
    contDiffAt_const.add (contDiffAt_const.mul hS_cd)
  have hE_at : ContDiffAt ℝ 4 (E (τ u)) (G_inner (τ u) (L_seg u s₀)) :=
    hE_joint.1 ⟨⟨τ u, ht⟩, G_inner (τ u) (L_seg u s₀)⟩ (mem_univ _)
  have hF2 : ContDiffAt ℝ j (f₂ (τ u)) (L_seg u s₀) :=
    ((hE_at.sub contDiffAt_const).div_const _ |>.comp (L_seg u s₀) hG_cd).of_le (by exact_mod_cast hj)
  exact iteratedDeriv_fun_mul hF1 hF2

private lemma continuousSpatialJetsOn_add {T : Type*} [TopologicalSpace T]
    {n : ℕ} {F G : T → ℝ → ℝ} {D : Set (T × ℝ)}
    (hF : ContinuousSpatialJetsOn n F D) (hG : ContinuousSpatialJetsOn n G D) :
    ContinuousSpatialJetsOn n (fun t x => F t x + G t x) D := by
  refine ⟨fun p hp => (hF.1 p hp).add (hG.1 p hp), fun j hj => ?_⟩
  refine ((hF.2 j hj).add (hG.2 j hj)).congr fun p hp => ?_
  have hle : (j : ℕ∞ω) ≤ n := by exact_mod_cast hj
  change iteratedDeriv j (F p.1 + G p.1) p.2 =
    iteratedDeriv j (F p.1) p.2 + iteratedDeriv j (G p.1) p.2
  exact iteratedDeriv_fun_add ((hF.1 p hp).of_le hle) ((hG.1 p hp).of_le hle)

private lemma continuousSpatialJetsOn_timeScalar {T : Type*} [TopologicalSpace T]
    {n : ℕ} {a : T → ℝ} {D : Set (T × ℝ)}
    (ha : ContinuousOn a (Prod.fst '' D)) :
    ContinuousSpatialJetsOn n (fun t (_ : ℝ) => a t) D := by
  refine ⟨fun _ _ => contDiffAt_const, fun j _ => ?_⟩
  rcases Nat.eq_zero_or_pos j with rfl | hj_pos
  · refine (ha.comp continuousOn_fst (fun _ hp => mem_image_of_mem _ hp)).congr fun _ _ => ?_
    simp only [iteratedDeriv_zero]
    rfl
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj_pos.ne'
    refine (continuousOn_const (c := (0 : ℝ))).congr fun p _ => ?_
    change iteratedDeriv (k + 1) (fun _ => a p.1) p.2 = 0
    have hConst0 : ∀ (n : ℕ) (z : ℝ), iteratedDeriv (n + 1) (fun _ : ℝ => a p.1) z = 0 := by
      intro n z
      induction n generalizing z with
      | zero => simp [iteratedDeriv_one]
      | succ n ih =>
        rw [iteratedDeriv_succ]
        have hFun : iteratedDeriv (n + 1) (fun _ : ℝ => a p.1) = 0 := by ext w; exact ih w
        rw [hFun]
        simp
    exact hConst0 k p.2

private lemma continuousSpatialJetsOn_timePullback {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    {n : ℕ} {F : A → ℝ → ℝ} {g : B → A} {K_a K_b : Set ℝ}
    (hF : ContinuousSpatialJetsOn n F (univ ×ˢ K_a))
    (hg : Continuous g) (hSub : K_b ⊆ K_a) :
    ContinuousSpatialJetsOn n (fun b => F (g b)) (univ ×ˢ K_b) := by
  refine ⟨fun p hp => hF.1 (g p.1, p.2) ⟨mem_univ _, hSub hp.2⟩, fun j hj => ?_⟩
  have hMap : MapsTo (fun p : B × ℝ => (g p.1, p.2)) (univ ×ˢ K_b) (univ ×ˢ K_a) :=
    fun p hp => ⟨mem_univ _, hSub hp.2⟩
  exact (hF.2 j hj).comp ((hg.comp continuous_fst).prodMk continuous_snd).continuousOn hMap

private lemma continuousOn_signedForward_clock
    {tb : ℝ} {H : ℝ → ℝ → ℝ} {center m : ℝ → ℝ}
    (hH_jets : AppF.JointSpatialJets 10 (fun t : Icc (0 : ℝ) tb => H t))
    (hCenterC : ContinuousOn center (Icc 0 tb))
    (hmC : ContinuousOn m (Icc 0 tb))
    (hmPos : ∀ t ∈ Icc 0 tb, 0 < m t)
    (hm_eq : ∀ t ∈ Icc 0 tb, m t = H t (center t))
    (hMin : ∀ t ∈ Icc 0 tb, ∀ s : ℝ, H t (center t) ≤ H t s)
    {D_u : Set ℝ} {τ : ℝ → ℝ}
    (hτ_cont : ContinuousOn τ D_u) (hMaps_τ : MapsTo τ D_u (Icc 0 tb))
    (s₀ : ℝ) :
    ContinuousOn (fun u => signedForward deltaZero H center m (τ u) s₀) D_u := by
  intro u₁ hu₁
  have ht₁ : τ u₁ ∈ Icc 0 tb := hMaps_τ hu₁
  have hc_tend : Tendsto (fun u => center (τ u)) (𝓝[D_u] u₁) (𝓝 (center (τ u₁))) :=
    (hCenterC.continuousWithinAt ht₁).comp (hτ_cont u₁ hu₁) hMaps_τ
  have hH_sub : Continuous (fun p : (Icc (0 : ℝ) tb) × ℝ => H p.1.1 p.2) :=
    (ContinuousSpatialJetsOn.of_joint hH_jets).continuousOn.comp_continuous continuous_id (fun _ => mem_univ _)
  have hτ_sub : Continuous (fun u : D_u => (⟨τ u.1, hMaps_τ u.2⟩ : Icc (0 : ℝ) tb)) :=
    ((continuousOn_iff_continuous_domRestrict.mp hτ_cont).subtype_mk _)
  have hHs_cont : ContinuousOn (fun u => H (τ u) s₀) D_u := by
    refine continuousOn_iff_continuous_domRestrict.mpr ?_
    change Continuous (fun u : D_u => H (τ u.1) s₀)
    exact hH_sub.comp (hτ_sub.prodMk continuous_const)
  have hm_u : ContinuousOn (fun u => m (τ u)) D_u := hmC.comp hτ_cont hMaps_τ
  have hx_tend : Tendsto (fun u => H (τ u) s₀ / m (τ u)) (𝓝[D_u] u₁)
      (𝓝 (H (τ u₁) s₀ / m (τ u₁))) :=
    (hHs_cont.div hm_u fun u hu => (hmPos _ (hMaps_τ hu)).ne') u₁ hu₁
  have hCenter_eq : s₀ = center (τ u₁) → H (τ u₁) s₀ / m (τ u₁) = 1 := fun hEq => by
    rw [hEq, ← hm_eq (τ u₁) ht₁, div_self (hmPos _ ht₁).ne']
  have hNonneg : ∀ᶠ u in 𝓝[D_u] u₁, 1 ≤ H (τ u) s₀ / m (τ u) := by
    filter_upwards [self_mem_nhdsWithin] with u hu
    have ht : τ u ∈ Icc 0 tb := hMaps_τ hu
    exact (one_le_div (hmPos _ ht)).mpr (by rw [hm_eq _ ht]; exact hMin _ ht s₀)
  exact AppF.Lemma06ChartLimit.tendsto_signedChart two_lt_deltaZero hc_tend hx_tend hCenter_eq hNonneg

private lemma iteratedDeriv_affine_eval (f : ℝ → ℝ) (c l : ℝ) :
    ∀ (n : ℕ) (x : ℝ), iteratedDeriv n (fun ξ => f (c + l * ξ)) x = l ^ n * iteratedDeriv n f (c + l * x)
  | 0, x => by simp
  | n + 1, x => by
    simp only [iteratedDeriv_succ]
    have hFun : iteratedDeriv n (fun ξ => f (c + l * ξ)) = fun y => l ^ n * iteratedDeriv n f (c + l * y) := by
      ext y; exact iteratedDeriv_affine_eval f c l n y
    rw [hFun, deriv_const_mul_field]
    let g : ℝ → ℝ := fun z => iteratedDeriv n f (c + z)
    change l ^ n * deriv (fun y => g (l * y)) x = l ^ (n + 1) * deriv (iteratedDeriv n f) (c + l * x)
    rw [deriv_comp_mul_left (f := g)]
    change l ^ n * (l • deriv (fun z => iteratedDeriv n f (c + z)) (l * x)) = _
    rw [deriv_comp_const_add]
    simp only [smul_eq_mul, pow_succ]
    ring

private lemma signed_forcing_envelope_at_slice
    {Ce Cσ cLambda ε m_u l_u c_t s₀ Λ : ℝ} {H E : ℝ → ℝ}
    (hcLam : 0 < cLambda) (hCσ : 0 ≤ Cσ) (hCe : 0 ≤ Ce) (hε : 0 ≤ ε)
    (hm : 0 < m_u) (hl : 0 < l_u)
    (hScale_lo : Real.exp (-1) * cLambda * ε ≤ m_u ^ deltaZero / l_u)
    (hH_pos : ∀ s : ℝ, 0 < H s)
    (hEnv : ForcingEnvelope Ce Cσ ε H E)
    (hs₀_eq : c_t + l_u * Λ = s₀)
    {F : ℝ} (hF : 1 ≤ F) (hHs₀ : H s₀ = m_u * F)
    (_hv_le : (m_u ^ (3 : ℕ) / l_u) * F ^ (3 - deltaZero) ≤ 1) :
    let ε_u := m_u ^ (3 : ℕ) / l_u
    let v := ε_u * F ^ (3 - deltaZero)
    let C_ord := Ce * max 1 (Cσ * (Real.exp 1 / cLambda)) ^ (9 / 2 : ℝ)
    ∀ j ≤ 4,
      |iteratedDeriv j (fun ξ => E (c_t + l_u * ξ) / H (c_t + l_u * ξ)) Λ| ≤
        C_ord * v ^ min 2 (4 + 1 / 2 - (j : ℝ)) * F ^ (-((j : ℝ) * deltaZero)) := by
  intro ε_u v C_ord j hj
  let q_err : ℝ → ℝ := fun s => E s / H s
  have hF_pos : 0 < F := zero_lt_one.trans_le hF
  have hεu_pos : 0 < ε_u := div_pos (pow_pos hm 3) hl
  have hv_pos : 0 < v := mul_pos hεu_pos (Real.rpow_pos_of_pos hF_pos _)
  have hAffine : iteratedDeriv j (fun ξ => q_err (c_t + l_u * ξ)) Λ = l_u ^ j * iteratedDeriv j q_err s₀ := by
    simpa only [hs₀_eq] using iteratedDeriv_affine_eval q_err c_t l_u j Λ
  change |iteratedDeriv j (fun ξ => q_err (c_t + l_u * ξ)) Λ| ≤ _
  rw [hAffine, abs_mul, abs_of_nonneg (pow_nonneg hl.le j)]
  have hEnv_j := hEnv s₀ j ⟨Nat.zero_le j, hj⟩
  have hOp_eq : |labelOperator j H q_err s₀| = (H s₀) ^ (3 * j) * |iteratedDeriv j q_err s₀| := by
    dsimp only [labelOperator]
    rw [abs_mul, abs_of_nonneg (pow_nonneg (hH_pos s₀).le _)]
  have hOp_le : (H s₀) ^ (3 * j) * |iteratedDeriv j q_err s₀| ≤
      Ce * localScale Cσ ε (H s₀) ^ min (2 + (j : ℝ)) kappa :=
    hOp_eq ▸ (le_trans (le_add_of_nonneg_right (abs_nonneg _)) hEnv_j)
  have hmF_pos : 0 < m_u * F := mul_pos hm hF_pos
  have hH_pow_pos : 0 < (H s₀) ^ (3 * j) := pow_pos (hH_pos s₀) _
  have hQ_le : |iteratedDeriv j q_err s₀| ≤
      (m_u * F) ^ (-((3 : ℝ) * (j : ℝ))) *
        (Ce * localScale Cσ ε (H s₀) ^ min (2 + (j : ℝ)) kappa) := by
    have h1 := (le_div_iff₀' hH_pow_pos).mpr hOp_le
    refine h1.trans_eq ?_
    rw [hHs₀, div_eq_mul_inv, mul_comm, Real.rpow_neg hmF_pos.le]
    congr 1
    rw [← Real.rpow_natCast]
    norm_cast
  have hLoc_le : localScale Cσ ε (H s₀) ≤ (Cσ * (Real.exp 1 / cLambda)) * v := by
    dsimp only [localScale, AppF.Lemma03.envelope]
    have hω_nn : 0 ≤ AppF.Lemma04Statement.omega := by
      unfold AppF.Lemma04Statement.omega
      linarith only [deltaZero_bounds.2]
    have hMin_le : min 1 (H s₀) ^ AppF.Lemma04Statement.omega ≤ (m_u * F) ^ (3 - deltaZero) := by
      rw [← hHs₀]
      exact Real.rpow_le_rpow (le_min zero_le_one (hH_pos s₀).le) (min_le_right _ _) hω_nn
    have hε_le : ε ≤ (Real.exp 1 / cLambda) * (m_u ^ deltaZero / l_u) := by
      have hExp_pos : 0 < Real.exp (-1) * cLambda := mul_pos (Real.exp_pos _) hcLam
      have h1 := (le_div_iff₀' hExp_pos).mpr hScale_lo
      refine h1.trans_eq ?_
      rw [Real.exp_neg]
      field_simp [hcLam.ne']
    -- Bound `localScale ≤ (Cσ * (Real.exp 1 / cLambda)) * v`
    -- Wait: `(Cσ * ε) * min 1 (H s₀) ^ ω ≤ Cσ * ((Real.exp 1 / cLambda) * v)`
    calc Cσ * ε * min 1 (H s₀) ^ AppF.Lemma04Statement.omega
        ≤ Cσ * (ε * (m_u * F) ^ (3 - deltaZero)) := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hMin_le hε) hCσ
      _ ≤ Cσ * ((Real.exp 1 / cLambda) * v) := by
          have hP : ε * (m_u * F) ^ (3 - deltaZero) ≤ (Real.exp 1 / cLambda) * v := by
            calc ε * (m_u * F) ^ (3 - deltaZero)
                ≤ ((Real.exp 1 / cLambda) * (m_u ^ deltaZero / l_u)) * (m_u * F) ^ (3 - deltaZero) :=
                  mul_le_mul_of_nonneg_right hε_le (Real.rpow_nonneg hmF_pos.le _)
              _ = (Real.exp 1 / cLambda) * v := by
                  rw [Real.mul_rpow hm.le hF_pos.le]
                  have hM3 : m_u ^ deltaZero * m_u ^ (3 - deltaZero) = m_u ^ (3 : ℕ) := by
                    rw [← Real.rpow_add hm, add_sub_cancel]; norm_cast
                  calc (Real.exp 1 / cLambda) * (m_u ^ deltaZero / l_u) * (m_u ^ (3 - deltaZero) * F ^ (3 - deltaZero))
                      = (Real.exp 1 / cLambda) * (((m_u ^ deltaZero * m_u ^ (3 - deltaZero)) / l_u) * F ^ (3 - deltaZero)) := by ring
                    _ = (Real.exp 1 / cLambda) * v := by rw [hM3]
          exact mul_le_mul_of_nonneg_left hP hCσ
      _ = (Cσ * (Real.exp 1 / cLambda)) * v := by ring
  let pj : ℝ := min (2 + (j : ℝ)) kappa
  have hpj_nn : 0 ≤ pj := le_min (by positivity) (by unfold kappa alphaStar; norm_num)
  have hpj_le : pj ≤ 9 / 2 := by
    have : kappa = 9 / 2 := by unfold kappa alphaStar; norm_num
    exact (min_le_right _ _).trans_eq this
  have hLoc_pow : localScale Cσ ε (H s₀) ^ pj ≤
      max 1 (Cσ * (Real.exp 1 / cLambda)) ^ (9 / 2 : ℝ) * v ^ pj := by
    have hLoc_nn : 0 ≤ localScale Cσ ε (H s₀) := by
      dsimp only [localScale, AppF.Lemma03.envelope]
      exact mul_nonneg (mul_nonneg hCσ hε) (Real.rpow_nonneg (le_min zero_le_one (hH_pos s₀).le) _)
    have hC1_ge : 1 ≤ max 1 (Cσ * (Real.exp 1 / cLambda)) := le_max_left _ _
    calc localScale Cσ ε (H s₀) ^ pj
        ≤ ((Cσ * (Real.exp 1 / cLambda)) * v) ^ pj :=
          Real.rpow_le_rpow hLoc_nn hLoc_le hpj_nn
      _ ≤ (max 1 (Cσ * (Real.exp 1 / cLambda)) * v) ^ pj :=
          Real.rpow_le_rpow (mul_nonneg (mul_nonneg hCσ (by positivity)) hv_pos.le)
            (mul_le_mul_of_nonneg_right (le_max_right _ _) hv_pos.le) hpj_nn
      _ = max 1 (Cσ * (Real.exp 1 / cLambda)) ^ pj * v ^ pj :=
          Real.mul_rpow (zero_le_one.trans hC1_ge) hv_pos.le
      _ ≤ max 1 (Cσ * (Real.exp 1 / cLambda)) ^ (9 / 2 : ℝ) * v ^ pj :=
          mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hC1_ge hpj_le) (Real.rpow_nonneg hv_pos.le _)
  have hAlg : l_u ^ j * (m_u * F) ^ (-((3 : ℝ) * (j : ℝ))) * v ^ pj =
      v ^ min 2 (4 + 1 / 2 - (j : ℝ)) * F ^ (-((j : ℝ) * deltaZero)) := by
    have hL_pow : l_u ^ j = ε_u ^ (-((j : ℝ))) * m_u ^ ((3 : ℝ) * (j : ℝ)) := by
      dsimp only [ε_u]
      have h3j : m_u ^ ((3 : ℝ) * (j : ℝ)) = m_u ^ (3 * j) := by
        rw [← Real.rpow_natCast m_u (3 * j)]
        congr 1
        push_cast
        ring
      rw [Real.rpow_neg hεu_pos.le, Real.div_rpow (pow_pos hm 3).le hl.le, inv_div,
        Real.rpow_natCast, Real.rpow_natCast, ← pow_mul, h3j,
        div_mul_cancel₀ _ (pow_pos hm _).ne']
    have hmF_split : (m_u * F) ^ (-((3 : ℝ) * (j : ℝ))) =
        m_u ^ (-((3 : ℝ) * (j : ℝ))) * F ^ (-((3 : ℝ) * (j : ℝ))) :=
      Real.mul_rpow hm.le hF_pos.le
    have hεu_split : ε_u ^ (-((j : ℝ))) = v ^ (-((j : ℝ))) * F ^ ((j : ℝ) * (3 - deltaZero)) := by
      have hv_eq : ε_u = v * F ^ (-(3 - deltaZero)) := by
        dsimp only [v]
        rw [Real.rpow_neg hF_pos.le, mul_assoc, mul_inv_cancel₀ (Real.rpow_pos_of_pos hF_pos _).ne', mul_one]
      rw [hv_eq, Real.mul_rpow hv_pos.le (Real.rpow_nonneg hF_pos.le _), ← Real.rpow_mul hF_pos.le]
      congr 2
      ring
    have hm_cancel : m_u ^ ((3 : ℝ) * (j : ℝ)) * m_u ^ (-((3 : ℝ) * (j : ℝ))) = 1 := by
      rw [← Real.rpow_add hm, add_neg_cancel, Real.rpow_zero]
    have hv_pow : v ^ (-((j : ℝ))) * v ^ pj = v ^ min 2 (4 + 1 / 2 - (j : ℝ)) := by
      rw [← Real.rpow_add hv_pos]
      congr 1
      have hK_eq : kappa = 4 + 1 / 2 := by unfold kappa alphaStar; norm_num
      dsimp only [pj]
      rw [hK_eq]
      interval_cases j <;> simp only [Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat] <;> norm_num
    have hF_pow : F ^ ((j : ℝ) * (3 - deltaZero)) * F ^ (-((3 : ℝ) * (j : ℝ))) =
        F ^ (-((j : ℝ) * deltaZero)) := by
      rw [← Real.rpow_add hF_pos]
      congr 1
      ring
    calc l_u ^ j * (m_u * F) ^ (-((3 : ℝ) * (j : ℝ))) * v ^ pj
        = (v ^ (-((j : ℝ))) * F ^ ((j : ℝ) * (3 - deltaZero))) *
            (m_u ^ ((3 : ℝ) * (j : ℝ)) * m_u ^ (-((3 : ℝ) * (j : ℝ)))) *
            F ^ (-((3 : ℝ) * (j : ℝ))) * v ^ pj := by
          rw [hL_pow, hmF_split, hεu_split]; ring
      _ = (v ^ (-((j : ℝ))) * v ^ pj) * (F ^ ((j : ℝ) * (3 - deltaZero)) * F ^ (-((3 : ℝ) * (j : ℝ)))) := by
          rw [hm_cancel]; ring
      _ = v ^ min 2 (4 + 1 / 2 - (j : ℝ)) * F ^ (-((j : ℝ) * deltaZero)) := by rw [hv_pow, hF_pow]
  calc l_u ^ j * |iteratedDeriv j q_err s₀|
      ≤ l_u ^ j * ((m_u * F) ^ (-((3 : ℝ) * (j : ℝ))) *
          (Ce * (max 1 (Cσ * (Real.exp 1 / cLambda)) ^ (9 / 2 : ℝ) * v ^ pj))) := by
        refine mul_le_mul_of_nonneg_left (hQ_le.trans ?_) (pow_nonneg hl.le j)
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hLoc_pow hCe)
          (Real.rpow_nonneg hmF_pos.le _)
    _ = C_ord * (l_u ^ j * (m_u * F) ^ (-((3 : ℝ) * (j : ℝ))) * v ^ pj) := by
        dsimp only [C_ord]; ring
    _ = C_ord * v ^ min 2 (4 + 1 / 2 - (j : ℝ)) * F ^ (-((j : ℝ) * deltaZero)) := by
        rw [hAlg]; ring

private lemma continuousSpatialJetsOn_signedVelocity
    {tb a_ent u₀ s₀ r_ball : ℝ}
    {tension center m τ : ℝ → ℝ} {W_seg L_seg E : ℝ → ℝ → ℝ}
    (hτ_on : ContinuousOn τ (Icc a_ent u₀))
    (hMaps_seg : MapsTo τ (Icc a_ent u₀) (Icc 0 tb))
    (hpC : ContinuousOn tension (Icc a_ent u₀))
    (hCenterC : ContinuousOn center (Icc 0 tb))
    (hmC : ContinuousOn m (Icc 0 tb))
    (hmPos : ∀ t ∈ Icc 0 tb, 0 < m t)
    (hE_joint : ContinuousSpatialJetsOn 4 (fun t : Icc (0 : ℝ) tb => E t) univ)
    (hL_jets : ContinuousSpatialJetsOn 4 (fun u : Icc a_ent u₀ => L_seg u.1) (univ ×ˢ Metric.ball s₀ r_ball))
    (hL_nz : ∀ u ∈ Icc a_ent u₀, ∀ y ∈ Metric.ball s₀ r_ball, L_seg u y ≠ 0)
    (hMatch : ∀ u ∈ Icc a_ent u₀, ∀ y ∈ Metric.ball s₀ r_ball,
      velocity tension W_seg u (L_seg u y) =
        responseRate deltaZero * L_seg u y + tension u * selectedDrift (L_seg u y) +
          (forcingFactor deltaZero two_lt_deltaZero (L_seg u y) / L_seg u y) *
            ((E (τ u) y + (-1) * E (τ u) (center (τ u))) * (m (τ u))⁻¹)) :
    ContinuousSpatialJetsOn 4
      (fun (u : Icc a_ent u₀) y => velocity tension W_seg u.1 (L_seg u.1 y))
      (univ ×ˢ Metric.ball s₀ r_ball) := by
  let g_map : Icc a_ent u₀ → Icc (0 : ℝ) tb := fun u => ⟨τ u.1, hMaps_seg u.2⟩
  have hg_cont : Continuous g_map := (continuousOn_iff_continuous_domRestrict.mp hτ_on).subtype_mk _
  have hp_sub : ContinuousSpatialJetsOn 4 (fun (u : Icc a_ent u₀) (_ : ℝ) => tension u.1)
      (univ ×ˢ Metric.ball s₀ r_ball) :=
    continuousSpatialJetsOn_timeScalar
      (hpC.comp continuous_subtype_val.continuousOn fun _ _ => Subtype.coe_prop _)
  have hDrift_sub : ContinuousSpatialJetsOn 4 (fun (u : Icc a_ent u₀) y => selectedDrift (L_seg u.1 y))
      (univ ×ˢ Metric.ball s₀ r_ball) := by
    have hCd : ContDiff ℝ 4 selectedDrift := by
      have hB : ContDiff ℝ 4 (responseModulation deltaZero two_lt_deltaZero) :=
        contDiff_iff_contDiffAt.mpr fun y =>
          (S04.Prop02Volterra.responseModulation_analyticAt deltaZero two_lt_deltaZero y).contDiffAt
      exact contDiff_id.mul (contDiff_const.add hB)
    exact hL_jets.comp isOpen_univ hCd.contDiffOn (mapsTo_univ _ _)
  have hFac_sub : ContinuousSpatialJetsOn 4
      (fun (u : Icc a_ent u₀) y => forcingFactor deltaZero two_lt_deltaZero (L_seg u.1 y) / L_seg u.1 y)
      (univ ×ˢ Metric.ball s₀ r_ball) :=
    hL_jets.comp isOpen_ne (forcingFactor_contDiff_four.contDiffOn.div contDiffOn_id fun _ hz => hz)
      fun p hp => hL_nz p.1.1 p.1.2 p.2 hp.2
  have hE_pull : ContinuousSpatialJetsOn 4 (fun (u : Icc a_ent u₀) y => E (τ u.1) y)
      (univ ×ˢ Metric.ball s₀ r_ball) :=
    continuousSpatialJetsOn_timePullback
      (by simpa only [univ_prod_univ] using hE_joint :
        ContinuousSpatialJetsOn 4 (fun t : Icc (0 : ℝ) tb => E t) (univ ×ˢ univ))
      hg_cont (subset_univ _)
  have hEc_pull : ContinuousSpatialJetsOn 4 (fun (u : Icc a_ent u₀) (_ : ℝ) => E (τ u.1) (center (τ u.1)))
      (univ ×ˢ Metric.ball s₀ r_ball) := by
    have hEc_cont : ContinuousOn (fun u : Icc a_ent u₀ => E (τ u.1) (center (τ u.1))) univ := by
      have hJ0 : Continuous (fun p : (Icc (0 : ℝ) tb) × ℝ => E p.1.1 p.2) :=
        hE_joint.continuousOn.comp_continuous continuous_id (fun _ => mem_univ _)
      have hc_on : Continuous (fun u : Icc a_ent u₀ => center (τ u.1)) :=
        continuousOn_iff_continuous_domRestrict.mp (hCenterC.comp hτ_on hMaps_seg)
      exact (hJ0.comp (hg_cont.prodMk hc_on)).continuousOn
    exact continuousSpatialJetsOn_timeScalar (hEc_cont.mono (subset_univ _))
  have hm_inv_pull : ContinuousSpatialJetsOn 4 (fun (u : Icc a_ent u₀) (_ : ℝ) => (m (τ u.1))⁻¹)
      (univ ×ˢ Metric.ball s₀ r_ball) :=
    continuousSpatialJetsOn_timeScalar
      (((hmC.comp hτ_on hMaps_seg).inv₀ fun u hu => (hmPos _ (hMaps_seg hu)).ne').comp
        continuous_subtype_val.continuousOn (fun _ _ => Subtype.coe_prop _) |>.mono (subset_univ _))
  have hLin_sub : ContinuousSpatialJetsOn 4
      (fun (u : Icc a_ent u₀) y => responseRate deltaZero * L_seg u.1 y)
      (univ ×ˢ Metric.ball s₀ r_ball) :=
    (continuousSpatialJetsOn_timeScalar continuousOn_const).mul hL_jets
  have hSec_sub : ContinuousSpatialJetsOn 4
      (fun (u : Icc a_ent u₀) y =>
        (E (τ u.1) y + (-1) * E (τ u.1) (center (τ u.1))) * (m (τ u.1))⁻¹)
      (univ ×ˢ Metric.ball s₀ r_ball) :=
    (continuousSpatialJetsOn_add hE_pull
      ((continuousSpatialJetsOn_timeScalar continuousOn_const).mul hEc_pull)).mul hm_inv_pull
  have hAll := continuousSpatialJetsOn_add (continuousSpatialJetsOn_add hLin_sub (hp_sub.mul hDrift_sub))
    (hFac_sub.mul hSec_sub)
  refine ⟨fun p hp => (hAll.1 p hp).congr_of_eventuallyEq ?_, fun j hj => ?_⟩
  · have hB_nhds : Metric.ball s₀ r_ball ∈ nhds p.2 := Metric.isOpen_ball.mem_nhds hp.2
    filter_upwards [hB_nhds] with y hy
    exact hMatch p.1.1 p.1.2 y hy
  · refine (hAll.2 j hj).congr fun p hp => ?_
    have hB_nhds : Metric.ball s₀ r_ball ∈ nhds p.2 := Metric.isOpen_ball.mem_nhds hp.2
    exact Filter.EventuallyEq.iteratedDeriv_eq j
      (Filter.eventually_of_mem hB_nhds fun y hy => hMatch p.1.1 p.1.2 y hy)

theorem signed_improvement_of_inputs :
    ∃ ζ₀ > (0 : ℝ),
      ∀ ζc ∈ Ioc 0 ζ₀,
        ∃ V₀ ≥ (1 : ℝ),
          ∀ V ≥ V₀,
            ∀ {cLambda Cσ Ce B_s06 : ℝ},
              0 < cLambda → 0 ≤ Cσ → 0 ≤ Ce → 1 ≤ B_s06 →
              ∃ C_W ≥ (0 : ℝ),
                ∀ {L₁ ε tb S_per a b' r c CF s κ b d Bd CLambda bEnd BEnd ηp stage dStar
                    B K B_neck : ℝ}
                  (hL₁ : 0 < L₁) (hε : 0 < ε),
                  0 ≤ tb → 0 < c → c ≤ 1 → 23 / 2 < s →
                  0 < S_per → b' - a < S_per / 4 → 0 < r → r < S_per / 8 →
                  0 ≤ CF → 0 ≤ ηp → ηp ≤ 3 * weight / 20 →
                  0 ≤ B_neck → B_neck ≤ 1 →
                  letI : Fact (0 < L₁ / ε) := ⟨div_pos hL₁ hε⟩
                  ∀ {f : AppF.PositiveInitialNeckClass (L₁ / ε) s c κ (-(L₁ / ε / 2)) (-b) (-d) d b (L₁ / ε / 2)}
                    {e : ℝ ≃o ℝ},
                    AppF.Prop01.InitialBounds (L₁ := L₁) (AppF.modelScalarParameters weight S04.Prop02Selected.weight_spec.2.1)
                      f e ε Bd CF cLambda CLambda bEnd BEnd ηp stage dStar →
                    ∀ {T : WithTop ℝ} {h : ℝ → AddCircle (L₁ / ε) → ℝ} {u' : ℝ → DropFormation.Velocity (L₁ / ε)}
                    {π : ℝ → DropFormation.Pressure (L₁ / ε)} {A_red Z : ℝ → ℝ → ℝ}
                    (hRed : S02.Prop01.VolumeLabelReduction 1 1 (lifespan T) 0 h u' π A_red Z),
                    h 0 = f.val.val.continuousProfile →
                    tb ∈ lifespan T →
                    ∀ (center : ℝ → ℝ),
                    Prop01Bootstrap.IsInitialSublevelNeck (labelHeight h Z 0) c
                      (a - S_per / 4) (volumePeriod h 0) a b' →
                    ContinuousOn (minimumHeight h Z center) (lifespan T) →
                    (∀ t ∈ lifespan T, 0 < minimumHeight h Z center t) →
                    (∀ t ∈ Icc 0 tb, minimumHeight h Z center t = labelHeight h Z t (center t)) →
                    AppF.JointSpatialJets 10 (fun t : Icc (0 : ℝ) tb => labelHeight h Z t) →
                    AppF.JointSpatialJets 8 (fun t : Icc (0 : ℝ) tb => labelError 1 1 h u' π Z t) →
                    ContinuousOn (tension 1 1 h u' π) (Icc 0 tb) →
                    (∀ t ∈ Icc 0 tb, ∀ x : ℝ, 0 < labelHeight h Z t x) →
                    (∀ t ∈ Icc 0 tb, ∀ x : ℝ, labelHeight h Z t (center t) ≤ labelHeight h Z t x) →
                    RegularNeck (Icc 0 tb) (labelHeight h Z) center a b' →
                    RegularNeck (Icc 0 tb) (labelHeight h Z) center (a - r) (b' + r) →
                    ContinuousSpatialJetsOn 4
                      (fun t : Icc (0 : ℝ) tb =>
                        signedForward deltaZero (labelHeight h Z) center (minimumHeight h Z center) t)
                      (univ ×ˢ Icc (a - r) (b' + r)) →
                    (∃ dc dm dl : ℝ → ℝ,
                      ContinuousOn dc (Icc 0 tb) ∧ ContinuousOn dm (Icc 0 tb) ∧
                        ContinuousOn dl (Icc 0 tb) ∧
                        ∀ t ∈ Icc 0 tb,
                          HasDerivWithinAt center (dc t) (Icc 0 tb) t ∧
                          HasDerivWithinAt (minimumHeight h Z center) (dm t) (Icc 0 tb) t ∧
                          HasDerivWithinAt (curvatureLength deltaZero two_lt_deltaZero
                            (labelHeight h Z) center (minimumHeight h Z center)) (dl t) (Icc 0 tb) t) →
                    (∀ (n : ℕ), n ≤ 8 → ∀ a₀ b₀ : ℝ, a₀ ≤ b₀ →
                      let H := labelHeight h Z
                      let Ht (t s : ℝ) := (1 / 6 : ℝ) *
                        (1 - (tension 1 1 h u' π t - labelError 1 1 h u' π Z t s) / H t s)
                      ∃ f g : ℝ → C(Icc a₀ b₀, ℝ),
                        ContinuousOn f (lifespan T) ∧ ContinuousOn g (lifespan T) ∧
                        (∀ t ∈ lifespan T, ∀ s : Icc a₀ b₀,
                          f t s = iteratedDeriv n (H t) s ∧ g t s = iteratedDeriv n (Ht t) s) ∧
                        ∀ t ∈ lifespan T, HasDerivWithinAt f (g t) (lifespan T) t) →
                    S_per = volumePeriod h 0 →
                    let phys := physicalChart T h u' π Z center S_per a b' r c ε CF
                    let σ := logarithmicTime (minimumHeight h Z center) tb
                    let P := Prop01Bootstrap.targets ηp phys.εM phys.Lb ζc V xStarTarget ε B K
                    let C := physicalFields hRed P two_lt_deltaZero a b' center
                    (∀ u ∈ Icc 0 σ, Real.exp (-1) * cLambda * ε ≤ phys.m u ^ deltaZero / phys.l u) →
                    (∀ u ∈ Icc 0 σ, S06.Prop01.neckParameter phys u ≤ B_neck * Real.exp (-gammaC * u)) →
                    (∀ u ∈ Icc 0 σ, ∀ s' ∈ Icc a b',
                      (phys.m u ^ deltaZero / phys.l u) * phys.H u s' ^ (3 - deltaZero) ≤ 1) →
                    phys.εM / (2 * gammaC) + C_W * B_neck ^ (1 / 2 : ℝ) / ((1 / 2) * gammaC) ≤ 1 / 20 →
                    (∀ t ∈ Icc 0 tb, ForcingEnvelope Ce Cσ ε (labelHeight h Z t) (labelError 1 1 h u' π Z t)) →
                    (∀ t ∈ Icc 0 tb, S06.Prop01.Hypotheses phys (C.toFields.σ t) B_s06 (1 / 2) (1 / 4) 4) →
                    (∀ t ∈ Icc 0 tb, Prop01Bootstrap.ScalarImprovement P C.toFields C.M₀ C.physicalM₁ t) →
                    (∀ t ∈ Icc 0 tb, BootstrapContinuationAssembly.Bounds (· ≤ ·) P C.toFields t) →
                    (∀ t ∈ Icc 0 tb, ∀ j ∈ Icc 3 4, ∀ z ∈ Icc (-ζc) ζc,
                      |C.toFields.Xjet j (t, z)| ≤ xStarTarget) →
                    ∀ t ∈ Icc 0 tb,
                      (∀ y ∈ Icc (C.toFields.left t) (C.toFields.right t),
                        1 / 2 ≤ C.toFields.Sjet 1 (t, y) ∧ C.toFields.Sjet 1 (t, y) ≤ 2) ∧
                      (∀ j ∈ Icc (2 : ℕ) 4, ∀ y ∈ Icc (C.toFields.left t) (C.toFields.right t),
                        P.cutoff ≤ |y| → |C.toFields.Sjet j (t, y)| ≤ P.V * labelBracket y ^ (1 - (j : ℝ))) := by
  obtain ⟨ζ₀, ⟨hζ₀_pos, hζ₀_le1⟩, hCore_all⟩ := exists_signed_core_slope_and_entry
  obtain ⟨B_drift, hBdrift_pos, hDrift_bd⟩ := exists_weighted_drift_jet_bound deltaZero two_lt_deltaZero
  refine ⟨ζ₀, hζ₀_pos, fun ζc hζc => ?_⟩
  obtain ⟨N_core, hNcore_ge, hCore⟩ := hCore_all ζc hζc
  obtain ⟨C_prof, hCprof_pos, hProf_bd⟩ :=
    exists_scaled_profile_jet_bound deltaZero two_lt_deltaZero (div_pos hζc.1 (by norm_num : (0 : ℝ) < 16))
  let N₀ : ℝ := max (3 / 2 : ℝ) (2 * N_core)
  let V₀ : ℝ := max 1 (Real.exp (3 * (1 + 18 * B_drift) / 20 + 1) * N₀)
  refine ⟨V₀, le_max_left _ _, fun V hV {cLambda Cσ Ce B_s06} hcLam hCσ hCe hBs06 => ?_⟩
  let C_ord : ℝ := Ce * max 1 (Cσ * (Real.exp 1 / cLambda)) ^ (9 / 2 : ℝ)
  let R_chart : ℝ := max 4 (2 * V)
  let C_W : ℝ := 16 * C_prof *
    (16 * C_prof * (signedCompositionCount * C_ord * (1 + coordinatePowerConstant deltaZero) ^ 4 * R_chart ^ 4) +
      B_s06)
  have hCord_nn : 0 ≤ C_ord := mul_nonneg hCe (Real.rpow_nonneg (by positivity) _)
  have hCW_nn : 0 ≤ C_W := by
    have hK_nn : 0 ≤ 1 + coordinatePowerConstant deltaZero := by
      have hC_nn : 0 ≤ coordinatePowerConstant deltaZero := by
        unfold coordinatePowerConstant
        exact Real.rpow_nonneg (by linarith [two_lt_deltaZero]) _
      linarith
    have hR_nn : 0 ≤ R_chart := by positivity
    exact mul_nonneg (mul_nonneg (by norm_num) hCprof_pos.le)
      (add_nonneg (mul_nonneg (mul_nonneg (by norm_num) hCprof_pos.le)
        (mul_nonneg (mul_nonneg (mul_nonneg signedCompositionCount_nonneg hCord_nn)
          (pow_nonneg hK_nn 4)) (pow_nonneg hR_nn 4))) (by positivity))
  refine ⟨C_W, hCW_nn, ?_⟩
  intro L₁ ε tb S_per a b' r c CF s κ b d Bd CLambda bEnd BEnd ηp stage dStar B K B_neck
    hL₁ hε htb hc hc1 hs hS_pos hb_gap hr hrS hCF hηp_nn hηp_le hBn_nn hBn_le
  have : Fact (0 < L₁ / ε) := ⟨div_pos hL₁ hε⟩
  intro f e hInitB T h u' π A_red Z hRed hEv0 htb_life center hInitNeck hmC_life hmPos_life hm_eq
    hH_jets hE_jets hTc_cont hPos hMin hReg hReg_col hCol_fwd hCol_deriv hHeightTime hS_per phys σ P C
    hScale_lo hNeck_decay hBound3 hBudget hEnv hS06 hScImp hBounds hCoreX
  have : Fact (0 < volumePeriod h 0) := ⟨hS_per ▸ hS_pos⟩
  have hζc_le1 : ζc ≤ 1 := hζc.2.trans hζ₀_le1
  have hV_ge1 : 1 ≤ V := (le_max_left _ _).trans hV
  let H := labelHeight h Z
  let E := labelError 1 1 h u' π Z
  let Tc := tension 1 1 h u' π
  let m := minimumHeight h Z center
  let ℓ := curvatureLength deltaZero two_lt_deltaZero H center m
  let σ_fn := logarithmicTime m
  let τ := inverseMinimumClock T m
  let Lf := signedLeft deltaZero H center m a
  let Rf := signedRight deltaZero H center m b'
  let Lf' := signedLeft deltaZero H center m (a - r)
  let Rf' := signedRight deltaZero H center m (b' + r)
  let S_norm := normalizedNeckInverse deltaZero H center m ℓ (a - r) (b' + r)
  have hCol := collar_neck_identities htb hS_pos hb_gap hr hrS hH_jets hPos hMin hm_eq hReg hReg_col
  have hJets_col := hCol.2.2.2.2.2.2.2.1
  have hClock := inverseMinimumClock_deriv_on_prefix htb_life hmC_life hmPos_life
  have hPref : BootstrapForcingPrefix.ProvisionalPrefix phys σ weight ηp :=
    provisionalPrefix_physicalChart hL₁ hε htb hS_pos hb_gap hr hrS hRed htb_life center hmC_life
      hmPos_life hm_eq hH_jets hE_jets hTc_cont hPos hMin hReg hReg_col hHeightTime ‹_› hBounds
  have hLaws := neck_scalar_time_laws (c := c) (CF := CF) hL₁ hε htb hS_pos hb_gap hr hrS htb_life
    center hmC_life hmPos_life hm_eq hH_jets hE_jets hPos hMin hReg hReg_col hHeightTime
  have hS_ab_eq : ∀ t ∈ Icc 0 tb, ∀ j ≤ 4, ∀ y ∈ Icc (Lf t) (Rf t),
      C.toFields.Sjet j (t, y) = iteratedDeriv j (S_norm t) y := by
    intro t ht j hj y hy
    have hCol_t := hCol.2.2.2.2.2.2.2.2.1 t ht
    have hInt : y ∈ Ioo (Lf' t) (Rf' t) := ⟨lt_of_lt_of_le hCol_t.1 hy.1, lt_of_le_of_lt hy.2 hCol_t.2.2.2⟩
    have hRaw_eq : EqOn (rawNeckInverse deltaZero H center m a b' t)
        (rawNeckInverse deltaZero H center m (a - r) (b' + r) t) (Icc (Lf t) (Rf t)) :=
      fun z hz => (hCol.2.2.2.2.2.2.2.2.2.1 t ht z hz).2.2.2.1.symm
    have hNorm_eq : EqOn (normalizedNeckInverse deltaZero H center m ℓ a b' t) (S_norm t)
        (Icc (Lf t) (Rf t)) := by
      intro z hz
      dsimp only [S_norm, normalizedNeckInverse]
      rw [hRaw_eq hz]
    have hS_cd : ContDiffAt ℝ 4 (S_norm t) y :=
      (hJets_col.rawContDiff t ht |>.sub contDiffOn_const |>.div_const _).contDiffAt
        (Icc_mem_nhds hInt.1 hInt.2)
    have hUd : UniqueDiffOn ℝ (Icc (Lf t) (Rf t)) :=
      uniqueDiffOn_Icc (hCol_t.2.1.trans hCol_t.2.2.1)
    change signedInverseJet deltaZero H center m ℓ a b' j (t, y) = iteratedDeriv j (S_norm t) y
    dsimp only [signedInverseJet]
    rw [iteratedDerivWithin_congr hNorm_eq hy]
    exact iteratedDerivWithin_eq_iteratedDeriv hUd (hS_cd.of_le (by exact_mod_cast hj)) hy
  have hCore_t : ∀ t ∈ Icc 0 tb,
      (∀ y ∈ Icc (-ζc / 16) (ζc / 16), 2 / 3 ≤ deriv (S_norm t) y ∧ deriv (S_norm t) y ≤ 3 / 2) ∧
      (∀ y ∈ Icc (-ζc / 16) (ζc / 16), |y| = ζc / 16 →
        ∀ j ∈ Icc 1 4, |iteratedDeriv j (S_norm t) y| ≤ N_core) := by
    intro t ht
    let X_t : ℝ → ℝ := fun x => H t (center t + ℓ t * x) / m t
    have hm_t : 0 < m t := (hCol.2.2.2.1 t ht).1
    have hℓ_t : 0 < ℓ t := (hCol.2.2.2.1 t ht).2
    have hCol_t := hCol.2.2.2.2.2.2.2.2.1 t ht
    have hDom_core : ζc / 16 < min (-Lf t) (Rf t) := by
      have hCore_in := (hS06 t ht).core_in_domain
      have hSig_t : τ (C.toFields.σ t) = t := hClock.2.2.2.2.2.1 t ht
      have hLeft_le : Lf t ≤ -1 := by
        have h1 : phys.left (C.toFields.σ t) ≤ -1 := (hCore_in (by norm_num : (-1 : ℝ) ∈ Icc (-1) 1)).1
        change Lf (τ (C.toFields.σ t)) ≤ -1 at h1
        rwa [hSig_t] at h1
      have hRight_ge : (1 : ℝ) ≤ Rf t := by
        have h1 : (1 : ℝ) ≤ phys.right (C.toFields.σ t) := (hCore_in (by norm_num : (1 : ℝ) ∈ Icc (-1) 1)).2
        change (1 : ℝ) ≤ Rf (τ (C.toFields.σ t)) at h1
        rwa [hSig_t] at h1
      exact lt_min (by linarith only [hLeft_le, hζc_le1]) (by linarith only [hRight_ge, hζc_le1])
    have hX_cd : ContDiff ℝ 4 X_t := by
      have hHt_cd : ContDiff ℝ 10 (H t) := hH_jets.slices ⟨t, ht⟩
      have hAff : ContDiff ℝ 10 (fun x => center t + ℓ t * x) :=
        contDiff_const.add (contDiff_const.mul contDiff_id)
      exact ((hHt_cd.comp hAff).div_const (m t)).of_le (by norm_num)
    have hS_cd : ∀ y ∈ Icc (Lf t) (Rf t), ContDiffAt ℝ 4 (S_norm t) y := fun y hy => by
      have hInt : y ∈ Ioo (Lf' t) (Rf' t) := ⟨lt_of_lt_of_le hCol_t.1 hy.1, lt_of_le_of_lt hy.2 hCol_t.2.2.2⟩
      exact (hJets_col.rawContDiff t ht |>.sub contDiffOn_const |>.div_const _).contDiffAt
        (Icc_mem_nhds hInt.1 hInt.2)
    have hX0 : X_t 0 = 1 := by
      dsimp only [X_t, H, m]
      rw [mul_zero, add_zero, ← hm_eq t ht, div_self hm_t.ne']
    have hX1 : deriv X_t 0 = 0 := by
      change deriv (fun x => H t (center t + ℓ t * x) / m t) 0 = 0
      have hAff : HasDerivAt (fun x => center t + ℓ t * x) (ℓ t) 0 :=
        ((hasDerivAt_const 0 (center t)).add ((hasDerivAt_id 0).const_mul (ℓ t))).congr_deriv (by ring)
      have hHt_d : HasDerivAt (H t) (deriv (H t) (center t)) (center t + ℓ t * 0) := by
        rw [mul_zero, add_zero]
        exact ((hH_jets.slices ⟨t, ht⟩).differentiable (by norm_num) _).hasDerivAt
      have hComp := (hHt_d.comp 0 hAff).div_const (m t)
      change deriv (fun x => (H t ∘ fun x => center t + ℓ t * x) x / m t) 0 = 0
      rw [hComp.deriv, hCol.2.2.2.2.2.2.1.stationary t ht, zero_mul, zero_div]
    have hComp_core : ∀ y ∈ Icc (Lf t) (Rf t), X_t (S_norm t y) = profile deltaZero two_lt_deltaZero y :=
      fun y hy => (hCol.2.2.2.2.2.2.2.2.2.1 t ht y hy).2.2.2.2
    have hS01 := hCol.2.2.2.2.2.2.2.2.2.2 t ht
    have hX2 : iteratedDeriv 2 X_t 0 = selectedCurvature := by
      have h0_in : (0 : ℝ) ∈ Ioo (Lf t) (Rf t) := ⟨hCol_t.2.1, hCol_t.2.2.1⟩
      have hEv : ∀ᶠ z in nhds 0, X_t (S_norm t z) = profile deltaZero two_lt_deltaZero z :=
        Filter.eventually_of_mem (Icc_mem_nhds h0_in.1 h0_in.2) hComp_core
      have hChain2 := (inverse_comp_higher_derivs (hX_cd.contDiffAt)
        (hS_cd 0 (Ioo_subset_Icc_self h0_in)) hEv).2.1
      dsimp only [S_norm] at hChain2
      rw [hS01.1, hS01.2, hX1, zero_mul, zero_add, one_pow, mul_one] at hChain2
      exact hChain2
    have hX34 : ∀ x ∈ Icc (-ζc) ζc, |iteratedDeriv 3 X_t x| ≤ xStarTarget ∧ |iteratedDeriv 4 X_t x| ≤ xStarTarget :=
      fun x hx => ⟨hCoreX t ht 3 (by norm_num) x hx, hCoreX t ht 4 (by norm_num) x hx⟩
    have hS_pos : ∀ y ∈ Icc (Lf t) (Rf t), 0 < deriv (S_norm t) y :=
      fun y hy => (hCol.2.2.2.2.2.2.2.2.2.1 t ht y hy).2.2.1
    exact hCore hCol_t.2.1 hCol_t.2.2.1 hDom_core hX_cd hS_cd hX0 hX1 hX2 hX34 hS01.1 hS01.2
      hS_pos hComp_core
  -- Now prove both parts at every `t₀ ∈ Icc 0 tb` and `y₀ ∈ Icc (Lf t₀) (Rf t₀)`:
  intro t₀ ht₀
  have hSlope_core_sub : ∀ y₀ ∈ Icc (Lf t₀) (Rf t₀), |y₀| ≤ ζc / 16 →
      1 / 2 ≤ C.toFields.Sjet 1 (t₀, y₀) ∧ C.toFields.Sjet 1 (t₀, y₀) ≤ 2 := by
    intro y₀ hy₀ hAbs
    have hAbs_mem : y₀ ∈ Icc (-ζc / 16) (ζc / 16) := by
      have := abs_le.mp hAbs
      exact ⟨by linarith only [this.1], this.2⟩
    have hS1 := (hCore_t t₀ ht₀).1 y₀ hAbs_mem
    have hEq := hS_ab_eq t₀ ht₀ 1 (by norm_num) y₀ hy₀
    rw [hEq, iteratedDeriv_one]
    exact ⟨by linarith only [hS1.1], by linarith only [hS1.2]⟩
  have hOuter_point : ∀ y₀ ∈ Icc (Lf t₀) (Rf t₀), ζc / 16 ≤ |y₀| →
      (1 / 2 ≤ C.toFields.Sjet 1 (t₀, y₀) ∧ C.toFields.Sjet 1 (t₀, y₀) ≤ 2) ∧
      (∀ j ∈ Icc (2 : ℕ) 4, |C.toFields.Sjet j (t₀, y₀)| ≤ P.V * labelBracket y₀ ^ (1 - (j : ℝ))) := by
    intro y₀ hy₀ hy₀_big
    rcases eq_or_lt_of_le hy₀_big with hEq_cut | _
    · have hAbs_mem : y₀ ∈ Icc (-ζc / 16) (ζc / 16) := by
        have := abs_le.mp hEq_cut.symm.le
        exact ⟨by linarith only [this.1], this.2⟩
      refine ⟨hSlope_core_sub y₀ hy₀ hEq_cut.symm.le, ?_⟩
      rintro j ⟨hj2, hj4⟩
      have hCore_j := (hCore_t t₀ ht₀).2 y₀ hAbs_mem hEq_cut.symm j ⟨by omega, hj4⟩
      rw [hS_ab_eq t₀ ht₀ j hj4 y₀ hy₀]
      have hExp : 1 - (j : ℝ) = -((j - 1 : ℕ) : ℝ) := by rw [Nat.cast_sub (by omega), Nat.cast_one]; ring
      have hBr_pos : 0 < labelBracket y₀ := by dsimp only [labelBracket]; exact Real.sqrt_pos.2 (by positivity)
      rw [hExp, Real.rpow_neg hBr_pos.le, Real.rpow_natCast, ← div_eq_mul_inv, le_div_iff₀ (pow_pos hBr_pos _),
        mul_comm]
      have hk : (⟨j - 1, by omega⟩ : Fin 4).val = j - 1 := rfl
      have hW := weighted_core_entry_le (J := iteratedDeriv j (S_norm t₀) y₀)
        hEq_cut.symm (by linarith only [hζc_le1]) hCore_j ⟨j - 1, by omega⟩
      dsimp only at hW
      rw [abs_mul, abs_of_nonneg (pow_nonneg hBr_pos.le _)] at hW
      have hV_ge : 2 * N_core ≤ P.V := by
        have hExp1 : 1 ≤ Real.exp (3 * (1 + 18 * B_drift) / 20 + 1) :=
          Real.one_le_exp (by positivity)
        have h1 : 2 * N_core ≤ Real.exp (3 * (1 + 18 * B_drift) / 20 + 1) * N₀ :=
          (le_max_right (3 / 2 : ℝ) (2 * N_core)).trans
            (le_mul_of_one_le_left (by positivity) hExp1)
        exact h1.trans ((le_max_right _ _).trans hV)
      exact hW.trans (by nlinarith only [hV_ge, pow_nonneg hBr_pos.le (j - 1)])
    let u₀ : ℝ := σ_fn t₀
    have hu₀_mem : u₀ ∈ Icc 0 σ := hClock.2.2.2.1 ht₀
    have hτu₀ : τ u₀ = t₀ := hClock.2.2.2.2.2.1 t₀ ht₀
    let s₀ : ℝ := rawNeckInverse deltaZero H center m (a - r) (b' + r) t₀ y₀
    have hs₀_raw_ab : s₀ = rawNeckInverse deltaZero H center m a b' t₀ y₀ :=
      (hCol.2.2.2.2.2.2.2.2.2.1 t₀ ht₀ y₀ hy₀).2.2.2.1
    have hs₀_mem : s₀ ∈ Icc a b' := by
      have hy₀_col : y₀ ∈ Icc (Lf' t₀) (Rf' t₀) :=
        ⟨(hCol.2.2.2.2.2.2.2.2.1 t₀ ht₀).1.le.trans hy₀.1, hy₀.2.trans (hCol.2.2.2.2.2.2.2.2.1 t₀ ht₀).2.2.2.le⟩
      have hs₀_col : s₀ ∈ Icc (a - r) (b' + r) := hJets_col.rawMapsTo t₀ ht₀ hy₀_col
      have hFwd_eq : signedForward deltaZero H center m t₀ s₀ = y₀ :=
        hJets_col.rawRightInverse t₀ ht₀ hy₀_col
      refine ⟨le_of_not_gt fun hLt => ?_, le_of_not_gt fun hGt => ?_⟩
      · have hL : signedForward deltaZero H center m t₀ s₀ < Lf t₀ :=
          hJets_col.strictMono t₀ ht₀ hs₀_col ⟨by linarith only [hr], by linarith only [hReg.interior t₀ ht₀ |>.1, hReg.interior t₀ ht₀ |>.2, hr]⟩ hLt
        rw [hFwd_eq] at hL
        linarith only [hL, hy₀.1]
      · have hR : Rf t₀ < signedForward deltaZero H center m t₀ s₀ :=
          hJets_col.strictMono t₀ ht₀ ⟨by linarith only [hReg.interior t₀ ht₀ |>.1, hReg.interior t₀ ht₀ |>.2, hr], by linarith only [hr]⟩ hs₀_col hGt
        rw [hFwd_eq] at hR
        linarith only [hR, hy₀.2]
    have hFwd_u₀ : signedForward deltaZero H center m (τ u₀) s₀ = y₀ := by
      rw [hτu₀]
      have hy₀_col : y₀ ∈ Icc (Lf' t₀) (Rf' t₀) :=
        ⟨(hCol.2.2.2.2.2.2.2.2.1 t₀ ht₀).1.le.trans hy₀.1, hy₀.2.trans (hCol.2.2.2.2.2.2.2.2.1 t₀ ht₀).2.2.2.le⟩
      exact hJets_col.rawRightInverse t₀ ht₀ hy₀_col
    have hMap_τ_u₀ : MapsTo τ (Icc 0 u₀) (Icc 0 tb) := fun u hu =>
      hClock.2.2.2.2.1 ⟨hu.1, hu.2.trans hu₀_mem.2⟩
    have hτ_cont_u₀ : ContinuousOn τ (Icc 0 u₀) :=
      hClock.2.2.1.mono (Icc_subset_Icc_right hu₀_mem.2)
    have hΛ_cont : ContinuousOn (fun u => signedForward deltaZero H center m (τ u) s₀) (Icc 0 u₀) :=
      continuousOn_signedForward_clock hH_jets hCol.1 hCol.2.1 (fun t ht => (hCol.2.2.2.1 t ht).1)
        hm_eq hMin hτ_cont_u₀ hMap_τ_u₀ s₀
    let Λ_char : ℝ → ℝ := fun u => signedForward deltaZero H center m (τ u) s₀
    let J_char : Fin 4 → ℝ → ℝ := fun i u => iteratedDeriv (i.val + 1) (S_norm (τ u)) (Λ_char u)
    let D_fun : ℝ → ℝ := fun u => C_W * S06.Prop01.neckParameter phys u ^ (1 / 2 : ℝ)
    have hD_cont : ContinuousOn D_fun (Icc 0 u₀) := by
      have hm_u : ContinuousOn (fun u => phys.m u) (Icc 0 u₀) :=
        hPref.mass_continuous.mono (Icc_subset_Icc_right hu₀_mem.2)
      have hl_u : ContinuousOn (fun u => phys.l u) (Icc 0 u₀) :=
        hPref.scale_continuous.mono (Icc_subset_Icc_right hu₀_mem.2)
      have hNp_cont : ContinuousOn (S06.Prop01.neckParameter phys) (Icc 0 u₀) := by
        unfold S06.Prop01.neckParameter
        exact (hm_u.pow 3).div hl_u fun u hu =>
          (hCol.2.2.2.1 _ (hMap_τ_u₀ hu)).2.ne'
      exact continuousOn_const.mul (hNp_cont.rpow_const fun _ _ => Or.inr (by norm_num))
    have hD_nn : ∀ u ∈ Icc 0 u₀, 0 ≤ D_fun u := fun _ _ =>
      mul_nonneg hCW_nn (Real.rpow_nonneg (div_nonneg (pow_nonneg (hCol.2.2.2.1 _ (hMap_τ_u₀ ‹_›)).1.le 3)
        (hCol.2.2.2.1 _ (hMap_τ_u₀ ‹_›)).2.le) _)
    have hpC : ContinuousOn phys.tension (Icc 0 u₀) :=
      hPref.tension_continuous.mono (Icc_subset_Icc_right hu₀_mem.2)
    have hMC : ContinuousOn phys.M₁ (Icc 0 u₀) :=
      hPref.modulation_continuous.mono (Icc_subset_Icc_right hu₀_mem.2)
    have hp_int : (∫ u in (0 : ℝ)..u₀, |phys.tension u|) ≤ 3 / 20 := by
      have hP_sub := hPref.tension_bound
      exact BootstrapNeckDecay.integral_abs_tension_le_three_twentieths hu₀_mem.1 weight_spec.1 hηp_le
        hpC (fun r hr => hP_sub r ⟨hr.1, hr.2.trans hu₀_mem.2⟩)
    have hRes_int : (∫ u in (0 : ℝ)..u₀, |phys.M₁ u| + D_fun u) ≤ 1 / 20 := by
      have hMod_le : (∫ u in (0 : ℝ)..u₀, |phys.M₁ u|) ≤ phys.εM / (2 * gammaC) := by
        simpa only [BootstrapContinuationScalar.modulationIntegral] using
          hPref.modulation_integral_bound u₀ hu₀_mem
      have hD_le : (∫ u in (0 : ℝ)..u₀, D_fun u) ≤ C_W * B_neck ^ (1 / 2 : ℝ) / ((1 / 2) * gammaC) := by
        have hBud := integral_signed_forcing_budget (εN := S06.Prop01.neckParameter phys)
          (M₁ := fun _ => (0 : ℝ)) (D_W := D_fun) le_rfl hu₀_mem.1 le_rfl hBn_nn le_rfl hCW_nn
          gammaC_pos (by norm_num) continuousOn_const hD_cont
          (fun u hu => div_nonneg (pow_nonneg (hCol.2.2.2.1 _ (hMap_τ_u₀ hu)).1.le 3)
            (hCol.2.2.2.1 _ (hMap_τ_u₀ hu)).2.le)
          (fun u hu => hNeck_decay u ⟨hu.1, hu.2.trans hu₀_mem.2⟩)
          hD_nn (fun _ _ => by simp) (fun _ _ => le_rfl)
        simpa only [abs_zero, zero_add, zero_mul, zero_div] using hBud
      have hI1 : IntervalIntegrable (fun u => |phys.M₁ u|) volume 0 u₀ :=
        hMC.abs.intervalIntegrable_of_Icc hu₀_mem.1
      have hI2 : IntervalIntegrable D_fun volume 0 u₀ :=
        hD_cont.intervalIntegrable_of_Icc hu₀_mem.1
      have hAdd := intervalIntegral.integral_add hI1 hI2
      rw [hAdd]
      linarith only [hMod_le, hD_le, hBudget]
    have hInitNeck' : Prop01Bootstrap.IsInitialSublevelNeck (labelHeight h Z 0) c (a - S_per / 4) S_per a b' :=
      hS_per ▸ hInitNeck
    have hInit_id := initial_signed_neck_identities (L₁ := L₁) hs hc hInitB hRed hEv0 htb
      htb_life hS_per hS_pos hb_gap hr hrS hInitNeck' hm_eq hH_jets hPos hMin hReg hReg_col
    have hΛ0_mem : Λ_char 0 ∈ Icc (-heightCoordinate deltaZero (c / f.val.minHeight))
        (heightCoordinate deltaZero (c / f.val.minHeight)) := by
      have h0_Icc : (0 : ℝ) ∈ Icc 0 tb := ⟨le_rfl, htb⟩
      have hτ0 : τ 0 = 0 := hClock.2.2.2.2.2.2.2.1
      dsimp only [Λ_char]; rw [hτ0]
      have hLo : Lf 0 ≤ signedForward deltaZero H center m 0 s₀ := by
        rcases eq_or_lt_of_le hs₀_mem.1 with h_eq | h_lt
        · rw [← h_eq]; rfl
        · exact (hJets_col.strictMono 0 h0_Icc
            ⟨by linarith only [(hReg.interior 0 h0_Icc).1, (hReg.interior 0 h0_Icc).2, hr],
             by linarith only [(hReg.interior 0 h0_Icc).1, (hReg.interior 0 h0_Icc).2, hr]⟩
            ⟨by linarith only [hs₀_mem.1, hr], by linarith only [hs₀_mem.2, hr]⟩ h_lt).le
      have hHi : signedForward deltaZero H center m 0 s₀ ≤ Rf 0 := by
        rcases eq_or_lt_of_le hs₀_mem.2 with h_eq | h_lt
        · rw [h_eq]; rfl
        · exact (hJets_col.strictMono 0 h0_Icc
            ⟨by linarith only [hs₀_mem.1, hr], by linarith only [hs₀_mem.2, hr]⟩
            ⟨by linarith only [(hReg.interior 0 h0_Icc).1, (hReg.interior 0 h0_Icc).2, hr],
             by linarith only [(hReg.interior 0 h0_Icc).1, (hReg.interior 0 h0_Icc).2, hr]⟩ h_lt).le
      dsimp only [Lf, H, m] at hLo
      dsimp only [Rf, H, m] at hHi
      rw [hInit_id.1] at hLo
      rw [hInit_id.2.1] at hHi
      exact ⟨hLo, hHi⟩
    have hS0_eq : ∀ j : ℕ, 1 ≤ j → j ≤ 4 →
        iteratedDeriv j (S_norm 0) (Λ_char 0) = iteratedDeriv j e.symm (Λ_char 0) := by
      intro j hj1 hj4
      let L₀ := heightCoordinate deltaZero (c / f.val.minHeight)
      have hL₀_pos : 0 < L₀ := hInitB.signed_geometry.radius_pos
      have h0_Icc : (0 : ℝ) ∈ Icc 0 tb := ⟨le_rfl, htb⟩
      have hCol0 := hCol.2.2.2.2.2.2.2.2.1 0 h0_Icc
      rw [hInit_id.1] at hCol0
      rw [hInit_id.2.1] at hCol0
      have hS_cd0 : ContDiffAt ℝ 4 (S_norm 0) (Λ_char 0) :=
        (hJets_col.rawContDiff 0 h0_Icc |>.sub contDiffOn_const |>.div_const _).contDiffAt
          (Icc_mem_nhds (hCol0.1.trans_le hΛ0_mem.1) (hΛ0_mem.2.trans_lt hCol0.2.2.2))
      have hUd0 : UniqueDiffOn ℝ (Icc (-L₀) L₀) := uniqueDiffOn_Icc (by linarith only [hL₀_pos])
      have hEq0 : EqOn (S_norm 0) e.symm (Icc (-L₀) L₀) := hInit_id.2.2
      rw [← iteratedDerivWithin_eq_iteratedDeriv hUd0 (hS_cd0.of_le (by exact_mod_cast hj4)) hΛ0_mem]
      · rw [iteratedDerivWithin_congr hEq0 hΛ0_mem]
        exact iteratedDerivWithin_eq_iteratedDeriv hUd0
          (hInitB.inverse_smooth.contDiffAt.of_le (by exact_mod_cast hj4)) hΛ0_mem
    have hInitSlope : J_char 0 0 ∈ Icc (2 / 3 : ℝ) (3 / 2) := by
      dsimp only [J_char]
      have hτ0 : τ 0 = 0 := hClock.2.2.2.2.2.2.2.1
      rw [hτ0, Fin.val_zero, zero_add, hS0_eq 1 le_rfl (by norm_num), iteratedDeriv_one]
      have hB0 := hInitB.signed_geometry.inverse_jet_bounds (Λ_char 0) hΛ0_mem
      exact ⟨hB0.1.le, hB0.2.1.le⟩
    have hInitJets : ∀ i : Fin 4, |labelBracket (Λ_char 0) ^ i.val * J_char i 0| ≤ 3 / 2 := by
      intro i
      dsimp only [J_char]
      have hτ0 : τ 0 = 0 := hClock.2.2.2.2.2.2.2.1
      rw [hτ0, hS0_eq (i.val + 1) (by omega) (by omega)]
      have hB0 := hInitB.signed_geometry.inverse_jet_bounds (Λ_char 0) hΛ0_mem
      rcases Nat.eq_zero_or_pos i.val with hi0 | hi_pos
      · rw [hi0, pow_zero, one_mul, zero_add, iteratedDeriv_one]
        rw [abs_le]
        exact ⟨by linarith only [hB0.1], by linarith only [hB0.2.1]⟩
      · have h2 : 2 ≤ i.val + 1 := by omega
        have h4 : i.val + 1 ≤ 4 := by omega
        have hBd := (hB0.2.2 (i.val + 1) h2 h4).le
        have hBr_nn : 0 ≤ labelBracket (Λ_char 0) := by dsimp only [labelBracket]; positivity
        rw [abs_mul, abs_of_nonneg (pow_nonneg hBr_nn _)]
        simpa only [Nat.add_sub_cancel] using hBd.trans (by norm_num : (1 / 2 : ℝ) ≤ 3 / 2)
    have hCoreSlope : ∀ u ∈ Icc 0 u₀, |Λ_char u| = ζc / 16 → J_char 0 u ∈ Icc (2 / 3 : ℝ) (3 / 2) := by
      intro u hu hEq_u
      have hMem : Λ_char u ∈ Icc (-ζc / 16) (ζc / 16) := by
        have := abs_le.mp hEq_u.le
        exact ⟨by linarith only [this.1], this.2⟩
      have hS := (hCore_t (τ u) (hMap_τ_u₀ hu)).1 (Λ_char u) hMem
      dsimp only [J_char]
      rwa [Fin.val_zero, zero_add, iteratedDeriv_one]
    have hCoreJets : ∀ u ∈ Icc 0 u₀, |Λ_char u| = ζc / 16 → ∀ i : Fin 4, |J_char i u| ≤ N_core := by
      intro u hu hEq_u i
      have hMem : Λ_char u ∈ Icc (-ζc / 16) (ζc / 16) := by
        have := abs_le.mp hEq_u.le
        exact ⟨by linarith only [this.1], this.2⟩
      exact (hCore_t (τ u) (hMap_τ_u₀ hu)).2 (Λ_char u) hMem hEq_u (i.val + 1) ⟨by omega, by omega⟩
    obtain ⟨a_ent, ha_mem, _, hOutside, ha_slope, ha_jets, hp_seg, hRes_seg⟩ :=
      exists_signed_entry_data hu₀_mem.1 (by linarith only [hζc_le1]) hΛ_cont (by rwa [hFwd_u₀])
        hpC hMC hD_cont hD_nn hp_int hRes_int hInitSlope hInitJets hCoreSlope hCoreJets
    rcases eq_or_lt_of_le ha_mem.2 with ha_eq | hau
    · refine ⟨?_, ?_⟩
      · rw [hS_ab_eq t₀ ht₀ 1 (by norm_num) y₀ hy₀, iteratedDeriv_one]
        have : deriv (S_norm t₀) y₀ = J_char 0 a_ent := by
          dsimp only [J_char, Λ_char]
          rw [Fin.val_zero, zero_add, iteratedDeriv_one, ha_eq, hFwd_u₀, hτu₀]
        rw [this]
        exact ⟨by linarith only [ha_slope.1], by linarith only [ha_slope.2]⟩
      · rintro j ⟨hj2, hj4⟩
        rw [hS_ab_eq t₀ ht₀ j hj4 y₀ hy₀]
        have hExp : 1 - (j : ℝ) = -((j - 1 : ℕ) : ℝ) := by rw [Nat.cast_sub (by omega), Nat.cast_one]; ring
        have hBr_pos : 0 < labelBracket y₀ := by dsimp only [labelBracket]; exact Real.sqrt_pos.2 (by positivity)
        rw [hExp, Real.rpow_neg hBr_pos.le, Real.rpow_natCast, ← div_eq_mul_inv, le_div_iff₀ (pow_pos hBr_pos _),
          mul_comm]
        have hj_eq : (⟨j - 1, by omega⟩ : Fin 4).val + 1 = j := by dsimp; omega
        have hJ := ha_jets ⟨j - 1, by omega⟩
        dsimp only [J_char, Λ_char] at hJ
        rw [hj_eq, ha_eq, hFwd_u₀, hτu₀, abs_mul, abs_of_nonneg (pow_nonneg hBr_pos.le _)] at hJ
        have hN₀_le : N₀ ≤ P.V := by
          have hExp1 : 1 ≤ Real.exp (3 * (1 + 18 * B_drift) / 20 + 1) := Real.one_le_exp (by positivity)
          exact (le_mul_of_one_le_left (by positivity) hExp1).trans ((le_max_right _ _).trans hV)
        exact hJ.trans hN₀_le
    · let clamp : ℝ → ℝ := fun u => max a_ent (min u₀ u)
      let W_seg : ℝ → ℝ → ℝ := fun u z => chartSignedForcing phys (clamp u) z
      let L_seg : ℝ → ℝ → ℝ := fun u s =>
        signedForward deltaZero H center m (τ (clamp u)) s
      let S_seg : ℝ → ℝ → ℝ := fun u z => S_norm (τ u) z
      let slopeScale : ℝ → ℝ := fun u => (phys.l u)⁻¹
      let intercept : ℝ → ℝ := fun u => -center (τ u) / phys.l u
      have hSep : ∃ δ₁ > (0 : ℝ), ∀ u ∈ Icc a_ent u₀, δ₁ ≤ |s₀ - center (τ u)| := by
        have hCont_sep : ContinuousOn (fun u => |s₀ - center (τ u)|) (Icc a_ent u₀) :=
          (continuousOn_const.sub
            (hCol.1.comp (hτ_cont_u₀.mono (Icc_subset_Icc_left ha_mem.1))
              (fun u hu => hMap_τ_u₀ ⟨ha_mem.1.trans hu.1, hu.2⟩))).abs
        have hNe : (Icc a_ent u₀).Nonempty := ⟨a_ent, left_mem_Icc.mpr hau.le⟩
        obtain ⟨u_min, hu_min, hIsMin⟩ := isCompact_Icc.exists_isMinOn hNe hCont_sep
        have hPos_min : 0 < |s₀ - center (τ u_min)| := by
          rw [abs_pos, sub_ne_zero]
          intro hEq
          have h0 : Λ_char u_min = 0 := by
            dsimp only [Λ_char, signedForward, H, m]
            have ht_m : τ u_min ∈ Icc 0 tb := hMap_τ_u₀ ⟨ha_mem.1.trans hu_min.1, hu_min.2⟩
            rw [hEq, ← hm_eq _ ht_m, div_self (hCol.2.2.2.1 _ ht_m).1.ne',
              AppF.Lemma06ChartLimit.signedChart_at_minimum]
          have hOut := hOutside u_min hu_min
          dsimp only [Λ_char] at h0
          rw [h0, abs_zero] at hOut
          linarith only [hζc.1, hOut]
        exact ⟨|s₀ - center (τ u_min)|, hPos_min, fun u hu => hIsMin hu⟩
      obtain ⟨δ₁, hδ₁_pos, hSep_bd⟩ := hSep
      let r_ball : ℝ := min r (δ₁ / 2)
      have hr_ball : 0 < r_ball := lt_min hr (half_pos hδ₁_pos)
      have hBall_sub : ∀ y ∈ Metric.ball s₀ r_ball, y ∈ Ioo (a - r) (b' + r) := by
        intro y hy
        rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hy
        have hrr : r_ball ≤ r := min_le_left _ _
        exact ⟨by linarith only [hy.1, hrr, hs₀_mem.1], by linarith only [hy.2, hrr, hs₀_mem.2]⟩
      have hBall_ne_center : ∀ u ∈ Icc a_ent u₀, ∀ y ∈ Metric.ball s₀ r_ball, y ≠ center (τ u) := by
        intro u hu y hy hEq
        rw [Metric.mem_ball, Real.dist_eq] at hy
        have h1 : |s₀ - center (τ u)| ≤ |y - s₀| + |y - center (τ u)| := by
          calc |s₀ - center (τ u)| = |(y - center (τ u)) - (y - s₀)| := by congr 1; ring
            _ ≤ |y - center (τ u)| + |y - s₀| := abs_sub _ _
            _ = |y - s₀| + |y - center (τ u)| := add_comm _ _
        rw [hEq, sub_self, abs_zero, add_zero] at h1
        rw [hEq] at hy
        have h2 := (hSep_bd u hu).trans h1
        have h3 : r_ball ≤ δ₁ / 2 := min_le_right _ _
        linarith only [h2, hy, h3, hδ₁_pos]
      have hClamp_eq : ∀ u ∈ Icc a_ent u₀, clamp u = u := fun u hu => by
        dsimp only [clamp]; rw [min_eq_right hu.2, max_eq_right hu.1]
      have hIcc_sub_σ : Icc a_ent u₀ ⊆ Icc 0 σ := fun u hu =>
        ⟨ha_mem.1.trans hu.1, hu.2.trans hu₀_mem.2⟩
      have hMaps_seg : MapsTo τ (Icc a_ent u₀) (Icc 0 tb) := fun u hu => hMap_τ_u₀ ⟨ha_mem.1.trans hu.1, hu.2⟩
      have hL_jets : ContinuousSpatialJetsOn 4 (fun u : Icc a_ent u₀ => L_seg u) (univ ×ˢ Metric.ball s₀ r_ball) := by
        let g_map : Icc a_ent u₀ → Icc (0 : ℝ) tb := fun u => ⟨τ u.1, hMaps_seg u.2⟩
        have hg_cont : Continuous g_map := by
          have hτ_on : ContinuousOn τ (Icc a_ent u₀) := hClock.2.2.1.mono hIcc_sub_σ
          exact (continuousOn_iff_continuous_domRestrict.mp hτ_on).subtype_mk _
        have hPB := continuousSpatialJetsOn_timePullback hCol_fwd hg_cont
          (fun y hy => Ioo_subset_Icc_self (hBall_sub y hy))
        refine ⟨fun p hp => ?_, fun j hj => ?_⟩
        · have hEq_fn : L_seg p.1.1 = signedForward deltaZero H center m (g_map p.1).1 := by
            dsimp only [L_seg, g_map]; rw [hClamp_eq p.1.1 p.1.2]
          change ContDiffAt ℝ 4 (L_seg p.1.1) p.2
          rw [hEq_fn]
          exact hPB.1 p hp
        · refine (hPB.2 j hj).congr fun p _ => ?_
          have hEq_fn : L_seg p.1.1 = signedForward deltaZero H center m (g_map p.1).1 := by
            dsimp only [L_seg, g_map]; rw [hClamp_eq p.1.1 p.1.2]
          change iteratedDeriv j (L_seg p.1.1) p.2 = _
          rw [hEq_fn]
      have hL_range_in : ∀ u ∈ Icc a_ent u₀, ∀ y ∈ Metric.ball s₀ r_ball,
          L_seg u y ∈ Ioo (Lf' (τ u)) (Rf' (τ u)) ∧ L_seg u y ≠ 0 := by
        intro u hu y hy
        have ht := hMaps_seg hu
        have hy_col : y ∈ Ioo (a - r) (b' + r) := hBall_sub y hy
        have hL_eq : L_seg u y = signedForward deltaZero H center m (τ u) y := by
          dsimp only [L_seg]; rw [hClamp_eq u hu]
        have hLo : Lf' (τ u) < L_seg u y := by
          rw [hL_eq]
          exact hJets_col.strictMono (τ u) ht ⟨le_rfl, by linarith only [(hReg.interior _ ht).1, (hReg.interior _ ht).2, hr]⟩
            (Ioo_subset_Icc_self hy_col) hy_col.1
        have hHi : L_seg u y < Rf' (τ u) := by
          rw [hL_eq]
          exact hJets_col.strictMono (τ u) ht (Ioo_subset_Icc_self hy_col)
            ⟨by linarith only [(hReg.interior _ ht).1, (hReg.interior _ ht).2, hr], le_rfl⟩ hy_col.2
        have hNz : L_seg u y ≠ 0 := by
          intro h0
          have hS0_fwd : signedForward deltaZero H center m (τ u) (center (τ u)) = 0 := by
            dsimp only [signedForward, H]
            rw [← hm_eq _ ht, div_self (hCol.2.2.2.1 _ ht).1.ne',
              AppF.Lemma06ChartLimit.signedChart_at_minimum]
          rw [hL_eq, ← hS0_fwd] at h0
          have hInj := (hJets_col.strictMono (τ u) ht).injOn
            (Ioo_subset_Icc_self hy_col)
            ⟨by linarith only [(hReg.interior _ ht).1, hr], by linarith only [(hReg.interior _ ht).2, hr]⟩
            h0
          exact hBall_ne_center u hu y hy hInj
        exact ⟨⟨hLo, hHi⟩, hNz⟩
      have hForc_cont := local_signed_forcing_continuous (c := c) (CF := CF) hL₁ hε htb hS_pos hb_gap hr hrS htb_life
        center hmC_life hmPos_life hm_eq hH_jets hE_jets hPos hMin hReg hReg_col
        ha_mem.1 hau hu₀_mem.2 (div_pos hζc.1 (by norm_num)) hs₀_mem hOutside
      have hW_at : ∀ u ∈ Icc a_ent u₀, ContDiffAt ℝ 4 (W_seg u) (L_seg u s₀) := hForc_cont.1
      have hW_cont : ∀ j ≤ 4, ContinuousOn (fun u => iteratedDeriv j (W_seg u) (L_seg u s₀)) (Icc a_ent u₀) :=
        hForc_cont.2
      have hE_joint : ContinuousSpatialJetsOn 4 (fun t : Icc (0 : ℝ) tb => E t) univ :=
        (ContinuousSpatialJetsOn.of_joint hE_jets).of_le (by norm_num)
      have hFlux_jets : ContinuousSpatialJetsOn 4
          (fun (u : Icc a_ent u₀) y => velocity phys.tension W_seg u (L_seg u y))
          (univ ×ˢ Metric.ball s₀ r_ball) := by
        have hτ_on : ContinuousOn τ (Icc a_ent u₀) := hClock.2.2.1.mono hIcc_sub_σ
        refine continuousSpatialJetsOn_signedVelocity hτ_on hMaps_seg
          (hpC.mono (Icc_subset_Icc_left ha_mem.1)) hCol.1 hCol.2.1
          (fun t ht => (hCol.2.2.2.1 t ht).1) hE_joint hL_jets
          (fun u hu y hy => (hL_range_in u hu y hy).2) ?_
        intro u hu y hy
        have ht := hMaps_seg hu
        obtain ⟨_hInt, hNz⟩ := hL_range_in u hu y hy
        have hS0 : S_norm (τ u) 0 = 0 := by
          have hFwd0 : signedForward deltaZero H center m (τ u) (center (τ u)) = 0 := by
            dsimp only [signedForward, H]
            rw [← hm_eq _ ht, div_self (hCol.2.2.2.1 _ ht).1.ne',
              AppF.Lemma06ChartLimit.signedChart_at_minimum]
          have hRaw0 := hJets_col.rawLeftInverse (τ u) ht
            (Ioo_subset_Icc_self (hCol.2.2.2.2.2.2.1.centerInterior _ ht))
          rw [hFwd0] at hRaw0
          dsimp only [S_norm, normalizedNeckInverse]; rw [hRaw0, sub_self, zero_div]
        have hRaw_y : rawNeckInverse deltaZero H center m (a - r) (b' + r) (τ u) (L_seg u y) = y := by
          dsimp only [L_seg]; rw [hClamp_eq u hu]
          exact hJets_col.rawLeftInverse (τ u) ht (Ioo_subset_Icc_self (hBall_sub y hy))
        have hCoord_y : phys.coordinate u (L_seg u y) = y := by
          have hl0 : ℓ (τ u) ≠ 0 := (hCol.2.2.2.1 _ ht).2.ne'
          change center (τ u) + ℓ (τ u) * ((rawNeckInverse deltaZero H center m (a - r) (b' + r) (τ u) (L_seg u y) - center (τ u)) / ℓ (τ u)) = y
          rw [hRaw_y, mul_div_cancel₀ _ hl0]
          ring
        have hCoord_0 : phys.coordinate u 0 = center (τ u) := by
          change center (τ u) + ℓ (τ u) * S_norm (τ u) 0 = center (τ u)
          rw [hS0, mul_zero, add_zero]
        dsimp only [velocity, W_seg]; rw [hClamp_eq u hu]
        dsimp only [chartSignedForcing, signedForcing]
        rw [dslope_of_ne _ hNz, slope_def_field, sub_zero]
        dsimp only [chartForcingInput]
        rw [hCoord_y, hCoord_0]
        change responseRate deltaZero * L_seg u y + phys.tension u * selectedDrift (L_seg u y) +
            forcingFactor deltaZero two_lt_deltaZero (L_seg u y) *
              ((E (τ u) y / m (τ u) - E (τ u) (center (τ u)) / m (τ u)) / L_seg u y) =
          responseRate deltaZero * L_seg u y + phys.tension u * selectedDrift (L_seg u y) +
            (forcingFactor deltaZero two_lt_deltaZero (L_seg u y) / L_seg u y) *
              ((E (τ u) y + (-1) * E (τ u) (center (τ u))) * (m (τ u))⁻¹)
        ring
      have hS_at : ∀ u ∈ Icc a_ent u₀, ContDiffAt ℝ 4 (S_seg u) (L_seg u s₀) := fun u hu => by
        have ht := hMaps_seg hu
        have hInt := (hL_range_in u hu s₀ (Metric.mem_ball_self hr_ball)).1
        exact (hJets_col.rawContDiff (τ u) ht |>.sub contDiffOn_const |>.div_const _).contDiffAt
          (Icc_mem_nhds hInt.1 hInt.2)
      have hAffine : ∀ u ∈ Icc a_ent u₀, S_seg u ∘ L_seg u =ᶠ[𝓝 s₀] fun y => slopeScale u * y + intercept u := by
        intro u hu
        have ht := hMaps_seg hu
        filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr_ball)] with y hy
        dsimp only [Function.comp_def, S_seg, L_seg, slopeScale, intercept]
        rw [hClamp_eq u hu]
        have hRaw_y : rawNeckInverse deltaZero H center m (a - r) (b' + r) (τ u)
            (signedForward deltaZero H center m (τ u) y) = y :=
          hJets_col.rawLeftInverse (τ u) ht (Ioo_subset_Icc_self (hBall_sub y hy))
        change (rawNeckInverse deltaZero H center m (a - r) (b' + r) (τ u)
            (signedForward deltaZero H center m (τ u) y) - center (τ u)) / ℓ (τ u) =
          (phys.l u)⁻¹ * y + -center (τ u) / phys.l u
        rw [hRaw_y]
        have hl_eq : phys.l u = ℓ (τ u) := rfl
        rw [hl_eq]
        ring
      have hScale₀ : ∀ u ∈ Icc a_ent u₀, slopeScale u ≠ 0 := fun u hu =>
        inv_ne_zero (hCol.2.2.2.1 _ (hMaps_seg hu)).2.ne'
      have hσ_pos : 0 < σ := hu₀_mem.2.trans_lt' (ha_mem.1.trans_lt hau)
      obtain ⟨dc, dm, dl, hdc_cont, hdm_cont, hdl_cont, hCol_der⟩ := hCol_deriv
      have hClock_full := hasDerivWithinAt_inverseMinimumClock_full htb_life hmC_life hmPos_life
      have hm_full_der : ∀ u ∈ Icc 0 σ,
          HasDerivWithinAt (fun v => m (τ v))
            ((-(qOfDelta deltaZero - 1) - phys.tension u) * m (τ u)) (Icc 0 σ) u := by
        have hLHS_cont : ContinuousOn (fun u => dm (τ u) * (6 * m (τ u))) (Icc 0 σ) :=
          (hdm_cont.comp hClock.2.2.1 hClock.2.2.2.2.1).mul
            (continuousOn_const.mul (hCol.2.1.comp hClock.2.2.1 hClock.2.2.2.2.1))
        have hRHS_cont : ContinuousOn (fun u => (-(qOfDelta deltaZero - 1) - phys.tension u) * m (τ u)) (Icc 0 σ) :=
          (continuousOn_const.sub hPref.tension_continuous).mul
            (hCol.2.1.comp hClock.2.2.1 hClock.2.2.2.2.1)
        have hEq_Ioo : EqOn (fun u => dm (τ u) * (6 * m (τ u)))
            (fun u => (-(qOfDelta deltaZero - 1) - phys.tension u) * m (τ u)) (Ioo 0 σ) := by
          intro u hu
          have hd1 := ((hCol_der (τ u) (hClock.2.2.2.2.1 (Ioo_subset_Icc_self hu))).2.1).comp u
            (hClock_full u (Ioo_subset_Icc_self hu)) hClock.2.2.2.2.1
          have hd2 := (hLaws u hu).2.2.2.2.1.hasDerivWithinAt (s := Icc 0 σ)
          have hU := (uniqueDiffOn_Icc hσ_pos u (Ioo_subset_Icc_self hu)).eq hd1 hd2
          have hEqVal : dm (τ u) * (6 * m (τ u)) = (-(qOfDelta deltaZero - 1) - phys.tension u) * m (τ u) := by
            have h1 := congrArg (fun L : ℝ →L[ℝ] ℝ => L 1) hU
            simp only [ContinuousLinearMap.toSpanSingleton_apply, one_smul] at h1
            exact h1
          exact hEqVal
        have hEq_Icc : EqOn (fun u => dm (τ u) * (6 * m (τ u)))
            (fun u => (-(qOfDelta deltaZero - 1) - phys.tension u) * m (τ u)) (Icc 0 σ) := by
          intro u hu
          have hNe : (𝓝[Ioo 0 σ] u).NeBot :=
            mem_closure_iff_nhdsWithin_neBot.mp (by rw [closure_Ioo hσ_pos.ne]; exact hu)
          have hT1 : Tendsto (fun v => dm (τ v) * (6 * m (τ v))) (𝓝[Ioo 0 σ] u)
              (𝓝 (dm (τ u) * (6 * m (τ u)))) :=
            (hLHS_cont.continuousWithinAt hu).mono_left (nhdsWithin_mono _ Ioo_subset_Icc_self)
          have hT2 : Tendsto (fun v => dm (τ v) * (6 * m (τ v))) (𝓝[Ioo 0 σ] u)
              (𝓝 ((-(qOfDelta deltaZero - 1) - phys.tension u) * m (τ u))) :=
            ((hRHS_cont.continuousWithinAt hu).mono_left (nhdsWithin_mono _ Ioo_subset_Icc_self)).congr'
              (eventually_of_mem self_mem_nhdsWithin fun v hv => (hEq_Ioo hv).symm)
          exact tendsto_nhds_unique hT1 hT2
        intro u hu
        have hd1 := ((hCol_der (τ u) (hClock.2.2.2.2.1 hu)).2.1).comp u
          (hClock_full u hu) hClock.2.2.2.2.1
        exact hd1.congr_deriv (hEq_Icc hu)
      have hl_full_der : ∀ u ∈ Icc 0 σ,
          HasDerivWithinAt (fun v => ℓ (τ v))
            ((-responseRate deltaZero - phys.tension u - phys.M₁ u) * ℓ (τ u)) (Icc 0 σ) u := by
        have hLHS_cont : ContinuousOn (fun u => dl (τ u) * (6 * m (τ u))) (Icc 0 σ) :=
          (hdl_cont.comp hClock.2.2.1 hClock.2.2.2.2.1).mul
            (continuousOn_const.mul (hCol.2.1.comp hClock.2.2.1 hClock.2.2.2.2.1))
        have hRHS_cont : ContinuousOn
            (fun u => (-responseRate deltaZero - phys.tension u - phys.M₁ u) * ℓ (τ u)) (Icc 0 σ) :=
          ((continuousOn_const.sub hPref.tension_continuous).sub hPref.modulation_continuous).mul
            (hCol.2.2.1.comp hClock.2.2.1 hClock.2.2.2.2.1)
        have hEq_Ioo : EqOn (fun u => dl (τ u) * (6 * m (τ u)))
            (fun u => (-responseRate deltaZero - phys.tension u - phys.M₁ u) * ℓ (τ u)) (Ioo 0 σ) := by
          intro u hu
          have hd1 := ((hCol_der (τ u) (hClock.2.2.2.2.1 (Ioo_subset_Icc_self hu))).2.2).comp u
            (hClock_full u (Ioo_subset_Icc_self hu)) hClock.2.2.2.2.1
          have hd2 := (hLaws u hu).2.2.2.2.2.2.1.hasDerivWithinAt (s := Icc 0 σ)
          have hU := (uniqueDiffOn_Icc hσ_pos u (Ioo_subset_Icc_self hu)).eq hd1 hd2
          have hEqVal : dl (τ u) * (6 * m (τ u)) =
              (-responseRate deltaZero - phys.tension u - phys.M₁ u) * ℓ (τ u) := by
            have h1 := congrArg (fun L : ℝ →L[ℝ] ℝ => L 1) hU
            simp only [ContinuousLinearMap.toSpanSingleton_apply, one_smul] at h1
            exact h1
          exact hEqVal
        have hEq_Icc : EqOn (fun u => dl (τ u) * (6 * m (τ u)))
            (fun u => (-responseRate deltaZero - phys.tension u - phys.M₁ u) * ℓ (τ u)) (Icc 0 σ) := by
          intro u hu
          have hNe : (𝓝[Ioo 0 σ] u).NeBot :=
            mem_closure_iff_nhdsWithin_neBot.mp (by rw [closure_Ioo hσ_pos.ne]; exact hu)
          have hT1 : Tendsto (fun v => dl (τ v) * (6 * m (τ v))) (𝓝[Ioo 0 σ] u)
              (𝓝 (dl (τ u) * (6 * m (τ u)))) :=
            (hLHS_cont.continuousWithinAt hu).mono_left (nhdsWithin_mono _ Ioo_subset_Icc_self)
          have hT2 : Tendsto (fun v => dl (τ v) * (6 * m (τ v))) (𝓝[Ioo 0 σ] u)
              (𝓝 ((-responseRate deltaZero - phys.tension u - phys.M₁ u) * ℓ (τ u))) :=
            ((hRHS_cont.continuousWithinAt hu).mono_left (nhdsWithin_mono _ Ioo_subset_Icc_self)).congr'
              (eventually_of_mem self_mem_nhdsWithin fun v hv => (hEq_Ioo hv).symm)
          exact tendsto_nhds_unique hT1 hT2
        intro u hu
        have hd1 := ((hCol_der (τ u) (hClock.2.2.2.2.1 hu)).2.2).comp u
          (hClock_full u hu) hClock.2.2.2.2.1
        exact hd1.congr_deriv (hEq_Icc hu)
      have hScale_der : ∀ u ∈ Icc a_ent u₀,
          HasDerivWithinAt slopeScale ((responseRate deltaZero + phys.tension u + phys.M₁ u) * slopeScale u)
            (Icc a_ent u₀) u := by
        intro u hu
        have hInv := (hl_full_der u (hIcc_sub_σ hu)).inv (hCol.2.2.2.1 _ (hMaps_seg hu)).2.ne'
        have hMono := hInv.mono (Icc_subset_Icc (ha_mem.1.trans (le_refl _)) hu₀_mem.2)
        refine hMono.congr_deriv ?_
        dsimp only [slopeScale]
        have hl_eq : phys.l u = ℓ (τ u) := rfl
        rw [hl_eq]
        field_simp [(hCol.2.2.2.1 _ (hMaps_seg hu)).2.ne']
        ring
      have hFlow : ∀ u ∈ Icc a_ent u₀, ∀ y ∈ Metric.ball s₀ r_ball,
          HasDerivWithinAt (fun v => L_seg v y) (velocity phys.tension W_seg u (L_seg u y))
            (Icc a_ent u₀) u := by
        intro u hu y hy
        have ht := hMaps_seg hu
        have hy_col : y ∈ Icc (a - r) (b' + r) := Ioo_subset_Icc_self (hBall_sub y hy)
        have hSub_sub : Icc a_ent u₀ ⊆ Icc 0 σ := hIcc_sub_σ
        obtain ⟨f0, g0, hf0_cont, hg0_cont, hfg0, hf0_der⟩ :=
          hHeightTime 0 (by norm_num) (a - r) (b' + r) (by linarith only [hr, hb_gap, (hReg.interior _ ht).1, (hReg.interior _ ht).2])
        have hLif_sub : Icc (0 : ℝ) tb ⊆ lifespan T := fun _ hv =>
          ⟨hv.1, (WithTop.coe_le_coe.mpr hv.2).trans_lt htb_life.2⟩
        have hH_eval_der : ∀ t ∈ Icc (0 : ℝ) tb,
            HasDerivWithinAt (fun t' => H t' y)
              ((1 / 6 : ℝ) * (1 - (Tc t - E t y) / H t y)) (Icc 0 tb) t := by
          intro t' ht'
          have hDt := hf0_der t' (hLif_sub ht')
          let ev : C(Icc (a - r) (b' + r), ℝ) →L[ℝ] ℝ :=
            { toLinearMap :=
                { toFun := fun φ => φ ⟨y, hy_col⟩
                  map_add' := fun _ _ => rfl
                  map_smul' := fun _ _ => rfl }
              cont := continuous_eval.comp (continuous_id.prodMk continuous_const) }
          have hEv_at : HasDerivWithinAt (fun r => f0 r ⟨y, hy_col⟩) (g0 t' ⟨y, hy_col⟩) (Icc 0 tb) t' :=
            ev.hasFDerivAt.comp_hasDerivWithinAt t' (hDt.mono hLif_sub)
          have hEv_f : ∀ w ∈ Icc 0 tb, f0 w ⟨y, hy_col⟩ = H w y := fun w hw => by
            simpa only [iteratedDeriv_zero] using (hfg0 w (hLif_sub hw) ⟨y, hy_col⟩).1
          have hEv_g : g0 t' ⟨y, hy_col⟩ = (1 / 6 : ℝ) * (1 - (Tc t' - E t' y) / H t' y) := by
            simpa only [iteratedDeriv_zero] using (hfg0 t' (hLif_sub ht') ⟨y, hy_col⟩).2
          have hEv_der : HasDerivWithinAt (fun r => f0 r ⟨y, hy_col⟩)
              ((1 / 6 : ℝ) * (1 - (Tc t' - E t' y) / H t' y)) (Icc 0 tb) t' :=
            hEv_at.congr_deriv hEv_g
          refine hEv_der.congr_of_eventuallyEq ?_ (hEv_f t' ht').symm
          filter_upwards [self_mem_nhdsWithin] with w hw
          exact (hEv_f w hw).symm
        have hH_u_der : HasDerivWithinAt (fun v => H (τ v) y)
            (m (τ u) * (1 - (Tc (τ u) - E (τ u) y) / H (τ u) y)) (Icc a_ent u₀) u := by
          have hd := (hH_eval_der (τ u) ht).comp u ((hClock_full u (hIcc_sub_σ hu)).mono hIcc_sub_σ)
            hMaps_seg
          exact hd.congr_deriv (by ring)
        have hQ_u_der : HasDerivWithinAt (fun v => H (τ v) y / m (τ v))
            ((m (τ u) * (1 - (Tc (τ u) - E (τ u) y) / H (τ u) y) * m (τ u) -
              H (τ u) y * ((-(qOfDelta deltaZero - 1) - phys.tension u) * m (τ u))) / m (τ u) ^ 2)
            (Icc a_ent u₀) u :=
          hH_u_der.div ((hm_full_der u (hIcc_sub_σ hu)).mono hIcc_sub_σ) (hCol.2.2.2.1 _ ht).1.ne'
        have hComp_eq : ∀ v ∈ Icc a_ent u₀,
            profile deltaZero two_lt_deltaZero (L_seg v y) = H (τ v) y / m (τ v) := by
          intro v hv
          have ht_v := hMaps_seg hv
          dsimp only [L_seg]; rw [hClamp_eq v hv]
          have hm_v := (hCol.2.2.2.1 _ ht_v).1
          have hQ_ge1 : 1 ≤ H (τ v) y / m (τ v) :=
            (one_le_div hm_v).mpr (by rw [hm_eq _ ht_v]; exact hMin _ ht_v y)
          have hHC_nn : 0 ≤ heightCoordinate deltaZero (H (τ v) y / m (τ v)) :=
            heightCoordinate_nonneg_wide (one_lt_two.trans two_lt_deltaZero) hQ_ge1
          have hAbs_hc : heightCoordinate deltaZero (H (τ v) y / m (τ v)) =
              |signedForward deltaZero H center m (τ v) y| := by
            dsimp only [signedForward, AppF.Lemma06ChartLimit.signedChart]
            by_cases hlt : y < center (τ v)
            · simp [hlt, abs_neg, abs_of_nonneg hHC_nn]
            · simp [hlt, abs_of_nonneg hHC_nn]
          exact (eq_profile_of_heightCoordinate_eq two_lt_deltaZero hQ_ge1 hAbs_hc).symm
        have hL_diff : DifferentiableWithinAt ℝ (fun v => L_seg v y) (Icc a_ent u₀) u := by
          have hm_u := (hCol.2.2.2.1 _ ht).1
          have hGt1 : 1 < H (τ u) y / m (τ u) :=
            (one_lt_div hm_u).mpr (by
              rw [hm_eq _ ht]
              exact hCol.2.2.2.2.2.2.1.strictNeckMinimum (τ u) ht y hy_col (hBall_ne_center u hu y hy))
          have hHC_diff : DifferentiableAt ℝ (heightCoordinate deltaZero) (H (τ u) y / m (τ u)) :=
            (hasDerivAt_heightCoordinate (one_lt_two.trans two_lt_deltaZero) hGt1).differentiableAt
          have hHC_comp : DifferentiableWithinAt ℝ (fun v => heightCoordinate deltaZero (H (τ v) y / m (τ v)))
              (Icc a_ent u₀) u :=
            hHC_diff.comp_differentiableWithinAt (f := fun v => H (τ v) y / m (τ v)) u
              hQ_u_der.differentiableWithinAt
          have hτ_on : ContinuousOn τ (Icc a_ent u₀) := hClock.2.2.1.mono hIcc_sub_σ
          have hc_cont : ContinuousWithinAt (fun v => center (τ v)) (Icc a_ent u₀) u :=
            (hCol.1.continuousWithinAt ht).comp (hτ_on u hu) hMaps_seg
          rcases lt_or_gt_of_ne (hBall_ne_center u hu y hy) with hlt | hgt
          · have hEv : ∀ᶠ v in 𝓝[Icc a_ent u₀] u,
                L_seg v y = -heightCoordinate deltaZero (H (τ v) y / m (τ v)) := by
              filter_upwards [self_mem_nhdsWithin, tendsto_const_nhds.eventually_lt hc_cont hlt] with v hv hvy
              dsimp only [L_seg]; rw [hClamp_eq v hv]
              dsimp only [signedForward, AppF.Lemma06ChartLimit.signedChart]
              simp only [hvy, ↓reduceIte]
            exact hHC_comp.neg.congr_of_eventuallyEq hEv
              (by dsimp only [L_seg]; rw [hClamp_eq u hu]; dsimp only [signedForward, AppF.Lemma06ChartLimit.signedChart]; simp only [hlt, ↓reduceIte]; rfl)
          · have hEv : ∀ᶠ v in 𝓝[Icc a_ent u₀] u,
                L_seg v y = heightCoordinate deltaZero (H (τ v) y / m (τ v)) := by
              filter_upwards [self_mem_nhdsWithin, hc_cont.eventually_lt tendsto_const_nhds hgt] with v hv hvy
              dsimp only [L_seg]; rw [hClamp_eq v hv]
              dsimp only [signedForward, AppF.Lemma06ChartLimit.signedChart]
              simp only [hvy.not_gt, ↓reduceIte]
            exact hHC_comp.congr_of_eventuallyEq hEv
              (by dsimp only [L_seg]; rw [hClamp_eq u hu]; dsimp only [signedForward, AppF.Lemma06ChartLimit.signedChart]; simp only [hgt.not_gt, ↓reduceIte])
        have hComp_der : HasDerivWithinAt (fun v => profile deltaZero two_lt_deltaZero (L_seg v y))
            ((qOfDelta deltaZero + phys.tension u - 1) * profile deltaZero two_lt_deltaZero (L_seg u y) + 1 -
              (qOfDelta deltaZero + phys.tension u) / profile deltaZero two_lt_deltaZero (L_seg u y) +
              (E (τ u) y - E (τ u) (center (τ u))) / (m (τ u) * profile deltaZero two_lt_deltaZero (L_seg u y)))
            (Icc a_ent u₀) u := by
          have hEv : (fun v => profile deltaZero two_lt_deltaZero (L_seg v y)) =ᶠ[𝓝[Icc a_ent u₀] u]
              fun v => H (τ v) y / m (τ v) :=
            Filter.eventually_of_mem self_mem_nhdsWithin hComp_eq
          have hEq0 : profile deltaZero two_lt_deltaZero (L_seg u y) = H (τ u) y / m (τ u) := hComp_eq u hu
          have hQ' := hQ_u_der.congr_of_eventuallyEq hEv hEq0
          refine hQ'.congr_deriv ?_
          have hm_u_ne : m (τ u) ≠ 0 := (hCol.2.2.2.1 _ ht).1.ne'
          have hH_ne : H (τ u) y ≠ 0 := (hPos _ ht y).ne'
          have hp_eq : phys.tension u = (Tc (τ u) - E (τ u) (center (τ u))) / m (τ u) - qOfDelta deltaZero := rfl
          rw [hEq0, hp_eq]
          field_simp [hm_u_ne, hH_ne]
          ring
        have hFlow_phys := hasDerivWithinAt_fixedLabelFlow_within two_lt_deltaZero (hCol.2.2.2.1 _ ht).1
          (uniqueDiffOn_Icc hau u hu) (hL_range_in u hu y hy).2 hL_diff hComp_der
        refine hFlow_phys.congr_deriv ?_
        have hProf_u : profile deltaZero two_lt_deltaZero (L_seg u y) = H (τ u) y / m (τ u) := hComp_eq u hu
        have hRaw_u : rawNeckInverse deltaZero H center m (a - r) (b' + r) (τ u) (L_seg u y) = y := by
          dsimp only [L_seg]; rw [hClamp_eq u hu]
          exact hJets_col.rawLeftInverse (τ u) ht hy_col
        have hCoord_u : phys.coordinate u (L_seg u y) = y := by
          have hl0 : ℓ (τ u) ≠ 0 := (hCol.2.2.2.1 _ ht).2.ne'
          change center (τ u) + ℓ (τ u) * ((rawNeckInverse deltaZero H center m (a - r) (b' + r) (τ u) (L_seg u y) - center (τ u)) / ℓ (τ u)) = y
          rw [hRaw_u, mul_div_cancel₀ _ hl0]
          ring
        have hS0 : S_norm (τ u) 0 = 0 := by
          have hFwd0 : signedForward deltaZero H center m (τ u) (center (τ u)) = 0 := by
            dsimp only [signedForward, H]
            rw [← hm_eq _ ht, div_self (hCol.2.2.2.1 _ ht).1.ne', AppF.Lemma06ChartLimit.signedChart_at_minimum]
          have hRaw0 := hJets_col.rawLeftInverse (τ u) ht
            (Ioo_subset_Icc_self (hCol.2.2.2.2.2.2.1.centerInterior _ ht))
          rw [hFwd0] at hRaw0; dsimp only [S_norm, normalizedNeckInverse]; rw [hRaw0, sub_self, zero_div]
        have hCoord_0 : phys.coordinate u 0 = center (τ u) := by
          change center (τ u) + ℓ (τ u) * S_norm (τ u) 0 = center (τ u); rw [hS0, mul_zero, add_zero]
        have hNz_u := (hL_range_in u hu y hy).2
        have hW_u_eq : W_seg u (L_seg u y) = chartSignedForcing phys u (L_seg u y) := by
          dsimp only [W_seg]; rw [hClamp_eq u hu]
        dsimp only [velocity]
        rw [hW_u_eq]
        dsimp only [chartSignedForcing, signedForcing]
        rw [dslope_of_ne _ hNz_u, slope_def_field, sub_zero,
          ← label_div_profile_mul_deriv_eq_forcingFactor two_lt_deltaZero hNz_u]
        dsimp only [chartForcingInput, selectedDrift, drift]
        rw [hCoord_u, hCoord_0]
        have hE_p : phys.E u = E (τ u) := rfl
        have hm_p : phys.m u = m (τ u) := rfl
        rw [hE_p, hm_p]
        dsimp only [m]
        -- Clear denominators cleanly:
        have hf_ne : profile deltaZero two_lt_deltaZero (L_seg u y) ≠ 0 :=
          (zero_lt_one.trans_le (one_le_profile deltaZero two_lt_deltaZero _)).ne'
        have hm_ne : m (τ u) ≠ 0 := (hCol.2.2.2.1 _ ht).1.ne'
        have hfd_ne : deriv (profile deltaZero two_lt_deltaZero) (L_seg u y) ≠ 0 := by
          have hP := profile_deriv_mul_label deltaZero two_lt_deltaZero (L_seg u y)
          intro hd0
          rw [hd0, mul_zero] at hP
          have hF1 : 1 < profile deltaZero two_lt_deltaZero (L_seg u y) := by
            rw [hProf_u]
            exact (one_lt_div (hCol.2.2.2.1 _ ht).1).mpr (by
              rw [hm_eq _ ht]
              exact hCol.2.2.2.2.2.2.1.strictNeckMinimum (τ u) ht y hy_col (hBall_ne_center u hu y hy))
          have hPos_rhs : 0 < (profile deltaZero two_lt_deltaZero (L_seg u y) - 1) *
              (profile deltaZero two_lt_deltaZero (L_seg u y) + (2 * deltaZero - 1)) /
              (deltaZero * profile deltaZero two_lt_deltaZero (L_seg u y)) :=
            div_pos (mul_pos (by linarith) (by linarith [two_lt_deltaZero]))
              (mul_pos (by linarith [two_lt_deltaZero]) (zero_lt_one.trans hF1))
          linarith only [hP, hPos_rhs]
        field_simp [hm_ne, hf_ne, hfd_ne, hNz_u]
      have hV_cont : ∀ j ∈ Icc (1 : ℕ) 4, ContinuousOn (weightedJet j S_seg L_seg s₀) (Icc a_ent u₀) := by
        intro j hj
        have hΛ_seg : ContinuousOn (fun u => L_seg u s₀) (Icc a_ent u₀) :=
          (hΛ_cont.mono (Icc_subset_Icc_left ha_mem.1)).congr fun u hu => by
            dsimp only [L_seg, Λ_char]; rw [hClamp_eq u hu]
        have hMaps_graph : MapsTo (fun u => (τ u, L_seg u s₀)) (Icc a_ent u₀)
            (BootstrapContinuationChart.chartGraph (Icc 0 tb) Lf' Rf') := fun u hu =>
          ⟨hMaps_seg hu, Ioo_subset_Icc_self (hL_range_in u hu s₀ (Metric.mem_ball_self hr_ball)).1⟩
        have hτ_on : ContinuousOn τ (Icc a_ent u₀) := hClock.2.2.1.mono hIcc_sub_σ
        have hJet_cont : ContinuousOn (fun u => iteratedDeriv j (S_seg u) (L_seg u s₀)) (Icc a_ent u₀) := by
          have hC := (hJets_col.normalizedJetsContinuous j hj.2).comp (hτ_on.prodMk hΛ_seg) hMaps_graph
          refine hC.congr fun u hu => ?_
          have ht := hMaps_seg hu
          have hInt := (hL_range_in u hu s₀ (Metric.mem_ball_self hr_ball)).1
          have hS_cd := hS_at u hu
          have hUd := uniqueDiffOn_Icc (hInt.1.trans hInt.2)
          dsimp only [signedInverseJet, S_seg, S_norm]
          exact (iteratedDerivWithin_eq_iteratedDeriv hUd (hS_cd.of_le (by exact_mod_cast hj.2))
            (Ioo_subset_Icc_self hInt)).symm
        have hBr : ContinuousOn (fun u => labelBracket (L_seg u s₀) ^ (j - 1)) (Icc a_ent u₀) :=
          ((Real.continuous_sqrt.comp (continuous_const.add (continuous_id.pow 2))).comp_continuousOn hΛ_seg).pow _
        exact hBr.mul hJet_cont
      have hV₁_pos : ∀ u ∈ Icc a_ent u₀, 0 < weightedJet 1 S_seg L_seg s₀ u := by
        intro u hu
        have ht := hMaps_seg hu
        dsimp only [weightedJet, chartJet]
        rw [Nat.sub_self, pow_zero, one_mul, iteratedDeriv_one]
        have hL_eq : L_seg u s₀ = Λ_char u := by dsimp only [L_seg, Λ_char]; rw [hClamp_eq u hu]
        have hLo : Lf (τ u) ≤ L_seg u s₀ := by
          rw [hL_eq]
          dsimp only [Lf, Λ_char]
          rcases eq_or_lt_of_le hs₀_mem.1 with h_eq | h_lt
          · rw [← h_eq]; rfl
          · exact (hJets_col.strictMono (τ u) ht
              ⟨by linarith only [(hReg.interior _ ht).1, (hReg.interior _ ht).2, hr],
               by linarith only [(hReg.interior _ ht).1, (hReg.interior _ ht).2, hr]⟩
              ⟨by linarith only [hs₀_mem.1, hr], by linarith only [hs₀_mem.2, hr]⟩ h_lt).le
        have hHi : L_seg u s₀ ≤ Rf (τ u) := by
          rw [hL_eq]
          dsimp only [Rf, Λ_char]
          rcases eq_or_lt_of_le hs₀_mem.2 with h_eq | h_lt
          · rw [h_eq]; rfl
          · exact (hJets_col.strictMono (τ u) ht
              ⟨by linarith only [hs₀_mem.1, hr], by linarith only [hs₀_mem.2, hr]⟩
              ⟨by linarith only [(hReg.interior _ ht).1, (hReg.interior _ ht).2, hr],
               by linarith only [(hReg.interior _ ht).1, (hReg.interior _ ht).2, hr]⟩ h_lt).le
        have hDer_pos : 0 < deriv (S_norm (τ u)) (L_seg u s₀) :=
          (hCol.2.2.2.2.2.2.2.2.2.1 (τ u) ht (L_seg u s₀) ⟨hLo, hHi⟩).2.2.1
        exact hDer_pos
      have hWBound : ∀ u ∈ Icc a_ent u₀, ∀ j : ℕ, j ≤ 4 →
          labelBracket (L_seg u s₀) ^ ((j : ℝ) - 1) * |iteratedDeriv j (W_seg u) (L_seg u s₀)| ≤ D_fun u := by
        intro u hu j hj
        have ht := hMaps_seg hu
        have hu_σ : u ∈ Icc 0 σ := hIcc_sub_σ hu
        have hL_eq : L_seg u s₀ = Λ_char u := by dsimp only [L_seg, Λ_char]; rw [hClamp_eq u hu]
        have hOut_u : ζc / 16 ≤ |L_seg u s₀| := by rw [hL_eq]; exact hOutside u hu
        have hΛ_ne : L_seg u s₀ ≠ 0 := (hL_range_in u hu s₀ (Metric.mem_ball_self hr_ball)).2
        have hm_u : 0 < phys.m u := (hCol.2.2.2.1 _ ht).1
        have hl_u : 0 < phys.l u := (hCol.2.2.2.1 _ ht).2
        let F_u := profile deltaZero two_lt_deltaZero (L_seg u s₀)
        have hF_ge1 : 1 ≤ F_u := one_le_profile deltaZero two_lt_deltaZero _
        have hε_u_nn : 0 ≤ S06.Prop01.neckParameter phys u :=
          div_nonneg (pow_nonneg hm_u.le 3) hl_u.le
        have hε_u_le1 : S06.Prop01.neckParameter phys u ≤ 1 := by
          have h1 := hNeck_decay u hu_σ
          have hExp1 : Real.exp (-gammaC * u) ≤ 1 :=
            Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr gammaC_pos.le) hu_σ.1)
          exact h1.trans (by nlinarith only [hBn_nn, hBn_le, hExp1])
        have hProf_u := hProf_bd (L_seg u s₀) hOut_u
        let e_u : ℝ → ℝ := fun ξ => E (τ u) (center (τ u) + ℓ (τ u) * ξ) / H (τ u) (center (τ u) + ℓ (τ u) * ξ)
        have hS0_u : S_seg u 0 = 0 := (hCol.2.2.2.2.2.2.2.2.2.2 (τ u) ht).1
        have hS_at_u : ContDiffAt ℝ 4 (S_seg u) (L_seg u s₀) := hS_at u hu
        have hs₀_coord : center (τ u) + ℓ (τ u) * S_seg u (L_seg u s₀) = s₀ := by
          dsimp only [S_seg, S_norm, normalizedNeckInverse]
          have hRaw : rawNeckInverse deltaZero H center m (a - r) (b' + r) (τ u) (L_seg u s₀) = s₀ := by
            dsimp only [L_seg]; rw [hClamp_eq u hu]
            exact hJets_col.rawLeftInverse (τ u) ht
              ⟨by linarith only [hr, hs₀_mem.1], by linarith only [hr, hs₀_mem.2]⟩
          have hl0 : ℓ (τ u) ≠ 0 := (hCol.2.2.2.1 _ ht).2.ne'
          rw [hRaw, mul_div_cancel₀ _ hl0]
          ring
        have he_at_u : ContDiffAt ℝ 4 e_u (S_seg u (L_seg u s₀)) := by
          have hH_at : ContDiffAt ℝ 4 (fun ξ => H (τ u) (center (τ u) + ℓ (τ u) * ξ)) (S_seg u (L_seg u s₀)) :=
            ((hH_jets.slices ⟨τ u, ht⟩).of_le (by norm_num)).contDiffAt.comp _
              (contDiffAt_const.add (contDiffAt_const.mul contDiffAt_id))
          have hE_at : ContDiffAt ℝ 4 (fun ξ => E (τ u) (center (τ u) + ℓ (τ u) * ξ)) (S_seg u (L_seg u s₀)) :=
            ((hE_jets.slices ⟨τ u, ht⟩).of_le (by norm_num)).contDiffAt.comp _
              (contDiffAt_const.add (contDiffAt_const.mul contDiffAt_id))
          exact hE_at.div hH_at (hPos (τ u) ht _).ne'
        have hCenter_u : |e_u 0| ≤ B_s06 * S06.Prop01.neckParameter phys u ^ 2 := by
          have hRF := (hS06 (τ u) ht).relative_forcing 0
            ((hS06 (τ u) ht).core_in_domain (by norm_num : (0 : ℝ) ∈ Icc (-1) 1))
          have hClock_eq : C.toFields.σ (τ u) = u := hClock.2.2.2.2.2.2.1 u hu_σ
          rw [hClock_eq] at hRF
          have he0_eq : e_u 0 = phys.E u (phys.coordinate u 0) / phys.H u (phys.coordinate u 0) := by
            have hCoord0 : phys.coordinate u 0 = center (τ u) := by
              dsimp only [phys, physicalChart, Chart.coordinate]
              change center (τ u) + ℓ (τ u) * S_seg u 0 = center (τ u)
              rw [hS0_u, mul_zero, add_zero]
            dsimp only [e_u]
            rw [hCoord0, mul_zero, add_zero]
            rfl
          rw [he0_eq]
          simpa only [profile_zero, Real.one_rpow, mul_one] using hRF
        have hHs₀_eq : H (τ u) s₀ = phys.m u * F_u := by
          have hL_in_ab : L_seg u s₀ ∈ Icc (Lf (τ u)) (Rf (τ u)) := by
            rw [hL_eq]
            dsimp only [Lf, Rf, Λ_char]
            constructor
            · rcases eq_or_lt_of_le hs₀_mem.1 with h_eq | h_lt
              · rw [← h_eq]; rfl
              · exact (hJets_col.strictMono (τ u) ht
                  ⟨by linarith only [(hReg.interior _ ht).1, (hReg.interior _ ht).2, hr],
                   by linarith only [(hReg.interior _ ht).1, (hReg.interior _ ht).2, hr]⟩
                  ⟨by linarith only [hs₀_mem.1, hr], by linarith only [hs₀_mem.2, hr]⟩ h_lt).le
            · rcases eq_or_lt_of_le hs₀_mem.2 with h_eq | h_lt
              · rw [h_eq]; rfl
              · exact (hJets_col.strictMono (τ u) ht
                  ⟨by linarith only [hs₀_mem.1, hr], by linarith only [hs₀_mem.2, hr]⟩
                  ⟨by linarith only [(hReg.interior _ ht).1, (hReg.interior _ ht).2, hr],
                   by linarith only [(hReg.interior _ ht).1, (hReg.interior _ ht).2, hr]⟩ h_lt).le
          have hEq := (hCol.2.2.2.2.2.2.2.2.2.1 (τ u) ht (L_seg u s₀) hL_in_ab).2.2.2.2
          change H (τ u) (center (τ u) + ℓ (τ u) * S_seg u (L_seg u s₀)) / phys.m u = F_u at hEq
          rw [hs₀_coord] at hEq
          exact ((div_eq_iff hm_u.ne').mp hEq).trans (mul_comm _ _)
        have hv_le : (phys.m u ^ (3 : ℕ) / phys.l u) * F_u ^ (3 - deltaZero) ≤ 1 := by
          have hB3 := hBound3 u hu_σ s₀ hs₀_mem
          have hH_eq : phys.H u s₀ = H (τ u) s₀ := rfl
          rw [hH_eq, hHs₀_eq, Real.mul_rpow hm_u.le (zero_le_one.trans hF_ge1)] at hB3
          refine le_trans (le_of_eq ?_) hB3
          have hM3 : phys.m u ^ deltaZero * phys.m u ^ (3 - deltaZero) = phys.m u ^ (3 : ℕ) := by
            rw [← Real.rpow_add hm_u, add_sub_cancel]; norm_cast
          calc (phys.m u ^ (3 : ℕ) / phys.l u) * F_u ^ (3 - deltaZero)
              = ((phys.m u ^ deltaZero * phys.m u ^ (3 - deltaZero)) / phys.l u) * F_u ^ (3 - deltaZero) := by rw [hM3]
            _ = (phys.m u ^ deltaZero / phys.l u) * (phys.m u ^ (3 - deltaZero) * F_u ^ (3 - deltaZero)) := by ring
        have hChart_bd : ∀ k : ℕ, 0 < k → k ≤ 4 →
            labelBracket (L_seg u s₀) ^ ((k : ℝ) - 1) * |iteratedDeriv k (S_seg u) (L_seg u s₀)| ≤ R_chart := by
          intro k hk0 hk4
          have hB_t := hBounds (τ u) ht
          have hL_in_ab : L_seg u s₀ ∈ Icc (Lf (τ u)) (Rf (τ u)) := by
            rw [hL_eq]
            dsimp only [Lf, Rf, Λ_char]
            constructor
            · rcases eq_or_lt_of_le hs₀_mem.1 with h_eq | h_lt
              · rw [← h_eq]; rfl
              · exact (hJets_col.strictMono (τ u) ht
                  ⟨by linarith only [(hReg.interior _ ht).1, (hReg.interior _ ht).2, hr],
                   by linarith only [(hReg.interior _ ht).1, (hReg.interior _ ht).2, hr]⟩
                  ⟨by linarith only [hs₀_mem.1, hr], by linarith only [hs₀_mem.2, hr]⟩ h_lt).le
            · rcases eq_or_lt_of_le hs₀_mem.2 with h_eq | h_lt
              · rw [h_eq]; rfl
              · exact (hJets_col.strictMono (τ u) ht
                  ⟨by linarith only [hs₀_mem.1, hr], by linarith only [hs₀_mem.2, hr]⟩
                  ⟨by linarith only [(hReg.interior _ ht).1, (hReg.interior _ ht).2, hr],
                   by linarith only [(hReg.interior _ ht).1, (hReg.interior _ ht).2, hr]⟩ h_lt).le
          rw [← hS_ab_eq (τ u) ht k hk4 (L_seg u s₀) hL_in_ab]
          rcases Nat.eq_or_lt_of_le hk0 with hk1 | hk2
          · rw [← hk1, Nat.cast_one, sub_self, Real.rpow_zero, one_mul]
            have h1 := hB_t.2.1.1 (L_seg u s₀) hL_in_ab
            rw [abs_le]
            exact ⟨by linarith only [h1.1, show (4 : ℝ) ≤ R_chart from le_max_left _ _],
              by linarith only [h1.2, show (4 : ℝ) ≤ R_chart from le_max_left _ _]⟩
          · have hBr_pos : 0 < labelBracket (L_seg u s₀) := by dsimp only [labelBracket]; exact Real.sqrt_pos.2 (by positivity)
            have hk_le : |C.toFields.Sjet k (τ u, L_seg u s₀)| ≤ 2 * P.V * labelBracket (L_seg u s₀) ^ (1 - (k : ℝ)) :=
              hB_t.2.1.2.1 k ⟨hk2, hk4⟩ (L_seg u s₀) hL_in_ab hOut_u
            calc labelBracket (L_seg u s₀) ^ ((k : ℝ) - 1) * |C.toFields.Sjet k (τ u, L_seg u s₀)|
                ≤ labelBracket (L_seg u s₀) ^ ((k : ℝ) - 1) *
                    (2 * P.V * labelBracket (L_seg u s₀) ^ (1 - (k : ℝ))) :=
                  mul_le_mul_of_nonneg_left hk_le (Real.rpow_nonneg hBr_pos.le _)
              _ = 2 * P.V := by
                  rw [mul_left_comm, ← Real.rpow_add hBr_pos, show (k : ℝ) - 1 + (1 - (k : ℝ)) = 0 by ring,
                    Real.rpow_zero, mul_one]
              _ ≤ R_chart := le_max_right _ _
        have hOrd_u := signed_forcing_envelope_at_slice hcLam hCσ hCe hε.le hm_u hl_u
          (hScale_lo u hu_σ) (hPos (τ u) ht) (hEnv (τ u) ht) hs₀_coord hF_ge1 hHs₀_eq hv_le
        have hRes_W := weighted_signed_forcing_jet_le_of_ordinary two_lt_deltaZero
          (by linarith only [deltaZero_bounds.2] : deltaZero ≤ 3)
          hΛ_ne hε_u_nn hε_u_le1 (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 2)
          (by linarith only [two_lt_deltaZero, deltaZero_bounds.2])
          hCprof_pos.le hCprof_pos.le hCord_nn (zero_le_one.trans hBs06)
          (by linarith only [show (4 : ℝ) ≤ R_chart from le_max_left _ _])
          hS0_u hS_at_u he_at_u hCenter_u hv_le hChart_bd hOrd_u
          (fun k hk => (hProf_u k hk).1) (fun k hk => (hProf_u k hk).2.2) j hj
        have hW_eq_for : W_seg u =ᶠ[𝓝 (L_seg u s₀)]
            signedForcing deltaZero two_lt_deltaZero (fun x => profile deltaZero two_lt_deltaZero x * e_u (S_seg u x)) := by
          have hInt := (hL_range_in u hu s₀ (Metric.mem_ball_self hr_ball)).1
          have hU : Ioo (Lf' (τ u)) (Rf' (τ u)) \ {0} ∈ 𝓝 (L_seg u s₀) :=
            (isOpen_Ioo.sdiff isClosed_singleton).mem_nhds ⟨hInt, hΛ_ne⟩
          filter_upwards [hU] with z hz
          have hS00 : S_seg u 0 = 0 := hS0_u
          have hX_z : H (τ u) (center (τ u) + ℓ (τ u) * S_seg u z) / phys.m u =
              profile deltaZero two_lt_deltaZero z := by
            have hS_inv : signedForward deltaZero H center m (τ u) (center (τ u) + ℓ (τ u) * S_seg u z) = z := by
              have hRaw_right := hJets_col.rawRightInverse (τ u) ht (Ioo_subset_Icc_self hz.1)
              have hl0 : ℓ (τ u) ≠ 0 := (hCol.2.2.2.1 _ ht).2.ne'
              change signedForward deltaZero H center m (τ u)
                  (center (τ u) + ℓ (τ u) * ((rawNeckInverse deltaZero H center m (a - r) (b' + r) (τ u) z - center (τ u)) / ℓ (τ u))) = z
              have hRW : center (τ u) + ℓ (τ u) * ((rawNeckInverse deltaZero H center m (a - r) (b' + r) (τ u) z - center (τ u)) / ℓ (τ u)) =
                  rawNeckInverse deltaZero H center m (a - r) (b' + r) (τ u) z := by
                rw [mul_div_cancel₀ _ hl0]; ring
              rw [hRW]; exact hRaw_right
            have hQ_ge : 1 ≤ H (τ u) (center (τ u) + ℓ (τ u) * S_seg u z) / phys.m u := by
              refine (one_le_div hm_u).mpr ?_
              change minimumHeight h Z center (τ u) ≤ labelHeight h Z (τ u) (center (τ u) + ℓ (τ u) * S_seg u z)
              rw [hm_eq _ ht]
              exact hMin _ ht _
            have hAbs : heightCoordinate deltaZero (H (τ u) (center (τ u) + ℓ (τ u) * S_seg u z) / phys.m u) = |z| := by
              change heightCoordinate deltaZero (H (τ u) (center (τ u) + ℓ (τ u) * S_seg u z) / m (τ u)) = |z|
              conv_rhs => rw [← hS_inv]
              dsimp only [signedForward, AppF.Lemma06ChartLimit.signedChart]
              have hHC : 0 ≤ heightCoordinate deltaZero (H (τ u) (center (τ u) + ℓ (τ u) * S_seg u z) / m (τ u)) :=
                heightCoordinate_nonneg_wide (one_lt_two.trans two_lt_deltaZero) hQ_ge
              by_cases hlt : center (τ u) + ℓ (τ u) * S_seg u z < center (τ u)
              · simp [hlt, abs_neg, abs_of_nonneg hHC]
              · simp [hlt, abs_of_nonneg hHC]
            exact eq_profile_of_heightCoordinate_eq two_lt_deltaZero hQ_ge hAbs
          have hW_cl : W_seg u z = chartSignedForcing phys u z := by
            dsimp only [W_seg]; rw [hClamp_eq u hu]
          rw [hW_cl]
          dsimp only [chartSignedForcing, signedForcing]
          rw [dslope_of_ne _ hz.2, dslope_of_ne _ hz.2, slope_def_field, slope_def_field, sub_zero]
          dsimp only [chartForcingInput]
          have hIz : phys.E u (phys.coordinate u z) / phys.m u =
              profile deltaZero two_lt_deltaZero z * e_u (S_seg u z) := by
            dsimp only [phys, physicalChart, Chart.coordinate, e_u, S_seg]
            change E (τ u) (center (τ u) + ℓ (τ u) * S_seg u z) / phys.m u =
              profile deltaZero two_lt_deltaZero z *
                (E (τ u) (center (τ u) + ℓ (τ u) * S_seg u z) / H (τ u) (center (τ u) + ℓ (τ u) * S_seg u z))
            rw [← hX_z]
            have hH_ne : H (τ u) (center (τ u) + ℓ (τ u) * S_seg u z) ≠ 0 := (hPos (τ u) ht _).ne'
            field_simp [hm_u.ne', hH_ne]
          have hI0 : phys.E u (phys.coordinate u 0) / phys.m u =
              profile deltaZero two_lt_deltaZero 0 * e_u (S_seg u 0) := by
            have hCoord0 : phys.coordinate u 0 = center (τ u) := by
              dsimp only [phys, physicalChart, Chart.coordinate]
              change center (τ u) + ℓ (τ u) * S_seg u 0 = center (τ u)
              rw [hS00, mul_zero, add_zero]
            rw [hCoord0, hS00, profile_zero, one_mul]
            dsimp only [e_u]
            rw [mul_zero, add_zero]
            change E (τ u) (center (τ u)) / minimumHeight h Z center (τ u) =
              E (τ u) (center (τ u)) / labelHeight h Z (τ u) (center (τ u))
            rw [hm_eq (τ u) ht]
          rw [hIz, hI0]
        rw [Filter.EventuallyEq.iteratedDeriv_eq j hW_eq_for]
        exact hRes_W
      have ha_slope_w : weightedJet 1 S_seg L_seg s₀ a_ent ∈ Icc (2 / 3) (3 / 2) := by
        simpa only [weightedJet, chartJet, Nat.sub_self, pow_zero, one_mul, S_seg, L_seg, J_char,
          Fin.val_zero, zero_add, hClamp_eq a_ent (left_mem_Icc.mpr hau.le)] using ha_slope
      have ha_jets_w : ∀ i : Fin 4, |weightedJet (i.val + 1) S_seg L_seg s₀ a_ent| ≤ max (3 / 2) (2 * N_core) := by
        intro i
        simpa only [weightedJet, chartJet, Nat.add_sub_cancel, S_seg, L_seg, J_char,
          hClamp_eq a_ent (left_mem_Icc.mpr hau.le)] using ha_jets i
      have hRes := signed_estimates_on_segment hau.le hr_ball hBdrift_pos.le hDrift_bd hL_jets hFlux_jets
        hS_at hW_at hFlow hAffine hScale₀ hScale_der hV_cont hV₁_pos hW_cont hWBound
        (hpC.mono (Icc_subset_Icc_left ha_mem.1)) (hMC.mono (Icc_subset_Icc_left ha_mem.1))
        (hD_cont.mono (Icc_subset_Icc_left ha_mem.1)) hp_seg hRes_seg ha_slope_w ha_jets_w
      refine ⟨?_, ?_⟩
      · have h1 := hRes.1
        rw [hS_ab_eq t₀ ht₀ 1 (by norm_num) y₀ hy₀, iteratedDeriv_one]
        dsimp only [weightedJet, chartJet, S_seg, L_seg] at h1
        rw [Nat.sub_self, pow_zero, one_mul, iteratedDeriv_one, hClamp_eq u₀ (right_mem_Icc.mpr hau.le),
          hFwd_u₀, hτu₀] at h1
        exact ⟨h1.1.le, h1.2.le⟩
      · rintro j ⟨hj2, hj4⟩
        rw [hS_ab_eq t₀ ht₀ j hj4 y₀ hy₀]
        have hExp : 1 - (j : ℝ) = -((j - 1 : ℕ) : ℝ) := by rw [Nat.cast_sub (by omega), Nat.cast_one]; ring
        have hBr_pos : 0 < labelBracket y₀ := by dsimp only [labelBracket]; exact Real.sqrt_pos.2 (by positivity)
        rw [hExp, Real.rpow_neg hBr_pos.le, Real.rpow_natCast, ← div_eq_mul_inv, le_div_iff₀ (pow_pos hBr_pos _),
          mul_comm]
        have hJ := hRes.2 ⟨j - 1, by omega⟩
        dsimp only [weightedJet, chartJet, S_seg, L_seg] at hJ
        have hj_eq : (⟨j - 1, by omega⟩ : Fin 4).val + 1 = j := by dsimp; omega
        rw [hj_eq, hClamp_eq u₀ (right_mem_Icc.mpr hau.le), hFwd_u₀, hτu₀,
          abs_mul, abs_of_nonneg (pow_nonneg hBr_pos.le _)] at hJ
        have hTarget_le : Real.exp (3 * (1 + 18 * B_drift) / 20 + 1) * N₀ ≤ P.V :=
          (le_max_right _ _).trans hV
        exact hJ.trans hTarget_le
  refine ⟨fun y hy => ?_, fun j hj y hy hcut => ?_⟩
  · rcases le_or_gt |y| (ζc / 16) with hle | hgt
    · exact hSlope_core_sub y hy hle
    · exact (hOuter_point y hy hgt.le).1
  · exact (hOuter_point y hy hcut).2 j hj

end MainBridge

end DropFormation.Manuscript.S08.Prop01SignedBridge
