import DropFormation.Definitions.LineHolder
import DropFormation.Manuscript.AppC.Lemma06Kinematics
import DropFormation.Manuscript.AppC.Prop01GraphBoundary
import DropFormation.Manuscript.AppC.Prop01HolderRestriction
import DropFormation.Manuscript.AppC.Prop01RemoteShapePolynomial
import Mathlib.Analysis.Calculus.ContDiff.Bounds

/-!
# Remote directions for the fixed-force graph velocity

The perturbation is a real-line Hölder profile supported on the enlarged
window. The output evaluates to the section-mean corrected wall trace of
the total velocity. The uniform Cauchy bound and the separated Stokes
comparison are inputs to the finite-difference implication below.
-/

set_option autoImplicit false

namespace DropFormation.Manuscript.AppC.Prop01RemoteGraphVelocity

open Metric Set
open scoped BigOperators ContDiff
open Prop01GraphBoundary (stretchGradient)
open Lemma06Kinematics (reducedGraphVelocity)
open Prop01Perturbation Prop01HolderRestriction Prop01RemoteShapeEstimate Prop01RemoteShapePolynomial

noncomputable section

/-- The support margin for the perturbation map in the Neumann argument. -/
abbrev WindowPerturbation (σ M : ℝ) := LineSupportedHolderProfile 2 σ (M + 1)

/-- The graph radius corresponding to a perturbation of the fixed cylinder. -/
def windowGraph (R : ℝ) {σ M : ℝ} (w : WindowPerturbation σ M) : ℝ → ℝ :=
  fun z => R + w.onReal z

/-- The pointwise graph velocity at fixed force, including the stretching field. -/
def graphVelocityAtFixedForce (R T : ℝ) {σ M : ℝ} (w : WindowPerturbation σ M)
    (disturbance : Cartesian → Cartesian) : ℝ → ℝ :=
  reducedGraphVelocity (windowGraph R w)
    (fun x => stretchGradient ((T - R) / (3 * R ^ 2)) x + disturbance x)

/-- A Hölder realization of the graph velocity for the given disturbance family. -/
structure GraphVelocityFamily (σ c₀ : ℝ) where
  disturbance : (M R T : ℝ) → WindowPerturbation σ M → Cartesian → Cartesian
  velocity : (M R T : ℝ) → WindowPerturbation σ M → LineHolderProfile 1 σ
  velocity_onReal : ∀ (M R T : ℝ) (w : WindowPerturbation σ M),
    ‖w‖ < perturbationRadius c₀ M →
    (velocity M R T w).onReal = graphVelocityAtFixedForce R T w (disturbance M R T w)

/-- Directions which vanish identically on the comparison interval. -/
def vanishingDirections (σ M : ℝ) (I : Set ℝ) : Submodule ℝ (WindowPerturbation σ M) where
  carrier := {v | ∀ z ∈ I, v.onReal z = 0}
  zero_mem' := by
    intro z _
    change (0 : LineHolderProfile 2 σ).onReal z = 0
    simp
  add_mem' := by
    intro f g hf hg z hz
    have hf₀ : f.val.onReal z = 0 := hf z hz
    have hg₀ : g.val.onReal z = 0 := hg z hz
    change ((f.val + g.val).onReal) z = 0
    simp only [LineHolderProfile.add_onReal, Pi.add_apply, hf₀, hg₀, add_zero]
  smul_mem' := by
    intro a f hf z hz
    have hf₀ : f.val.onReal z = 0 := hf z hz
    change ((a • f.val).onReal) z = 0
    simp only [LineHolderProfile.smul_onReal, Pi.smul_apply, hf₀, smul_zero]

private theorem eqOn_of_sub_mem_vanishingDirections {σ M : ℝ} {I : Set ℝ}
    {p q : WindowPerturbation σ M} (h : q - p ∈ vanishingDirections σ M I) :
    EqOn p.onReal q.onReal I := by
  intro z hz
  have hz₀ : (q - p).onReal z = 0 := h z hz
  have hsub : (q - p).onReal z = q.onReal z - p.onReal z :=
    (LineHolderProfile.eval z).map_sub q.val p.val
  exact (sub_eq_zero.mp (hsub.symm.trans hz₀)).symm

/-- The constants are uniform in radius, force, interval centre and window
width. The norm of the restricted derivative is the ordinary `C^σ` norm on
the half interval, realized by the constant-endpoint extension. -/
theorem exists_remoteGraphVelocityEstimate_of_comparison
    {σ c₀ K C p c : ℝ} (hσ : 0 < σ) (hσ₁ : σ < 1)
    (hc₀ : 0 < c₀) (hC : 0 ≤ C) (hc : 0 < c) (k : ℕ)
    (V : GraphVelocityFamily σ c₀)
    (hSmooth : ∀ (M : ℝ), 1 ≤ M → ∀ R ∈ Icc (1 / 2 : ℝ) 2, ∀ T : ℝ, |T| ≤ K →
      ContDiffOn ℝ (k + 3 : ℕ) (V.velocity M R T) (ball 0 (perturbationRadius c₀ M)))
    (hCauchy : ∀ (M : ℝ), 1 ≤ M → ∀ R ∈ Icc (1 / 2 : ℝ) 2, ∀ T : ℝ, |T| ≤ K →
      ∀ m : ℕ, 1 ≤ m → m ≤ k + 2 → ∀ w ∈ closedBall 0 (perturbationRadius c₀ M / 2),
      ‖iteratedFDeriv ℝ (m + 1) (V.velocity M R T) w‖ ≤ C * (1 + M) ^ p)
    (hCompare : ∀ (M : ℝ), 1 ≤ M → ∀ R ∈ Icc (1 / 2 : ℝ) 2, ∀ T : ℝ, |T| ≤ K →
      ∀ a d : ℝ, ∀ hd : 0 ≤ d,
      ∀ f ∈ closedBall 0 (perturbationRadius c₀ M / 2),
      ∀ g ∈ closedBall 0 (perturbationRadius c₀ M / 2),
        EqOn f.onReal g.onReal (Icc (a - d) (a + d)) →
      ‖restrictLineHolder (show a - d / 2 ≤ a + d / 2 by linarith) hσ.le hσ₁.le
          (V.velocity M R T g - V.velocity M R T f)‖ ≤
        C * (1 + M) ^ p * Real.exp (-c * d)) :
    ∃ C' > 0, ∃ c' > 0, ∀ (M : ℝ), 1 ≤ M → ∀ R ∈ Icc (1 / 2 : ℝ) 2,
      ∀ T : ℝ, |T| ≤ K → ∀ a d : ℝ, ∀ hd : 0 ≤ d,
      ∀ m : ℕ, 1 ≤ m → m ≤ k + 2 →
      ∀ w : WindowPerturbation σ M, ‖w‖ ≤ perturbationRadius c₀ M / 4 →
      ∀ v : Fin m → WindowPerturbation σ M,
      (∃ i, ∀ z ∈ Icc (a - d) (a + d), (v i).onReal z = 0) →
      ‖restrictLineHolder (show a - d / 2 ≤ a + d / 2 by linarith) hσ.le hσ₁.le
          (iteratedFDeriv ℝ m (V.velocity M R T) w v)‖ ≤
        C' * (1 + M) ^ (p + remoteWidthExponent k) * Real.exp (-c' * d) * ∏ i, ‖v i‖ := by
  have h3C : 0 ≤ 3 * C := mul_nonneg (by norm_num) hC
  obtain ⟨C', hC', hpolynomial⟩ := exists_remoteShapeConstant_le_polynomial k (p := p) hc₀ h3C
  refine ⟨C', hC', c / ((k : ℝ) + 3), by positivity, ?_⟩
  intro M hM R hR T hT a d hd m hm hm' w hw v hv
  obtain ⟨i, hi⟩ := hv
  let r := perturbationRadius c₀ M
  have hab : a - d / 2 ≤ a + d / 2 := by linarith
  let L := restrictLineHolder hab hσ.le hσ₁.le
  let f := V.velocity M R T
  let B := C * (1 + M) ^ p
  have hr : 0 < r := mul_pos hc₀ (Real.rpow_pos_of_pos (by linarith) _)
  have hW : 0 < 1 + M := by linarith
  have hB : 0 ≤ B := mul_nonneg hC (Real.rpow_nonneg hW.le _)
  have hL : ‖L‖ ≤ 3 := norm_restrictLineHolder_le hab hσ.le hσ₁.le
  have hmOrder : (m + 1 : ℕ) ≤ k + 3 := Nat.add_le_add_right hm' 1
  have hf : ContDiffOn ℝ (m + 1 : ℕ) f (ball 0 r) :=
    (hSmooth M hM R hR T hT).of_le (by exact_mod_cast hmOrder)
  have hfL : ContDiffOn ℝ (m + 1 : ℕ) (L ∘ f) (ball 0 r) := L.contDiff.comp_contDiffOn hf
  have hD (y : WindowPerturbation σ M) (hy : y ∈ closedBall 0 (r / 2)) :
      ‖iteratedFDeriv ℝ (m + 1) (L ∘ f) y‖ ≤ 3 * B := by
    have hy' : y ∈ ball 0 r := mem_ball.mpr ((mem_closedBall.mp hy).trans_lt (by linarith))
    have hmap := L.norm_iteratedFDeriv_comp_left
      (hf.contDiffAt (isOpen_ball.mem_nhds hy')) (n := m + 1) le_rfl
    exact hmap.trans (mul_le_mul hL (hCauchy M hM R hR T hT m hm hm' y hy)
      (norm_nonneg (iteratedFDeriv ℝ (m + 1) f y)) (by norm_num))
  let Z := vanishingDirections σ M (Icc (a - d) (a + d))
  have hcompare (y : WindowPerturbation σ M) (hy : y ∈ closedBall 0 (r / 2))
      (z : WindowPerturbation σ M) (hz : z ∈ closedBall 0 (r / 2)) (hzy : z - y ∈ Z) :
      ‖(L ∘ f) z - (L ∘ f) y‖ ≤ B * Real.exp (-c * d) := by
    change ‖L (f z) - L (f y)‖ ≤ _
    rw [← map_sub]
    exact hCompare M hM R hR T hT a d hd y hy z hz (eqOn_of_sub_mem_vanishingDirections hzy)
  have hstep := norm_iteratedFDeriv_remote hm hr hc.le hd hB hfL hD Z hcompare hw v i hi
  have hwball : w ∈ ball 0 r := by
    rw [mem_ball, dist_zero_right]
    exact hw.trans_lt (by linarith)
  have hML : (m : ℕ∞ω) ≤ ((m + 1 : ℕ) : ℕ∞ω) := by exact_mod_cast Nat.le_succ m
  rw [L.iteratedFDeriv_comp_left (hf.contDiffAt (isOpen_ball.mem_nhds hwball)) hML] at hstep
  have hbound := hpolynomial (m := m) hM hm'
    (show B ≤ (3 * C) * (1 + M) ^ p by
      calc
        B ≤ 3 * B := le_mul_of_one_le_left hB (by norm_num)
        _ = _ := by dsimp only [B]; ring)
    (show 3 * B ≤ (3 * C) * (1 + M) ^ p by dsimp only [B]; rw [mul_assoc])
  have hprod : 0 ≤ ∏ j, ‖v j‖ := Finset.prod_nonneg (fun _ _ => norm_nonneg _)
  exact hstep.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul hbound (remoteShape_exp_le hm' hc.le hd) (Real.exp_nonneg _) (by positivity)) hprod)

end

end DropFormation.Manuscript.AppC.Prop01RemoteGraphVelocity
