import DropFormation.Definitions.ClosedPatchHolder
import DropFormation.Manuscript.AppA.Lemma05Statement
import DropFormation.Manuscript.AppB.Lemma01Statement
import DropFormation.Manuscript.AppB.ScreenedPressureSlab
import DropFormation.Manuscript.AppC.Lemma06MovingFrame
import DropFormation.Manuscript.AppC.Lemma06Statement
import DropFormation.Manuscript.AppC.WindowSetting
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Closed-patch boundary regularity, bilinear Leibniz Hölder bounds, and section-mean calculus

Provides:
1. Conversions between `HolderNormLe`, `ClosedPatchJets` / `HolderBudget` in 1D, and rescaled
   patch charts `h₀ z = b (c₀ + R₀ * z) / R₀`.
2. Bilinear `ContinuousLinearMap` derivative and `σ`-Hölder propagation (`bilin_clm_deriv_holder`)
   and `HolderNormLe` algebra (`holderNormLe_mul`, `holderNormLe_sub`, `holderNormLe_mono`).
3. Closed-patch curve regularity (`patchCurve_closed` and `patchCurve_deriv_bounds`): passing
   interior `C^{m+1}` curves `γ r t ∈ U` (`r < 1`) to the wall boundary `γ 1 t ∈ closure U`
   while preserving `C^m` regularity and `1..m` derivative / `σ`-Hölder bounds controlled
   strictly by positive-order `GradientHolderData` jets (`1 ≤ i ≤ m`), independent of `M 0`.
4. Smoothness and derivative estimates for `sectionMean` via parametric differentiation over
   the unit transverse ball `Metric.ball 0 1`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Filter MeasureTheory Set
open scoped BigOperators ContDiff ENNReal InnerProductSpace Interval Topology

namespace DropFormation.Manuscript.AppC.Lemma06BoundaryHolder

open AppA.Lemma05Statement AppB.Lemma01Statement AppB.ScreenedPressureSlab
open Lemma06MovingFrame Lemma06Statement WindowSetting S02.Prop01Balance

noncomputable section

/-! ### 1D `ClosedPatchJets`, `HolderNormLe`, and rescaled profile charts -/

private theorem continuousMultilinearMap_eq_mkPiRing {G : Type*} [NormedAddCommGroup G]
    [NormedSpace ℝ G] {n : ℕ} (m : ℝ [×n]→L[ℝ] G) :
    m = ContinuousMultilinearMap.mkPiRing ℝ (Fin n) (m fun _ => 1) := by
  apply ContinuousMultilinearMap.ext
  intro v
  calc
    m v = m (fun i => v i • (1 : ℝ)) := by simp
    _ = (∏ i : Fin n, v i) • m (fun _ => 1) := m.map_smul_univ v (fun _ => 1)
    _ = ContinuousMultilinearMap.mkPiRing ℝ (Fin n) (m fun _ => 1) v := rfl

private theorem continuous_mkPiRing (n : ℕ) :
    Continuous (fun y : ℝ => ContinuousMultilinearMap.mkPiRing ℝ (Fin n) y) := by
  rw [continuous_iff_continuousAt]
  intro y
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  refine Metric.eventually_nhds_iff.mpr ⟨ε, hε, fun {z} hz => ?_⟩
  have hSub : ContinuousMultilinearMap.mkPiRing ℝ (Fin n) z -
      ContinuousMultilinearMap.mkPiRing ℝ (Fin n) y =
      ContinuousMultilinearMap.mkPiRing ℝ (Fin n) (z - y) := by
    apply ContinuousMultilinearMap.ext
    intro v
    change (∏ i, v i) • z - (∏ i, v i) • y = (∏ i, v i) • (z - y)
    rw [← smul_sub]
  rw [dist_eq_norm, hSub, ContinuousMultilinearMap.norm_mkPiRing]
  exact hz

/-- Constructs 1D `ClosedPatchJets` on `Ioo a b` from `ContDiffOn ℝ k` on `Icc a b`. -/
def closedPatchJets_Ioo_of_contDiffOn {k : ℕ} {a b : ℝ} (hab : a < b) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ k f (Icc a b)) : ClosedPatchJets (Ioo a b) f k where
  isOpen := isOpen_Ioo
  contDiffOn := hf.mono Ioo_subset_Icc_self
  jet j x := ContinuousMultilinearMap.mkPiRing ℝ (Fin j) (iteratedDerivWithin j f (Icc a b) x)
  agree j _ x hx := by
    have hEq : iteratedDerivWithin j f (Icc a b) x = iteratedDerivWithin j f (Ioo a b) x := by
      rw [iteratedDerivWithin_eq_iteratedFDerivWithin, iteratedDerivWithin_eq_iteratedFDerivWithin]
      have hFEq : iteratedFDerivWithin ℝ j f (Icc a b) x = iteratedFDerivWithin ℝ j f (Ioo a b) x := by
        rw [← iteratedFDerivWithin_inter_open isOpen_Ioo hx, inter_eq_right.mpr Ioo_subset_Icc_self]
      rw [hFEq]
    change ContinuousMultilinearMap.mkPiRing ℝ (Fin j) (iteratedDerivWithin j f (Icc a b) x) = _
    rw [hEq, continuousMultilinearMap_eq_mkPiRing (iteratedFDerivWithin ℝ j f (Ioo a b) x),
      iteratedDerivWithin_eq_iteratedFDerivWithin]
  continuous j hj := by
    have hCont := hf.continuousOn_iteratedDerivWithin (by exact_mod_cast hj) (uniqueDiffOn_Icc hab)
    rw [closure_Ioo hab.ne]
    exact (continuous_mkPiRing j).comp_continuousOn hCont

theorem contDiffAt_deriv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {n : ℕ} {f : ℝ → F} {x : ℝ} (hf : ContDiffAt ℝ (n + 1) f x) :
    ContDiffAt ℝ n (deriv f) x := by
  have hLe : ((n : WithTop ℕ∞) + 1) ≤ (↑n + 1 : WithTop ℕ∞) := le_rfl
  have hf' := hf.fderiv_right hLe
  exact hf'.clm_apply contDiffAt_const

theorem contDiffAt_iteratedDeriv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {m i n : ℕ} {f : ℝ → F} {x : ℝ} (hf : ContDiffAt ℝ n f x) (hmi : m + i ≤ n) :
    ContDiffAt ℝ m (iteratedDeriv i f) x := by
  have hF : ContDiffAt ℝ m (iteratedFDeriv ℝ i f) x :=
    hf.iteratedFDeriv_right (by exact_mod_cast hmi)
  have hApp : ContDiffAt ℝ m (fun y => iteratedFDeriv ℝ i f y (fun _ => 1)) x :=
    (ContinuousMultilinearMap.apply ℝ (fun _ : Fin i => ℝ) F (fun _ => 1)).contDiff.contDiffAt.comp x hF
  exact hApp.congr_of_eventuallyEq (Eventually.of_forall fun y => (iteratedDeriv_eq_iteratedFDeriv).symm)

theorem iteratedDeriv_comp_affine_at {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {j : ℕ} {f : ℝ → F} {c₀ R₀ z : ℝ} (hf : ContDiffAt ℝ j f (c₀ + R₀ * z)) :
    iteratedDeriv j (fun t => f (c₀ + R₀ * t)) z = R₀ ^ j • iteratedDeriv j f (c₀ + R₀ * z) := by
  induction j generalizing f z with
  | zero => simp
  | succ j ih =>
      have hf1 : ContDiffAt ℝ 1 f (c₀ + R₀ * z) := hf.of_le (by simp)
      have hContAff : Continuous (fun t : ℝ => c₀ + R₀ * t) :=
        continuous_const.add (continuous_const.mul continuous_id)
      have hNhd : ∀ᶠ t in 𝓝 z, ContDiffAt ℝ 1 f (c₀ + R₀ * t) :=
        hContAff.continuousAt.eventually (hf1.eventually (by simp))
      have hEq : deriv (fun t => f (c₀ + R₀ * t)) =ᶠ[𝓝 z] fun t => R₀ • deriv f (c₀ + R₀ * t) := by
        filter_upwards [hNhd] with t ht
        have h1 : HasDerivAt f (deriv f (c₀ + R₀ * t)) (c₀ + R₀ * t) :=
          (ht.differentiableAt (by simp)).hasDerivAt
        have hMul : HasDerivAt (fun s : ℝ => R₀ * s) R₀ t := by
          simpa only [mul_one] using (hasDerivAt_id' t).const_mul R₀
        have h2 : HasDerivAt (fun s : ℝ => c₀ + R₀ * s) R₀ t := hMul.const_add c₀
        have hComp := (h1.hasFDerivAt.comp_hasDerivAt t h2).deriv
        simpa only [ContinuousLinearMap.toSpanSingleton_apply, Function.comp_def] using hComp
      have hDf : ContDiffAt ℝ j (deriv f) (c₀ + R₀ * z) := contDiffAt_deriv hf
      have hDfComp : ContDiffAt ℝ j (fun t => deriv f (c₀ + R₀ * t)) z :=
        hDf.comp z (contDiffAt_const.add (contDiffAt_const.mul contDiffAt_id))
      have hSmul : iteratedDeriv j (fun t => R₀ • deriv f (c₀ + R₀ * t)) z =
          R₀ • iteratedDeriv j (fun t => deriv f (c₀ + R₀ * t)) z :=
        iteratedDeriv_const_smul hDfComp R₀
      rw [iteratedDeriv_succ', hEq.iteratedDeriv_eq j, hSmul, ih hDf, smul_smul, pow_succ,
        mul_comm (R₀ ^ j) R₀, iteratedDeriv_succ']

/-- If `HolderNormLe (Icc (-ρ_I - 4) (ρ_I + 4)) (m + 1) σ Lb b`, then `b` has interior
`ContDiffAt ℝ (m + 1)` and derivative bounds up to `m + 1` on `Icc (-ρ_I - 3) (ρ_I + 3)`,
`deriv b` satisfies `HolderNormLe (Icc (-ρ_I) ρ_I) m σ (max Lb 0)`, and for any center
`c₀ ∈ Icc (-ρ_I) ρ_I` and `R₀ ∈ Icc (1/2) 2`, the normalized profile `h₀ z = b (c₀ + R₀ * z) / R₀`
has `HolderBudget` of order `m` depending only on `m` and `Lb`. -/
theorem holderNormLe_interior_and_patch {m : ℕ} {σ Lb ρ_I : ℝ} {b : ℝ → ℝ}
    (hρI : 0 < ρ_I) (hσ₀ : 0 ≤ σ) (hσ₁ : σ ≤ 1)
    (hb : HolderNormLe (Icc (-ρ_I - 4) (ρ_I + 4)) (m + 1) σ Lb b) :
    let Lb₀ := max Lb 0
    let I_mid := Icc (-ρ_I - 3) (ρ_I + 3)
    (∀ z ∈ I_mid, ContDiffAt ℝ (m + 1) b z ∧ ∀ j ≤ m + 1, |iteratedDeriv j b z| ≤ Lb₀) ∧
    HolderNormLe (Icc (-ρ_I) ρ_I) m σ Lb₀ (deriv b) ∧
    (∀ c₀ ∈ Icc (-ρ_I) ρ_I, ∀ R₀ ∈ Icc (1 / 2 : ℝ) 2,
      let h₀ := fun z : ℝ => b (c₀ + R₀ * z) / R₀
      ContDiffOn ℝ (m + 1) h₀ (Ioo (-3 / 2 : ℝ) (3 / 2)) ∧
      (∀ z ∈ Icc (-1 : ℝ) 1, ∀ j ≤ m + 1, |iteratedDeriv j h₀ z| ≤ (2 : ℝ) ^ (m + 1) * Lb₀) ∧
      ∃ Jh : ClosedPatchJets (Ioo (-1) 1) h₀ m,
        HolderBudget Jh σ (((m : ℝ) + 5) * (2 : ℝ) ^ (m + 1) * Lb₀)) := by
  intro Lb₀ I_mid
  have hLb₀ : 0 ≤ Lb₀ := le_max_right Lb 0
  have hI_open : IsOpen (Ioo (-ρ_I - 4) (ρ_I + 4)) := isOpen_Ioo
  have hU_outer : UniqueDiffOn ℝ (Icc (-ρ_I - 4) (ρ_I + 4)) := uniqueDiffOn_Icc (by linarith)
  have hMidSub : I_mid ⊆ Ioo (-ρ_I - 4) (ρ_I + 4) :=
    fun z hz => ⟨by linarith [hz.1], by linarith [hz.2]⟩
  have hOuter : ∀ z ∈ I_mid, ContDiffAt ℝ (m + 1) b z ∧ ∀ j ≤ m + 1, |iteratedDeriv j b z| ≤ Lb₀ := by
    intro z hz
    have hNhd : Icc (-ρ_I - 4) (ρ_I + 4) ∈ 𝓝 z :=
      mem_of_superset (hI_open.mem_nhds (hMidSub hz)) Ioo_subset_Icc_self
    have hC : ContDiffAt ℝ (m + 1) b z := hb.1.contDiffAt hNhd
    refine ⟨hC, fun j hj => ?_⟩
    have hEq := iteratedDerivWithin_eq_iteratedDeriv hU_outer (hC.of_le (by exact_mod_cast hj))
      (Ioo_subset_Icc_self (hMidSub hz))
    rw [← hEq]
    exact (hb.2.1 j hj z (Ioo_subset_Icc_self (hMidSub hz))).trans (le_max_left Lb 0)
  refine ⟨hOuter, ?_, ?_⟩
  · have hU_inner : UniqueDiffOn ℝ (Icc (-ρ_I) ρ_I) := uniqueDiffOn_Icc (by linarith)
    have hSubMid : Icc (-ρ_I) ρ_I ⊆ I_mid := fun z hz => ⟨by linarith [hz.1], by linarith [hz.2]⟩
    have hContDeriv : ContDiffOn ℝ m (deriv b) (Icc (-ρ_I) ρ_I) := fun z hz =>
      (contDiffAt_deriv (hOuter z (hSubMid hz)).1).contDiffWithinAt
    refine ⟨hContDeriv, ?_, ?_⟩
    · intro j hj z hz
      have hCd : ContDiffAt ℝ j (deriv b) z :=
        (contDiffAt_deriv (hOuter z (hSubMid hz)).1).of_le (by exact_mod_cast hj)
      rw [iteratedDerivWithin_eq_iteratedDeriv hU_inner hCd hz, ← iteratedDeriv_succ']
      exact (hOuter z (hSubMid hz)).2 (j + 1) (Nat.add_le_add_right hj 1)
    · intro x hx y hy
      have hCx : ContDiffAt ℝ (↑(m + 1) : WithTop ℕ∞) b x := by
        simpa only [Nat.cast_add, Nat.cast_one] using (hOuter x (hSubMid hx)).1
      have hCy : ContDiffAt ℝ (↑(m + 1) : WithTop ℕ∞) b y := by
        simpa only [Nat.cast_add, Nat.cast_one] using (hOuter y (hSubMid hy)).1
      rw [iteratedDerivWithin_eq_iteratedDeriv hU_inner (contDiffAt_deriv (hOuter x (hSubMid hx)).1) hx,
        iteratedDerivWithin_eq_iteratedDeriv hU_inner (contDiffAt_deriv (hOuter y (hSubMid hy)).1) hy,
        ← iteratedDeriv_succ',
        ← iteratedDerivWithin_eq_iteratedDeriv hU_outer hCx (Ioo_subset_Icc_self (hMidSub (hSubMid hx))),
        ← iteratedDerivWithin_eq_iteratedDeriv hU_outer hCy (Ioo_subset_Icc_self (hMidSub (hSubMid hy)))]
      exact (hb.2.2 x (Ioo_subset_Icc_self (hMidSub (hSubMid hx)))
        y (Ioo_subset_Icc_self (hMidSub (hSubMid hy)))).trans
        (mul_le_mul_of_nonneg_right (le_max_left Lb 0) (Real.rpow_nonneg (abs_nonneg _) _))
  · intro c₀ hc₀ R₀ hR₀ h₀
    have hR₀pos : 0 < R₀ := by linarith [hR₀.1]
    have hMapMid : ∀ z ∈ Ioo (-3 / 2 : ℝ) (3 / 2), c₀ + R₀ * z ∈ I_mid := by
      intro z hz
      have hzAbs : |z| ≤ 3 / 2 := abs_le.mpr ⟨by linarith [hz.1], by linarith [hz.2]⟩
      have h1 : |R₀ * z| ≤ 2 * (3 / 2) := by
        rw [abs_mul, abs_of_pos hR₀pos]
        exact mul_le_mul hR₀.2 hzAbs (abs_nonneg z) (by norm_num)
      have h2 := abs_le.mp h1
      exact ⟨by linarith [hc₀.1, h2.1], by linarith [hc₀.2, h2.2]⟩
    have hCont : ContDiffOn ℝ (m + 1) h₀ (Ioo (-3 / 2 : ℝ) (3 / 2)) := by
      intro z hz
      have hAff : ContDiffAt ℝ (m + 1) (fun t : ℝ => c₀ + R₀ * t) z :=
        contDiffAt_const.add (contDiffAt_const.mul contDiffAt_id)
      exact (((hOuter _ (hMapMid z hz)).1.comp z hAff).div_const R₀).contDiffWithinAt
    have hDerivBd : ∀ z ∈ Icc (-1 : ℝ) 1, ∀ j ≤ m + 1,
        |iteratedDeriv j h₀ z| ≤ (2 : ℝ) ^ (m + 1) * Lb₀ := by
      intro z hz j hj
      have hZ_Ioo : z ∈ Ioo (-3 / 2 : ℝ) (3 / 2) := ⟨by linarith [hz.1], by linarith [hz.2]⟩
      have hbAt : ContDiffAt ℝ j b (c₀ + R₀ * z) :=
        (hOuter (c₀ + R₀ * z) (hMapMid z hZ_Ioo)).1.of_le (by exact_mod_cast (by omega : j ≤ m + 1))
      have hVal : iteratedDeriv j h₀ z = R₀ ^ j * iteratedDeriv j b (c₀ + R₀ * z) / R₀ := by
        rw [show h₀ = fun t => b (c₀ + R₀ * t) / R₀ from rfl, iteratedDeriv_div_const,
          iteratedDeriv_comp_affine_at hbAt, smul_eq_mul]
      rw [hVal, abs_div, abs_mul, abs_pow, abs_of_pos hR₀pos]
      have hRatio : R₀ ^ j / R₀ ≤ (2 : ℝ) ^ (m + 1) := by
        cases j with
        | zero =>
            rw [pow_zero, one_div]
            have : R₀⁻¹ ≤ 2 := inv_le_of_inv_le₀ (by norm_num) (by linarith [hR₀.1])
            exact this.trans (by
              simpa only [pow_one] using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (Nat.succ_pos m))
        | succ j' =>
            rw [pow_succ, mul_div_cancel_right₀ _ hR₀pos.ne']
            exact (pow_le_pow_left₀ hR₀pos.le hR₀.2 j').trans
              (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega))
      calc
        R₀ ^ j * |iteratedDeriv j b (c₀ + R₀ * z)| / R₀
          = (R₀ ^ j / R₀) * |iteratedDeriv j b (c₀ + R₀ * z)| := by ring
        _ ≤ (2 : ℝ) ^ (m + 1) * Lb₀ :=
            mul_le_mul hRatio ((hOuter _ (hMapMid z hZ_Ioo)).2 j hj) (abs_nonneg _) (by positivity)
    refine ⟨hCont, hDerivBd, ?_⟩
    have hU_unit : UniqueDiffOn ℝ (Icc (-1 : ℝ) 1) := uniqueDiffOn_Icc (by norm_num)
    have hContIcc : ContDiffOn ℝ m h₀ (Icc (-1 : ℝ) 1) :=
      (hCont.mono (fun z hz => ⟨by linarith [hz.1], by linarith [hz.2]⟩)).of_le (by simp)
    let Jh : ClosedPatchJets (Ioo (-1) 1) h₀ m := closedPatchJets_Ioo_of_contDiffOn (by norm_num) hContIcc
    refine ⟨Jh, fun _ => (2 : ℝ) ^ (m + 1) * Lb₀, 4 * (2 : ℝ) ^ (m + 1) * Lb₀, ?_, ?_⟩
    · refine ⟨fun _ _ => by positivity, by positivity, ?_, ?_⟩
      · intro j hj z hz
        rw [closure_Ioo (by norm_num)] at hz
        change ‖ContinuousMultilinearMap.mkPiRing ℝ (Fin j) (iteratedDerivWithin j h₀ (Icc (-1) 1) z)‖ ≤ _
        rw [ContinuousMultilinearMap.norm_mkPiRing, Real.norm_eq_abs]
        have hMem32 : z ∈ Ioo (-3 / 2 : ℝ) (3 / 2) := ⟨by linarith [hz.1], by linarith [hz.2]⟩
        have hCz := hCont.contDiffAt (isOpen_Ioo.mem_nhds hMem32)
        rw [iteratedDerivWithin_eq_iteratedDeriv hU_unit (hCz.of_le (by exact_mod_cast (by omega : j ≤ m + 1))) hz]
        exact hDerivBd z hz j (by omega)
      · intro x hx y hy _
        rw [closure_Ioo (by norm_num)] at hx hy
        have hDiff (z : ℝ) (hz : z ∈ Icc (-1 : ℝ) 1) :
            DifferentiableAt ℝ (iteratedDeriv m h₀) z := by
          have hMem32 : z ∈ Ioo (-3 / 2 : ℝ) (3 / 2) := ⟨by linarith [hz.1], by linarith [hz.2]⟩
          have hCz := hCont.contDiffAt (isOpen_Ioo.mem_nhds hMem32)
          exact (contDiffAt_iteratedDeriv hCz (by omega : 1 + m ≤ m + 1)).differentiableAt (by simp)
        have hBdDeriv (z : ℝ) (hz : z ∈ Icc (-1 : ℝ) 1) :
            ‖deriv (iteratedDeriv m h₀) z‖ ≤ (2 : ℝ) ^ (m + 1) * Lb₀ := by
          rw [← iteratedDeriv_succ, Real.norm_eq_abs]
          exact hDerivBd z hz (m + 1) le_rfl
        have hLip := (convex_Icc (-1 : ℝ) 1).norm_image_sub_le_of_norm_deriv_le hDiff hBdDeriv hy hx
        have hDist : dist x y ≤ 2 := by
          rw [Real.dist_eq]
          exact abs_le.mpr ⟨by linarith [hx.1, hy.2], by linarith [hx.2, hy.1]⟩
        have hPow : dist x y ≤ 4 * dist x y ^ σ := by
          by_cases h1 : dist x y ≤ 1
          · exact (Real.self_le_rpow_of_le_one dist_nonneg h1 hσ₁).trans
              (le_mul_of_one_le_left (Real.rpow_nonneg dist_nonneg _) (by norm_num))
          · have hgt : 1 ≤ dist x y ^ σ := Real.one_le_rpow (lt_of_not_ge h1).le hσ₀
            calc
              dist x y ≤ 2 := hDist
              _ ≤ 4 * 1 := by norm_num
              _ ≤ 4 * dist x y ^ σ := mul_le_mul_of_nonneg_left hgt (by norm_num)
        have hSub : Jh.jet m x - Jh.jet m y =
            ContinuousMultilinearMap.mkPiRing ℝ (Fin m)
              (iteratedDerivWithin m h₀ (Icc (-1) 1) x - iteratedDerivWithin m h₀ (Icc (-1) 1) y) := by
          apply ContinuousMultilinearMap.ext
          intro v
          change ContinuousMultilinearMap.mkPiRing ℝ (Fin m) (iteratedDerivWithin m h₀ (Icc (-1) 1) x) v -
            ContinuousMultilinearMap.mkPiRing ℝ (Fin m) (iteratedDerivWithin m h₀ (Icc (-1) 1) y) v =
            ContinuousMultilinearMap.mkPiRing ℝ (Fin m)
              (iteratedDerivWithin m h₀ (Icc (-1) 1) x - iteratedDerivWithin m h₀ (Icc (-1) 1) y) v
          change (∏ i, v i) • iteratedDerivWithin m h₀ (Icc (-1) 1) x -
            (∏ i, v i) • iteratedDerivWithin m h₀ (Icc (-1) 1) y =
            (∏ i, v i) • (iteratedDerivWithin m h₀ (Icc (-1) 1) x - iteratedDerivWithin m h₀ (Icc (-1) 1) y)
          rw [← smul_sub]
        have hx32 : x ∈ Ioo (-3 / 2 : ℝ) (3 / 2) := ⟨by linarith [hx.1], by linarith [hx.2]⟩
        have hy32 : y ∈ Ioo (-3 / 2 : ℝ) (3 / 2) := ⟨by linarith [hy.1], by linarith [hy.2]⟩
        have hCx := hCont.contDiffAt (isOpen_Ioo.mem_nhds hx32)
        have hCy := hCont.contDiffAt (isOpen_Ioo.mem_nhds hy32)
        rw [hSub, ContinuousMultilinearMap.norm_mkPiRing,
          iteratedDerivWithin_eq_iteratedDeriv hU_unit (hCx.of_le (by exact_mod_cast Nat.le_succ m)) hx,
          iteratedDerivWithin_eq_iteratedDeriv hU_unit (hCy.of_le (by exact_mod_cast Nat.le_succ m)) hy]
        exact hLip.trans ((mul_le_mul_of_nonneg_left hPow (by positivity)).trans_eq (by ring))
    · rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      have : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
      rw [this]
      exact le_of_eq (by ring)

/-! ### Bilinear Leibniz Hölder propagation and `HolderNormLe` algebra -/

private theorem norm_sub_rpow_le_of_deriv_le {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {I : Set ℝ} (hI : IsOpen I) {a b : ℝ} (_hab : a ≤ b) (hSub : Icc a b ⊆ I)
    (hLen : b - a ≤ 1) {σ M : ℝ} (_hσ₀ : 0 ≤ σ) (hσ₁ : σ ≤ 1) (hM : 0 ≤ M)
    {f : ℝ → F} (hf : ContDiffOn ℝ 1 f I) (hDeriv : ∀ t ∈ Icc a b, ‖deriv f t‖ ≤ M)
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ Icc a b) (ht₂ : t₂ ∈ Icc a b) :
    ‖f t₁ - f t₂‖ ≤ M * |t₁ - t₂| ^ σ := by
  have hDiff : ∀ t ∈ Icc a b, DifferentiableAt ℝ f t := fun t ht =>
    (hf.contDiffAt (hI.mem_nhds (hSub ht))).differentiableAt (by simp)
  have hLip := (convex_Icc a b).norm_image_sub_le_of_norm_deriv_le hDiff hDeriv ht₂ ht₁
  rw [Real.norm_eq_abs] at hLip
  have hDist : |t₁ - t₂| ≤ 1 :=
    (abs_le.mpr ⟨by linarith [ht₁.1, ht₂.2], by linarith [ht₁.2, ht₂.1]⟩).trans hLen
  exact hLip.trans (mul_le_mul_of_nonneg_left (Real.self_le_rpow_of_le_one (abs_nonneg _) hDist hσ₁) hM)

/-- Bilinear `ContinuousLinearMap` derivative and `σ`-Hölder propagation on a small interval
`Icc a b ⊆ I` (`b - a ≤ 1`). -/
theorem bilin_clm_deriv_holder {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] :
    ∀ (n : ℕ) {I : Set ℝ}, IsOpen I → ∀ {a b : ℝ}, a ≤ b → Icc a b ⊆ I →
      b - a ≤ 1 → ∀ {σ : ℝ}, 0 ≤ σ → σ ≤ 1 →
      ∀ {L : ℝ → F →L[ℝ] G} {v : ℝ → F} {ML HL MV HV : ℝ},
      0 ≤ ML → ML ≤ HL → 0 ≤ MV → MV ≤ HV →
      ContDiffOn ℝ n L I → ContDiffOn ℝ n v I →
      (∀ j ≤ n, ∀ t ∈ Icc a b, ‖iteratedDeriv j L t‖ ≤ ML) →
      (∀ j ≤ n, ∀ t ∈ Icc a b, ‖iteratedDeriv j v t‖ ≤ MV) →
      (∀ t₁ ∈ Icc a b, ∀ t₂ ∈ Icc a b, ‖iteratedDeriv n L t₁ - iteratedDeriv n L t₂‖ ≤ HL * |t₁ - t₂| ^ σ) →
      (∀ t₁ ∈ Icc a b, ∀ t₂ ∈ Icc a b, ‖iteratedDeriv n v t₁ - iteratedDeriv n v t₂‖ ≤ HV * |t₁ - t₂| ^ σ) →
      ContDiffOn ℝ n (fun t => L t (v t)) I ∧
        (∀ j ≤ n, ∀ t ∈ Icc a b, ‖iteratedDeriv j (fun s => L s (v s)) t‖ ≤ (2 : ℝ) ^ n * ML * MV) ∧
        (∀ t₁ ∈ Icc a b, ∀ t₂ ∈ Icc a b,
          ‖iteratedDeriv n (fun s => L s (v s)) t₁ - iteratedDeriv n (fun s => L s (v s)) t₂‖ ≤
            (2 : ℝ) ^ n * (HL * MV + ML * HV) * |t₁ - t₂| ^ σ) := by
  intro n
  induction n with
  | zero =>
      intro I _ a b _ _ _ σ _ _ L v ML HL MV HV hML hMLH hMV _ hL hV hLbd hVbd hLhol hVhol
      refine ⟨hL.clm_apply hV, ?_, ?_⟩
      · intro j hj t ht
        rw [Nat.eq_zero_of_le_zero hj, iteratedDeriv_zero, pow_zero, one_mul]
        exact ((L t).le_opNorm (v t)).trans (mul_le_mul (hLbd 0 le_rfl t ht) (hVbd 0 le_rfl t ht)
          (norm_nonneg _) hML)
      · intro t₁ ht₁ t₂ ht₂
        simp only [iteratedDeriv_zero, pow_zero, one_mul]
        have hEq : L t₁ (v t₁) - L t₂ (v t₂) = (L t₁ - L t₂) (v t₁) + L t₂ (v t₁ - v t₂) := by
          simp [map_sub]
        rw [hEq]
        have h1 : ‖(L t₁ - L t₂) (v t₁)‖ ≤ HL * |t₁ - t₂| ^ σ * MV := by
          calc
            ‖(L t₁ - L t₂) (v t₁)‖ ≤ ‖L t₁ - L t₂‖ * ‖v t₁‖ := ContinuousLinearMap.le_opNorm _ _
            _ ≤ (HL * |t₁ - t₂| ^ σ) * MV :=
                mul_le_mul (by simpa only [iteratedDeriv_zero] using hLhol t₁ ht₁ t₂ ht₂)
                  (by simpa only [iteratedDeriv_zero] using hVbd 0 le_rfl t₁ ht₁)
                  (norm_nonneg _) (mul_nonneg (hML.trans hMLH) (Real.rpow_nonneg (abs_nonneg _) _))
        have h2 : ‖L t₂ (v t₁ - v t₂)‖ ≤ ML * (HV * |t₁ - t₂| ^ σ) := by
          calc
            ‖L t₂ (v t₁ - v t₂)‖ ≤ ‖L t₂‖ * ‖v t₁ - v t₂‖ := ContinuousLinearMap.le_opNorm _ _
            _ ≤ ML * (HV * |t₁ - t₂| ^ σ) :=
                mul_le_mul (by simpa only [iteratedDeriv_zero] using hLbd 0 le_rfl t₂ ht₂)
                  (by simpa only [iteratedDeriv_zero] using hVhol t₁ ht₁ t₂ ht₂)
                  (norm_nonneg _) hML
        exact (norm_add_le _ _).trans (by linarith only [h1, h2])
  | succ n ih =>
      intro I hI a b hab hSub hLen σ hσ₀ hσ₁ L v ML HL MV HV hML hMLH hMV hMVH hL hV hLbd hVbd hLhol hVhol
      have hCont : ContDiffOn ℝ (n + 1) (fun t => L t (v t)) I := hL.clm_apply hV
      have hDerivEq : ∀ t ∈ I, deriv (fun s => L s (v s)) t = (deriv L t) (v t) + L t (deriv v t) := by
        intro t ht
        have hLt := (hL.contDiffAt (hI.mem_nhds ht)).differentiableAt (by simp)
        have hVt := (hV.contDiffAt (hI.mem_nhds ht)).differentiableAt (by simp)
        exact (hLt.hasDerivAt.clm_apply hVt.hasDerivAt).deriv
      have hdLCont : ContDiffOn ℝ n (deriv L) I := fun t ht =>
        (contDiffAt_deriv (hL.contDiffAt (hI.mem_nhds ht))).contDiffWithinAt
      have hdVCont : ContDiffOn ℝ n (deriv v) I := fun t ht =>
        (contDiffAt_deriv (hV.contDiffAt (hI.mem_nhds ht))).contDiffWithinAt
      have hL_hol_n : ∀ t₁ ∈ Icc a b, ∀ t₂ ∈ Icc a b,
          ‖iteratedDeriv n L t₁ - iteratedDeriv n L t₂‖ ≤ ML * |t₁ - t₂| ^ σ := by
        intro t₁ ht₁ t₂ ht₂
        have hCn : ContDiffOn ℝ 1 (iteratedDeriv n L) I := fun t ht =>
          (contDiffAt_iteratedDeriv (hL.contDiffAt (hI.mem_nhds ht)) (by omega : 1 + n ≤ n + 1)).contDiffWithinAt
        exact norm_sub_rpow_le_of_deriv_le hI hab hSub hLen hσ₀ hσ₁ hML hCn
          (fun t ht => by rw [← iteratedDeriv_succ]; exact hLbd (n + 1) le_rfl t ht) ht₁ ht₂
      have hV_hol_n : ∀ t₁ ∈ Icc a b, ∀ t₂ ∈ Icc a b,
          ‖iteratedDeriv n v t₁ - iteratedDeriv n v t₂‖ ≤ MV * |t₁ - t₂| ^ σ := by
        intro t₁ ht₁ t₂ ht₂
        have hCn : ContDiffOn ℝ 1 (iteratedDeriv n v) I := fun t ht =>
          (contDiffAt_iteratedDeriv (hV.contDiffAt (hI.mem_nhds ht)) (by omega : 1 + n ≤ n + 1)).contDiffWithinAt
        exact norm_sub_rpow_le_of_deriv_le hI hab hSub hLen hσ₀ hσ₁ hMV hCn
          (fun t ht => by rw [← iteratedDeriv_succ]; exact hVbd (n + 1) le_rfl t ht) ht₁ ht₂
      have hdLbd : ∀ j ≤ n, ∀ t ∈ Icc a b, ‖iteratedDeriv j (deriv L) t‖ ≤ ML := fun j hj t ht => by
        rw [← iteratedDeriv_succ']; exact hLbd (j + 1) (Nat.add_le_add_right hj 1) t ht
      have hdVbd : ∀ j ≤ n, ∀ t ∈ Icc a b, ‖iteratedDeriv j (deriv v) t‖ ≤ MV := fun j hj t ht => by
        rw [← iteratedDeriv_succ']; exact hVbd (j + 1) (Nat.add_le_add_right hj 1) t ht
      have hdLhol : ∀ t₁ ∈ Icc a b, ∀ t₂ ∈ Icc a b,
          ‖iteratedDeriv n (deriv L) t₁ - iteratedDeriv n (deriv L) t₂‖ ≤ HL * |t₁ - t₂| ^ σ := by
        intro t₁ ht₁ t₂ ht₂
        simpa only [← iteratedDeriv_succ'] using hLhol t₁ ht₁ t₂ ht₂
      have hdVhol : ∀ t₁ ∈ Icc a b, ∀ t₂ ∈ Icc a b,
          ‖iteratedDeriv n (deriv v) t₁ - iteratedDeriv n (deriv v) t₂‖ ≤ HV * |t₁ - t₂| ^ σ := by
        intro t₁ ht₁ t₂ ht₂
        simpa only [← iteratedDeriv_succ'] using hVhol t₁ ht₁ t₂ ht₂
      have hTerm1 := ih hI hab hSub hLen hσ₀ hσ₁ hML hMLH hMV le_rfl hdLCont
        (hV.of_le (by exact_mod_cast Nat.le_succ n))
        hdLbd (fun j hj => hVbd j (Nat.le_succ_of_le hj)) hdLhol hV_hol_n
      have hTerm2 := ih hI hab hSub hLen hσ₀ hσ₁ hML le_rfl hMV hMVH
        (hL.of_le (by exact_mod_cast Nat.le_succ n)) hdVCont
        (fun j hj => hLbd j (Nat.le_succ_of_le hj)) hdVbd hL_hol_n hdVhol
      have hIterSucc (j : ℕ) (hj : j ≤ n) {t : ℝ} (ht : t ∈ I) :
          iteratedDeriv (j + 1) (fun s => L s (v s)) t =
            iteratedDeriv j (fun s => deriv L s (v s)) t +
            iteratedDeriv j (fun s => L s (deriv v s)) t := by
        have hNear : deriv (fun s => L s (v s)) =ᶠ[𝓝 t]
            fun s => (deriv L s) (v s) + L s (deriv v s) :=
          Eventually.mono (hI.mem_nhds ht) fun s hs => hDerivEq s hs
        rw [iteratedDeriv_succ', hNear.iteratedDeriv_eq j]
        have h1 : ContDiffAt ℝ j (fun s => deriv L s (v s)) t :=
          (hTerm1.1.contDiffAt (hI.mem_nhds ht)).of_le (by exact_mod_cast hj)
        have h2 : ContDiffAt ℝ j (fun s => L s (deriv v s)) t :=
          (hTerm2.1.contDiffAt (hI.mem_nhds ht)).of_le (by exact_mod_cast hj)
        exact iteratedDeriv_add h1 h2
      refine ⟨hCont, ?_, ?_⟩
      · intro j hj t ht
        cases j with
        | zero =>
            rw [iteratedDeriv_zero]
            have h0 : ‖L t (v t)‖ ≤ ML * MV :=
              ((L t).le_opNorm (v t)).trans
                (mul_le_mul (hLbd 0 (Nat.zero_le _) t ht) (hVbd 0 (Nat.zero_le _) t ht) (norm_nonneg _) hML)
            have h1 : (1 : ℝ) ≤ 2 ^ (n + 1) := one_le_pow₀ (by norm_num)
            exact h0.trans (by
              have := mul_le_mul_of_nonneg_right h1 (mul_nonneg hML hMV)
              linarith only [this])
        | succ j' =>
            have hj' : j' ≤ n := Nat.succ_le_succ_iff.mp hj
            rw [hIterSucc j' hj' (hSub ht)]
            calc
              ‖iteratedDeriv j' (fun s => deriv L s (v s)) t +
                  iteratedDeriv j' (fun s => L s (deriv v s)) t‖
                ≤ ‖iteratedDeriv j' (fun s => deriv L s (v s)) t‖ +
                    ‖iteratedDeriv j' (fun s => L s (deriv v s)) t‖ := norm_add_le _ _
              _ ≤ (2 : ℝ) ^ n * ML * MV + (2 : ℝ) ^ n * ML * MV :=
                  add_le_add (hTerm1.2.1 j' hj' t ht) (hTerm2.2.1 j' hj' t ht)
              _ = (2 : ℝ) ^ (n + 1) * ML * MV := by rw [pow_succ']; ring
      · intro t₁ ht₁ t₂ ht₂
        rw [hIterSucc n le_rfl (hSub ht₁), hIterSucc n le_rfl (hSub ht₂)]
        have hArrange :
            (iteratedDeriv n (fun s => deriv L s (v s)) t₁ + iteratedDeriv n (fun s => L s (deriv v s)) t₁) -
            (iteratedDeriv n (fun s => deriv L s (v s)) t₂ + iteratedDeriv n (fun s => L s (deriv v s)) t₂) =
            (iteratedDeriv n (fun s => deriv L s (v s)) t₁ - iteratedDeriv n (fun s => deriv L s (v s)) t₂) +
            (iteratedDeriv n (fun s => L s (deriv v s)) t₁ - iteratedDeriv n (fun s => L s (deriv v s)) t₂) := by
          abel
        rw [hArrange]
        have hMid : HL * MV + ML * MV + (ML * MV + ML * HV) ≤ 2 * (HL * MV + ML * HV) := by
          have h1 : ML * MV ≤ HL * MV := mul_le_mul_of_nonneg_right hMLH hMV
          have h2 : ML * MV ≤ ML * HV := mul_le_mul_of_nonneg_left hMVH hML
          linarith only [h1, h2]
        calc
          ‖(iteratedDeriv n (fun s => deriv L s (v s)) t₁ - iteratedDeriv n (fun s => deriv L s (v s)) t₂) +
              (iteratedDeriv n (fun s => L s (deriv v s)) t₁ - iteratedDeriv n (fun s => L s (deriv v s)) t₂)‖
            ≤ ‖iteratedDeriv n (fun s => deriv L s (v s)) t₁ - iteratedDeriv n (fun s => deriv L s (v s)) t₂‖ +
                ‖iteratedDeriv n (fun s => L s (deriv v s)) t₁ - iteratedDeriv n (fun s => L s (deriv v s)) t₂‖ :=
                norm_add_le _ _
          _ ≤ (2 : ℝ) ^ n * (HL * MV + ML * MV) * |t₁ - t₂| ^ σ +
                (2 : ℝ) ^ n * (ML * MV + ML * HV) * |t₁ - t₂| ^ σ :=
                add_le_add (hTerm1.2.2 t₁ ht₁ t₂ ht₂) (hTerm2.2.2 t₁ ht₁ t₂ ht₂)
          _ = (2 : ℝ) ^ n * (HL * MV + ML * MV + (ML * MV + ML * HV)) * |t₁ - t₂| ^ σ := by ring
          _ ≤ (2 : ℝ) ^ n * (2 * (HL * MV + ML * HV)) * |t₁ - t₂| ^ σ := by
                have hd : 0 ≤ |t₁ - t₂| ^ σ := Real.rpow_nonneg (abs_nonneg _) _
                exact mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left hMid (by positivity)) hd
          _ = (2 : ℝ) ^ (n + 1) * (HL * MV + ML * HV) * |t₁ - t₂| ^ σ := by rw [pow_succ']; ring

/-- Monotonicity of `HolderNormLe` in the constant `Q`. -/
theorem holderNormLe_mono {I : Set ℝ} {m : ℕ} {σ Q₁ Q₂ : ℝ} {f : ℝ → ℝ}
    (hQ : Q₁ ≤ Q₂) (hf : HolderNormLe I m σ Q₁ f) : HolderNormLe I m σ Q₂ f :=
  ⟨hf.1, fun j hj x hx => (hf.2.1 j hj x hx).trans hQ, fun x hx y hy =>
    (hf.2.2 x hx y hy).trans (mul_le_mul_of_nonneg_right hQ (Real.rpow_nonneg (abs_nonneg _) _))⟩

/-- Difference of two `HolderNormLe` functions on the same set. -/
theorem holderNormLe_sub {I : Set ℝ} {m : ℕ} {σ Q₁ Q₂ : ℝ} {f g : ℝ → ℝ}
    (hU : UniqueDiffOn ℝ I) (hf : HolderNormLe I m σ Q₁ f) (hg : HolderNormLe I m σ Q₂ g) :
    HolderNormLe I m σ (Q₁ + Q₂) (fun x => f x - g x) := by
  refine ⟨hf.1.sub hg.1, ?_, ?_⟩
  · intro j hj x hx
    have hfAt : ContDiffWithinAt ℝ j f I x := (hf.1.of_le (by exact_mod_cast hj)) x hx
    have hgAt : ContDiffWithinAt ℝ j g I x := (hg.1.of_le (by exact_mod_cast hj)) x hx
    rw [show (fun x => f x - g x) = f - g from rfl, iteratedDerivWithin_sub hx hU hfAt hgAt]
    exact (abs_sub _ _).trans (add_le_add (hf.2.1 j hj x hx) (hg.2.1 j hj x hx))
  · intro x hx y hy
    have hfX : ContDiffWithinAt ℝ m f I x := hf.1 x hx
    have hgX : ContDiffWithinAt ℝ m g I x := hg.1 x hx
    have hfY : ContDiffWithinAt ℝ m f I y := hf.1 y hy
    have hgY : ContDiffWithinAt ℝ m g I y := hg.1 y hy
    rw [show (fun x => f x - g x) = f - g from rfl,
      iteratedDerivWithin_sub hx hU hfX hgX, iteratedDerivWithin_sub hy hU hfY hgY]
    have hEq : (iteratedDerivWithin m f I x - iteratedDerivWithin m g I x) -
        (iteratedDerivWithin m f I y - iteratedDerivWithin m g I y) =
        (iteratedDerivWithin m f I x - iteratedDerivWithin m f I y) -
        (iteratedDerivWithin m g I x - iteratedDerivWithin m g I y) := by ring
    rw [hEq]
    calc
      _ ≤ |iteratedDerivWithin m f I x - iteratedDerivWithin m f I y| +
            |iteratedDerivWithin m g I x - iteratedDerivWithin m g I y| := abs_sub _ _
      _ ≤ Q₁ * |x - y| ^ σ + Q₂ * |x - y| ^ σ := add_le_add (hf.2.2 x hx y hy) (hg.2.2 x hx y hy)
      _ = (Q₁ + Q₂) * |x - y| ^ σ := by ring

private theorem iteratedDerivWithin_lower_rpow_le {a b : ℝ} (hab : a < b) {m : ℕ} {σ Q : ℝ}
    (hσ₀ : 0 ≤ σ) (hσ₁ : σ ≤ 1) {f : ℝ → ℝ} (hf : HolderNormLe (Icc a b) m σ Q f)
    {i : ℕ} (hi : i ≤ m) (x y : ℝ) (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) :
    |iteratedDerivWithin i f (Icc a b) x - iteratedDerivWithin i f (Icc a b) y| ≤
      (2 * max Q 0) * |x - y| ^ σ := by
  have hQ₀ : 0 ≤ max Q 0 := le_max_right Q 0
  rcases eq_or_lt_of_le hi with rfl | hilt
  · exact (hf.2.2 x hx y hy).trans (mul_le_mul_of_nonneg_right
      ((le_max_left Q 0).trans (by linarith only [hQ₀])) (Real.rpow_nonneg (abs_nonneg _) _))
  · by_cases hxy : |x - y| ≤ 1
    · have hU : UniqueDiffOn ℝ (Icc a b) := uniqueDiffOn_Icc hab
      have hDiff : DifferentiableOn ℝ (iteratedDerivWithin i f (Icc a b)) (Icc a b) :=
        hf.1.differentiableOn_iteratedDerivWithin (by exact_mod_cast hilt) hU
      have hDerivBd : ∀ z ∈ Icc a b,
          ‖derivWithin (iteratedDerivWithin i f (Icc a b)) (Icc a b) z‖ ≤ max Q 0 := by
        intro z hz
        rw [← iteratedDerivWithin_succ, Real.norm_eq_abs]
        exact (hf.2.1 (i + 1) (Nat.succ_le_of_lt hilt) z hz).trans (le_max_left Q 0)
      have hLip := (convex_Icc a b).norm_image_sub_le_of_norm_derivWithin_le hDiff hDerivBd hy hx
      rw [Real.norm_eq_abs, Real.norm_eq_abs] at hLip
      calc
        |iteratedDerivWithin i f (Icc a b) x - iteratedDerivWithin i f (Icc a b) y|
          ≤ max Q 0 * |x - y| := hLip
        _ ≤ max Q 0 * |x - y| ^ σ :=
            mul_le_mul_of_nonneg_left (Real.self_le_rpow_of_le_one (abs_nonneg _) hxy hσ₁) hQ₀
        _ ≤ (2 * max Q 0) * |x - y| ^ σ :=
            mul_le_mul_of_nonneg_right (by linarith only [hQ₀]) (Real.rpow_nonneg (abs_nonneg _) _)
    · have h1 := (hf.2.1 i hi x hx).trans (le_max_left Q 0)
      have h2 := (hf.2.1 i hi y hy).trans (le_max_left Q 0)
      have hp : 1 ≤ |x - y| ^ σ := Real.one_le_rpow (lt_of_not_ge hxy).le hσ₀
      calc
        |iteratedDerivWithin i f (Icc a b) x - iteratedDerivWithin i f (Icc a b) y|
          ≤ |iteratedDerivWithin i f (Icc a b) x| + |iteratedDerivWithin i f (Icc a b) y| := abs_sub _ _
        _ ≤ max Q 0 + max Q 0 := add_le_add h1 h2
        _ = 2 * max Q 0 * 1 := by ring
        _ ≤ 2 * max Q 0 * |x - y| ^ σ := mul_le_mul_of_nonneg_left hp (by positivity)

/-- Product of two `HolderNormLe` functions on a nontrivial closed interval `Icc a b`. -/
theorem holderNormLe_mul {a b : ℝ} (hab : a < b) {m : ℕ} {σ Q₁ Q₂ : ℝ} {f g : ℝ → ℝ}
    (hσ₀ : 0 ≤ σ) (hσ₁ : σ ≤ 1)
    (hf : HolderNormLe (Icc a b) m σ Q₁ f) (hg : HolderNormLe (Icc a b) m σ Q₂ g) :
    HolderNormLe (Icc a b) m σ ((2 : ℝ) ^ (m + 2) * max Q₁ 0 * max Q₂ 0) (fun x => f x * g x) := by
  have hU : UniqueDiffOn ℝ (Icc a b) := uniqueDiffOn_Icc hab
  have hQ₁ : 0 ≤ max Q₁ 0 := le_max_right Q₁ 0
  have hQ₂ : 0 ≤ max Q₂ 0 := le_max_right Q₂ 0
  refine ⟨hf.1.mul hg.1, ?_, ?_⟩
  · intro j hj x hx
    have hfAt : ContDiffWithinAt ℝ j f (Icc a b) x := (hf.1.of_le (by exact_mod_cast hj)) x hx
    have hgAt : ContDiffWithinAt ℝ j g (Icc a b) x := (hg.1.of_le (by exact_mod_cast hj)) x hx
    rw [show (fun x => f x * g x) = f * g from rfl, iteratedDerivWithin_mul hx hU hfAt hgAt]
    have hChoose : (∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ)) = (2 : ℝ) ^ j := by
      exact_mod_cast Nat.sum_range_choose j
    calc
      |∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) *
          iteratedDerivWithin i f (Icc a b) x * iteratedDerivWithin (j - i) g (Icc a b) x|
        ≤ ∑ i ∈ Finset.range (j + 1), |(j.choose i : ℝ) *
            iteratedDerivWithin i f (Icc a b) x * iteratedDerivWithin (j - i) g (Icc a b) x| :=
            Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * (max Q₁ 0 * max Q₂ 0) := by
          refine Finset.sum_le_sum fun i hi => ?_
          have hij : i ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
          have hBin : 0 ≤ (j.choose i : ℝ) := Nat.cast_nonneg _
          rw [abs_mul, abs_mul, abs_of_nonneg hBin, mul_assoc]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul ((hf.2.1 i (hij.trans hj) x hx).trans (le_max_left Q₁ 0))
              ((hg.2.1 (j - i) (by omega) x hx).trans (le_max_left Q₂ 0))
              (abs_nonneg _) hQ₁) hBin
      _ = (2 : ℝ) ^ j * (max Q₁ 0 * max Q₂ 0) := by rw [← Finset.sum_mul, hChoose]
      _ ≤ (2 : ℝ) ^ (m + 2) * max Q₁ 0 * max Q₂ 0 := by
          have hp : (2 : ℝ) ^ j ≤ (2 : ℝ) ^ (m + 2) :=
            pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)
          exact (mul_le_mul_of_nonneg_right hp (mul_nonneg hQ₁ hQ₂)).trans_eq (by ring)
  · intro x hx y hy
    rw [show (fun z => f z * g z) = f * g from rfl,
      iteratedDerivWithin_mul hx hU (hf.1 x hx) (hg.1 x hx),
      iteratedDerivWithin_mul hy hU (hf.1 y hy) (hg.1 y hy),
      ← Finset.sum_sub_distrib]
    have hChoose : (∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ)) = (2 : ℝ) ^ m := by
      exact_mod_cast Nat.sum_range_choose m
    calc
      |∑ i ∈ Finset.range (m + 1),
          ((m.choose i : ℝ) * iteratedDerivWithin i f (Icc a b) x * iteratedDerivWithin (m - i) g (Icc a b) x -
           (m.choose i : ℝ) * iteratedDerivWithin i f (Icc a b) y * iteratedDerivWithin (m - i) g (Icc a b) y)|
        ≤ ∑ i ∈ Finset.range (m + 1),
            |(m.choose i : ℝ) * iteratedDerivWithin i f (Icc a b) x * iteratedDerivWithin (m - i) g (Icc a b) x -
             (m.choose i : ℝ) * iteratedDerivWithin i f (Icc a b) y * iteratedDerivWithin (m - i) g (Icc a b) y| :=
            Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) * (4 * max Q₁ 0 * max Q₂ 0 * |x - y| ^ σ) := by
          refine Finset.sum_le_sum fun i hi => ?_
          have him : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
          have hBin : 0 ≤ (m.choose i : ℝ) := Nat.cast_nonneg _
          have hEq :
              (m.choose i : ℝ) * iteratedDerivWithin i f (Icc a b) x * iteratedDerivWithin (m - i) g (Icc a b) x -
              (m.choose i : ℝ) * iteratedDerivWithin i f (Icc a b) y * iteratedDerivWithin (m - i) g (Icc a b) y =
              (m.choose i : ℝ) *
                (iteratedDerivWithin i f (Icc a b) x *
                  (iteratedDerivWithin (m - i) g (Icc a b) x - iteratedDerivWithin (m - i) g (Icc a b) y) +
                 (iteratedDerivWithin i f (Icc a b) x - iteratedDerivWithin i f (Icc a b) y) *
                  iteratedDerivWithin (m - i) g (Icc a b) y) := by ring
          rw [hEq, abs_mul, abs_of_nonneg hBin]
          refine mul_le_mul_of_nonneg_left ?_ hBin
          have hT1 : |iteratedDerivWithin i f (Icc a b) x *
              (iteratedDerivWithin (m - i) g (Icc a b) x - iteratedDerivWithin (m - i) g (Icc a b) y)| ≤
              max Q₁ 0 * ((2 * max Q₂ 0) * |x - y| ^ σ) := by
            rw [abs_mul]
            exact mul_le_mul ((hf.2.1 i him x hx).trans (le_max_left Q₁ 0))
              (iteratedDerivWithin_lower_rpow_le hab hσ₀ hσ₁ hg (by omega) x y hx hy) (abs_nonneg _) hQ₁
          have hT2 : |(iteratedDerivWithin i f (Icc a b) x - iteratedDerivWithin i f (Icc a b) y) *
              iteratedDerivWithin (m - i) g (Icc a b) y| ≤
              ((2 * max Q₁ 0) * |x - y| ^ σ) * max Q₂ 0 := by
            rw [abs_mul]
            exact mul_le_mul (iteratedDerivWithin_lower_rpow_le hab hσ₀ hσ₁ hf him x y hx hy)
              ((hg.2.1 (m - i) (by omega) y hy).trans (le_max_left Q₂ 0)) (abs_nonneg _) (by positivity)
          exact (abs_add_le _ _).trans ((add_le_add hT1 hT2).trans_eq (by ring))
      _ = (2 : ℝ) ^ m * (4 * max Q₁ 0 * max Q₂ 0 * |x - y| ^ σ) := by rw [← Finset.sum_mul, hChoose]
      _ = (2 : ℝ) ^ (m + 2) * max Q₁ 0 * max Q₂ 0 * |x - y| ^ σ := by
          rw [pow_add]; norm_num; ring

/-! ### Closed-patch curve regularity up to the boundary -/

/-- Recursive polynomial coefficient for `1..m` derivatives along closed-patch curves. -/
def patchDerivCoeff : ℕ → ℝ → ℝ
  | 0, _ => 1
  | n + 1, B => (2 : ℝ) ^ n * B * patchDerivCoeff n B

/-- Recursive polynomial coefficient for the `σ`-Hölder modulus along closed-patch curves. -/
def patchHolCoeff : ℕ → ℝ → ℝ
  | 0, B => B
  | n + 1, B => (2 : ℝ) ^ (n + 1) * B * patchHolCoeff n B

theorem patchDerivCoeff_pos {B : ℝ} (hB : 1 ≤ B) : ∀ n, 1 ≤ patchDerivCoeff n B
  | 0 => le_rfl
  | n + 1 => by
      unfold patchDerivCoeff
      have h1 : 1 ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
      have h2 := patchDerivCoeff_pos hB n
      exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h1 hB) h2

theorem patchDerivCoeff_le_patchHolCoeff {B : ℝ} (hB : 1 ≤ B) :
    ∀ n, patchDerivCoeff n B ≤ patchHolCoeff n B
  | 0 => hB
  | n + 1 => by
      unfold patchDerivCoeff patchHolCoeff
      have ih := patchDerivCoeff_le_patchHolCoeff hB n
      have hPow : (2 : ℝ) ^ n ≤ (2 : ℝ) ^ (n + 1) :=
        pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (Nat.le_succ n)
      have hC : 0 ≤ patchDerivCoeff n B := by linarith only [patchDerivCoeff_pos hB n]
      exact mul_le_mul (mul_le_mul_of_nonneg_right hPow (by linarith)) ih hC (by positivity)

private theorem closedPatchJets_holderBound_derivative {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {U : Set E} {f : E → F}
    {k : ℕ} {J : ClosedPatchJets U f (k + 1)} {σ : ℝ} {M : ℕ → ℝ} {H : ℝ}
    (hB : J.HolderBound σ M H) :
    J.derivative.HolderBound σ (fun j => M (j + 1)) H where
  M_nonneg j hj := hB.M_nonneg (j + 1) (Nat.add_le_add_right hj 1)
  H_nonneg := hB.H_nonneg
  jet_le j hj x hx := by
    simpa only [ClosedPatchJets.derivative, LinearIsometryEquiv.norm_map] using
      hB.jet_le (j + 1) (Nat.add_le_add_right hj 1) x hx
  increment_le x hx y hy hne := by
    simpa only [ClosedPatchJets.derivative, ← LinearIsometryEquiv.map_sub,
      LinearIsometryEquiv.norm_map] using hB.increment_le x hx y hy hne

private theorem continuousOn_closedPatchJets_value {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {U : Set E} {f : E → F}
    {k : ℕ} (J : ClosedPatchJets U f k) : ContinuousOn J.value (closure U) := by
  have heq : J.value = fun x => J.jet 0 x Fin.elim0 := rfl
  rw [heq]
  exact ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin 0 => E) F Fin.elim0).continuous.comp_continuousOn
    (J.continuous 0 (Nat.zero_le k)))

private theorem patchCurve_hasDerivAt {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F]
    {U : Set Cartesian} {f : Cartesian → F} {k : ℕ} (J : ClosedPatchJets U f (k + 1))
    {a₀ b₀ : ℝ} (_hab₀ : a₀ < b₀) {γ : ℝ → ℝ → Cartesian}
    (hIn : ∀ r ∈ Ioo (0 : ℝ) 1, ∀ t ∈ Ioo a₀ b₀, γ r t ∈ U)
    (hEnd : ∀ t ∈ Ioo a₀ b₀, γ 1 t ∈ closure U)
    (hCont : ContinuousOn (fun p : ℝ × ℝ => γ p.1 p.2) (Ioc (0 : ℝ) 1 ×ˢ Ioo a₀ b₀))
    (hSmoothR : ∀ r ∈ Ioo (0 : ℝ) 1, ContDiffOn ℝ 1 (γ r) (Ioo a₀ b₀))
    (hContDeriv : ContinuousOn (fun p : ℝ × ℝ => deriv (γ p.1) p.2) (Ioc (0 : ℝ) 1 ×ˢ Ioo a₀ b₀))
    {t : ℝ} (ht : t ∈ Ioo a₀ b₀) :
    HasDerivAt (fun s => J.value (γ 1 s)) (J.derivative.value (γ 1 t) (deriv (γ 1) t)) t := by
  let I := Ioo a₀ b₀
  let a' := (a₀ + t) / 2
  let b' := (t + b₀) / 2
  have ha' : a₀ < a' := by dsimp [a']; linarith [ht.1]
  have ha't : a' < t := by dsimp [a']; linarith [ht.1]
  have htb' : t < b' := by dsimp [b']; linarith [ht.2]
  have hb' : b' < b₀ := by dsimp [b']; linarith [ht.2]
  have hSubI : Icc a' b' ⊆ I := fun s hs => ⟨lt_of_lt_of_le ha' hs.1, lt_of_le_of_lt hs.2 hb'⟩
  have hJ0 : ContinuousOn J.value (closure U) := continuousOn_closedPatchJets_value J
  have hJ1 : ContinuousOn J.derivative.value (closure U) := continuousOn_closedPatchJets_value J.derivative
  have hClMap : MapsTo (fun p : ℝ × ℝ => γ p.1 p.2) (Ioc (0 : ℝ) 1 ×ˢ I) (closure U) := by
    rintro ⟨r, s⟩ ⟨⟨hr0, hr1⟩, hs⟩
    rcases lt_or_eq_of_le hr1 with hlt | rfl
    · exact subset_closure (hIn r ⟨hr0, hlt⟩ s hs)
    · exact hEnd s hs
  let gInt : ℝ × ℝ → F := fun p => J.derivative.value (γ p.1 p.2) (deriv (γ p.1) p.2)
  let gVal : ℝ × ℝ → F := fun p => J.value (γ p.1 p.2)
  have hIntCont : ContinuousOn gInt (Ioc (0 : ℝ) 1 ×ˢ I) :=
    (hJ1.comp hCont hClMap).clm_apply hContDeriv
  have hValCont : ContinuousOn gVal (Ioc (0 : ℝ) 1 ×ˢ I) := hJ0.comp hCont hClMap
  have hFTC (x : ℝ) (hx : x ∈ Ioo a' b') :
      (∫ s in a'..x, gInt (1, s)) = gVal (1, x) - gVal (1, a') := by
    let r : ℕ → ℝ := fun n => 1 - 1 / ((n : ℝ) + 1 + 1)
    have hrMem (n : ℕ) : r n ∈ Ioo (0 : ℝ) 1 := by
      have hn : (2 : ℝ) ≤ (n : ℝ) + 1 + 1 := by linarith
      have hdiv : 0 < 1 / ((n : ℝ) + 1 + 1) := by positivity
      have hdiv_le : 1 / ((n : ℝ) + 1 + 1) ≤ 1 / 2 := (one_div_le_one_div (by positivity) (by norm_num)).mpr hn
      exact ⟨by linarith only [hdiv_le], by linarith only [hdiv]⟩
    have hrTend : Tendsto r atTop (𝓝 (1 : ℝ)) := by
      have h0 : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1 + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1) |>.congr fun n => by
          simp [Nat.cast_add, add_assoc]
      simpa only [sub_zero] using tendsto_const_nhds.sub h0
    have ha'x : a' ≤ x := hx.1.le
    have hxIcc : Icc a' x ⊆ I := fun s hs => hSubI ⟨hs.1, hs.2.trans hx.2.le⟩
    have hEqN (n : ℕ) :
        (∫ s in a'..x, gInt (r n, s)) = gVal (r n, x) - gVal (r n, a') := by
      have hDeriv : ∀ s ∈ uIcc a' x,
          HasDerivAt (fun u => gVal (r n, u)) (gInt (r n, s)) s := by
        intro s hs
        rw [uIcc_of_le ha'x] at hs
        have hsI := hxIcc hs
        have hyU := hIn (r n) (hrMem n) s hsI
        have hF : HasFDerivAt f (fderivWithin ℝ f U (γ (r n) s)) (γ (r n) s) := by
          have hCA : ContDiffAt ℝ 1 f (γ (r n) s) :=
            (J.contDiffOn.of_le (by simp)).contDiffAt (J.isOpen.mem_nhds hyU)
          rw [fderivWithin_of_isOpen J.isOpen hyU]
          exact (hCA.differentiableAt (by simp)).hasFDerivAt
        have hG : HasDerivAt (γ (r n)) (deriv (γ (r n)) s) s :=
          ((hSmoothR (r n) (hrMem n)).contDiffAt (isOpen_Ioo.mem_nhds hsI)).differentiableAt
            (by simp) |>.hasDerivAt
        have hComp := hF.comp_hasDerivAt s hG
        have hNear : (fun u => gVal (r n, u)) =ᶠ[𝓝 s] (fun u => f (γ (r n) u)) :=
          Eventually.mono (isOpen_Ioo.mem_nhds hsI) fun u hu =>
            J.value_eq (hIn (r n) (hrMem n) u hu)
        have hValEq : J.derivative.value (γ (r n) s) = fderivWithin ℝ f U (γ (r n) s) :=
          J.derivative.value_eq hyU
        change HasDerivAt (fun u => gVal (r n, u)) (J.derivative.value (γ (r n) s) (deriv (γ (r n)) s)) s
        rw [hValEq]
        exact hComp.congr_of_eventuallyEq hNear
      have hInt : IntervalIntegrable (fun s => gInt (r n, s)) volume a' x := by
        refine ContinuousOn.intervalIntegrable ?_
        rw [uIcc_of_le ha'x]
        exact hIntCont.comp (continuous_const.prodMk continuous_id).continuousOn
          fun u hu => ⟨⟨(hrMem n).1, (hrMem n).2.le⟩, hxIcc hu⟩
      exact intervalIntegral.integral_eq_sub_of_hasDerivAt hDeriv hInt
    let K : Set (ℝ × ℝ) := Icc (1 / 2 : ℝ) 1 ×ˢ Icc a' b'
    have hKComp : IsCompact K := isCompact_Icc.prod isCompact_Icc
    have hKSub : K ⊆ Ioc (0 : ℝ) 1 ×ˢ I := fun ⟨p1, p2⟩ hp => ⟨⟨by linarith [hp.1.1], hp.1.2⟩, hSubI hp.2⟩
    obtain ⟨M_bd, hM_bd⟩ := hKComp.exists_bound_of_continuousOn (hIntCont.mono hKSub)
    have hrHalf (n : ℕ) : 1 / 2 ≤ r n := by
      have hn : (2 : ℝ) ≤ (n : ℝ) + 1 + 1 := by linarith
      have : 1 / ((n : ℝ) + 1 + 1) ≤ 1 / 2 := (one_div_le_one_div (by positivity) (by norm_num)).mpr hn
      linarith only [this]
    have hBound (n : ℕ) (s : ℝ) (hs : s ∈ Ioc a' x) : ‖gInt (r n, s)‖ ≤ M_bd :=
      hM_bd (r n, s) ⟨⟨hrHalf n, (hrMem n).2.le⟩, hs.1.le, hs.2.trans hx.2.le⟩
    have hLHS_tend :
        Tendsto (fun n : ℕ => ∫ s in a'..x, gInt (r n, s))
          atTop (𝓝 (∫ s in a'..x, gInt (1, s))) := by
      simp_rw [intervalIntegral.integral_of_le ha'x]
      refine MeasureTheory.tendsto_integral_of_dominated_convergence (fun _ => M_bd) ?_ ?_ ?_ ?_
      · intro n
        have hContS : ContinuousOn (fun s => gInt (r n, s)) (Ioc a' x) :=
          hIntCont.comp (continuous_const.prodMk continuous_id).continuousOn
            fun u hu => ⟨⟨(hrMem n).1, (hrMem n).2.le⟩, hSubI ⟨hu.1.le, hu.2.trans hx.2.le⟩⟩
        exact hContS.aestronglyMeasurable measurableSet_Ioc
      · exact integrableOn_const (hs := measure_Ioc_lt_top.ne)
      · intro n
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
        exact hBound n s hs
      · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
        have hsI : s ∈ I := hSubI ⟨hs.1.le, hs.2.trans hx.2.le⟩
        have hLimP : Tendsto (fun n : ℕ => (r n, s)) atTop (𝓝[(Ioc (0 : ℝ) 1 ×ˢ I)] (1, s)) :=
          tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (hrTend.prodMk_nhds (tendsto_const_nhds (x := s)))
            (Eventually.of_forall fun n => ⟨⟨(hrMem n).1, (hrMem n).2.le⟩, hsI⟩)
        exact (hIntCont (1, s) ⟨⟨zero_lt_one, le_rfl⟩, hsI⟩).tendsto.comp hLimP
    have hValTend (z : ℝ) (hz : z ∈ I) :
        Tendsto (fun n : ℕ => gVal (r n, z)) atTop (𝓝 (gVal (1, z))) := by
      have hLimP : Tendsto (fun n : ℕ => (r n, z)) atTop (𝓝[(Ioc (0 : ℝ) 1 ×ˢ I)] (1, z)) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (hrTend.prodMk_nhds (tendsto_const_nhds (x := z)))
          (Eventually.of_forall fun n => ⟨⟨(hrMem n).1, (hrMem n).2.le⟩, hz⟩)
      exact (hValCont (1, z) ⟨⟨zero_lt_one, le_rfl⟩, hz⟩).tendsto.comp hLimP
    have hRHS_tend :
        Tendsto (fun n : ℕ => gVal (r n, x) - gVal (r n, a'))
          atTop (𝓝 (gVal (1, x) - gVal (1, a'))) :=
      (hValTend x (hSubI ⟨hx.1.le, hx.2.le⟩)).sub (hValTend a' (hSubI ⟨le_rfl, ha't.le.trans htb'.le⟩))
    exact tendsto_nhds_unique hLHS_tend (hRHS_tend.congr fun n => (hEqN n).symm)
  have hCont1 : ContinuousOn (fun s => gInt (1, s)) (Icc a' b') :=
    hIntCont.comp (continuous_const.prodMk continuous_id).continuousOn
      fun u hu => ⟨⟨zero_lt_one, le_rfl⟩, hSubI hu⟩
  have hInt1 : IntervalIntegrable (fun s => gInt (1, s)) volume a' t := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le ha't.le]
    exact hCont1.mono (Icc_subset_Icc_right htb'.le)
  have hMeas1 : StronglyMeasurableAtFilter (fun s => gInt (1, s)) (𝓝 t) volume :=
    ⟨Ioo a' b', isOpen_Ioo.mem_nhds ⟨ha't, htb'⟩,
      (hCont1.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo⟩
  have hCA1 : ContinuousAt (fun s => gInt (1, s)) t :=
    (hCont1 t ⟨ha't.le, htb'.le⟩).continuousAt (mem_of_superset (isOpen_Ioo.mem_nhds ⟨ha't, htb'⟩) Ioo_subset_Icc_self)
  have hDerivInt := (intervalIntegral.integral_hasDerivAt_right hInt1 hMeas1 hCA1).const_add (gVal (1, a'))
  have hNearEq : (fun x => gVal (1, a') + ∫ s in a'..x, gInt (1, s)) =ᶠ[𝓝 t]
      fun x => J.value (γ 1 x) := by
    filter_upwards [isOpen_Ioo.mem_nhds ⟨ha't, htb'⟩] with x hx
    change gVal (1, a') + ∫ s in a'..x, gInt (1, s) = gVal (1, x)
    rw [hFTC x hx]; abel
  exact hDerivInt.congr_of_eventuallyEq hNearEq.symm

/-- Closed-patch curve regularity for all orders `n`: passes interior smooth curves `γ r t ∈ U`
to the wall `γ 1 t ∈ closure U` and propagates derivative and `σ`-Hölder bounds. -/
theorem patchCurve_closed :
    ∀ (n : ℕ) {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
      {U : Set Cartesian} {f : Cartesian → F} (J : ClosedPatchJets U f n)
      {a₀ b₀ a b : ℝ}, a₀ < b₀ → a ≤ b → Icc a b ⊆ Ioo a₀ b₀ →
      b - a ≤ 1 → ∀ {σ : ℝ}, 0 ≤ σ → σ ≤ 1 →
      ∀ {M : ℕ → ℝ} {H : ℝ}, J.HolderBound σ M H →
      ∀ {γ : ℝ → ℝ → Cartesian},
      (∀ r ∈ Ioo (0 : ℝ) 1, ∀ t ∈ Ioo a₀ b₀, γ r t ∈ U) →
      (∀ t ∈ Ioo a₀ b₀, γ 1 t ∈ closure U) →
      ContinuousOn (fun p : ℝ × ℝ => γ p.1 p.2) (Ioc (0 : ℝ) 1 ×ˢ Ioo a₀ b₀) →
      (∀ r ∈ Ioo (0 : ℝ) 1, ContDiffOn ℝ 1 (γ r) (Ioo a₀ b₀)) →
      ContDiffOn ℝ (n + 1) (γ 1) (Ioo a₀ b₀) →
      ContinuousOn (fun p : ℝ × ℝ => deriv (γ p.1) p.2) (Ioc (0 : ℝ) 1 ×ˢ Ioo a₀ b₀) →
      ∀ {Bγ : ℝ}, 1 ≤ Bγ →
      (∀ j, 1 ≤ j → j ≤ n + 1 → ∀ t ∈ Icc a b, ‖iteratedDeriv j (γ 1) t‖ ≤ Bγ) →
      ContDiffOn ℝ n (fun t => J.value (γ 1 t)) (Ioo a₀ b₀) ∧
        (∀ j ≤ n, ∀ t ∈ Icc a b,
          ‖iteratedDeriv j (fun s => J.value (γ 1 s)) t‖ ≤
            patchDerivCoeff n Bγ * (∑ i ∈ Finset.range (n + 1), M i)) ∧
        (∀ t₁ ∈ Icc a b, ∀ t₂ ∈ Icc a b,
          ‖iteratedDeriv n (fun s => J.value (γ 1 s)) t₁ -
            iteratedDeriv n (fun s => J.value (γ 1 s)) t₂‖ ≤
            patchHolCoeff n Bγ * (H + ∑ i ∈ Finset.range (n + 1), M i) * |t₁ - t₂| ^ σ) := by
  intro n
  induction n with
  | zero =>
      intro F _ _ _ U f J a₀ b₀ a b _ _ hSub _ σ hσ₀ hσ₁ M H hJB γ _ hEnd hCont _ hSmooth1 _ Bγ hBγ1 hBγ
      have hJ0 : ContinuousOn J.value (closure U) := continuousOn_closedPatchJets_value J
      have hCont1 : ContinuousOn (γ 1) (Ioo a₀ b₀) :=
        hCont.comp (continuous_const.prodMk continuous_id).continuousOn
          fun u hu => ⟨⟨zero_lt_one, le_rfl⟩, hu⟩
      have hContVal : ContDiffOn ℝ 0 (fun t => J.value (γ 1 t)) (Ioo a₀ b₀) :=
        contDiffOn_zero.mpr (hJ0.comp hCont1 fun t ht => hEnd t ht)
      have hBd0 : ∀ j ≤ 0, ∀ t ∈ Icc a b,
          ‖iteratedDeriv j (fun s => J.value (γ 1 s)) t‖ ≤
            patchDerivCoeff 0 Bγ * (∑ i ∈ Finset.range 1, M i) := by
        intro j hj t ht
        rw [Nat.eq_zero_of_le_zero hj, iteratedDeriv_zero, patchDerivCoeff, one_mul, Finset.sum_range_one]
        have hJet := hJB.jet_le 0 le_rfl (γ 1 t) (hEnd t (hSub ht))
        have hOp : ‖J.value (γ 1 t)‖ ≤ ‖J.jet 0 (γ 1 t)‖ := by
          change ‖(J.jet 0 (γ 1 t)) Fin.elim0‖ ≤ ‖J.jet 0 (γ 1 t)‖
          simpa only [Finset.univ_eq_empty, Finset.prod_empty, mul_one] using
            (J.jet 0 (γ 1 t)).le_opNorm Fin.elim0
        exact hOp.trans hJet
      have hHol0 : ∀ t₁ ∈ Icc a b, ∀ t₂ ∈ Icc a b,
          ‖iteratedDeriv 0 (fun s => J.value (γ 1 s)) t₁ -
            iteratedDeriv 0 (fun s => J.value (γ 1 s)) t₂‖ ≤
            patchHolCoeff 0 Bγ * (H + ∑ i ∈ Finset.range 1, M i) * |t₁ - t₂| ^ σ := by
        intro t₁ ht₁ t₂ ht₂
        simp only [iteratedDeriv_zero, patchHolCoeff, Finset.sum_range_one]
        have hDiff : ∀ t ∈ Icc a b, DifferentiableAt ℝ (γ 1) t := fun t ht =>
          (hSmooth1.contDiffAt (isOpen_Ioo.mem_nhds (hSub ht))).differentiableAt (by simp)
        have hLip := (convex_Icc a b).norm_image_sub_le_of_norm_deriv_le hDiff
          (fun t ht => by rw [← iteratedDeriv_one]; exact hBγ 1 le_rfl (by omega) t ht) ht₂ ht₁
        rw [Real.norm_eq_abs, ← dist_eq_norm] at hLip
        have hBγ0 : 0 ≤ Bγ := by linarith only [hBγ1]
        have hBγPow : Bγ ^ σ ≤ Bγ :=
          (Real.rpow_le_rpow_of_exponent_le hBγ1 hσ₁).trans_eq (Real.rpow_one Bγ)
        have hDistPow : dist (γ 1 t₁) (γ 1 t₂) ^ σ ≤ Bγ * |t₁ - t₂| ^ σ := by
          calc
            dist (γ 1 t₁) (γ 1 t₂) ^ σ
              ≤ (Bγ * |t₁ - t₂|) ^ σ := Real.rpow_le_rpow dist_nonneg hLip hσ₀
            _ = Bγ ^ σ * |t₁ - t₂| ^ σ := Real.mul_rpow hBγ0 (abs_nonneg _)
            _ ≤ Bγ * |t₁ - t₂| ^ σ :=
                mul_le_mul_of_nonneg_right hBγPow (Real.rpow_nonneg (abs_nonneg _) _)
        have hValInc : ‖J.value (γ 1 t₁) - J.value (γ 1 t₂)‖ ≤ H * dist (γ 1 t₁) (γ 1 t₂) ^ σ := by
          by_cases hEq : γ 1 t₁ = γ 1 t₂
          · rw [hEq, sub_self, norm_zero]
            exact mul_nonneg hJB.H_nonneg (Real.rpow_nonneg dist_nonneg _)
          · have hOp : ‖J.value (γ 1 t₁) - J.value (γ 1 t₂)‖ ≤ ‖J.jet 0 (γ 1 t₁) - J.jet 0 (γ 1 t₂)‖ := by
              change ‖(J.jet 0 (γ 1 t₁) - J.jet 0 (γ 1 t₂)) Fin.elim0‖ ≤ _
              simpa only [Finset.univ_eq_empty, Finset.prod_empty, mul_one] using
                (J.jet 0 (γ 1 t₁) - J.jet 0 (γ 1 t₂)).le_opNorm Fin.elim0
            exact hOp.trans (hJB.increment_le _ (hEnd t₁ (hSub ht₁)) _ (hEnd t₂ (hSub ht₂)) hEq)
        have hM0 : 0 ≤ M 0 := hJB.M_nonneg 0 le_rfl
        calc
          ‖J.value (γ 1 t₁) - J.value (γ 1 t₂)‖
            ≤ H * (Bγ * |t₁ - t₂| ^ σ) := hValInc.trans (mul_le_mul_of_nonneg_left hDistPow hJB.H_nonneg)
          _ = Bγ * H * |t₁ - t₂| ^ σ := by ring
          _ ≤ Bγ * (H + M 0) * |t₁ - t₂| ^ σ :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hM0) hBγ0)
                (Real.rpow_nonneg (abs_nonneg _) _)
      exact ⟨hContVal, hBd0, hHol0⟩
  | succ n ih =>
      intro F _ _ _ U f J a₀ b₀ a b hab₀ hab hSub hLen σ hσ₀ hσ₁ M H hJB γ hIn hEnd hCont hSmoothR
        hSmooth1 hContDeriv Bγ hBγ1 hBγ
      have hBγ0 : 0 ≤ Bγ := by linarith only [hBγ1]
      have hDeriv : ∀ t ∈ Ioo a₀ b₀,
          HasDerivAt (fun s => J.value (γ 1 s)) (J.derivative.value (γ 1 t) (deriv (γ 1) t)) t :=
        fun t ht => patchCurve_hasDerivAt J hab₀ hIn hEnd hCont hSmoothR hContDeriv ht
      have hIH := ih J.derivative hab₀ hab hSub hLen hσ₀ hσ₁ (closedPatchJets_holderBound_derivative hJB)
        hIn hEnd hCont hSmoothR (hSmooth1.of_le (by exact_mod_cast Nat.le_succ (n + 1)))
        hContDeriv hBγ1 (fun j hj1 hj2 => hBγ j hj1 (Nat.le_succ_of_le hj2))
      have hdγCont : ContDiffOn ℝ n (deriv (γ 1)) (Ioo a₀ b₀) := fun t ht =>
        ((contDiffAt_deriv (hSmooth1.contDiffAt (isOpen_Ioo.mem_nhds ht))).of_le
          (by exact_mod_cast Nat.le_succ n)).contDiffWithinAt
      have hdγBd : ∀ j ≤ n, ∀ t ∈ Icc a b, ‖iteratedDeriv j (deriv (γ 1)) t‖ ≤ Bγ := fun j hj t ht => by
        rw [← iteratedDeriv_succ']
        exact hBγ (j + 1) (Nat.succ_pos _) (Nat.le_succ_of_le (Nat.add_le_add_right hj 1)) t ht
      have hdγHol : ∀ t₁ ∈ Icc a b, ∀ t₂ ∈ Icc a b,
          ‖iteratedDeriv n (deriv (γ 1)) t₁ - iteratedDeriv n (deriv (γ 1)) t₂‖ ≤ Bγ * |t₁ - t₂| ^ σ := by
        intro t₁ ht₁ t₂ ht₂
        have hC1 : ContDiffOn ℝ 1 (iteratedDeriv n (deriv (γ 1))) (Ioo a₀ b₀) := fun t ht =>
          (contDiffAt_iteratedDeriv (contDiffAt_deriv (hSmooth1.contDiffAt (isOpen_Ioo.mem_nhds ht)))
            (by omega : 1 + n ≤ n + 1)).contDiffWithinAt
        exact norm_sub_rpow_le_of_deriv_le isOpen_Ioo hab hSub hLen hσ₀ hσ₁ hBγ0 hC1
          (fun t ht => by
            rw [← iteratedDeriv_succ, ← iteratedDeriv_succ']
            exact hBγ (n + 2) (by omega) le_rfl t ht) ht₁ ht₂
      let S_pos := ∑ i ∈ Finset.range (n + 1), M (i + 1)
      let S_all := ∑ i ∈ Finset.range (n + 2), M i
      have hS_pos0 : 0 ≤ S_pos := Finset.sum_nonneg fun i hi =>
        hJB.M_nonneg (i + 1) (Nat.add_le_add_right (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)) 1)
      have hS_eq : S_all = M 0 + S_pos := by
        dsimp [S_all, S_pos]
        rw [Finset.sum_range_succ']
        ring
      have hM0 : 0 ≤ M 0 := hJB.M_nonneg 0 (Nat.zero_le _)
      have hS_le : S_pos ≤ S_all := by linarith only [hM0, hS_eq]
      let ML := patchDerivCoeff n Bγ * S_pos
      let HL := patchHolCoeff n Bγ * (H + S_pos)
      have hML0 : 0 ≤ ML := mul_nonneg (by linarith only [patchDerivCoeff_pos hBγ1 n]) hS_pos0
      have hMLHL : ML ≤ HL := mul_le_mul (patchDerivCoeff_le_patchHolCoeff hBγ1 n)
        (le_add_of_nonneg_left hJB.H_nonneg) hS_pos0
        (by linarith only [patchDerivCoeff_pos hBγ1 n, patchDerivCoeff_le_patchHolCoeff hBγ1 n])
      have hBilin := bilin_clm_deriv_holder n isOpen_Ioo hab hSub hLen hσ₀ hσ₁ hML0 hMLHL hBγ0 le_rfl
        hIH.1 hdγCont hIH.2.1 hdγBd hIH.2.2 hdγHol
      have hContVal : ContDiffOn ℝ (n + 1) (fun t => J.value (γ 1 t)) (Ioo a₀ b₀) := by
        rw [contDiffOn_succ_iff_hasFDerivWithinAt (by simp)]
        intro t ht
        refine ⟨Ioo a₀ b₀, nhdsWithin_le_nhds (isOpen_Ioo.mem_nhds ht), fun hTop => absurd hTop (by simp), ?_⟩
        refine ⟨fun s => ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ)
          (J.derivative.value (γ 1 s) (deriv (γ 1) s)), ?_, ?_⟩
        · intro s hs
          exact (hDeriv s hs).hasFDerivAt.hasFDerivWithinAt
        · exact (ContinuousLinearMap.smulRightL ℝ ℝ F (1 : ℝ →L[ℝ] ℝ)).contDiff.comp_contDiffOn hBilin.1
      have hIterEq (j : ℕ) {t : ℝ} (ht : t ∈ Ioo a₀ b₀) :
          iteratedDeriv (j + 1) (fun s => J.value (γ 1 s)) t =
            iteratedDeriv j (fun s => J.derivative.value (γ 1 s) (deriv (γ 1) s)) t := by
        have hNear : deriv (fun s => J.value (γ 1 s)) =ᶠ[𝓝 t]
            fun s => J.derivative.value (γ 1 s) (deriv (γ 1) s) :=
          Eventually.mono (isOpen_Ioo.mem_nhds ht) fun s hs => (hDeriv s hs).deriv
        rw [iteratedDeriv_succ', hNear.iteratedDeriv_eq j]
      refine ⟨hContVal, ?_, ?_⟩
      · intro j hj t ht
        cases j with
        | zero =>
            rw [iteratedDeriv_zero]
            have hJet := hJB.jet_le 0 (Nat.zero_le _) (γ 1 t) (hEnd t (hSub ht))
            have hOp : ‖J.value (γ 1 t)‖ ≤ M 0 := by
              change ‖(J.jet 0 (γ 1 t)) Fin.elim0‖ ≤ M 0
              have := (J.jet 0 (γ 1 t)).le_opNorm Fin.elim0
              simp only [Finset.univ_eq_empty, Finset.prod_empty, mul_one] at this
              exact this.trans hJet
            have hCpos : 1 ≤ patchDerivCoeff (n + 1) Bγ := patchDerivCoeff_pos hBγ1 (n + 1)
            have hM0_le : M 0 ≤ S_all := by linarith only [hS_pos0, hS_eq]
            exact hOp.trans (hM0_le.trans (le_mul_of_one_le_left (by linarith) hCpos))
        | succ j' =>
            have hj' : j' ≤ n := Nat.succ_le_succ_iff.mp hj
            rw [hIterEq j' (hSub ht)]
            refine (hBilin.2.1 j' hj' t ht).trans ?_
            have hCoeffEq : (2 : ℝ) ^ n * ML * Bγ = patchDerivCoeff (n + 1) Bγ * S_pos := by
              dsimp [ML]; rw [patchDerivCoeff]; ring
            rw [hCoeffEq]
            exact mul_le_mul_of_nonneg_left hS_le (by linarith only [patchDerivCoeff_pos hBγ1 (n + 1)])
      · intro t₁ ht₁ t₂ ht₂
        rw [hIterEq n (hSub ht₁), hIterEq n (hSub ht₂)]
        refine (hBilin.2.2 t₁ ht₁ t₂ ht₂).trans ?_
        have hMid : HL * Bγ + ML * Bγ ≤ 2 * (HL * Bγ) := by
          have : ML * Bγ ≤ HL * Bγ := mul_le_mul_of_nonneg_right hMLHL hBγ0
          linarith only [this]
        have hLHS : (2 : ℝ) ^ n * (HL * Bγ + ML * Bγ) ≤ patchHolCoeff (n + 1) Bγ * (H + S_all) := by
          calc
            (2 : ℝ) ^ n * (HL * Bγ + ML * Bγ)
              ≤ (2 : ℝ) ^ n * (2 * (HL * Bγ)) := mul_le_mul_of_nonneg_left hMid (by positivity)
            _ = ((2 : ℝ) ^ (n + 1) * Bγ * patchHolCoeff n Bγ) * (H + S_pos) := by
                dsimp [HL]; rw [pow_succ']; ring
            _ ≤ patchHolCoeff (n + 1) Bγ * (H + S_all) := by
                rw [patchHolCoeff]
                have hHolN : 0 ≤ patchHolCoeff n Bγ := by
                  linarith only [patchDerivCoeff_pos hBγ1 n, patchDerivCoeff_le_patchHolCoeff hBγ1 n]
                have hCoeffNN : 0 ≤ (2 : ℝ) ^ (n + 1) * Bγ * patchHolCoeff n Bγ :=
                  mul_nonneg (mul_nonneg (by positivity) hBγ0) hHolN
                exact mul_le_mul_of_nonneg_left (by linarith only [hS_le]) hCoeffNN
        exact mul_le_mul_of_nonneg_right hLHS (Real.rpow_nonneg (abs_nonneg _) _)

/-- Positive-order specialization of `patchCurve_closed` (`1 ≤ m`) whose bounds depend ONLY on
positive-order jets `∑ i ∈ Finset.Ico 1 (m + 1), M i` and `H` (independent of `M 0`). -/
theorem patchCurve_deriv_bounds {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {k : ℕ} {U : Set Cartesian} {f : Cartesian → F} (J : ClosedPatchJets U f (k + 1))
    {a₀ b₀ a b : ℝ} (hab₀ : a₀ < b₀) (hab : a ≤ b) (hSub : Icc a b ⊆ Ioo a₀ b₀)
    (hLen : b - a ≤ 1) {σ : ℝ} (hσ₀ : 0 ≤ σ) (hσ₁ : σ ≤ 1)
    {M : ℕ → ℝ} {H : ℝ} (hJB : J.HolderBound σ M H)
    {γ : ℝ → ℝ → Cartesian}
    (hIn : ∀ r ∈ Ioo (0 : ℝ) 1, ∀ t ∈ Ioo a₀ b₀, γ r t ∈ U)
    (hEnd : ∀ t ∈ Ioo a₀ b₀, γ 1 t ∈ closure U)
    (hCont : ContinuousOn (fun p : ℝ × ℝ => γ p.1 p.2) (Ioc (0 : ℝ) 1 ×ˢ Ioo a₀ b₀))
    (hSmoothR : ∀ r ∈ Ioo (0 : ℝ) 1, ContDiffOn ℝ 1 (γ r) (Ioo a₀ b₀))
    (hSmooth1 : ContDiffOn ℝ (k + 2) (γ 1) (Ioo a₀ b₀))
    (hContDeriv : ContinuousOn (fun p : ℝ × ℝ => deriv (γ p.1) p.2) (Ioc (0 : ℝ) 1 ×ˢ Ioo a₀ b₀))
    {Bγ : ℝ} (hBγ1 : 1 ≤ Bγ)
    (hBγ : ∀ j, 1 ≤ j → j ≤ k + 2 → ∀ t ∈ Icc a b, ‖iteratedDeriv j (γ 1) t‖ ≤ Bγ) :
    ContDiffOn ℝ (k + 1) (fun t => J.value (γ 1 t)) (Ioo a₀ b₀) ∧
      (∀ j, 1 ≤ j → j ≤ k + 1 → ∀ t ∈ Icc a b,
        ‖iteratedDeriv j (fun s => J.value (γ 1 s)) t‖ ≤
          patchDerivCoeff (k + 1) Bγ * (∑ i ∈ Finset.Ico 1 (k + 2), M i)) ∧
      (∀ t₁ ∈ Icc a b, ∀ t₂ ∈ Icc a b,
        ‖iteratedDeriv (k + 1) (fun s => J.value (γ 1 s)) t₁ -
          iteratedDeriv (k + 1) (fun s => J.value (γ 1 s)) t₂‖ ≤
          patchHolCoeff (k + 1) Bγ * (H + ∑ i ∈ Finset.Ico 1 (k + 2), M i) * |t₁ - t₂| ^ σ) := by
  have hBγ0 : 0 ≤ Bγ := by linarith only [hBγ1]
  have hDeriv : ∀ t ∈ Ioo a₀ b₀,
      HasDerivAt (fun s => J.value (γ 1 s)) (J.derivative.value (γ 1 t) (deriv (γ 1) t)) t :=
    fun t ht => patchCurve_hasDerivAt J hab₀ hIn hEnd hCont hSmoothR hContDeriv ht
  have hIH := patchCurve_closed k J.derivative hab₀ hab hSub hLen hσ₀ hσ₁
    (closedPatchJets_holderBound_derivative hJB) hIn hEnd hCont hSmoothR
    (hSmooth1.of_le (by exact_mod_cast Nat.le_succ (k + 1))) hContDeriv hBγ1
    (fun j hj1 hj2 => hBγ j hj1 (Nat.le_succ_of_le hj2))
  have hdγCont : ContDiffOn ℝ k (deriv (γ 1)) (Ioo a₀ b₀) := fun t ht =>
    ((contDiffAt_deriv (hSmooth1.contDiffAt (isOpen_Ioo.mem_nhds ht))).of_le
      (by exact_mod_cast Nat.le_succ k)).contDiffWithinAt
  have hdγBd : ∀ j ≤ k, ∀ t ∈ Icc a b, ‖iteratedDeriv j (deriv (γ 1)) t‖ ≤ Bγ := fun j hj t ht => by
    rw [← iteratedDeriv_succ']
    exact hBγ (j + 1) (Nat.succ_pos _) (Nat.le_succ_of_le (Nat.add_le_add_right hj 1)) t ht
  have hdγHol : ∀ t₁ ∈ Icc a b, ∀ t₂ ∈ Icc a b,
      ‖iteratedDeriv k (deriv (γ 1)) t₁ - iteratedDeriv k (deriv (γ 1)) t₂‖ ≤ Bγ * |t₁ - t₂| ^ σ := by
    intro t₁ ht₁ t₂ ht₂
    have hC1 : ContDiffOn ℝ 1 (iteratedDeriv k (deriv (γ 1))) (Ioo a₀ b₀) := fun t ht =>
      (contDiffAt_iteratedDeriv (contDiffAt_deriv (hSmooth1.contDiffAt (isOpen_Ioo.mem_nhds ht)))
        (by omega : 1 + k ≤ k + 1)).contDiffWithinAt
    exact norm_sub_rpow_le_of_deriv_le isOpen_Ioo hab hSub hLen hσ₀ hσ₁ hBγ0 hC1
      (fun t ht => by
        rw [← iteratedDeriv_succ, ← iteratedDeriv_succ']
        exact hBγ (k + 2) (by omega) le_rfl t ht) ht₁ ht₂
  let S_pos := ∑ i ∈ Finset.Ico 1 (k + 2), M i
  have hSumEq : ∑ i ∈ Finset.range (k + 1), M (i + 1) = S_pos := by
    dsimp [S_pos]
    rw [Finset.sum_Ico_eq_sum_range]
    exact Finset.sum_congr (by simp) fun i _ => by rw [Nat.add_comm]
  have hS_pos0 : 0 ≤ S_pos := by
    rw [← hSumEq]
    exact Finset.sum_nonneg fun i hi =>
      hJB.M_nonneg (i + 1) (Nat.add_le_add_right (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)) 1)
  let ML := patchDerivCoeff k Bγ * S_pos
  let HL := patchHolCoeff k Bγ * (H + S_pos)
  have hML0 : 0 ≤ ML := mul_nonneg (by linarith only [patchDerivCoeff_pos hBγ1 k]) hS_pos0
  have hMLHL : ML ≤ HL := mul_le_mul (patchDerivCoeff_le_patchHolCoeff hBγ1 k)
    (le_add_of_nonneg_left hJB.H_nonneg) hS_pos0
    (by linarith only [patchDerivCoeff_pos hBγ1 k, patchDerivCoeff_le_patchHolCoeff hBγ1 k])
  rw [hSumEq] at hIH
  have hBilin := bilin_clm_deriv_holder k isOpen_Ioo hab hSub hLen hσ₀ hσ₁ hML0 hMLHL hBγ0 le_rfl
    hIH.1 hdγCont hIH.2.1 hdγBd hIH.2.2 hdγHol
  have hContVal : ContDiffOn ℝ (k + 1) (fun t => J.value (γ 1 t)) (Ioo a₀ b₀) := by
    rw [contDiffOn_succ_iff_hasFDerivWithinAt (by simp)]
    intro t ht
    refine ⟨Ioo a₀ b₀, nhdsWithin_le_nhds (isOpen_Ioo.mem_nhds ht), fun hTop => absurd hTop (by simp), ?_⟩
    refine ⟨fun s => ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ)
      (J.derivative.value (γ 1 s) (deriv (γ 1) s)), ?_, ?_⟩
    · intro s hs
      exact (hDeriv s hs).hasFDerivAt.hasFDerivWithinAt
    · exact (ContinuousLinearMap.smulRightL ℝ ℝ F (1 : ℝ →L[ℝ] ℝ)).contDiff.comp_contDiffOn hBilin.1
  have hIterEq (j : ℕ) {t : ℝ} (ht : t ∈ Ioo a₀ b₀) :
      iteratedDeriv (j + 1) (fun s => J.value (γ 1 s)) t =
        iteratedDeriv j (fun s => J.derivative.value (γ 1 s) (deriv (γ 1) s)) t := by
    have hNear : deriv (fun s => J.value (γ 1 s)) =ᶠ[𝓝 t]
        fun s => J.derivative.value (γ 1 s) (deriv (γ 1) s) :=
      Eventually.mono (isOpen_Ioo.mem_nhds ht) fun s hs => (hDeriv s hs).deriv
    rw [iteratedDeriv_succ', hNear.iteratedDeriv_eq j]
  refine ⟨hContVal, ?_, ?_⟩
  · intro j hj1 hj2 t ht
    obtain ⟨j', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hj1)
    rw [hIterEq j' (hSub ht)]
    refine (hBilin.2.1 j' (Nat.succ_le_succ_iff.mp hj2) t ht).trans_eq ?_
    dsimp [ML]; rw [patchDerivCoeff]; ring
  · intro t₁ ht₁ t₂ ht₂
    rw [hIterEq k (hSub ht₁), hIterEq k (hSub ht₂)]
    refine (hBilin.2.2 t₁ ht₁ t₂ ht₂).trans ?_
    have hMid : HL * Bγ + ML * Bγ ≤ 2 * (HL * Bγ) := by
      have : ML * Bγ ≤ HL * Bγ := mul_le_mul_of_nonneg_right hMLHL hBγ0
      linarith only [this]
    calc
      (2 : ℝ) ^ k * (HL * Bγ + ML * Bγ) * |t₁ - t₂| ^ σ
        ≤ (2 : ℝ) ^ k * (2 * (HL * Bγ)) * |t₁ - t₂| ^ σ :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hMid (by positivity))
              (Real.rpow_nonneg (abs_nonneg _) _)
      _ = patchHolCoeff (k + 1) Bγ * (H + S_pos) * |t₁ - t₂| ^ σ := by
            dsimp [HL]; rw [patchHolCoeff, pow_succ']; ring

/-! ### `sectionMean` regularity and positive-order derivative estimates -/

private theorem volume_real_unit_ball_transverse :
    volume.real (Metric.ball (0 : Transverse) 1) = Real.pi := by
  rw [Measure.real_def, EuclideanSpace.volume_ball (Fin 2) (0 : Transverse) 1]
  simp only [Fintype.card_fin, Nat.cast_ofNat, ENNReal.ofReal_one, one_pow, one_mul]
  rw [show (2 : ℝ) / 2 + 1 = (1 : ℕ) + 1 by norm_num, Real.Gamma_nat_eq_factorial 1,
    Nat.factorial_one, Nat.cast_one, div_one, Real.sq_sqrt Real.pi_pos.le,
    ENNReal.toReal_ofReal Real.pi_pos.le]

private theorem clm_iteratedDeriv_comp {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (L : E →L[ℝ] F) :
    ∀ {n : ℕ} {f : ℝ → E} {t : ℝ}, ContDiffAt ℝ n f t →
      iteratedDeriv n (fun s => L (f s)) t = L (iteratedDeriv n f t) := by
  intro n
  induction n with
  | zero => intro f t _; simp
  | succ n ih =>
      intro f t hf
      have hNhd : ∀ᶠ s in 𝓝 t, ContDiffAt ℝ 1 f s :=
        (hf.of_le (by simp)).eventually (by simp)
      have hEqD : deriv (fun s => L (f s)) =ᶠ[𝓝 t] fun s => L (deriv f s) := by
        filter_upwards [hNhd] with s hs
        exact (L.hasFDerivAt.comp_hasDerivAt s (hs.differentiableAt (by simp)).hasDerivAt).deriv
      rw [iteratedDeriv_succ', hEqD.iteratedDeriv_eq n,
        ih (contDiffAt_deriv hf), iteratedDeriv_succ']

/-- Differentiates `t ↦ ∫ w in Metric.ball 0 1, G t w` up to order `k + 1` on `Ioo (-3/8) (3/8)`
when each `t ↦ G t w` (`w ∈ ball 0 1`) arises from `J.value (sectionPoint (h₀ t • w) t)`. -/
theorem sectionMean_patch_bounds {k : ℕ} {h₀ : ℝ → ℝ} {Wr : Cartesian → Cartesian}
    (J : ClosedPatchJets (unitSlab h₀ (1 / 2)) Wr (k + 1))
    {σ : ℝ} (hσ₀ : 0 ≤ σ) (hσ₁ : σ ≤ 1)
    {M : ℕ → ℝ} {H : ℝ} (hJB : J.HolderBound σ M H)
    (hhCont : ContDiffOn ℝ (k + 2) h₀ (Ioo (-3 / 2 : ℝ) (3 / 2)))
    (hhPos : ∀ t ∈ Ioo (-1 / 2 : ℝ) (1 / 2), 0 < h₀ t)
    {M_h : ℝ} (hMh0 : 0 ≤ M_h)
    (hhBd : ∀ t ∈ Icc (-1 : ℝ) 1, ∀ j ≤ k + 2, |iteratedDeriv j h₀ t| ≤ M_h) :
    let FMean := fun t : ℝ =>
      (Real.pi)⁻¹ * ∫ w in Metric.ball (0 : Transverse) 1, (J.value (sectionPoint (h₀ t • w) t)) 2
    let Bγ := 1 + M_h
    ContDiffOn ℝ (k + 1) FMean (Ioo (-3 / 8 : ℝ) (3 / 8)) ∧
      (∀ j, 1 ≤ j → j ≤ k + 1 → ∀ t ∈ Icc (-1 / 4 : ℝ) (1 / 4),
        |iteratedDeriv j FMean t| ≤
          patchDerivCoeff (k + 1) Bγ * (∑ i ∈ Finset.Ico 1 (k + 2), M i)) ∧
      (∀ t₁ ∈ Icc (-1 / 4 : ℝ) (1 / 4), ∀ t₂ ∈ Icc (-1 / 4 : ℝ) (1 / 4),
        |iteratedDeriv (k + 1) FMean t₁ - iteratedDeriv (k + 1) FMean t₂| ≤
          patchHolCoeff (k + 1) Bγ * (H + ∑ i ∈ Finset.Ico 1 (k + 2), M i) * |t₁ - t₂| ^ σ) := by
  intro FMean Bγ
  let I := Ioo (-1 / 2 : ℝ) (1 / 2)
  let I_sub := Ioo (-3 / 8 : ℝ) (3 / 8)
  let K_sub := Icc (-3 / 8 : ℝ) (3 / 8)
  have hSubI : K_sub ⊆ I := fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hI_in : I ⊆ Ioo (-3 / 2 : ℝ) (3 / 2) := fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hK_in_unit : K_sub ⊆ Icc (-1 : ℝ) 1 := fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hBγ1 : 1 ≤ Bγ := le_add_of_nonneg_right hMh0
  let e2 : Cartesian →L[ℝ] ℝ := EuclideanSpace.proj 2
  let e1 : Cartesian := EuclideanSpace.single 2 (1 : ℝ)
  have hSecPt (w : Transverse) (t : ℝ) :
      sectionPoint (h₀ t • w) t = h₀ t • sectionPoint w 0 + t • e1 := by
    ext i
    fin_cases i <;> simp [sectionPoint, e1, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  let γw (w : Transverse) (_ : ℝ) (t : ℝ) : Cartesian := sectionPoint (h₀ t • w) t
  have hγwSmooth (w : Transverse) : ContDiffOn ℝ (k + 2) (γw w 1) I := by
    have heq : γw w 1 = fun t => h₀ t • sectionPoint w 0 + t • e1 := funext (hSecPt w)
    rw [heq]
    exact ((hhCont.mono hI_in).smul contDiffOn_const).add (contDiffOn_id.smul contDiffOn_const)
  have hγwMem (w : Transverse) (hw : w ∈ Metric.ball (0 : Transverse) 1) (t : ℝ) (ht : t ∈ I) :
      γw w 1 t ∈ unitSlab h₀ (1 / 2) := by
    have hNorm : ‖w‖ < 1 := by simpa only [Metric.mem_ball, dist_zero_right] using hw
    refine ⟨?_, ?_⟩
    · change |t| < 1 / 2
      exact abs_lt.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
    · have hTr : WithLp.toLp 2 ![(γw w 1 t) 0, (γw w 1 t) 1] = h₀ t • w := by
        ext i; fin_cases i <;> rfl
      change ‖WithLp.toLp 2 ![(γw w 1 t) 0, (γw w 1 t) 1]‖ < h₀ t
      rw [hTr, norm_smul, Real.norm_eq_abs, abs_of_pos (hhPos t ht)]
      exact mul_lt_of_lt_one_right (hhPos t ht) hNorm
  have hγwBd (w : Transverse) (hw : w ∈ Metric.ball (0 : Transverse) 1)
      (j : ℕ) (hj1 : 1 ≤ j) (hj2 : j ≤ k + 2) (t : ℝ) (ht : t ∈ K_sub) :
      ‖iteratedDeriv j (γw w 1) t‖ ≤ Bγ := by
    have hNormW : ‖w‖ ≤ 1 := (by simpa only [Metric.mem_ball, dist_zero_right] using hw : ‖w‖ < 1).le
    have hSecW0 : ‖sectionPoint w 0‖ ≤ 1 := by
      rw [EuclideanSpace.norm_eq]
      have hSq : ∑ i : Fin 3, ‖sectionPoint w 0 i‖ ^ 2 = ‖w‖ ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq]
        simp [sectionPoint, Fin.sum_univ_three, Fin.sum_univ_two]
      rw [hSq, Real.sqrt_sq (norm_nonneg w)]
      exact hNormW
    have hEqNear : γw w 1 =ᶠ[𝓝 t] fun s => h₀ s • sectionPoint w 0 + s • e1 :=
      Eventually.of_forall (hSecPt w)
    have hC1 : ContDiffAt ℝ (k + 2) (fun s => h₀ s • sectionPoint w 0) t :=
      ((hhCont.contDiffAt (isOpen_Ioo.mem_nhds (hI_in (hSubI ht)))).smul contDiffAt_const)
    have hC2 : ContDiffAt ℝ (k + 2) (fun s : ℝ => s • e1) t :=
      contDiffAt_id.smul contDiffAt_const
    rw [hEqNear.iteratedDeriv_eq j,
      show (fun s => h₀ s • sectionPoint w 0 + s • e1) =
        (fun s => h₀ s • sectionPoint w 0) + (fun s => s • e1) from rfl,
      iteratedDeriv_add (hC1.of_le (by exact_mod_cast hj2)) (hC2.of_le (by exact_mod_cast hj2))]
    have hD1 : iteratedDeriv j (fun s => h₀ s • sectionPoint w 0) t =
        iteratedDeriv j h₀ t • sectionPoint w 0 := by
      have hSm : ∀ (n : ℕ) (f : ℝ → ℝ) (z : ℝ), ContDiffAt ℝ n f z →
          iteratedDeriv n (fun s => f s • sectionPoint w 0) z = iteratedDeriv n f z • sectionPoint w 0 := by
        intro n
        induction n with
        | zero => intro f z _; simp
        | succ n ih' =>
            intro f z hf
            have hNhd : ∀ᶠ s in 𝓝 z, ContDiffAt ℝ 1 f s :=
              (hf.of_le (by simp)).eventually (by simp)
            have hEqD : deriv (fun s => f s • sectionPoint w 0) =ᶠ[𝓝 z]
                fun s => deriv f s • sectionPoint w 0 := by
              filter_upwards [hNhd] with s hs
              exact ((hs.differentiableAt (by simp)).hasDerivAt.smul_const (sectionPoint w 0)).deriv
            rw [iteratedDeriv_succ', hEqD.iteratedDeriv_eq n, ih' (deriv f) z (contDiffAt_deriv hf),
              iteratedDeriv_succ']
      exact hSm j h₀ t ((hhCont.contDiffAt (isOpen_Ioo.mem_nhds (hI_in (hSubI ht)))).of_le
        (by exact_mod_cast hj2))
    have hD2 : ‖iteratedDeriv j (fun s : ℝ => s • e1) t‖ ≤ 1 := by
      have he1 : ‖e1‖ = 1 := by simp [e1]
      cases j with
      | zero => omega
      | succ j' =>
          cases j' with
          | zero =>
              rw [iteratedDeriv_one]
              have hAt : HasDerivAt (fun s : ℝ => s • e1) e1 t := by
                simpa only [one_smul] using (hasDerivAt_id' t).smul_const e1
              rw [hAt.deriv, he1]
          | succ j'' =>
              have hEq0 : deriv (fun s : ℝ => s • e1) = fun _ => e1 := by
                funext s
                have hS : HasDerivAt (fun x : ℝ => x • e1) e1 s := by
                  simpa only [one_smul] using (hasDerivAt_id' s).smul_const e1
                exact hS.deriv
              rw [iteratedDeriv_succ', hEq0, iteratedDeriv_const]
              split_ifs <;> simp [he1]
    rw [hD1]
    have hN1 : ‖iteratedDeriv j h₀ t • sectionPoint w 0‖ ≤ M_h := by
      rw [norm_smul, Real.norm_eq_abs]
      exact (mul_le_mul (hhBd t (hK_in_unit ht) j hj2) hSecW0 (norm_nonneg _) hMh0).trans_eq (mul_one M_h)
    exact (norm_add_le _ _).trans (add_le_add hN1 hD2 |>.trans (by dsimp [Bγ]; linarith))
  have hγwCont (w : Transverse) : ContinuousOn (fun p : ℝ × ℝ => γw w p.1 p.2) (Ioc (0 : ℝ) 1 ×ˢ I) := by
    refine ContinuousOn.congr ?_ (fun p _ => hSecPt w p.2)
    have hComp : ContinuousOn (fun p : ℝ × ℝ => h₀ p.2) (Ioc (0 : ℝ) 1 ×ˢ I) :=
      (hhCont.mono hI_in).continuousOn.comp continuousOn_snd (fun _ hx => hx.2)
    exact (hComp.smul continuousOn_const).add (continuousOn_snd.smul continuousOn_const)
  have hγwDerivCont (w : Transverse) :
      ContinuousOn (fun p : ℝ × ℝ => deriv (γw w p.1) p.2) (Ioc (0 : ℝ) 1 ×ˢ I) := by
    have hD1 : ContinuousOn (deriv (γw w 1)) I := fun t ht =>
      ((contDiffAt_deriv ((hγwSmooth w).contDiffAt (isOpen_Ioo.mem_nhds ht))).continuousAt).continuousWithinAt
    exact hD1.comp continuousOn_snd (fun _ hx => hx.2)
  have hPatchAll (w : Transverse) (hw : w ∈ Metric.ball (0 : Transverse) 1) :=
    patchCurve_closed (k + 1) J (by norm_num : (-1 / 2 : ℝ) < 1 / 2) (by norm_num : (-3 / 8 : ℝ) ≤ 3 / 8)
      hSubI (by norm_num : (3 / 8 : ℝ) - (-3 / 8) ≤ 1) hσ₀ hσ₁ hJB (γ := γw w)
      (fun _ _ t ht => hγwMem w hw t ht) (fun t ht => subset_closure (hγwMem w hw t ht))
      (hγwCont w) (fun _ _ => (hγwSmooth w).of_le (by norm_cast; omega)) (hγwSmooth w) (hγwDerivCont w)
      hBγ1 (hγwBd w hw)
  have hPatchPos (w : Transverse) (hw : w ∈ Metric.ball (0 : Transverse) 1) :=
    patchCurve_deriv_bounds J (by norm_num : (-1 / 2 : ℝ) < 1 / 2) (by norm_num : (-3 / 8 : ℝ) ≤ 3 / 8)
      hSubI (by norm_num : (3 / 8 : ℝ) - (-3 / 8) ≤ 1) hσ₀ hσ₁ hJB (γ := γw w)
      (fun _ _ t ht => hγwMem w hw t ht) (fun t ht => subset_closure (hγwMem w hw t ht))
      (hγwCont w) (fun _ _ => (hγwSmooth w).of_le (by norm_cast; omega)) (hγwSmooth w) (hγwDerivCont w)
      hBγ1 (hγwBd w hw)
  let G : ℝ → Transverse → ℝ := fun t w => (J.value (γw w 1 t)) 2
  let U_all : ℝ := patchDerivCoeff (k + 1) Bγ * (∑ i ∈ Finset.range (k + 2), M i)
  have hG_iter (w : Transverse) (hw : w ∈ Metric.ball (0 : Transverse) 1) (j : ℕ) (hj : j ≤ k + 1)
      {t : ℝ} (ht : t ∈ I) :
      iteratedDeriv j (fun s => G s w) t = (iteratedDeriv j (fun s => J.value (γw w 1 s)) t) 2 := by
    have hEq : (fun s => G s w) = fun s => e2 (J.value (γw w 1 s)) := rfl
    rw [hEq]
    have hC : ContDiffAt ℝ j (fun s => J.value (γw w 1 s)) t :=
      ((hPatchAll w hw).1.contDiffAt (isOpen_Ioo.mem_nhds ht)).of_le (by exact_mod_cast hj)
    exact clm_iteratedDeriv_comp e2 hC
  have hG_bd (w : Transverse) (hw : w ∈ Metric.ball (0 : Transverse) 1) (j : ℕ) (hj : j ≤ k + 1)
      (t : ℝ) (ht : t ∈ K_sub) : |iteratedDeriv j (fun s => G s w) t| ≤ U_all := by
    rw [hG_iter w hw j hj (hSubI ht)]
    have hN : ‖(iteratedDeriv j (fun s => J.value (γw w 1 s)) t) 2‖ ≤
        ‖iteratedDeriv j (fun s => J.value (γw w 1 s)) t‖ := PiLp.norm_apply_le _ 2
    rw [Real.norm_eq_abs] at hN
    exact hN.trans ((hPatchAll w hw).2.1 j hj t ht)
  let μB : Measure Transverse := volume.restrict (Metric.ball (0 : Transverse) 1)
  have hμBFin : IsFiniteMeasure μB :=
    ⟨by simpa only [μB, Measure.restrict_apply_univ] using measure_ball_lt_top (x := (0 : Transverse)) (r := 1)⟩
  have hAESM : ∀ j ≤ k + 1, ∀ t ∈ I_sub,
      AEStronglyMeasurable (fun w => iteratedDeriv j (fun s => G s w) t) μB := by
    intro j
    induction j with
    | zero =>
        intro _ t ht
        simp only [iteratedDeriv_zero]
        have hJ0 : ContinuousOn J.value (closure (unitSlab h₀ (1 / 2))) := continuousOn_closedPatchJets_value J
        have hContW : ContinuousOn (fun w : Transverse => G t w) (Metric.ball (0 : Transverse) 1) := by
          have hMap : MapsTo (fun w : Transverse => γw w 1 t) (Metric.ball (0 : Transverse) 1)
              (closure (unitSlab h₀ (1 / 2))) :=
            fun w hw => subset_closure (hγwMem w hw t (hSubI (Ioo_subset_Icc_self ht)))
          have hW : Continuous (fun w : Transverse => γw w 1 t) := by
            have hEq : (fun w : Transverse => γw w 1 t) = fun w => h₀ t • sectionPoint w 0 + t • e1 :=
              funext fun w => hSecPt w t
            rw [hEq]
            have hSec0 : Continuous (fun w : Transverse => sectionPoint w 0) := by
              apply (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp
              apply continuous_pi
              intro i
              fin_cases i
              · exact PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 0
              · exact PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 1
              · exact continuous_const
            exact ((continuous_const (y := h₀ t)).smul hSec0).add continuous_const
          exact e2.continuous.comp_continuousOn (hJ0.comp hW.continuousOn hMap)
        exact hContW.aestronglyMeasurable measurableSet_ball
    | succ j ih =>
        intro hj t ht
        let step := (3 / 8 - t) / 2
        have hStepPos : 0 < step := by dsimp [step]; linarith [ht.2]
        let r : ℕ → ℝ := fun n => t + step / ((n : ℝ) + 1)
        have hrMem (n : ℕ) : r n ∈ I_sub := by
          have h1 : 0 < step / ((n : ℝ) + 1) := by positivity
          have h2 : step / ((n : ℝ) + 1) ≤ step := div_le_self hStepPos.le (by linarith)
          exact ⟨by linarith [ht.1, h1], by dsimp [r, step] at *; linarith [ht.2, h2]⟩
        let q : ℕ → Transverse → ℝ := fun n w =>
          (step / ((n : ℝ) + 1))⁻¹ *
            (iteratedDeriv j (fun s => G s w) (r n) - iteratedDeriv j (fun s => G s w) t)
        have hqMeas (n : ℕ) : AEStronglyMeasurable (q n) μB :=
          ((ih (Nat.le_of_succ_le hj) (r n) (hrMem n)).sub (ih (Nat.le_of_succ_le hj) t ht)).const_mul _
        have hLim : ∀ᵐ w ∂μB, Tendsto (fun n => q n w) atTop
            (𝓝 (iteratedDeriv (j + 1) (fun s => G s w) t)) := by
          refine (ae_restrict_iff' measurableSet_ball).mpr (Eventually.of_forall fun w hw => ?_)
          have hDiff : HasDerivAt (fun s => iteratedDeriv j (fun u => G u w) s)
              (iteratedDeriv (j + 1) (fun u => G u w) t) t := by
            have hC := (hPatchAll w hw).1.contDiffAt (isOpen_Ioo.mem_nhds (hSubI (Ioo_subset_Icc_self ht)))
            have hCe2 : ContDiffAt ℝ (k + 1) (fun s => G s w) t := e2.contDiff.contDiffAt.comp t hC
            rw [iteratedDeriv_succ]
            exact (contDiffAt_iteratedDeriv hCe2 (by omega : 1 + j ≤ k + 1)).differentiableAt (by simp) |>.hasDerivAt
          have hSlope := hDiff.tendsto_slope_zero
          have hrTend : Tendsto (fun n : ℕ => step / ((n : ℝ) + 1)) atTop (𝓝[≠] 0) := by
            refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
              (Eventually.of_forall fun n => (div_pos hStepPos (by positivity)).ne')
            have hInv : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
              tendsto_one_div_add_atTop_nhds_zero_nat
            have hMul : Tendsto (fun n : ℕ => step * ((1 : ℝ) / ((n : ℝ) + 1))) atTop (𝓝 0) := by
              simpa only [mul_zero] using (tendsto_const_nhds (x := step)).mul hInv
            exact hMul.congr fun n => by ring
          exact (hSlope.comp hrTend).congr fun n => by dsimp [q, r]
        exact aestronglyMeasurable_of_tendsto_ae atTop hqMeas hLim
  let I_int (j : ℕ) (t : ℝ) : ℝ := ∫ w in Metric.ball (0 : Transverse) 1, iteratedDeriv j (fun s => G s w) t
  have hI_int_int : ∀ j ≤ k + 1, ∀ t ∈ I_sub,
      Integrable (fun w => iteratedDeriv j (fun u => G u w) t) μB := by
    intro j hj t ht
    refine (MemLp.of_bound (hAESM j hj t ht) U_all ?_).integrable le_top
    refine (ae_restrict_iff' measurableSet_ball).mpr (Eventually.of_forall fun w hw => ?_)
    simpa only [Real.norm_eq_abs] using hG_bd w hw j hj t (Ioo_subset_Icc_self ht)
  have hI_int_deriv : ∀ j ≤ k, ∀ t ∈ I_sub, HasDerivAt (I_int j) (I_int (j + 1) t) t := by
    intro j hj t ht
    have hF_meas : ∀ᶠ s in 𝓝 t, AEStronglyMeasurable (fun w => iteratedDeriv j (fun u => G u w) s) μB :=
      Eventually.mono (isOpen_Ioo.mem_nhds ht) fun s hs => hAESM j (Nat.le_succ_of_le hj) s hs
    have hF_int := hI_int_int j (Nat.le_succ_of_le hj) t ht
    have hF'_meas := hAESM (j + 1) (Nat.add_le_add_right hj 1) t ht
    have hBound : ∀ᵐ w ∂μB, ∀ s ∈ I_sub, ‖iteratedDeriv (j + 1) (fun u => G u w) s‖ ≤ U_all := by
      refine (ae_restrict_iff' measurableSet_ball).mpr (Eventually.of_forall fun w hw s hs => ?_)
      simpa only [Real.norm_eq_abs] using hG_bd w hw (j + 1) (Nat.add_le_add_right hj 1) s (Ioo_subset_Icc_self hs)
    have hDiff : ∀ᵐ w ∂μB, ∀ s ∈ I_sub,
        HasDerivAt (fun u => iteratedDeriv j (fun v => G v w) u)
          (iteratedDeriv (j + 1) (fun v => G v w) s) s := by
      refine (ae_restrict_iff' measurableSet_ball).mpr (Eventually.of_forall fun w hw s hs => ?_)
      have hC := (hPatchAll w hw).1.contDiffAt (isOpen_Ioo.mem_nhds (hSubI (Ioo_subset_Icc_self hs)))
      have hCe2 : ContDiffAt ℝ (k + 1) (fun v => G v w) s := e2.contDiff.contDiffAt.comp s hC
      rw [iteratedDeriv_succ]
      exact (contDiffAt_iteratedDeriv hCe2 (by omega : 1 + j ≤ k + 1)).differentiableAt (by simp) |>.hasDerivAt
    have hBoundInt : Integrable (fun _ : Transverse => U_all) μB := integrable_const _
    exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (isOpen_Ioo.mem_nhds ht) hF_meas hF_int
      hF'_meas hBound hBoundInt hDiff).2
  have hI_int_cont : ∀ j ≤ k + 1, ContinuousOn (I_int j) I_sub := by
    intro j hj t ht
    apply ContinuousAt.continuousWithinAt
    change Tendsto (I_int j) (𝓝 t) (𝓝 (I_int j t))
    rw [tendsto_nhds_iff_seq_tendsto]
    intro u hu
    let u' : ℕ → ℝ := fun n => if u n ∈ I_sub then u n else t
    have hu'Mem (n : ℕ) : u' n ∈ I_sub := by
      dsimp [u']; split_ifs with h <;> [exact h; exact ht]
    have hu'Ev : ∀ᶠ n in atTop, u' n = u n :=
      (hu.eventually (isOpen_Ioo.mem_nhds ht)).mono fun n (hn : u n ∈ I_sub) => by
        dsimp [u']; split_ifs; rfl
    have hu'Tend : Tendsto u' atTop (𝓝 t) := hu.congr' (Filter.Eventually.mono hu'Ev fun _ h => h.symm)
    have hTend' : Tendsto (fun n => I_int j (u' n)) atTop (𝓝 (I_int j t)) := by
      refine MeasureTheory.tendsto_integral_of_dominated_convergence (fun _ => U_all)
        (fun n => hAESM j hj (u' n) (hu'Mem n)) (integrable_const _) ?_ ?_
      · intro n
        filter_upwards [ae_restrict_mem measurableSet_ball] with w hw
        simpa only [Real.norm_eq_abs] using hG_bd w hw j hj (u' n) (Ioo_subset_Icc_self (hu'Mem n))
      · filter_upwards [ae_restrict_mem measurableSet_ball] with w hw
        have hCw : ContinuousAt (fun s => iteratedDeriv j (fun v => G v w) s) t := by
          have hC := (hPatchAll w hw).1.contDiffAt (isOpen_Ioo.mem_nhds (hSubI (Ioo_subset_Icc_self ht)))
          have hCe2 : ContDiffAt ℝ (k + 1) (fun v => G v w) t := e2.contDiff.contDiffAt.comp t hC
          exact (contDiffAt_iteratedDeriv hCe2 (by omega : 0 + j ≤ k + 1)).continuousAt
        exact hCw.tendsto.comp hu'Tend
    exact hTend'.congr' (Filter.Eventually.mono hu'Ev fun n hn => by dsimp; rw [hn])
  have hI_smooth : ∀ d j, j + d ≤ k + 1 → ContDiffOn ℝ d (I_int j) I_sub := by
    intro d
    induction d with
    | zero => intro j hj; exact contDiffOn_zero.mpr (hI_int_cont j hj)
    | succ d ih =>
        intro j hj
        rw [Nat.cast_succ, contDiffOn_succ_iff_hasFDerivWithinAt (by simp)]
        intro t ht
        refine ⟨I_sub, nhdsWithin_le_nhds (isOpen_Ioo.mem_nhds ht), fun hTop => absurd hTop (by simp), ?_⟩
        refine ⟨fun s => ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (I_int (j + 1) s), ?_, ?_⟩
        · intro s hs
          exact (hI_int_deriv j (by omega) s hs).hasFDerivAt.hasFDerivWithinAt
        · exact (ContinuousLinearMap.smulRightL ℝ ℝ ℝ (1 : ℝ →L[ℝ] ℝ)).contDiff.comp_contDiffOn
            (ih (j + 1) (by omega))
  have hI_iter : ∀ j ≤ k + 1, ∀ t ∈ I_sub, iteratedDeriv j (I_int 0) t = I_int j t := by
    intro j
    induction j with
    | zero => intro _ t _; rw [iteratedDeriv_zero]
    | succ j ih =>
        intro hj t ht
        have hNear : iteratedDeriv j (I_int 0) =ᶠ[𝓝 t] I_int j :=
          Eventually.mono (isOpen_Ioo.mem_nhds ht) fun s hs => ih (Nat.le_of_succ_le hj) s hs
        rw [iteratedDeriv_succ, hNear.deriv_eq]
        exact (hI_int_deriv j (by omega) t ht).deriv
  have hFMeanEq : FMean = fun t => (Real.pi)⁻¹ * I_int 0 t := rfl
  refine ⟨contDiffOn_const.mul (hI_smooth (k + 1) 0 (by omega)), ?_, ?_⟩
  · intro j hj1 hj2 t ht
    have htSub : t ∈ I_sub := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have htK : t ∈ K_sub := Ioo_subset_Icc_self htSub
    have hCI : ContDiffAt ℝ j (I_int 0) t :=
      ((hI_smooth (k + 1) 0 (by omega)).contDiffAt (isOpen_Ioo.mem_nhds htSub)).of_le
        (by exact_mod_cast hj2)
    rw [hFMeanEq, iteratedDeriv_const_mul Real.pi⁻¹ hCI, hI_iter j hj2 t htSub,
      abs_mul, abs_of_nonneg (inv_nonneg.mpr Real.pi_pos.le)]
    let Q := patchDerivCoeff (k + 1) Bγ * (∑ i ∈ Finset.Ico 1 (k + 2), M i)
    have hBallLt : volume (Metric.ball (0 : Transverse) 1) < ⊤ :=
      measure_ball_lt_top (μ := (volume : Measure Transverse)) (x := (0 : Transverse)) (r := 1)
    have hDirect : |I_int j t| ≤ Real.pi * Q := by
      rw [← Real.norm_eq_abs]
      calc
        ‖I_int j t‖ ≤ Q * volume.real (Metric.ball (0 : Transverse) 1) := by
          refine norm_setIntegral_le_of_norm_le_const hBallLt ?_
          intro w hw
          rw [Real.norm_eq_abs, hG_iter w hw j hj2 (hSubI htK)]
          exact (PiLp.norm_apply_le _ 2).trans ((hPatchPos w hw).2.1 j hj1 hj2 t htK)
        _ = Real.pi * Q := by rw [volume_real_unit_ball_transverse, mul_comm]
    calc
      (Real.pi)⁻¹ * |I_int j t| ≤ (Real.pi)⁻¹ * (Real.pi * Q) :=
          mul_le_mul_of_nonneg_left hDirect (inv_nonneg.mpr Real.pi_pos.le)
      _ = Q := by field_simp [Real.pi_pos.ne']
  · intro t₁ ht₁ t₂ ht₂
    have ht₁Sub : t₁ ∈ I_sub := ⟨by linarith [ht₁.1], by linarith [ht₁.2]⟩
    have ht₂Sub : t₂ ∈ I_sub := ⟨by linarith [ht₂.1], by linarith [ht₂.2]⟩
    have ht₁K : t₁ ∈ K_sub := Ioo_subset_Icc_self ht₁Sub
    have ht₂K : t₂ ∈ K_sub := Ioo_subset_Icc_self ht₂Sub
    have hC1 : ContDiffAt ℝ (k + 1) (I_int 0) t₁ :=
      (hI_smooth (k + 1) 0 (by omega)).contDiffAt (isOpen_Ioo.mem_nhds ht₁Sub)
    have hC2 : ContDiffAt ℝ (k + 1) (I_int 0) t₂ :=
      (hI_smooth (k + 1) 0 (by omega)).contDiffAt (isOpen_Ioo.mem_nhds ht₂Sub)
    rw [hFMeanEq, iteratedDeriv_const_mul Real.pi⁻¹ hC1, iteratedDeriv_const_mul Real.pi⁻¹ hC2,
      hI_iter (k + 1) le_rfl t₁ ht₁Sub, hI_iter (k + 1) le_rfl t₂ ht₂Sub,
      ← mul_sub, abs_mul, abs_of_nonneg (inv_nonneg.mpr Real.pi_pos.le)]
    let Q := patchHolCoeff (k + 1) Bγ * (H + ∑ i ∈ Finset.Ico 1 (k + 2), M i) * |t₁ - t₂| ^ σ
    have hBallLt : volume (Metric.ball (0 : Transverse) 1) < ⊤ :=
      measure_ball_lt_top (μ := (volume : Measure Transverse)) (x := (0 : Transverse)) (r := 1)
    have hDiffInt :
        I_int (k + 1) t₁ - I_int (k + 1) t₂ =
          ∫ w in Metric.ball (0 : Transverse) 1,
            (iteratedDeriv (k + 1) (fun s => G s w) t₁ - iteratedDeriv (k + 1) (fun s => G s w) t₂) :=
      (integral_sub (hI_int_int (k + 1) le_rfl t₁ ht₁Sub) (hI_int_int (k + 1) le_rfl t₂ ht₂Sub)).symm
    have hDirect : |I_int (k + 1) t₁ - I_int (k + 1) t₂| ≤ Real.pi * Q := by
      rw [hDiffInt, ← Real.norm_eq_abs]
      calc
        ‖∫ w in Metric.ball (0 : Transverse) 1,
            (iteratedDeriv (k + 1) (fun s => G s w) t₁ - iteratedDeriv (k + 1) (fun s => G s w) t₂)‖
          ≤ Q * volume.real (Metric.ball (0 : Transverse) 1) := by
              refine norm_setIntegral_le_of_norm_le_const hBallLt ?_
              intro w hw
              rw [Real.norm_eq_abs, hG_iter w hw (k + 1) le_rfl (hSubI ht₁K),
                hG_iter w hw (k + 1) le_rfl (hSubI ht₂K)]
              have hEq : (iteratedDeriv (k + 1) (fun s => J.value (γw w 1 s)) t₁) 2 -
                  (iteratedDeriv (k + 1) (fun s => J.value (γw w 1 s)) t₂) 2 =
                  (iteratedDeriv (k + 1) (fun s => J.value (γw w 1 s)) t₁ -
                    iteratedDeriv (k + 1) (fun s => J.value (γw w 1 s)) t₂) 2 := rfl
              rw [hEq]
              exact (PiLp.norm_apply_le _ 2).trans ((hPatchPos w hw).2.2 t₁ ht₁K t₂ ht₂K)
        _ = Real.pi * Q := by rw [volume_real_unit_ball_transverse, mul_comm]
    calc
      (Real.pi)⁻¹ * |I_int (k + 1) t₁ - I_int (k + 1) t₂| ≤ (Real.pi)⁻¹ * (Real.pi * Q) :=
          mul_le_mul_of_nonneg_left hDirect (inv_nonneg.mpr Real.pi_pos.le)
      _ = Q := by field_simp [Real.pi_pos.ne']

end

end DropFormation.Manuscript.AppC.Lemma06BoundaryHolder
