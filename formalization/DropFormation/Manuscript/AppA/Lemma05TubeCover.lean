import DropFormation.Manuscript.AppA.Lemma05Statement
import DropFormation.Manuscript.AppA.Lemma05ClosedPatchAlgebra
import DropFormation.Manuscript.AppA.Lemma05LittleHolderBridge
import DropFormation.Manuscript.AppA.Lemma01Periodization
import DropFormation.Manuscript.AppA.Lemma03EndExtension
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Covering the periodic tube by local interior and boundary charts (Lemma A.5)

Derives `AppA.Lemma05Statement.tubeStatement` from `AppA.Lemma05Statement.localStatement`
by covering one closed fundamental period of `liftedTube h` with finitely many small
interior balls and rotated boundary graph charts of uniform radii `(r, R)` and uniform
`C^{j,β}` graph bound `K`, transferring `TubeWeakSolution` and periodic/wall data onto
each patch, and gluing the resulting local `C^{k+1,β} × C^{k,β}` estimates back onto
`liftedTube h`.
-/

namespace DropFormation.Manuscript.AppA.Lemma05TubeCover

open Filter Function MeasureTheory Metric Set
open DropFormation
open DropFormation.Manuscript.AppA.Lemma05Statement
open DropFormation.Manuscript.AppA.Lemma05ClosedPatchAlgebra
open DropFormation.Manuscript.AppA.Lemma01Periodization
open DropFormation.Manuscript.AppA.Lemma03EndExtension
open DropFormation.Manuscript.AppA.Lemma03LocalMollify
open DropFormation.Manuscript.AppC.Lemma02Stress
open scoped BigOperators ContDiff ENNReal InnerProductSpace NNReal Topology

noncomputable section

/-! ## Closed-patch jet uniqueness, overlap agreement, and `LittleTop` algebra -/

section LittleTopAlgebra

private theorem value_eq_curryFin0 {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U : Set E} {f : E → F} {k : ℕ} (J : ClosedPatchJets U f k) (x : E) :
    J.value x = (continuousMultilinearCurryFin0 ℝ E F) (J.jet 0 x) := by
  change J.jet 0 x Fin.elim0 = J.jet 0 x _
  exact congrArg (J.jet 0 x) (Subsingleton.elim _ _)

/-- Two `ClosedPatchJets` for functions agreeing on `U` have identical jets on `closure U`. -/
theorem closedPatchJets_jet_unique {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U : Set E} {f g : E → F} {k : ℕ}
    (J₁ : ClosedPatchJets U f k) (J₂ : ClosedPatchJets U g k) (hfg : EqOn f g U)
    {j : ℕ} (hj : j ≤ k) {x : E} (hx : x ∈ closure U) :
    J₁.jet j x = J₂.jet j x := by
  have hOnU : EqOn (J₁.jet j) (J₂.jet j) U := fun y hy => by
    rw [J₁.agree j hj hy, J₂.agree j hj hy]
    exact iteratedFDerivWithin_congr hfg hy j
  exact hOnU.of_subset_closure (J₁.continuous j hj) (J₂.continuous j hj) subset_closure Subset.rfl hx

/-- Two `ClosedPatchJets` on open sets `U₁, U₂` whose functions agree on `U₁ ∩ U₂`
have identical jets on `closure (U₁ ∩ U₂)`. -/
theorem closedPatchJets_jet_agree_inter {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U₁ U₂ : Set E} {f₁ f₂ : E → F} {k : ℕ}
    (J₁ : ClosedPatchJets U₁ f₁ k) (J₂ : ClosedPatchJets U₂ f₂ k)
    (hfg : EqOn f₁ f₂ (U₁ ∩ U₂)) {j : ℕ} (hj : j ≤ k)
    {x : E} (hx : x ∈ closure (U₁ ∩ U₂)) :
    J₁.jet j x = J₂.jet j x := by
  have hOpen : IsOpen (U₁ ∩ U₂) := J₁.isOpen.inter J₂.isOpen
  exact closedPatchJets_jet_unique (J₁.restrict hOpen inter_subset_left)
    (J₂.restrict hOpen inter_subset_right) hfg hj hx

theorem littleTop_congr {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U : Set E} {f g : E → F} {k : ℕ} {β : ℝ}
    (J₁ : ClosedPatchJets U f k) (J₂ : ClosedPatchJets U g k)
    (hfg : EqOn f g U) (hL : LittleTop J₁ β) : LittleTop J₂ β := by
  intro ε hε
  obtain ⟨δ, hδ, hMod⟩ := hL ε hε
  refine ⟨δ, hδ, fun x hx y hy hxy => ?_⟩
  rw [← closedPatchJets_jet_unique J₁ J₂ hfg le_rfl hx,
    ← closedPatchJets_jet_unique J₁ J₂ hfg le_rfl hy]
  exact hMod x hx y hy hxy

theorem littleTop_restrict {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U V : Set E} {f : E → F} {k : ℕ} {β : ℝ}
    (J : ClosedPatchJets U f k) (hL : LittleTop J β)
    (hV : IsOpen V) (hVU : V ⊆ U) :
    LittleTop (J.restrict hV hVU) β := by
  intro ε hε
  obtain ⟨δ, hδ, hMod⟩ := hL ε hε
  exact ⟨δ, hδ, fun x hx y hy hxy =>
    hMod x (closure_mono hVU hx) y (closure_mono hVU hy) hxy⟩

theorem littleTop_iff_derivative {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U : Set E} {f : E → F} {k : ℕ} {β : ℝ}
    (J : ClosedPatchJets U f (k + 1)) :
    LittleTop J β ↔ LittleTop J.derivative β := by
  constructor
  · intro hL ε hε
    obtain ⟨δ, hδ, hMod⟩ := hL ε hε
    refine ⟨δ, hδ, fun x hx y hy hxy => ?_⟩
    change ‖continuousMultilinearCurryRightEquiv' ℝ k E F (J.jet (k + 1) x) -
        continuousMultilinearCurryRightEquiv' ℝ k E F (J.jet (k + 1) y)‖ ≤ ε * dist x y ^ β
    rw [← LinearIsometryEquiv.map_sub, LinearIsometryEquiv.norm_map]
    exact hMod x hx y hy hxy
  · intro hL ε hε
    obtain ⟨δ, hδ, hMod⟩ := hL ε hε
    refine ⟨δ, hδ, fun x hx y hy hxy => ?_⟩
    have hEq := hMod x hx y hy hxy
    change ‖continuousMultilinearCurryRightEquiv' ℝ k E F (J.jet (k + 1) x) -
        continuousMultilinearCurryRightEquiv' ℝ k E F (J.jet (k + 1) y)‖ ≤ _ at hEq
    rwa [← LinearIsometryEquiv.map_sub, LinearIsometryEquiv.norm_map] at hEq

theorem littleTop_of_lt_convex {E F : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U : Set E} (hConv : Convex ℝ U) {f : E → F} {k : ℕ}
    (J : ClosedPatchJets U f k) {β B : ℝ} (_hβ₀ : 0 ≤ β) (hβ₁ : β < 1)
    (hJ : HolderBudget J β B) {m : ℕ} (hm : m < k) :
    LittleTop (closedPatchJetsOfLe J hm.le) β := by
  obtain ⟨M, H, hBound, _⟩ := hJ
  have hMnn : 0 ≤ M (m + 1) := hBound.M_nonneg (m + 1) hm
  have hExp : 0 < 1 - β := sub_pos.mpr hβ₁
  intro ε hε
  let δ : ℝ := (ε / (M (m + 1) + 1)) ^ (1 - β)⁻¹
  have hδ : 0 < δ := Real.rpow_pos_of_pos (div_pos hε (by linarith)) _
  refine ⟨δ, hδ, fun x hx y hy hxy => ?_⟩
  change ‖J.jet m x - J.jet m y‖ ≤ ε * dist x y ^ β
  rcases eq_or_ne x y with rfl | hne
  · rw [sub_self, norm_zero]
    exact mul_nonneg hε.le (Real.rpow_nonneg dist_nonneg _)
  · have hDistPos : 0 < dist x y := dist_pos.mpr hne
    have hLip : ‖J.jet m x - J.jet m y‖ ≤ M (m + 1) * dist x y :=
      norm_jet_sub_le_lipschitz_of_convex hConv J hBound hm hx hy
    have hPowLe : dist x y ^ (1 - β) ≤ δ ^ (1 - β) :=
      Real.rpow_le_rpow dist_nonneg hxy.le hExp.le
    have hDeltaPow : δ ^ (1 - β) = ε / (M (m + 1) + 1) := by
      dsimp [δ]
      rw [← Real.rpow_mul (div_pos hε (by linarith)).le, inv_mul_cancel₀ hExp.ne', Real.rpow_one]
    have hSplit : dist x y = dist x y ^ (1 - β) * dist x y ^ β := by
      rw [← Real.rpow_add hDistPos, sub_add_cancel, Real.rpow_one]
    have hCoeff : M (m + 1) * dist x y ^ (1 - β) ≤ ε := by
      calc
        M (m + 1) * dist x y ^ (1 - β)
            ≤ M (m + 1) * (ε / (M (m + 1) + 1)) :=
              mul_le_mul_of_nonneg_left (hPowLe.trans_eq hDeltaPow) hMnn
        _ = (M (m + 1) / (M (m + 1) + 1)) * ε := by ring
        _ ≤ 1 * ε := mul_le_mul_of_nonneg_right
              ((div_le_one (by linarith)).mpr (by linarith)) hε.le
        _ = ε := one_mul ε
    calc
      ‖J.jet m x - J.jet m y‖ ≤ M (m + 1) * dist x y := hLip
      _ = (M (m + 1) * dist x y ^ (1 - β)) * dist x y ^ β := by
          conv_lhs => rw [hSplit]
          ring
      _ ≤ ε * dist x y ^ β := mul_le_mul_of_nonneg_right hCoeff (Real.rpow_nonneg dist_nonneg _)

theorem littleTop_of_le_convex {E F : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U : Set E} (hConv : Convex ℝ U) {f : E → F} {k : ℕ}
    (J : ClosedPatchJets U f k) {β B : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1)
    (hJ : HolderBudget J β B) (hL : LittleTop J β) {m : ℕ} (hm : m ≤ k) :
    LittleTop (closedPatchJetsOfLe J hm) β := by
  rcases lt_or_eq_of_le hm with hlt | rfl
  · exact littleTop_of_lt_convex hConv J hβ₀ hβ₁ hJ hlt
  · exact hL

theorem littleTop_closedPatchJetsConst {E F : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U : Set E} (hU : IsOpen U) (c : F) (k : ℕ) {β : ℝ} :
    LittleTop (closedPatchJetsConst hU c k) β := by
  intro ε hε
  refine ⟨1, zero_lt_one, fun x _ y _ _ => ?_⟩
  cases k <;> simp [closedPatchJetsConst, mul_nonneg hε.le (Real.rpow_nonneg dist_nonneg _)]

theorem littleTop_closedPatchJetsCompCLM {E F₁ F₂ : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
    [NormedAddCommGroup F₂] [NormedSpace ℝ F₂]
    (L : F₁ →L[ℝ] F₂) {U : Set E} {f : E → F₁} {k : ℕ}
    {J : ClosedPatchJets U f k} {β : ℝ} (hL : LittleTop J β) :
    LittleTop (closedPatchJetsCompCLM L J) β := by
  intro ε hε
  obtain ⟨δ, hδ, hMod⟩ := hL (ε / (‖L‖ + 1)) (div_pos hε (by positivity))
  refine ⟨δ, hδ, fun x hx y hy hxy => ?_⟩
  let compMap := ContinuousLinearMap.compContinuousMultilinearMapL ℝ (fun _ : Fin k => E) F₁ F₂ L
  change ‖compMap (J.jet k x) - compMap (J.jet k y)‖ ≤ ε * dist x y ^ β
  rw [← compMap.map_sub]
  have h1 := L.norm_compContinuousMultilinearMap_le (J.jet k x - J.jet k y)
  have h2 := mul_le_mul_of_nonneg_left (hMod x hx y hy hxy) (norm_nonneg L)
  have h3 : ‖L‖ * (ε / (‖L‖ + 1)) ≤ ε := by
    calc
      ‖L‖ * (ε / (‖L‖ + 1)) = (‖L‖ / (‖L‖ + 1)) * ε := by ring
      _ ≤ 1 * ε := mul_le_mul_of_nonneg_right
            ((div_le_one (by positivity)).mpr (by linarith [norm_nonneg L])) hε.le
      _ = ε := one_mul ε
  exact h1.trans (h2.trans (by
    calc
      ‖L‖ * (ε / (‖L‖ + 1) * dist x y ^ β) = (‖L‖ * (ε / (‖L‖ + 1))) * dist x y ^ β := by ring
      _ ≤ ε * dist x y ^ β := mul_le_mul_of_nonneg_right h3 (Real.rpow_nonneg dist_nonneg _)))

theorem littleTop_closedPatchJetsAdd {E F₁ : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
    {U : Set E} {f g : E → F₁} {k : ℕ}
    {Jf : ClosedPatchJets U f k} {Jg : ClosedPatchJets U g k} {β : ℝ}
    (hLf : LittleTop Jf β) (hLg : LittleTop Jg β) :
    LittleTop (closedPatchJetsAdd Jf Jg) β := by
  intro ε hε
  obtain ⟨δf, hδf, hModf⟩ := hLf (ε / 2) (half_pos hε)
  obtain ⟨δg, hδg, hModg⟩ := hLg (ε / 2) (half_pos hε)
  refine ⟨min δf δg, lt_min hδf hδg, fun x hx y hy hxy => ?_⟩
  change ‖(Jf.jet k x + Jg.jet k x) - (Jf.jet k y + Jg.jet k y)‖ ≤ ε * dist x y ^ β
  rw [add_sub_add_comm]
  exact (norm_add_le _ _).trans
    ((add_le_add (hModf x hx y hy (hxy.trans_le (min_le_left _ _)))
      (hModg x hx y hy (hxy.trans_le (min_le_right _ _)))).trans_eq (by ring))

theorem littleTop_bilinear {E : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] :
    ∀ k : ℕ, ∀ {U₁ U₂ W : Type}
      [NormedAddCommGroup U₁] [NormedSpace ℝ U₁]
      [NormedAddCommGroup U₂] [NormedSpace ℝ U₂]
      [NormedAddCommGroup W] [NormedSpace ℝ W]
      (B : U₁ →L[ℝ] U₂ →L[ℝ] W) (Bnorm : ℝ), 0 ≤ Bnorm →
      (∀ u v, ‖B u v‖ ≤ Bnorm * ‖u‖ * ‖v‖) →
      ∀ {U : Set E}, Convex ℝ U → ∀ {f : E → U₁} {g : E → U₂}
      (Jf : ClosedPatchJets U f k) (Jg : ClosedPatchJets U g k)
      (J : ClosedPatchJets U (fun x => B (f x) (g x)) k)
      {β Bf Bg : ℝ}, 0 ≤ β → β < 1 →
      HolderBudget Jf β Bf → HolderBudget Jg β Bg →
      LittleTop Jf β → LittleTop Jg β → LittleTop J β := by
  intro k
  induction k with
  | zero =>
    intro U₁ U₂ W _ _ _ _ _ _ B Bnorm hBnorm0 hBnorm U _hConv f g Jf Jg J β Bf Bg
      hβ₀ hβ₁ hJf hJg hLf hLg
    have hCont : ContinuousOn (fun x => B (Jf.value x) (Jg.value x)) (closure U) :=
      B.continuous₂.comp_continuousOn
        ((closedPatchJets_value_continuousOn Jf).prodMk (closedPatchJets_value_continuousOn Jg))
    have hEq₀ : EqOn (fun x => B (Jf.value x) (Jg.value x)) (fun x => B (f x) (g x)) U :=
      fun x hx => by dsimp only; rw [Jf.value_eq hx, Jg.value_eq hx]
    let J₀ := closedPatchJetsZero Jf.isOpen hCont hEq₀
    refine littleTop_congr J₀ J (fun _ _ => rfl) ?_
    have hBf0 : 0 ≤ Bf := holderBudget_nonneg hJf
    have hBg0 : 0 ≤ Bg := holderBudget_nonneg hJg
    obtain ⟨Mf, Hf, hBf, hSumF⟩ := hJf
    obtain ⟨Mg, Hg, hBg, hSumG⟩ := hJg
    simp only [Nat.zero_add, Finset.sum_range_one] at hSumF hSumG
    have hMf0_le : Mf 0 ≤ Bf := by linarith [hBf.H_nonneg]
    have hMg0_le : Mg 0 ≤ Bg := by linarith [hBg.H_nonneg]
    intro ε hε
    let denom := 2 * (Bnorm + 1) * (Bf + Bg + 1)
    have hDenPos : 0 < denom := by positivity
    obtain ⟨δf, hδf, hModf⟩ := hLf (ε / denom) (div_pos hε hDenPos)
    obtain ⟨δg, hδg, hModg⟩ := hLg (ε / denom) (div_pos hε hDenPos)
    refine ⟨min δf δg, lt_min hδf hδg, fun x hx y hy hxy => ?_⟩
    change ‖(continuousMultilinearCurryFin0 ℝ E W).symm (B (Jf.value x) (Jg.value x)) -
      (continuousMultilinearCurryFin0 ℝ E W).symm (B (Jf.value y) (Jg.value y))‖ ≤ ε * dist x y ^ β
    rw [← LinearIsometryEquiv.map_sub, LinearIsometryEquiv.norm_map]
    have hfx : ‖Jf.value x‖ ≤ Bf := by
      rw [value_eq_curryFin0 Jf x, LinearIsometryEquiv.norm_map]
      exact (hBf.jet_le 0 le_rfl x hx).trans hMf0_le
    have hgy : ‖Jg.value y‖ ≤ Bg := by
      rw [value_eq_curryFin0 Jg y, LinearIsometryEquiv.norm_map]
      exact (hBg.jet_le 0 le_rfl y hy).trans hMg0_le
    have hfx_y : ‖Jf.value x - Jf.value y‖ ≤ (ε / denom) * dist x y ^ β := by
      have hSub : Jf.value x - Jf.value y =
          (continuousMultilinearCurryFin0 ℝ E U₁) (Jf.jet 0 x - Jf.jet 0 y) := by
        rw [value_eq_curryFin0 Jf x, value_eq_curryFin0 Jf y, ← map_sub]
      rw [hSub, LinearIsometryEquiv.norm_map]
      exact hModf x hx y hy (hxy.trans_le (min_le_left _ _))
    have hgx_y : ‖Jg.value x - Jg.value y‖ ≤ (ε / denom) * dist x y ^ β := by
      have hSub : Jg.value x - Jg.value y =
          (continuousMultilinearCurryFin0 ℝ E U₂) (Jg.jet 0 x - Jg.jet 0 y) := by
        rw [value_eq_curryFin0 Jg x, value_eq_curryFin0 Jg y, ← map_sub]
      rw [hSub, LinearIsometryEquiv.norm_map]
      exact hModg x hx y hy (hxy.trans_le (min_le_right _ _))
    have hSplit : B (Jf.value x) (Jg.value x) - B (Jf.value y) (Jg.value y) =
        B (Jf.value x) (Jg.value x - Jg.value y) + B (Jf.value x - Jf.value y) (Jg.value y) := by
      simp [map_sub]
    rw [hSplit]
    have hT1 : ‖B (Jf.value x) (Jg.value x - Jg.value y)‖ ≤ (ε / 2) * dist x y ^ β := by
      calc
        ‖B (Jf.value x) (Jg.value x - Jg.value y)‖
            ≤ Bnorm * ‖Jf.value x‖ * ‖Jg.value x - Jg.value y‖ := hBnorm _ _
        _ ≤ Bnorm * Bf * ((ε / denom) * dist x y ^ β) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hfx hBnorm0) hgx_y (norm_nonneg _)
              (by positivity)
        _ = ((Bnorm * Bf) / denom) * ε * dist x y ^ β := by ring
        _ ≤ (1 / 2) * ε * dist x y ^ β := by
            refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hε.le)
              (Real.rpow_nonneg dist_nonneg _)
            rw [div_le_div_iff₀ hDenPos (by norm_num : (0 : ℝ) < 2)]
            dsimp [denom]
            nlinarith [hBnorm0, hBf0, hBg0]
        _ = (ε / 2) * dist x y ^ β := by ring
    have hT2 : ‖B (Jf.value x - Jf.value y) (Jg.value y)‖ ≤ (ε / 2) * dist x y ^ β := by
      calc
        ‖B (Jf.value x - Jf.value y) (Jg.value y)‖
            ≤ Bnorm * ‖Jf.value x - Jf.value y‖ * ‖Jg.value y‖ := hBnorm _ _
        _ ≤ Bnorm * ((ε / denom) * dist x y ^ β) * Bg :=
            mul_le_mul (mul_le_mul_of_nonneg_left hfx_y hBnorm0) hgy (norm_nonneg _)
              (by positivity)
        _ = ((Bnorm * Bg) / denom) * ε * dist x y ^ β := by ring
        _ ≤ (1 / 2) * ε * dist x y ^ β := by
            refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hε.le)
              (Real.rpow_nonneg dist_nonneg _)
            rw [div_le_div_iff₀ hDenPos (by norm_num : (0 : ℝ) < 2)]
            dsimp [denom]
            nlinarith [hBnorm0, hBf0, hBg0]
        _ = (ε / 2) * dist x y ^ β := by ring
    exact (norm_add_le _ _).trans ((add_le_add hT1 hT2).trans_eq (by ring))
  | succ k ih =>
    intro U₁ U₂ W _ _ _ _ _ _ B Bnorm hBnorm0 hBnorm U hConv f g Jf Jg J β Bf Bg
      hβ₀ hβ₁ hJf hJg hLf hLg
    have hβle : β ≤ 1 := hβ₁.le
    let B₁ : U₁ →L[ℝ] (E →L[ℝ] U₂) →L[ℝ] (E →L[ℝ] W) :=
      (ContinuousLinearMap.compL ℝ E U₂ W).comp B
    let B₂ : U₂ →L[ℝ] (E →L[ℝ] U₁) →L[ℝ] (E →L[ℝ] W) :=
      (ContinuousLinearMap.compL ℝ E U₁ W).comp B.flip
    have hB₁_norm : ∀ u L, ‖B₁ u L‖ ≤ Bnorm * ‖u‖ * ‖L‖ := fun u L => by
      change ‖(B u).comp L‖ ≤ Bnorm * ‖u‖ * ‖L‖
      have hu : ‖B u‖ ≤ Bnorm * ‖u‖ :=
        ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hBnorm0 (norm_nonneg u)) fun v => by
          simpa only [mul_assoc] using hBnorm u v
      exact (ContinuousLinearMap.opNorm_comp_le (B u) L).trans
        (mul_le_mul_of_nonneg_right hu (norm_nonneg L))
    have hB₂_norm : ∀ v L, ‖B₂ v L‖ ≤ Bnorm * ‖v‖ * ‖L‖ := fun v L => by
      change ‖(B.flip v).comp L‖ ≤ Bnorm * ‖v‖ * ‖L‖
      have hv : ‖B.flip v‖ ≤ Bnorm * ‖v‖ :=
        ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hBnorm0 (norm_nonneg v)) fun u => by
          change ‖B u v‖ ≤ Bnorm * ‖v‖ * ‖u‖
          exact (hBnorm u v).trans_eq (by ring)
      exact (ContinuousLinearMap.opNorm_comp_le (B.flip v) L).trans
        (mul_le_mul_of_nonneg_right hv (norm_nonneg L))
    have hJfLe : HolderBudget (closedPatchJetsOfLe Jf (Nat.le_succ k)) β (4 * Bf) :=
      holderBudget_ofLe_convex hConv Jf hβ₀ hβle hJf (Nat.le_succ k)
    have hJgLe : HolderBudget (closedPatchJetsOfLe Jg (Nat.le_succ k)) β (4 * Bg) :=
      holderBudget_ofLe_convex hConv Jg hβ₀ hβle hJg (Nat.le_succ k)
    have hJfD : HolderBudget Jf.derivative β Bf := by
      obtain ⟨M, H, hB, hSum⟩ := hJf
      refine ⟨fun j => M (j + 1), H, hB.derivative, ?_⟩
      rw [Finset.sum_range_succ'] at hSum
      linarith [hB.M_nonneg 0 (Nat.zero_le _)]
    have hJgD : HolderBudget Jg.derivative β Bg := by
      obtain ⟨M, H, hB, hSum⟩ := hJg
      refine ⟨fun j => M (j + 1), H, hB.derivative, ?_⟩
      rw [Finset.sum_range_succ'] at hSum
      linarith [hB.M_nonneg 0 (Nat.zero_le _)]
    have hLfLe := littleTop_of_lt_convex hConv Jf hβ₀ hβ₁ hJf (Nat.lt_succ_self k)
    have hLgLe := littleTop_of_lt_convex hConv Jg hβ₀ hβ₁ hJg (Nat.lt_succ_self k)
    have hLfD := (littleTop_iff_derivative Jf).mp hLf
    have hLgD := (littleTop_iff_derivative Jg).mp hLg
    obtain ⟨C_bil, _, hBil⟩ := exists_closedPatchJets_bilinear (E := E) k
    obtain ⟨J₁, _⟩ := hBil B₁ Bnorm hBnorm0 hB₁_norm hConv
      (closedPatchJetsOfLe Jf (Nat.le_succ k)) Jg.derivative hβ₀ hβle hJfLe hJgD
    obtain ⟨J₂, _⟩ := hBil B₂ Bnorm hBnorm0 hB₂_norm hConv
      (closedPatchJetsOfLe Jg (Nat.le_succ k)) Jf.derivative hβ₀ hβle hJgLe hJfD
    have hL₁ := ih B₁ Bnorm hBnorm0 hB₁_norm hConv
      (closedPatchJetsOfLe Jf (Nat.le_succ k)) Jg.derivative J₁ hβ₀ hβ₁ hJfLe hJgD hLfLe hLgD
    have hL₂ := ih B₂ Bnorm hBnorm0 hB₂_norm hConv
      (closedPatchJetsOfLe Jg (Nat.le_succ k)) Jf.derivative J₂ hβ₀ hβ₁ hJgLe hJfD hLgLe hLfD
    have hEqDeriv : EqOn
        (fun x => B₁ (f x) (fderivWithin ℝ g U x) + B₂ (g x) (fderivWithin ℝ f U x))
        (fderivWithin ℝ (fun y => B (f y) (g y)) U) U := by
      intro x hx
      have hfx := (Jf.contDiffOn.of_le (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le k))
        |>.differentiableOn one_ne_zero x hx).hasFDerivWithinAt
      have hgx := (Jg.contDiffOn.of_le (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le k))
        |>.differentiableOn one_ne_zero x hx).hasFDerivWithinAt
      have hBxy := (B.isBoundedBilinearMap.hasFDerivAt (f x, g x)).hasFDerivWithinAt (s := Set.univ)
      have hComp : HasFDerivWithinAt (fun y => B (f y) (g y))
          (B₁ (f x) (fderivWithin ℝ g U x) + B₂ (g x) (fderivWithin ℝ f U x)) U x := by
        simpa only [Function.comp_def] using
          (hBxy.comp x (hfx.prodMk hgx) (fun _ _ => mem_univ _)).congr_fderiv
            (ContinuousLinearMap.ext fun v => by
              dsimp only [B₁, B₂]
              change (B (f x)) (fderivWithin ℝ g U x v) + (B (fderivWithin ℝ f U x v)) (g x) =
                (B.isBoundedBilinearMap.deriv (f x, g x)) ((fderivWithin ℝ f U x v), (fderivWithin ℝ g U x v))
              simp [IsBoundedBilinearMap.deriv_apply])
      exact (hComp.fderivWithin (Jf.isOpen.uniqueDiffOn x hx)).symm
    exact (littleTop_iff_derivative J).mpr
      (littleTop_congr (closedPatchJetsAdd J₁ J₂) J.derivative hEqDeriv
        (littleTop_closedPatchJetsAdd hL₁ hL₂))

theorem littleTop_comp {E V : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] :
    ∀ k : ℕ, ∀ {W_sp : Type} [NormedAddCommGroup W_sp] [NormedSpace ℝ W_sp]
      {U : Set E} {W : Set V}, Convex ℝ U →
      ∀ {φ : E → V} {g : V → W_sp}, MapsTo φ U W →
      ∀ (Jφ : ClosedPatchJets U φ (max 1 k)) (Jg : ClosedPatchJets W g k)
      (J : ClosedPatchJets U (fun x => g (φ x)) k)
      {β Kφ Bg : ℝ}, 0 ≤ β → β < 1 →
      HolderBudget Jφ β Kφ → HolderBudget Jg β Bg →
      LittleTop Jφ β → LittleTop Jg β → LittleTop J β := by
  intro k
  induction k with
  | zero =>
    intro W_sp _ _ U W hConvU φ g hMap Jφ Jg J β Kφ Bg hβ₀ hβ₁ hJφ hJg _hLφ hLg
    have hContφ : ContinuousOn Jφ.value (closure U) := closedPatchJets_value_continuousOn Jφ
    have hImage : MapsTo Jφ.value (closure U) (closure W) := by
      intro x hx
      have hMem := hContφ.image_closure (mem_image_of_mem Jφ.value hx)
      have hEqImg : Jφ.value '' U = φ '' U := by
        ext y
        simp only [mem_image]
        exact ⟨fun ⟨a, ha, hay⟩ => ⟨a, ha, (Jφ.value_eq ha).symm.trans hay⟩,
          fun ⟨a, ha, hay⟩ => ⟨a, ha, (Jφ.value_eq ha).trans hay⟩⟩
      rw [hEqImg] at hMem
      exact closure_mono hMap.image_subset hMem
    have hCont : ContinuousOn (fun x => Jg.value (Jφ.value x)) (closure U) :=
      (closedPatchJets_value_continuousOn Jg).comp hContφ hImage
    have hEq0 : EqOn (fun x => Jg.value (Jφ.value x)) (fun x => g (φ x)) U := fun x hx => by
      dsimp only
      rw [Jφ.value_eq hx, Jg.value_eq (hMap hx)]
    let J₀ := closedPatchJetsZero Jφ.isOpen hCont hEq0
    refine littleTop_congr J₀ J (fun _ _ => rfl) ?_
    have hKφ0 : 0 ≤ Kφ := holderBudget_nonneg hJφ
    intro ε hε
    let scale := Kφ ^ β + 1
    have hScale : 0 < scale := by positivity
    obtain ⟨δg, hδg, hModg⟩ := hLg (ε / scale) (div_pos hε hScale)
    refine ⟨δg / (Kφ + 1), div_pos hδg (by linarith), fun x hx y hy hxy => ?_⟩
    change ‖(continuousMultilinearCurryFin0 ℝ E W_sp).symm (Jg.value (Jφ.value x)) -
      (continuousMultilinearCurryFin0 ℝ E W_sp).symm (Jg.value (Jφ.value y))‖ ≤ ε * dist x y ^ β
    rw [← LinearIsometryEquiv.map_sub, LinearIsometryEquiv.norm_map]
    have hLip : dist (Jφ.value x) (Jφ.value y) ≤ Kφ * dist x y := by
      rw [dist_eq_norm]
      exact norm_value_sub_le_lipschitz_of_convex hConvU Jφ hJφ (le_max_left 1 0) hx hy
    have hDistG : dist (Jφ.value x) (Jφ.value y) < δg := by
      calc
        dist (Jφ.value x) (Jφ.value y) ≤ Kφ * dist x y := hLip
        _ ≤ Kφ * (δg / (Kφ + 1)) := mul_le_mul_of_nonneg_left hxy.le hKφ0
        _ < (Kφ + 1) * (δg / (Kφ + 1)) :=
            mul_lt_mul_of_pos_right (lt_add_one Kφ) (div_pos hδg (by linarith))
        _ = δg := mul_div_cancel₀ δg (by linarith)
    have hMod : ‖Jg.value (Jφ.value x) - Jg.value (Jφ.value y)‖ ≤
        (ε / scale) * dist (Jφ.value x) (Jφ.value y) ^ β := by
      have hSub : Jg.value (Jφ.value x) - Jg.value (Jφ.value y) =
          (continuousMultilinearCurryFin0 ℝ V W_sp)
            (Jg.jet 0 (Jφ.value x) - Jg.jet 0 (Jφ.value y)) := by
        rw [value_eq_curryFin0 Jg, value_eq_curryFin0 Jg, ← map_sub]
      rw [hSub, LinearIsometryEquiv.norm_map]
      exact hModg (Jφ.value x) (hImage hx) (Jφ.value y) (hImage hy) hDistG
    have hPow : dist (Jφ.value x) (Jφ.value y) ^ β ≤ Kφ ^ β * dist x y ^ β := by
      calc
        dist (Jφ.value x) (Jφ.value y) ^ β ≤ (Kφ * dist x y) ^ β :=
          Real.rpow_le_rpow dist_nonneg hLip hβ₀
        _ = Kφ ^ β * dist x y ^ β := Real.mul_rpow hKφ0 dist_nonneg
    calc
      ‖Jg.value (Jφ.value x) - Jg.value (Jφ.value y)‖
          ≤ (ε / scale) * dist (Jφ.value x) (Jφ.value y) ^ β := hMod
      _ ≤ (ε / scale) * (Kφ ^ β * dist x y ^ β) :=
          mul_le_mul_of_nonneg_left hPow (by positivity)
      _ = ((Kφ ^ β) / scale) * ε * dist x y ^ β := by ring
      _ ≤ 1 * ε * dist x y ^ β :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right ((div_le_one hScale).mpr (by linarith)) hε.le)
            (Real.rpow_nonneg dist_nonneg _)
      _ = ε * dist x y ^ β := by ring
  | succ k ih =>
    intro W_sp _ _ U W hConvU φ g hMap Jφ Jg J β Kφ Bg hβ₀ hβ₁ hJφ hJg hLφ hLg
    have hβle : β ≤ 1 := hβ₁.le
    have hKφ0 : 0 ≤ Kφ := holderBudget_nonneg hJφ
    have hBg0 : 0 ≤ Bg := holderBudget_nonneg hJg
    have hm : max 1 k ≤ max 1 (k + 1) := max_le_max_left 1 (Nat.le_succ k)
    have hJφLe : HolderBudget (closedPatchJetsOfLe Jφ hm) β (4 * Kφ) :=
      holderBudget_ofLe_convex hConvU Jφ hβ₀ hβle hJφ hm
    have hLφLe : LittleTop (closedPatchJetsOfLe Jφ hm) β :=
      littleTop_of_le_convex hConvU Jφ hβ₀ hβ₁ hJφ hLφ hm
    have hJgD : HolderBudget Jg.derivative β Bg := by
      obtain ⟨M, H, hB, hSum⟩ := hJg
      refine ⟨fun j => M (j + 1), H, hB.derivative, ?_⟩
      rw [Finset.sum_range_succ'] at hSum
      linarith [hB.M_nonneg 0 (Nat.zero_le _)]
    have hLgD := (littleTop_iff_derivative Jg).mp hLg
    obtain ⟨C_ih, _, hCompIH⟩ := exists_closedPatchJets_comp (E := E) (V := V)
      k β (4 * Kφ) hβ₀ hβle (by positivity)
    obtain ⟨JgComp, hJgComp⟩ := hCompIH hConvU hMap (closedPatchJetsOfLe Jφ hm) Jg.derivative
      hJφLe hJgD
    have hLgComp := ih hConvU hMap (closedPatchJetsOfLe Jφ hm) Jg.derivative JgComp
      hβ₀ hβ₁ hJφLe hJgD hLφLe hLgD
    have hk1_eq : max 1 (k + 1) = k + 1 := max_eq_right (Nat.succ_pos k)
    let Jφ_exact : ClosedPatchJets U φ (k + 1) := hk1_eq ▸ Jφ
    have hJφ_exact : HolderBudget Jφ_exact β Kφ := by
      cases hk1_eq
      exact hJφ
    have hLφ_exact : LittleTop Jφ_exact β := by
      cases hk1_eq
      exact hLφ
    have hJφD_exact : HolderBudget Jφ_exact.derivative β Kφ := by
      obtain ⟨M, H, hB, hSum⟩ := hJφ_exact
      refine ⟨fun j => M (j + 1), H, hB.derivative, ?_⟩
      rw [Finset.sum_range_succ'] at hSum
      linarith [hB.M_nonneg 0 (Nat.zero_le _)]
    have hLφD_exact := (littleTop_iff_derivative Jφ_exact).mp hLφ_exact
    let compBilin : (V →L[ℝ] W_sp) →L[ℝ] (E →L[ℝ] V) →L[ℝ] (E →L[ℝ] W_sp) :=
      ContinuousLinearMap.compL ℝ E V W_sp
    have hCompNorm : ∀ L R, ‖compBilin L R‖ ≤ 1 * ‖L‖ * ‖R‖ := fun L R => by
      change ‖L.comp R‖ ≤ 1 * ‖L‖ * ‖R‖
      simpa only [one_mul] using L.opNorm_comp_le R
    obtain ⟨C_bil, _, hBil⟩ := exists_closedPatchJets_bilinear (E := E) k
    obtain ⟨J', _⟩ := hBil compBilin 1 zero_le_one hCompNorm hConvU JgComp Jφ_exact.derivative
      hβ₀ hβle hJgComp hJφD_exact
    have hLJ' := littleTop_bilinear k compBilin 1 zero_le_one hCompNorm hConvU
      JgComp Jφ_exact.derivative J' hβ₀ hβ₁ hJgComp hJφD_exact hLgComp hLφD_exact
    have hEqDeriv : EqOn (fun x => compBilin (fderivWithin ℝ g W (φ x)) (fderivWithin ℝ φ U x))
        (fderivWithin ℝ (fun y => g (φ y)) U) U := by
      intro x hx
      have hφx := ((Jφ.contDiffOn.of_le (by exact_mod_cast le_max_left 1 (k + 1))).differentiableOn
        one_ne_zero x hx).hasFDerivWithinAt
      have hgx := ((Jg.contDiffOn.of_le (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le k))).differentiableOn
        one_ne_zero (φ x) (hMap hx)).hasFDerivWithinAt
      exact ((hgx.comp x hφx hMap).fderivWithin (Jφ.isOpen.uniqueDiffOn x hx)).symm
    exact (littleTop_iff_derivative J).mpr (littleTop_congr J' J.derivative hEqDeriv hLJ')

theorem littleTop_inv {E : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] :
    ∀ k : ℕ, ∀ {U : Set E}, Convex ℝ U → ∀ {p : E → ℝ}
      (Jp : ClosedPatchJets U p k) (J : ClosedPatchJets U (fun x => (p x)⁻¹) k)
      {β c₀ Bp : ℝ}, 0 ≤ β → β < 1 → 0 < c₀ →
      (∀ x ∈ closure U, c₀ ≤ Jp.value x) →
      HolderBudget Jp β Bp → LittleTop Jp β → LittleTop J β := by
  intro k
  induction k with
  | zero =>
    intro U _hConv p Jp J β c₀ Bp hβ₀ hβ₁ hc₀ hc₀_bd _hJp hLp
    have hPos : ∀ x ∈ closure U, Jp.value x ≠ 0 := fun x hx => (hc₀.trans_le (hc₀_bd x hx)).ne'
    have hCont : ContinuousOn (fun x => (Jp.value x)⁻¹) (closure U) :=
      (closedPatchJets_value_continuousOn Jp).inv₀ hPos
    have hEq0 : EqOn (fun x => (Jp.value x)⁻¹) (fun x => (p x)⁻¹) U := fun x hx => by
      dsimp only
      rw [Jp.value_eq hx]
    let J₀ := closedPatchJetsZero Jp.isOpen hCont hEq0
    refine littleTop_congr J₀ J (fun _ _ => rfl) ?_
    intro ε hε
    obtain ⟨δ, hδ, hMod⟩ := hLp (ε * c₀ ^ 2) (by positivity)
    refine ⟨δ, hδ, fun x hx y hy hxy => ?_⟩
    change ‖(continuousMultilinearCurryFin0 ℝ E ℝ).symm ((Jp.value x)⁻¹) -
      (continuousMultilinearCurryFin0 ℝ E ℝ).symm ((Jp.value y)⁻¹)‖ ≤ ε * dist x y ^ β
    rw [← LinearIsometryEquiv.map_sub, LinearIsometryEquiv.norm_map, Real.norm_eq_abs]
    have hpx := hc₀.trans_le (hc₀_bd x hx)
    have hpy := hc₀.trans_le (hc₀_bd y hy)
    have hDiff : (Jp.value x)⁻¹ - (Jp.value y)⁻¹ =
        (Jp.value y - Jp.value x) / (Jp.value x * Jp.value y) := by
      field_simp [hpx.ne', hpy.ne']
    have hSub : |Jp.value y - Jp.value x| ≤ (ε * c₀ ^ 2) * dist x y ^ β := by
      have hS : Jp.value y - Jp.value x =
          (continuousMultilinearCurryFin0 ℝ E ℝ) (Jp.jet 0 y - Jp.jet 0 x) := by
        rw [value_eq_curryFin0 Jp y, value_eq_curryFin0 Jp x, ← map_sub]
      rw [← Real.norm_eq_abs, hS, LinearIsometryEquiv.norm_map]
      simpa only [dist_comm] using hMod y hy x hx (by simpa only [dist_comm] using hxy)
    rw [hDiff, abs_div, abs_of_pos (mul_pos hpx hpy)]
    have hDen : c₀ ^ 2 ≤ Jp.value x * Jp.value y := by
      rw [sq]
      exact mul_le_mul (hc₀_bd x hx) (hc₀_bd y hy) hc₀.le hpx.le
    calc
      |Jp.value y - Jp.value x| / (Jp.value x * Jp.value y)
          ≤ |Jp.value y - Jp.value x| / c₀ ^ 2 :=
            div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) hDen
      _ ≤ ((ε * c₀ ^ 2) * dist x y ^ β) / c₀ ^ 2 :=
            div_le_div_of_nonneg_right hSub (by positivity)
      _ = ε * dist x y ^ β := by field_simp [hc₀.ne']
  | succ k ih =>
    intro U hConv p Jp J β c₀ Bp hβ₀ hβ₁ hc₀ hc₀_bd hJp hLp
    have hβle : β ≤ 1 := hβ₁.le
    have hBp0 : 0 ≤ Bp := holderBudget_nonneg hJp
    obtain ⟨Binv_ih, hBinv_nn, hInv⟩ :=
      exists_closedPatchJets_inv (E := E) k β c₀ (4 * Bp) hβ₀ hβle hc₀ (by positivity)
    obtain ⟨C_bil, _, hBil⟩ := exists_closedPatchJets_bilinear (E := E) k
    have hJpLe : HolderBudget (closedPatchJetsOfLe Jp (Nat.le_succ k)) β (4 * Bp) :=
      holderBudget_ofLe_convex hConv Jp hβ₀ hβle hJp (Nat.le_succ k)
    have hLpLe : LittleTop (closedPatchJetsOfLe Jp (Nat.le_succ k)) β :=
      littleTop_of_lt_convex hConv Jp hβ₀ hβ₁ hJp (Nat.lt_succ_self k)
    obtain ⟨Jinv, hJinv⟩ := hInv hConv (closedPatchJetsOfLe Jp (Nat.le_succ k)) hc₀_bd hJpLe
    have hLinv : LittleTop Jinv β :=
      ih hConv (closedPatchJetsOfLe Jp (Nat.le_succ k)) Jinv hβ₀ hβ₁ hc₀ hc₀_bd hJpLe hLpLe
    let negMul : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := (-1 : ℝ) • ContinuousLinearMap.mul ℝ ℝ
    have hNegMul_norm : ∀ a b : ℝ, ‖negMul a b‖ ≤ 1 * ‖a‖ * ‖b‖ := fun a b => by
      simp [negMul]
    obtain ⟨Jsq, hJsq⟩ := hBil negMul 1 zero_le_one hNegMul_norm hConv Jinv Jinv
      hβ₀ hβle hJinv hJinv
    have hLsq := littleTop_bilinear k negMul 1 zero_le_one hNegMul_norm hConv Jinv Jinv Jsq
      hβ₀ hβ₁ hJinv hJinv hLinv hLinv
    let Bsmul : ℝ →L[ℝ] (E →L[ℝ] ℝ) →L[ℝ] (E →L[ℝ] ℝ) := ContinuousLinearMap.lsmul ℝ ℝ
    have hBsmul_norm : ∀ a : ℝ, ∀ L : E →L[ℝ] ℝ, ‖Bsmul a L‖ ≤ 1 * ‖a‖ * ‖L‖ := fun a L => by
      change ‖a • L‖ ≤ 1 * ‖a‖ * ‖L‖
      rw [one_mul, norm_smul]
    have hJpD : HolderBudget Jp.derivative β Bp := by
      obtain ⟨M, H, hB, hSum⟩ := hJp
      refine ⟨fun j => M (j + 1), H, hB.derivative, ?_⟩
      rw [Finset.sum_range_succ'] at hSum
      linarith [hB.M_nonneg 0 (Nat.zero_le _)]
    have hLpD := (littleTop_iff_derivative Jp).mp hLp
    obtain ⟨J', _⟩ := hBil Bsmul 1 zero_le_one hBsmul_norm hConv Jsq Jp.derivative
      hβ₀ hβle hJsq hJpD
    have hLJ' := littleTop_bilinear k Bsmul 1 zero_le_one hBsmul_norm hConv Jsq Jp.derivative J'
      hβ₀ hβ₁ hJsq hJpD hLsq hLpD
    have hPos : ∀ x ∈ closure U, Jp.value x ≠ 0 := fun x hx => (hc₀.trans_le (hc₀_bd x hx)).ne'
    have hEqDeriv : EqOn (fun x => Bsmul (negMul (p x)⁻¹ (p x)⁻¹) (fderivWithin ℝ p U x))
        (fderivWithin ℝ (fun y => (p y)⁻¹) U) U := by
      intro x hx
      have hpx := ((Jp.contDiffOn.of_le (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le k))).differentiableOn
        one_ne_zero x hx).hasFDerivWithinAt
      have hp_ne : p x ≠ 0 := by rw [← Jp.value_eq hx]; exact hPos x (subset_closure hx)
      have hComp : HasFDerivWithinAt (fun y => (p y)⁻¹)
          (Bsmul (negMul (p x)⁻¹ (p x)⁻¹) (fderivWithin ℝ p U x)) U x :=
        ((hasDerivAt_inv hp_ne).comp_hasFDerivWithinAt x hpx).congr_fderiv
          (ContinuousLinearMap.ext fun v => by
            dsimp only [Bsmul, negMul]
            simp only [ContinuousLinearMap.lsmul_apply, ContinuousLinearMap.mul_apply',
              smul_eq_mul, smul_apply, neg_mul, one_mul, sq, mul_inv_rev])
      exact (hComp.fderivWithin (Jp.isOpen.uniqueDiffOn x hx)).symm
    exact (littleTop_iff_derivative J).mpr (littleTop_congr J' J.derivative hEqDeriv hLJ')

theorem littleTop_sqrt {E : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] :
    ∀ k : ℕ, ∀ {U : Set E}, Convex ℝ U → ∀ {p : E → ℝ}
      (Jp : ClosedPatchJets U p k) (J : ClosedPatchJets U (fun x => Real.sqrt (p x)) k)
      {β c₀ Bp : ℝ}, 0 ≤ β → β < 1 → 0 < c₀ →
      (∀ x ∈ closure U, c₀ ≤ Jp.value x) →
      HolderBudget Jp β Bp → LittleTop Jp β → LittleTop J β := by
  intro k
  induction k with
  | zero =>
    intro U _hConv p Jp J β c₀ Bp hβ₀ hβ₁ hc₀ hc₀_bd _hJp hLp
    have hCont : ContinuousOn (fun x => Real.sqrt (Jp.value x)) (closure U) :=
      Real.continuous_sqrt.continuousOn.comp (closedPatchJets_value_continuousOn Jp)
        (fun _ _ => mem_univ _)
    have hEq0 : EqOn (fun x => Real.sqrt (Jp.value x)) (fun x => Real.sqrt (p x)) U := fun x hx => by
      dsimp only
      rw [Jp.value_eq hx]
    let J₀ := closedPatchJetsZero Jp.isOpen hCont hEq0
    refine littleTop_congr J₀ J (fun _ _ => rfl) ?_
    intro ε hε
    obtain ⟨δ, hδ, hMod⟩ := hLp (ε * (2 * Real.sqrt c₀)) (by positivity)
    refine ⟨δ, hδ, fun x hx y hy hxy => ?_⟩
    change ‖(continuousMultilinearCurryFin0 ℝ E ℝ).symm (Real.sqrt (Jp.value x)) -
      (continuousMultilinearCurryFin0 ℝ E ℝ).symm (Real.sqrt (Jp.value y))‖ ≤ ε * dist x y ^ β
    rw [← LinearIsometryEquiv.map_sub, LinearIsometryEquiv.norm_map, Real.norm_eq_abs]
    have hpx := hc₀.trans_le (hc₀_bd x hx)
    have hpy := hc₀.trans_le (hc₀_bd y hy)
    have hSumPos : 0 < Real.sqrt (Jp.value x) + Real.sqrt (Jp.value y) := by positivity
    have hDiff : Real.sqrt (Jp.value x) - Real.sqrt (Jp.value y) =
        (Jp.value x - Jp.value y) / (Real.sqrt (Jp.value x) + Real.sqrt (Jp.value y)) := by
      have hSq : (Real.sqrt (Jp.value x) - Real.sqrt (Jp.value y)) *
          (Real.sqrt (Jp.value x) + Real.sqrt (Jp.value y)) = Jp.value x - Jp.value y := by
        nlinarith [Real.mul_self_sqrt hpx.le, Real.mul_self_sqrt hpy.le]
      exact eq_div_of_mul_eq hSumPos.ne' hSq
    have hDen : 2 * Real.sqrt c₀ ≤ Real.sqrt (Jp.value x) + Real.sqrt (Jp.value y) := by
      linarith [Real.sqrt_le_sqrt (hc₀_bd x hx), Real.sqrt_le_sqrt (hc₀_bd y hy)]
    have hSub : |Jp.value x - Jp.value y| ≤ (ε * (2 * Real.sqrt c₀)) * dist x y ^ β := by
      have hS : Jp.value x - Jp.value y =
          (continuousMultilinearCurryFin0 ℝ E ℝ) (Jp.jet 0 x - Jp.jet 0 y) := by
        rw [value_eq_curryFin0 Jp x, value_eq_curryFin0 Jp y, ← map_sub]
      rw [← Real.norm_eq_abs, hS, LinearIsometryEquiv.norm_map]
      exact hMod x hx y hy hxy
    rw [hDiff, abs_div, abs_of_pos hSumPos]
    calc
      |Jp.value x - Jp.value y| / (Real.sqrt (Jp.value x) + Real.sqrt (Jp.value y))
          ≤ |Jp.value x - Jp.value y| / (2 * Real.sqrt c₀) :=
            div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) hDen
      _ ≤ ((ε * (2 * Real.sqrt c₀)) * dist x y ^ β) / (2 * Real.sqrt c₀) :=
            div_le_div_of_nonneg_right hSub (by positivity)
      _ = ε * dist x y ^ β := by field_simp [(Real.sqrt_pos.mpr hc₀).ne']
  | succ k ih =>
    intro U hConv p Jp J β c₀ Bp hβ₀ hβ₁ hc₀ hc₀_bd hJp hLp
    have hβle : β ≤ 1 := hβ₁.le
    have hBp0 : 0 ≤ Bp := holderBudget_nonneg hJp
    obtain ⟨Bsq_ih, hBsq_nn, hIH⟩ :=
      exists_closedPatchJets_sqrt (E := E) k β c₀ (4 * Bp) hβ₀ hβle hc₀ (by positivity)
    obtain ⟨Binv, hBinv_nn, hInv⟩ :=
      exists_closedPatchJets_inv (E := E) k β (Real.sqrt c₀) Bsq_ih hβ₀ hβle
        (Real.sqrt_pos.mpr hc₀) hBsq_nn
    obtain ⟨C_bil, _, hBil⟩ := exists_closedPatchJets_bilinear (E := E) k
    have hJpLe : HolderBudget (closedPatchJetsOfLe Jp (Nat.le_succ k)) β (4 * Bp) :=
      holderBudget_ofLe_convex hConv Jp hβ₀ hβle hJp (Nat.le_succ k)
    have hLpLe : LittleTop (closedPatchJetsOfLe Jp (Nat.le_succ k)) β :=
      littleTop_of_lt_convex hConv Jp hβ₀ hβ₁ hJp (Nat.lt_succ_self k)
    obtain ⟨Jsq, hJsq⟩ := hIH hConv (closedPatchJetsOfLe Jp (Nat.le_succ k)) hc₀_bd hJpLe
    have hLsq : LittleTop Jsq β :=
      ih hConv (closedPatchJetsOfLe Jp (Nat.le_succ k)) Jsq hβ₀ hβ₁ hc₀ hc₀_bd hJpLe hLpLe
    have hSqrtLower : ∀ x ∈ closure U, Real.sqrt c₀ ≤ Jsq.value x := by
      intro x hx
      have hContSq : ContinuousOn (fun y => Real.sqrt (Jp.value y)) (closure U) :=
        Real.continuous_sqrt.continuousOn.comp (closedPatchJets_value_continuousOn Jp)
          (fun _ _ => mem_univ _)
      have hEqSq : EqOn Jsq.value (fun y => Real.sqrt (Jp.value y)) U := fun y hy =>
        (Jsq.value_eq hy).trans (congrArg Real.sqrt ((closedPatchJetsOfLe Jp (Nat.le_succ k)).value_eq hy).symm)
      rw [hEqSq.of_subset_closure (closedPatchJets_value_continuousOn Jsq) hContSq
        subset_closure Subset.rfl hx]
      exact Real.sqrt_le_sqrt (hc₀_bd x hx)
    obtain ⟨Jinv, hJinv⟩ := hInv hConv Jsq hSqrtLower hJsq
    have hLinv := littleTop_inv k hConv Jsq Jinv hβ₀ hβ₁ (Real.sqrt_pos.mpr hc₀) hSqrtLower hJsq hLsq
    let halfId : ℝ →L[ℝ] ℝ := (1 / 2 : ℝ) • ContinuousLinearMap.id ℝ ℝ
    let Jhalf := closedPatchJetsCompCLM halfId Jinv
    have hHalfNorm : ‖halfId‖ ≤ 1 / 2 := by
      refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun t => ?_
      simp [halfId, mul_comm]
    have hJhalf : HolderBudget Jhalf β ((1 / 2 : ℝ) * Binv) :=
      holderBudget_mono (holderBudget_closedPatchJetsCompCLM halfId hJinv)
        (mul_le_mul_of_nonneg_right hHalfNorm hBinv_nn)
    have hLhalf : LittleTop Jhalf β := littleTop_closedPatchJetsCompCLM halfId hLinv
    let Bsmul : ℝ →L[ℝ] (E →L[ℝ] ℝ) →L[ℝ] (E →L[ℝ] ℝ) := ContinuousLinearMap.lsmul ℝ ℝ
    have hBsmul_norm : ∀ a : ℝ, ∀ L : E →L[ℝ] ℝ, ‖Bsmul a L‖ ≤ 1 * ‖a‖ * ‖L‖ := fun a L => by
      change ‖a • L‖ ≤ 1 * ‖a‖ * ‖L‖
      rw [one_mul, norm_smul]
    have hJpD : HolderBudget Jp.derivative β Bp := by
      obtain ⟨M, H, hB, hSum⟩ := hJp
      refine ⟨fun j => M (j + 1), H, hB.derivative, ?_⟩
      rw [Finset.sum_range_succ'] at hSum
      linarith [hB.M_nonneg 0 (Nat.zero_le _)]
    have hLpD := (littleTop_iff_derivative Jp).mp hLp
    obtain ⟨J', _⟩ := hBil Bsmul 1 zero_le_one hBsmul_norm hConv Jhalf Jp.derivative
      hβ₀ hβle hJhalf hJpD
    have hLJ' := littleTop_bilinear k Bsmul 1 zero_le_one hBsmul_norm hConv Jhalf Jp.derivative J'
      hβ₀ hβ₁ hJhalf hJpD hLhalf hLpD
    have hEqDeriv : EqOn (fun x => Bsmul (halfId (Real.sqrt (p x))⁻¹) (fderivWithin ℝ p U x))
        (fderivWithin ℝ (fun y => Real.sqrt (p y)) U) U := by
      intro x hx
      have hpx := ((Jp.contDiffOn.of_le (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le k))).differentiableOn
        one_ne_zero x hx).hasFDerivWithinAt
      have hp_ne : p x ≠ 0 := by
        rw [← Jp.value_eq hx]
        exact (hc₀.trans_le (hc₀_bd x (subset_closure hx))).ne'
      have hComp : HasFDerivWithinAt (fun y => Real.sqrt (p y))
          (Bsmul (halfId (Real.sqrt (p x))⁻¹) (fderivWithin ℝ p U x)) U x :=
        ((HasDerivAt.sqrt (hasDerivAt_id (p x)) hp_ne).comp_hasFDerivWithinAt x hpx).congr_fderiv
          (ContinuousLinearMap.ext fun v => by
            dsimp only [Bsmul, halfId]
            simp only [ContinuousLinearMap.id_apply, ContinuousLinearMap.lsmul_apply,
              smul_eq_mul, smul_apply, one_div, id_eq, mul_inv, mul_assoc])
      exact (hComp.fderivWithin (Jp.isOpen.uniqueDiffOn x hx)).symm
    exact (littleTop_iff_derivative J).mpr (littleTop_congr J' J.derivative hEqDeriv hLJ')

/-- `Real.arcsin` has `ClosedPatchJets` of any order `m` on `ball (0 : ℝ) (1 / 2)`,
with both a `HolderBudget` and `LittleTop`. -/
theorem exists_arcsin_closedPatchJets (m : ℕ) {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) :
    ∃ B : ℝ, 0 ≤ B ∧ ∃ J : ClosedPatchJets (ball (0 : ℝ) (1 / 2)) Real.arcsin m,
      HolderBudget J β B ∧ LittleTop J β := by
  let U : Set ℝ := ball (0 : ℝ) (1 / 2)
  let S : Set ℝ := ({-1, 1} : Set ℝ)ᶜ
  have hS_open : IsOpen S := (Finite.isClosed (by simp : ({-1, 1} : Set ℝ).Finite)).isOpen_compl
  have hClosU : closure U = closedBall (0 : ℝ) (1 / 2) :=
    closure_ball (0 : ℝ) (by norm_num)
  have hClosSub : closure U ⊆ S := by
    intro x hx
    rw [hClosU, mem_closedBall, dist_zero_right, Real.norm_eq_abs] at hx
    simp only [S, mem_compl_iff, mem_insert_iff, mem_singleton_iff, not_or]
    exact ⟨fun h => by linarith [abs_of_neg (by linarith : x < 0)],
      fun h => by linarith [abs_of_nonneg (by linarith : 0 ≤ x)]⟩
  have hSmooth : ContDiffOn ℝ ((m + 1 : ℕ) : ℕ∞ω) Real.arcsin S := Real.contDiffOn_arcsin
  let J_up : ClosedPatchJets U Real.arcsin (m + 1) :=
    { isOpen := isOpen_ball
      contDiffOn := (hSmooth.of_le (by exact_mod_cast le_rfl)).mono (subset_closure.trans hClosSub)
      jet := fun j x => iteratedFDerivWithin ℝ j Real.arcsin S x
      agree := fun j hj x hx =>
        (iteratedFDerivWithin_subset (subset_closure.trans hClosSub)
          isOpen_ball.uniqueDiffOn hS_open.uniqueDiffOn
          (hSmooth.of_le (by exact_mod_cast hj)) hx).symm
      continuous := fun j hj =>
        (hSmooth.continuousOn_iteratedFDerivWithin (by exact_mod_cast hj)
          hS_open.uniqueDiffOn).mono hClosSub }
  have hCompact : IsCompact (closure U) := by rw [hClosU]; exact isCompact_closedBall 0 (1 / 2)
  have hNE : (closure U).Nonempty := ⟨0, subset_closure (mem_ball_self (by norm_num))⟩
  have hMax (j : ℕ) (hj : j ≤ m + 1) :
      ∃ M : ℝ, 0 ≤ M ∧ ∀ x ∈ closure U, ‖J_up.jet j x‖ ≤ M := by
    obtain ⟨x₀, hx₀, hmax⟩ := hCompact.exists_isMaxOn hNE (J_up.continuous j hj).norm
    exact ⟨‖J_up.jet j x₀‖, norm_nonneg _, fun x hx => hmax hx⟩
  choose M hM_nn hM_le using fun j : Fin (m + 2) => hMax j.1 (Nat.lt_succ_iff.mp j.2)
  let Mf : ℕ → ℝ := fun j => if hj : j ≤ m + 1 then M ⟨j, Nat.lt_succ_of_le hj⟩ else 0
  have hMf_nn : ∀ j ≤ m + 1, 0 ≤ Mf j := fun j hj => by simp [Mf, hj, hM_nn]
  have hMf_le : ∀ j ≤ m + 1, ∀ x ∈ closure U, ‖J_up.jet j x‖ ≤ Mf j := fun j hj x hx => by
    simp only [Mf, hj, ↓reduceDIte]
    exact hM_le ⟨j, Nat.lt_succ_of_le hj⟩ x hx
  let Bup := (∑ j ∈ Finset.range (m + 2), Mf j) + 2 * Mf m + Mf (m + 1)
  have hLip : ∀ x ∈ closure U, ∀ y ∈ closure U,
      ‖J_up.jet m x - J_up.jet m y‖ ≤ Mf (m + 1) * dist x y := by
    intro x hx y hy
    have hOnU : ∀ a ∈ U, ∀ b ∈ U, ‖J_up.jet m a - J_up.jet m b‖ ≤ Mf (m + 1) * dist a b := by
      intro a ha b hb
      have hBound : ∀ z ∈ U, ‖fderivWithin ℝ (J_up.jet m) U z‖ ≤ Mf (m + 1) := by
        intro z hz
        have hFd := (hasFDerivWithinAt_jet J_up (Nat.le_refl (m + 1)) hz).fderivWithin
          (J_up.isOpen.uniqueDiffOn z hz)
        rw [hFd, LinearIsometryEquiv.norm_map]
        exact hMf_le (m + 1) le_rfl z (subset_closure hz)
      have hDiffOn : DifferentiableOn ℝ (J_up.jet m) U := fun z hz =>
        (hasFDerivWithinAt_jet J_up (Nat.le_refl (m + 1)) hz).differentiableWithinAt
      simpa only [dist_eq_norm] using
        (convex_ball (0 : ℝ) (1 / 2)).norm_image_sub_le_of_norm_fderivWithin_le hDiffOn hBound hb ha
    obtain ⟨ax, hax_mem, hax_tend⟩ := mem_closure_iff_seq_limit.mp hx
    obtain ⟨by_, hby_mem, hby_tend⟩ := mem_closure_iff_seq_limit.mp hy
    have hContX : Tendsto (fun n => J_up.jet m (ax n)) atTop (𝓝 (J_up.jet m x)) :=
      ((J_up.continuous m (Nat.le_succ m)).continuousWithinAt hx).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hax_tend
          (Eventually.of_forall fun n => subset_closure (hax_mem n)))
    have hContY : Tendsto (fun n => J_up.jet m (by_ n)) atTop (𝓝 (J_up.jet m y)) :=
      ((J_up.continuous m (Nat.le_succ m)).continuousWithinAt hy).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hby_tend
          (Eventually.of_forall fun n => subset_closure (hby_mem n)))
    exact le_of_tendsto_of_tendsto (hContX.sub hContY).norm
      (tendsto_const_nhds.mul (hax_tend.dist hby_tend))
      (Eventually.of_forall fun n => hOnU (ax n) (hax_mem n) (by_ n) (hby_mem n))
  let J := closedPatchJetsOfLe J_up (Nat.le_succ m)
  let H : ℝ := 2 * Mf m + Mf (m + 1)
  have hH_nn : 0 ≤ H := add_nonneg (mul_nonneg (by norm_num) (hMf_nn m (Nat.le_succ m)))
    (hMf_nn (m + 1) le_rfl)
  have hBoundJ : J.HolderBound β Mf H := by
    refine ⟨fun j hj => hMf_nn j (hj.trans (Nat.le_succ m)), hH_nn,
      fun j hj => hMf_le j (hj.trans (Nat.le_succ m)), fun x hx y hy hxy => ?_⟩
    change ‖J_up.jet m x - J_up.jet m y‖ ≤ H * dist x y ^ β
    rcases eq_or_ne x y with rfl | hne
    · exact absurd rfl hxy
    · have hDistPos : 0 < dist x y := dist_pos.mpr hne
      by_cases hd : dist x y ≤ 1
      · have hPow : dist x y ≤ dist x y ^ β := by
          simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hDistPos hd hβ₁.le
        calc
          ‖J_up.jet m x - J_up.jet m y‖ ≤ Mf (m + 1) * dist x y := hLip x hx y hy
          _ ≤ Mf (m + 1) * dist x y ^ β := mul_le_mul_of_nonneg_left hPow (hMf_nn (m + 1) le_rfl)
          _ ≤ H * dist x y ^ β :=
              mul_le_mul_of_nonneg_right (by linarith [hMf_nn m (Nat.le_succ m)])
                (Real.rpow_nonneg dist_nonneg _)
      · have hPow : 1 ≤ dist x y ^ β := Real.one_le_rpow (not_le.mp hd).le hβ₀
        have hSup : ‖J_up.jet m x - J_up.jet m y‖ ≤ 2 * Mf m :=
          (norm_sub_le _ _).trans (by linarith [hMf_le m (Nat.le_succ m) x hx, hMf_le m (Nat.le_succ m) y hy])
        have hMfm0 : 0 ≤ Mf m := hMf_nn m (Nat.le_succ m)
        calc
          ‖J_up.jet m x - J_up.jet m y‖ ≤ 2 * Mf m := hSup
          _ ≤ (2 * Mf m) * dist x y ^ β := le_mul_of_one_le_right (by positivity) hPow
          _ ≤ H * dist x y ^ β :=
              mul_le_mul_of_nonneg_right (by linarith [hMf_nn (m + 1) le_rfl])
                (Real.rpow_nonneg dist_nonneg _)
  have hBudgetJ : HolderBudget J β ((∑ j ∈ Finset.range (m + 1), Mf j) + H) :=
    ⟨Mf, H, hBoundJ, le_rfl⟩
  have hLittleJ : LittleTop J β := by
    have hExp : 0 < 1 - β := sub_pos.mpr hβ₁
    intro ε hε
    let δ : ℝ := (ε / (Mf (m + 1) + 1)) ^ (1 - β)⁻¹
    refine ⟨δ, Real.rpow_pos_of_pos (div_pos hε (by linarith [hMf_nn (m + 1) le_rfl])) _,
      fun x hx y hy hxy => ?_⟩
    change ‖J_up.jet m x - J_up.jet m y‖ ≤ ε * dist x y ^ β
    rcases eq_or_ne x y with rfl | hne
    · rw [sub_self, norm_zero]
      exact mul_nonneg hε.le (Real.rpow_nonneg dist_nonneg _)
    · have hDistPos : 0 < dist x y := dist_pos.mpr hne
      have hPowLe : dist x y ^ (1 - β) ≤ δ ^ (1 - β) :=
        Real.rpow_le_rpow dist_nonneg hxy.le hExp.le
      have hDeltaPow : δ ^ (1 - β) = ε / (Mf (m + 1) + 1) := by
        dsimp [δ]
        rw [← Real.rpow_mul (div_pos hε (by linarith [hMf_nn (m + 1) le_rfl])).le,
          inv_mul_cancel₀ hExp.ne', Real.rpow_one]
      have hSplit : dist x y = dist x y ^ (1 - β) * dist x y ^ β := by
        rw [← Real.rpow_add hDistPos, sub_add_cancel, Real.rpow_one]
      have hCoeff : Mf (m + 1) * dist x y ^ (1 - β) ≤ ε := by
        calc
          Mf (m + 1) * dist x y ^ (1 - β)
              ≤ Mf (m + 1) * (ε / (Mf (m + 1) + 1)) :=
                mul_le_mul_of_nonneg_left (hPowLe.trans_eq hDeltaPow) (hMf_nn (m + 1) le_rfl)
          _ = (Mf (m + 1) / (Mf (m + 1) + 1)) * ε := by ring
          _ ≤ 1 * ε := mul_le_mul_of_nonneg_right
                ((div_le_one (by linarith [hMf_nn (m + 1) le_rfl])).mpr (by linarith)) hε.le
          _ = ε := one_mul ε
      calc
        ‖J_up.jet m x - J_up.jet m y‖ ≤ Mf (m + 1) * dist x y := hLip x hx y hy
        _ = (Mf (m + 1) * dist x y ^ (1 - β)) * dist x y ^ β := by
            conv_lhs => rw [hSplit]
            ring
        _ ≤ ε * dist x y ^ β := mul_le_mul_of_nonneg_right hCoeff (Real.rpow_nonneg dist_nonneg _)
  exact ⟨(∑ j ∈ Finset.range (m + 1), Mf j) + H,
    add_nonneg (Finset.sum_nonneg fun j hj => hMf_nn j
      (Nat.le_trans (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)) (Nat.le_succ m))) hH_nn,
    J, hBudgetJ, hLittleJ⟩

end LittleTopAlgebra

/-! ## Periodic-to-local transport of weak solutions, data, and `L²` norms -/

section TubePeriodicTransport

private theorem eqOn_open_of_ae_eq {U : Set Cartesian} (hU : IsOpen U)
    {F : Type*} [NormedAddCommGroup F] {f g : Cartesian → F}
    (hf : ContinuousOn f U) (hg : ContinuousOn g U)
    (hae : f =ᵐ[volume.restrict U] g) : EqOn f g U := by
  intro x hx
  by_contra hne
  have hDiff : ContinuousWithinAt (fun y => ‖f y - g y‖) U x :=
    ((hf.sub hg).norm).continuousWithinAt hx
  have hOpen : {y | 0 < ‖f y - g y‖} ∩ U ∈ 𝓝 x := by
    have hPos : 0 < ‖f x - g x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
    have hMem := (hDiff.eventually (isOpen_Ioi.mem_nhds hPos))
    rw [nhdsWithin_eq_nhds.mpr (hU.mem_nhds hx)] at hMem
    exact inter_mem hMem (hU.mem_nhds hx)
  obtain ⟨r, hr, hBall⟩ := Metric.mem_nhds_iff.mp hOpen
  have hPosVol : 0 < volume (ball x r) := Metric.measure_ball_pos volume x hr
  have hZeroVol : volume (ball x r) = 0 := by
    have hSub : ball x r ⊆ U ∩ {y | f y ≠ g y} := fun y hy =>
      ⟨(hBall hy).2, fun hEq => by
        have hp := (hBall hy).1
        simp only [mem_ofPred_eq, hEq, sub_self, norm_zero, lt_self_iff_false] at hp⟩
    have hNull : volume.restrict U {y | f y ≠ g y} = 0 := ae_iff.mp hae
    rw [Measure.restrict_apply₀' hU.measurableSet.nullMeasurableSet, inter_comm] at hNull
    exact measure_mono_null hSub hNull
  exact hPosVol.ne' hZeroVol

theorem closure_liftedTube {L : ℝ} {h : AddCircle L → ℝ} (hh : Continuous h)
    (hpos : ∀ z, 0 < h z) :
    closure (liftedTube h) = {x : Cartesian | ‖(periodicProjection L x).1‖ ≤ liftCircle L h (x 2)} := by
  have hClosed : IsClosed {x : Cartesian | ‖(periodicProjection L x).1‖ ≤ liftCircle L h (x 2)} := by
    have hCont1 : Continuous (fun x : Cartesian => ‖(periodicProjection L x).1‖) :=
      (continuous_fst.comp (continuous_periodicProjection L)).norm
    have hCont2 : Continuous (fun x : Cartesian => liftCircle L h (x 2)) :=
      (hh.comp (AddCircle.continuous_mk' L)).comp (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 2)
    exact isClosed_le hCont1 hCont2
  apply Subset.antisymm
  · exact closure_minimal (fun x (hx : ‖(periodicProjection L x).1‖ < liftCircle L h (x 2)) => hx.le) hClosed
  · intro x hx
    rw [mem_ofPred_eq] at hx
    rcases lt_or_eq_of_le hx with hlt | heq
    · exact subset_closure hlt
    · rw [mem_closure_iff_seq_limit]
      refine ⟨fun n : ℕ => WithLp.toLp 2
          ![(1 - ((n : ℝ) + 2)⁻¹) * x 0, (1 - ((n : ℝ) + 2)⁻¹) * x 1, x 2], ?_, ?_⟩
      · intro n
        have hn1 : (0 : ℝ) ≤ 1 - ((n : ℝ) + 2)⁻¹ := by
          have : ((n : ℝ) + 2)⁻¹ ≤ 1 := by
            rw [inv_le_one₀ (by positivity)]
            linarith
          linarith
        have hn2 : 1 - ((n : ℝ) + 2)⁻¹ < 1 := by
          have : (0 : ℝ) < ((n : ℝ) + 2)⁻¹ := by positivity
          linarith
        change ‖WithLp.toLp 2 ![(1 - ((n : ℝ) + 2)⁻¹) * x 0, (1 - ((n : ℝ) + 2)⁻¹) * x 1]‖ <
            liftCircle L h (x 2)
        have hEqScal : WithLp.toLp 2 ![(1 - ((n : ℝ) + 2)⁻¹) * x 0, (1 - ((n : ℝ) + 2)⁻¹) * x 1] =
            (1 - ((n : ℝ) + 2)⁻¹) • (periodicProjection L x).1 := by
          ext i
          fin_cases i <;> rfl
        rw [hEqScal, norm_smul, Real.norm_of_nonneg hn1, heq]
        have hPosZ : 0 < liftCircle L h (x 2) := hpos _
        nlinarith
      · have hInv : Tendsto (fun n : ℕ => ((n : ℝ) + 2)⁻¹) atTop (𝓝 0) :=
          tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        have hEqVec (n : ℕ) : WithLp.toLp 2
            ![(1 - ((n : ℝ) + 2)⁻¹) * x 0, (1 - ((n : ℝ) + 2)⁻¹) * x 1, x 2] =
            x - ((n : ℝ) + 2)⁻¹ • WithLp.toLp 2 ![x 0, x 1, 0] := by
          ext i
          fin_cases i
          · simp [sub_mul]
          · simp [sub_mul]
          · change x 2 = x 2 - ((n : ℝ) + 2)⁻¹ * 0; ring
        simp_rw [hEqVec]
        simpa only [zero_smul, sub_zero] using
          (tendsto_const_nhds : Tendsto (fun _ : ℕ => x) atTop (𝓝 x)).sub
            (hInv.smul tendsto_const_nhds)

private theorem isBounded_fundamentalTube {L : ℝ} (hL : 0 < L) {h : AddCircle L → ℝ}
    (hh : Continuous h) : Bornology.IsBounded (fundamentalTube h) := by
  have hCmp : IsCompact (univ : Set (AddCircle L)) := by
    have : Fact (0 < L) := ⟨hL⟩
    exact isCompact_univ
  obtain ⟨C, hC⟩ := hCmp.bddAbove_image (hh.norm.continuousOn)
  have hC0 : 0 ≤ C := by
    exact (norm_nonneg _).trans (hC (mem_image_of_mem _ (mem_univ 0)))
  rw [Metric.isBounded_iff_subset_closedBall (0 : Cartesian)]
  refine ⟨C + L, fun x hx => ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  have hx1 : ‖(periodicProjection L x).1‖ ≤ C := by
    have hlt : ‖(periodicProjection L x).1‖ < liftCircle L h (x 2) := hx.1
    exact hlt.le.trans ((le_abs_self _).trans (hC (mem_image_of_mem _ (mem_univ _))))
  have hx2 : 0 ≤ x 2 ∧ x 2 ≤ L := ⟨hx.2.1, hx.2.2.le⟩
  have hxySq : ‖(periodicProjection L x).1‖ ^ 2 ≤ C ^ 2 :=
    (sq_le_sq₀ (norm_nonneg _) hC0).mpr hx1
  have hzSq : (x 2) ^ 2 ≤ L ^ 2 := (sq_le_sq₀ hx2.1 hL.le).mpr hx2.2
  have hSq : ‖x‖ ^ 2 = ‖(periodicProjection L x).1‖ ^ 2 + (x 2) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
    simp [Fin.sum_univ_three, Fin.sum_univ_two, periodicProjection]
  rw [← sq_le_sq₀ (norm_nonneg x) (add_nonneg hC0 hL.le), hSq]
  nlinarith [mul_nonneg hC0 hL.le]

private theorem measure_fundamentalTube_lt_top {L : ℝ} (hL : 0 < L) {h : AddCircle L → ℝ}
    (hh : Continuous h) : volume (fundamentalTube h) < ⊤ :=
  (isBounded_fundamentalTube hL hh).measure_lt_top

private noncomputable def adjointCLM : Tensor →L[ℝ] Tensor :=
  LinearMap.mkContinuous
    { toFun := ContinuousLinearMap.adjoint
      map_add' := fun A B => by
        apply ContinuousLinearMap.ext
        intro x
        apply ext_inner_left ℝ
        intro y
        rw [ContinuousLinearMap.adjoint_inner_right, add_apply, add_apply,
          inner_add_left, inner_add_right,
          ContinuousLinearMap.adjoint_inner_right, ContinuousLinearMap.adjoint_inner_right]
      map_smul' := fun c A => by
        apply ContinuousLinearMap.ext
        intro x
        apply ext_inner_left ℝ
        intro y
        rw [RingHom.id_apply, ContinuousLinearMap.adjoint_inner_right, smul_apply, smul_apply,
          real_inner_smul_left, real_inner_smul_right,
          ContinuousLinearMap.adjoint_inner_right] }
    1 fun A => by
      rw [one_mul]
      refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg A) fun y => ?_
      change ‖(ContinuousLinearMap.adjoint A) y‖ ≤ ‖A‖ * ‖y‖
      by_cases hy0 : (ContinuousLinearMap.adjoint A) y = 0
      · simp [hy0, mul_nonneg (norm_nonneg A) (norm_nonneg y)]
      · have hPos : 0 < ‖(ContinuousLinearMap.adjoint A) y‖ := norm_pos_iff.mpr hy0
        have hSq : ‖(ContinuousLinearMap.adjoint A) y‖ ^ 2 ≤
            (‖A‖ * ‖y‖) * ‖(ContinuousLinearMap.adjoint A) y‖ := by
          calc
            ‖(ContinuousLinearMap.adjoint A) y‖ ^ 2
                = ⟪(ContinuousLinearMap.adjoint A) y, (ContinuousLinearMap.adjoint A) y⟫_ℝ :=
                  (real_inner_self_eq_norm_sq _).symm
            _ = ⟪A ((ContinuousLinearMap.adjoint A) y), y⟫_ℝ :=
                  ContinuousLinearMap.adjoint_inner_right A _ y
            _ ≤ ‖A ((ContinuousLinearMap.adjoint A) y)‖ * ‖y‖ := real_inner_le_norm _ _
            _ ≤ (‖A‖ * ‖(ContinuousLinearMap.adjoint A) y‖) * ‖y‖ :=
                  mul_le_mul_of_nonneg_right (A.le_opNorm _) (norm_nonneg y)
            _ = (‖A‖ * ‖y‖) * ‖(ContinuousLinearMap.adjoint A) y‖ := by ring
        exact le_of_mul_le_mul_right (by simpa only [sq] using hSq) hPos

private noncomputable def strainCLM : Tensor →L[ℝ] Tensor :=
  (1 / 2 : ℝ) • (ContinuousLinearMap.id ℝ Tensor + adjointCLM)

private theorem strainCLM_apply (A : Tensor) : strainCLM A = strain A := rfl

private theorem memLp_two_of_memLp_top_fundamental {L : ℝ} (hL : 0 < L) {h : AddCircle L → ℝ}
    (hh : Continuous h) {F : Type*} [NormedAddCommGroup F] {g : Cartesian → F}
    (hg : MemLp g ⊤ (volume.restrict (fundamentalTube h))) :
    MemLp g 2 (volume.restrict (fundamentalTube h)) := by
  have : IsFiniteMeasure (volume.restrict (fundamentalTube h)) :=
    ⟨by simpa only [Measure.restrict_apply_univ] using measure_fundamentalTube_lt_top hL hh⟩
  exact hg.mono_exponent le_top

private theorem memLp_integrable_inner {μ : Measure Cartesian}
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {u v : Cartesian → F} (hu : MemLp u 2 μ) (hv : MemLp v 2 μ) :
    Integrable (fun x => ⟪u x, v x⟫_ℝ) μ := by
  refine (MeasureTheory.L2.integrable_inner (hu.toLp u) (hv.toLp v)).congr ?_
  filter_upwards [hu.coeFn_toLp, hv.coeFn_toLp] with x hxu hxv
  rw [hxu, hxv]

private theorem integrable_frobeniusPairing_stress {μ : Measure Cartesian} {η : ℝ}
    {p : Cartesian → ℝ} {G Φ B : Cartesian → Tensor}
    (hp : MemLp p 2 μ) (hG : MemLp G 2 μ) (hΦ : MemLp Φ 2 μ) (hB : MemLp B 2 μ) :
    Integrable (fun x => frobeniusPairing (stress η (p x) (G x) + Φ x) (B x)) μ := by
  unfold frobeniusPairing
  refine integrable_finsetSum Finset.univ fun j _ => ?_
  let e : Cartesian := EuclideanSpace.single j (1 : ℝ)
  let ev : Tensor →L[ℝ] Cartesian := ContinuousLinearMap.apply ℝ Cartesian e
  let pv : ℝ →L[ℝ] Cartesian := ContinuousLinearMap.toSpanSingleton ℝ e
  have hP1 : MemLp (fun x => pv (-p x)) 2 μ := pv.comp_memLp' hp.neg
  have hG1 : MemLp (fun x => (ev.comp ((2 * η) • strainCLM)) (G x)) 2 μ :=
    (ev.comp ((2 * η) • strainCLM)).comp_memLp' hG
  have hΦ1 : MemLp (fun x => ev (Φ x)) 2 μ := ev.comp_memLp' hΦ
  have hS1 : MemLp (fun x => (stress η (p x) (G x) + Φ x) e) 2 μ := by
    have hEq : ((fun x => pv (-p x)) + (fun x => (ev.comp ((2 * η) • strainCLM)) (G x))) +
        (fun x => ev (Φ x)) = fun x => (stress η (p x) (G x) + Φ x) e := by
      funext x
      simp [stress, pv, ev, strainCLM_apply]
    rw [← hEq]
    exact (hP1.add hG1).add hΦ1
  exact memLp_integrable_inner hS1 (ev.comp_memLp' hB)

/-- Shift and periodize a smooth test function supported in `ball c R` when `2 * R ≤ L / 2`. -/
def periodizeBallTest {L : ℝ} [Fact (0 < L)] (c : Cartesian) (ψ : Cartesian → Cartesian) :
    PeriodicSpace L → Cartesian :=
  let a₀ : ℝ := c 2 - L / 2
  let u : Cartesian → Cartesian := fun y => ψ (axialShift a₀ y)
  fun q => periodize (L := L) u (q.1, q.2 - (a₀ : AddCircle L))

private theorem ball_subset_axialIoo {L : ℝ} {c : Cartesian} {R : ℝ} (hR : 2 * R ≤ L / 2)
    {x : Cartesian} (hx : x ∈ ball c R) :
    x 2 ∈ Ioo (c 2 - L / 2) (c 2 - L / 2 + L) := by
  have h2 : |x 2 - c 2| ≤ ‖x - c‖ := by
    simpa only [Real.norm_eq_abs, PiLp.sub_apply] using PiLp.norm_apply_le (x - c) 2
  have hxc : ‖x - c‖ < R := by simpa only [mem_ball, dist_eq_norm] using hx
  have hAbs : |x 2 - c 2| < L / 2 := h2.trans_lt (by linarith [norm_nonneg (x - c)])
  rw [abs_lt] at hAbs
  exact ⟨by linarith, by linarith⟩

theorem liftField_periodizeBallTest {L : ℝ} [Fact (0 < L)] (c : Cartesian)
    (ψ : Cartesian → Cartesian) (x : Cartesian) :
    liftField L (periodizeBallTest c ψ) x =
      liftField L (periodize (fun y => ψ (axialShift (c 2 - L / 2) y)))
        (axialShift (-(c 2 - L / 2)) x) := by
  have hProj : periodicProjection L (axialShift (-(c 2 - L / 2)) x) =
      ((periodicProjection L x).1, (periodicProjection L x).2 - ((c 2 - L / 2 : ℝ) : AddCircle L)) := by
    apply Prod.ext
    · ext i
      fin_cases i <;> simp [periodicProjection, axialShift_apply]
    · simp only [periodicProjection, axialShift_apply, ↓reduceIte, AddCircle.coe_add,
        AddCircle.coe_neg, sub_eq_add_neg]
  change periodizeBallTest c ψ (periodicProjection L x) =
    periodize (fun y => ψ (axialShift (c 2 - L / 2) y))
      (periodicProjection L (axialShift (-(c 2 - L / 2)) x))
  rw [hProj]
  rfl

theorem contDiff_liftField_periodizeBallTest {L : ℝ} [Fact (0 < L)] {c : Cartesian} {R : ℝ}
    (hR : 2 * R ≤ L / 2) {ψ : Cartesian → Cartesian} (hψ : ContDiff ℝ ∞ ψ)
    (hψc : HasCompactSupport ψ) (hψs : tsupport ψ ⊆ ball c R) :
    ContDiff ℝ ∞ (liftField L (periodizeBallTest c ψ)) := by
  let a₀ : ℝ := c 2 - L / 2
  let u : Cartesian → Cartesian := fun y => ψ (axialShift a₀ y)
  have hu : ContDiff ℝ ∞ u := hψ.comp (contDiff_id.add contDiff_const)
  have huc : HasCompactSupport u := hψc.comp_homeomorph (Homeomorph.addRight (EuclideanSpace.single 2 a₀))
  have hus : tsupport u ⊆ {y : Cartesian | y 2 ∈ Ioo 0 L} := by
    intro y hy
    have hy' : axialShift a₀ y ∈ tsupport ψ := by
      have hHomeo := (Homeomorph.addRight (EuclideanSpace.single 2 a₀)).preimage_closure (support ψ)
      have hSup : support u = Homeomorph.addRight (EuclideanSpace.single 2 a₀) ⁻¹' support ψ := by
        ext z; simp [u, axialShift]
      rw [tsupport, hSup, ← hHomeo] at hy
      exact hy
    have hI := ball_subset_axialIoo hR (hψs hy')
    change y 2 + a₀ ∈ Ioo a₀ (a₀ + L) at hI
    change y 2 ∈ Ioo 0 L
    exact ⟨by linarith [hI.1], by linarith [hI.2]⟩
  have hPer := contDiff_liftField_periodize_of_hasCompactSupport hu huc hus
  have hShift : ContDiff ℝ ∞ (fun x : Cartesian => axialShift (-a₀) x) := contDiff_id.add contDiff_const
  have hEqFun : liftField L (periodizeBallTest c ψ) =
      (liftField L (periodize u)) ∘ (fun x : Cartesian => axialShift (-a₀) x) :=
    funext (liftField_periodizeBallTest c ψ)
  rw [hEqFun]
  exact hPer.comp hShift

theorem liftField_periodizeBallTest_eqOn {L : ℝ} [Fact (0 < L)] {c : Cartesian}
    (ψ : Cartesian → Cartesian) :
    EqOn (liftField L (periodizeBallTest c ψ)) ψ {x : Cartesian | x 2 ∈ Ico (c 2 - L / 2) (c 2 - L / 2 + L)} := by
  intro x hx
  rw [liftField_periodizeBallTest]
  have hCell : axialShift (-(c 2 - L / 2)) x 2 ∈ Ico 0 L := by
    simp only [axialShift_apply, ↓reduceIte]
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  rw [liftField_periodize_of_mem _ hCell]
  change ψ (axialShift (c 2 - L / 2) (axialShift (-(c 2 - L / 2)) x)) = ψ x
  congr 1
  ext i
  by_cases hi : i = 2
  · subst hi; simp only [axialShift_apply, ↓reduceIte]; ring
  · simp [axialShift_apply, hi]

theorem fderiv_liftField_periodizeBallTest_eqOn {L : ℝ} [Fact (0 < L)] {c : Cartesian} {R : ℝ}
    (hR : 2 * R ≤ L / 2) {ψ : Cartesian → Cartesian} (hψ : ContDiff ℝ ∞ ψ)
    (hψc : HasCompactSupport ψ) (hψs : tsupport ψ ⊆ ball c R) :
    EqOn (fderiv ℝ (liftField L (periodizeBallTest c ψ))) (fderiv ℝ ψ)
      {x : Cartesian | x 2 ∈ Ico (c 2 - L / 2) (c 2 - L / 2 + L)} := by
  let a₀ : ℝ := c 2 - L / 2
  let u : Cartesian → Cartesian := fun y => ψ (axialShift a₀ y)
  have hu1 : ContDiff ℝ 1 u := (hψ.of_le (by simp)).comp (contDiff_id.add contDiff_const)
  have huc : HasCompactSupport u := hψc.comp_homeomorph (Homeomorph.addRight (EuclideanSpace.single 2 a₀))
  have hus : tsupport u ⊆ {y : Cartesian | y 2 ∈ Ioo 0 L} := by
    intro y hy
    have hHomeo := (Homeomorph.addRight (EuclideanSpace.single 2 a₀)).preimage_closure (support ψ)
    have hSup : support u = Homeomorph.addRight (EuclideanSpace.single 2 a₀) ⁻¹' support ψ := by
      ext z; simp [u, axialShift]
    rw [tsupport, hSup, ← hHomeo] at hy
    have hI := ball_subset_axialIoo hR (hψs hy)
    change y 2 + a₀ ∈ Ioo a₀ (a₀ + L) at hI
    exact ⟨by linarith [hI.1], by linarith [hI.2]⟩
  have hFd : fderiv ℝ (liftField L (periodize u)) = liftField L (periodize (fderiv ℝ u)) :=
    fderiv_liftField_periodize hu1 huc hus
  intro x hx
  have hShift : HasFDerivAt (axialShift (-a₀)) (ContinuousLinearMap.id ℝ Cartesian) x :=
    (hasFDerivAt_id x).add_const (EuclideanSpace.single 2 (-a₀))
  have hDiff : DifferentiableAt ℝ (liftField L (periodize u)) (axialShift (-a₀) x) :=
    ((contDiff_liftField_periodize_of_hasCompactSupport hu1 huc hus).differentiable one_ne_zero _)
  have hComp : HasFDerivAt (fun z => liftField L (periodize u) (axialShift (-a₀) z))
      ((fderiv ℝ (liftField L (periodize u)) (axialShift (-a₀) x)).comp
        (ContinuousLinearMap.id ℝ Cartesian)) x := hDiff.hasFDerivAt.comp x hShift
  have hEqFun : liftField L (periodizeBallTest c ψ) =
      fun z => liftField L (periodize u) (axialShift (-a₀) z) :=
    funext (liftField_periodizeBallTest c ψ)
  rw [hEqFun, hComp.fderiv, ContinuousLinearMap.comp_id, hFd]
  have hCell : axialShift (-a₀) x 2 ∈ Ico 0 L := by
    simp only [axialShift_apply, ↓reduceIte]
    dsimp only [a₀]
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  rw [liftField_periodize_of_mem _ hCell]
  have hShiftPos : HasFDerivAt (axialShift a₀) (ContinuousLinearMap.id ℝ Cartesian) (axialShift (-a₀) x) :=
    (hasFDerivAt_id _).add_const (EuclideanSpace.single 2 a₀)
  have hBack : axialShift a₀ (axialShift (-a₀) x) = x := by
    ext i
    by_cases hi : i = 2
    · subst hi; simp only [axialShift_apply, ↓reduceIte]; ring
    · simp [axialShift_apply, hi]
  have hDiffPsi : DifferentiableAt ℝ ψ (axialShift a₀ (axialShift (-a₀) x)) := by
    rw [hBack]
    exact (hψ.differentiable (by simp)) x
  have hCompU : HasFDerivAt (ψ ∘ axialShift a₀)
      (fderiv ℝ ψ (axialShift a₀ (axialShift (-a₀) x))) (axialShift (-a₀) x) := by
    rw [← ContinuousLinearMap.comp_id (fderiv ℝ ψ (axialShift a₀ (axialShift (-a₀) x)))]
    exact hDiffPsi.hasFDerivAt.comp (axialShift (-a₀) x) hShiftPos
  rw [hBack] at hCompU
  exact hCompU.fderiv

theorem integral_fundamentalTube_eq_Ico_of_integrableOn {L : ℝ} (hL : 0 < L)
    {h : AddCircle L → ℝ} (hh : Continuous h) {F : Cartesian → ℝ}
    (hPer : ∀ m : ℤ, ∀ x, F (axialShift (m • L) x) = F x) (a₀ : ℝ)
    (hInt : IntegrableOn F (fundamentalTube h)) :
    (∫ x in fundamentalTube h, F x) =
      ∫ x in liftedTube h ∩ {x : Cartesian | x 2 ∈ Ico a₀ (a₀ + L)}, F x := by
  let k : ℤ := toIcoDiv hL 0 a₀
  let r₀ : ℝ := toIcoMod hL 0 a₀
  have hr₀ : r₀ ∈ Ico 0 L := by simpa only [zero_add] using toIcoMod_mem_Ico hL 0 a₀
  have ha₀ : r₀ + k • L = a₀ := toIcoMod_add_toIcoDiv_zsmul hL 0 a₀
  let S₁ : Set Cartesian := liftedTube h ∩ {x : Cartesian | x 2 ∈ Ico a₀ ((k + 1) • L)}
  let S₂ : Set Cartesian := liftedTube h ∩ {x : Cartesian | x 2 ∈ Ico ((k + 1) • L) (a₀ + L)}
  let T₁ : Set Cartesian := liftedTube h ∩ {x : Cartesian | x 2 ∈ Ico r₀ L}
  let T₂ : Set Cartesian := liftedTube h ∩ {x : Cartesian | x 2 ∈ Ico 0 r₀}
  have hTubeOpen : IsOpen (liftedTube h) := isOpen_liftedTube hh
  have hS₁m : MeasurableSet S₁ := hTubeOpen.measurableSet.inter (measurableSet_Ico.preimage (PiLp.continuous_apply 2 _ 2).measurable)
  have hS₂m : MeasurableSet S₂ := hTubeOpen.measurableSet.inter (measurableSet_Ico.preimage (PiLp.continuous_apply 2 _ 2).measurable)
  have hT₁m : MeasurableSet T₁ := hTubeOpen.measurableSet.inter (measurableSet_Ico.preimage (PiLp.continuous_apply 2 _ 2).measurable)
  have hT₂m : MeasurableSet T₂ := hTubeOpen.measurableSet.inter (measurableSet_Ico.preimage (PiLp.continuous_apply 2 _ 2).measurable)
  have hUnionS : liftedTube h ∩ {x : Cartesian | x 2 ∈ Ico a₀ (a₀ + L)} = S₁ ∪ S₂ := by
    ext x
    simp only [mem_inter_iff, mem_ofPred_eq, mem_Ico, mem_union, S₁, S₂]
    constructor
    · rintro ⟨hx, ha1, ha2⟩
      by_cases hmid : x 2 < (k + 1) • L
      · exact Or.inl ⟨hx, ha1, hmid⟩
      · exact Or.inr ⟨hx, le_of_not_gt hmid, ha2⟩
    · rintro (⟨hx, h1, h2⟩ | ⟨hx, h1, h2⟩)
      · have hkp : (k + 1) • L = L + k • L := by rw [add_zsmul, one_zsmul, add_comm]
        exact ⟨hx, h1, h2.trans_le (by linarith [hr₀.1, ha₀, hkp])⟩
      · exact ⟨hx, by linarith [hr₀.2, ha₀, show (k + 1) • L = L + k • L by rw [add_zsmul, one_zsmul, add_comm]], h2⟩
  have hDisjS : Disjoint S₁ S₂ := by
    rw [disjoint_left]
    rintro x ⟨_, _, h2⟩ ⟨_, h1, _⟩
    linarith
  have hUnionT : fundamentalTube h = T₂ ∪ T₁ := by
    ext x
    simp only [fundamentalTube, mem_inter_iff, mem_ofPred_eq, mem_Ico, mem_union, T₁, T₂]
    constructor
    · rintro ⟨hx, h0, hL2⟩
      by_cases hlt : x 2 < r₀
      · exact Or.inl ⟨hx, h0, hlt⟩
      · exact Or.inr ⟨hx, le_of_not_gt hlt, hL2⟩
    · rintro (⟨hx, h0, hlt⟩ | ⟨hx, hge, hL2⟩)
      · exact ⟨hx, h0, hlt.trans_le hr₀.2.le⟩
      · exact ⟨hx, hr₀.1.trans hge, hL2⟩
  have hDisjT : Disjoint T₂ T₁ := by
    rw [disjoint_left]
    rintro x ⟨_, _, h2⟩ ⟨_, h1, _⟩
    linarith
  have hImg1 : axialShift (k • L) '' T₁ = S₁ := by
    ext x
    simp only [mem_image, T₁, S₁, mem_inter_iff, mem_ofPred_eq, mem_Ico]
    constructor
    · rintro ⟨y, ⟨hy1, hy2, hy3⟩, rfl⟩
      refine ⟨(mem_liftedTube_axialShift h k y).mpr hy1, ?_, ?_⟩
      · change y 2 + k • L ≥ a₀; linarith [ha₀]
      · change y 2 + k • L < (k + 1) • L; rw [add_zsmul, one_zsmul]; linarith
    · rintro ⟨hx1, hx2, hx3⟩
      refine ⟨axialShift (-(k • L)) x, ⟨?_, ?_, ?_⟩, ?_⟩
      · rw [← neg_zsmul]; exact (mem_liftedTube_axialShift h (-k) x).mpr hx1
      · change x 2 + -(k • L) ≥ r₀; linarith [ha₀]
      · change x 2 + -(k • L) < L
        have : (k + 1) • L = L + k • L := by rw [add_zsmul, one_zsmul, add_comm]
        linarith
      · ext i; by_cases hi : i = 2 <;> simp [axialShift_apply, hi]
  have hImg2 : axialShift ((k + 1) • L) '' T₂ = S₂ := by
    ext x
    simp only [mem_image, T₂, S₂, mem_inter_iff, mem_ofPred_eq, mem_Ico]
    constructor
    · rintro ⟨y, ⟨hy1, hy2, hy3⟩, rfl⟩
      refine ⟨(mem_liftedTube_axialShift h (k + 1) y).mpr hy1, ?_, ?_⟩
      · change y 2 + (k + 1) • L ≥ (k + 1) • L; linarith
      · change y 2 + (k + 1) • L < a₀ + L
        have : (k + 1) • L = L + k • L := by rw [add_zsmul, one_zsmul, add_comm]
        linarith [ha₀]
    · rintro ⟨hx1, hx2, hx3⟩
      refine ⟨axialShift (-((k + 1) • L)) x, ⟨?_, ?_, ?_⟩, ?_⟩
      · rw [← neg_zsmul]; exact (mem_liftedTube_axialShift h (-(k + 1)) x).mpr hx1
      · change x 2 + -((k + 1) • L) ≥ 0; linarith
      · change x 2 + -((k + 1) • L) < r₀
        have : (k + 1) • L = L + k • L := by rw [add_zsmul, one_zsmul, add_comm]
        linarith [ha₀]
      · ext i; by_cases hi : i = 2 <;> simp [axialShift_apply, hi]
  have hEmb (a : ℝ) : MeasurableEmbedding (axialShift a) :=
    (Homeomorph.addRight (EuclideanSpace.single (2 : Fin 3) a)).measurableEmbedding
  have hMP1 : MeasurePreserving (axialShift (k • L)) (volume.restrict T₁) (volume.restrict S₁) := by
    rw [← hImg1]
    exact (measurePreserving_add_right volume (EuclideanSpace.single 2 (k • L))).restrict_image_emb
      (hEmb _) T₁
  have hMP2 : MeasurePreserving (axialShift ((k + 1) • L)) (volume.restrict T₂) (volume.restrict S₂) := by
    rw [← hImg2]
    exact (measurePreserving_add_right volume (EuclideanSpace.single 2 ((k + 1) • L))).restrict_image_emb
      (hEmb _) T₂
  have hIntT1 : IntegrableOn F T₁ := hInt.mono_set (fun x hx => ⟨hx.1, hr₀.1.trans hx.2.1, hx.2.2⟩)
  have hIntT2 : IntegrableOn F T₂ := hInt.mono_set (fun x hx => ⟨hx.1, hx.2.1, hx.2.2.trans_le hr₀.2.le⟩)
  have hEqF1 : F ∘ axialShift (k • L) = F := funext (hPer k)
  have hEqF2 : F ∘ axialShift ((k + 1) • L) = F := funext (hPer (k + 1))
  have hIntS1 : IntegrableOn F S₁ :=
    (hMP1.integrable_comp_emb (hEmb (k • L)) (g := F)).mp (hEqF1.symm ▸ hIntT1)
  have hIntS2 : IntegrableOn F S₂ :=
    (hMP2.integrable_comp_emb (hEmb ((k + 1) • L)) (g := F)).mp (hEqF2.symm ▸ hIntT2)
  have hEq1 : (∫ x in S₁, F x) = ∫ y in T₁, F y := by
    rw [← hMP1.integral_comp (hEmb (k • L)) F]
    simp only [hPer k]
  have hEq2 : (∫ x in S₂, F x) = ∫ y in T₂, F y := by
    rw [← hMP2.integral_comp (hEmb ((k + 1) • L)) F]
    simp only [hPer (k + 1)]
  rw [hUnionT, setIntegral_union hDisjT hT₁m hIntT2 hIntT1,
    hUnionS, setIntegral_union hDisjS hS₂m hIntS1 hIntS2, hEq1, hEq2, add_comm]

theorem liftedTube_inter_ball_subset_two_shifted {L : ℝ} (hL : 0 < L) (h : AddCircle L → ℝ)
    {c : Cartesian} {R : ℝ} (hR : 2 * R ≤ L / 2) :
    let k : ℤ := toIcoDiv hL 0 (c 2 - L / 2)
    liftedTube h ∩ ball c R ⊆ shiftedFundamentalTube h k ∪ shiftedFundamentalTube h (k + 1) := by
  intro k x ⟨hxTube, hxBall⟩
  have ha₀ : toIcoMod hL 0 (c 2 - L / 2) + k • L = c 2 - L / 2 :=
    toIcoMod_add_toIcoDiv_zsmul hL 0 (c 2 - L / 2)
  have hr₀ : toIcoMod hL 0 (c 2 - L / 2) ∈ Ico 0 L := by
    simpa only [zero_add] using toIcoMod_mem_Ico hL 0 (c 2 - L / 2)
  have hxI := ball_subset_axialIoo hR hxBall
  have hkp : (k + 1) • L = L + k • L := by rw [add_zsmul, one_zsmul, add_comm]
  by_cases hmid : x 2 < (k + 1) • L
  · exact Or.inl ((mem_shiftedFundamentalTube h k x).2 ⟨hxTube,
      ⟨by linarith [hr₀.1, ha₀, hxI.1], by linarith [hkp]⟩⟩)
  · exact Or.inr ((mem_shiftedFundamentalTube h (k + 1) x).2 ⟨hxTube,
      ⟨le_of_not_gt hmid, by linarith [hr₀.2, ha₀, hxI.2, hkp]⟩⟩)

theorem memLp_two_liftedTube_inter_ball {L : ℝ} (hL : 0 < L) {h : AddCircle L → ℝ}
    {c : Cartesian} {R : ℝ} (hR : 2 * R ≤ L / 2)
    {F : Type*} [NormedAddCommGroup F] {u : PeriodicSpace L → F}
    (hu : MemLp (liftField L u) 2 (volume.restrict (fundamentalTube h))) :
    MemLp (liftField L u) 2 (volume.restrict (liftedTube h ∩ ball c R)) ∧
      eLpNorm (liftField L u) 2 (volume.restrict (liftedTube h ∩ ball c R)) ^ (2 : ℝ) ≤
        2 * eLpNorm (liftField L u) 2 (volume.restrict (fundamentalTube h)) ^ (2 : ℝ) := by
  let k : ℤ := toIcoDiv hL 0 (c 2 - L / 2)
  have hSub := liftedTube_inter_ball_subset_two_shifted hL h hR (c := c)
  have hμ : volume.restrict (liftedTube h ∩ ball c R) ≤
      volume.restrict (shiftedFundamentalTube h k) +
        volume.restrict (shiftedFundamentalTube h (k + 1)) :=
    (Measure.restrict_mono_set _ hSub).trans (Measure.restrict_union_le _ _)
  have hMeas := ((memLp_shiftedFundamentalTube hu k).1.add_measure
    (memLp_shiftedFundamentalTube hu (k + 1)).1).mono_measure hμ
  have hPow (μ : Measure Cartesian) :
      eLpNorm (liftField L u) 2 μ ^ (2 : ℝ) = ∫⁻ x, ‖liftField L u x‖ₑ ^ (2 : ℝ) ∂μ := by
    simpa using (eLpNorm_nnreal_pow_eq_lintegral (p := (2 : ℝ≥0))
      (f := liftField L u) (μ := μ) (by norm_num))
  have hBound : eLpNorm (liftField L u) 2 (volume.restrict (liftedTube h ∩ ball c R)) ^ (2 : ℝ) ≤
      2 * eLpNorm (liftField L u) 2 (volume.restrict (fundamentalTube h)) ^ (2 : ℝ) := by
    calc
      eLpNorm (liftField L u) 2 (volume.restrict (liftedTube h ∩ ball c R)) ^ (2 : ℝ)
          = ∫⁻ x, ‖liftField L u x‖ₑ ^ (2 : ℝ) ∂(volume.restrict (liftedTube h ∩ ball c R)) :=
            hPow _
      _ ≤ ∫⁻ x, ‖liftField L u x‖ₑ ^ (2 : ℝ) ∂(volume.restrict (shiftedFundamentalTube h k) +
              volume.restrict (shiftedFundamentalTube h (k + 1))) :=
            lintegral_mono' hμ le_rfl
      _ = eLpNorm (liftField L u) 2 (volume.restrict (shiftedFundamentalTube h k)) ^ (2 : ℝ) +
            eLpNorm (liftField L u) 2 (volume.restrict (shiftedFundamentalTube h (k + 1))) ^ (2 : ℝ) := by
            rw [lintegral_add_measure, ← hPow (volume.restrict (shiftedFundamentalTube h k)),
              ← hPow (volume.restrict (shiftedFundamentalTube h (k + 1)))]
      _ = 2 * eLpNorm (liftField L u) 2 (volume.restrict (fundamentalTube h)) ^ (2 : ℝ) := by
            rw [eLpNorm_shiftedFundamentalTube hu k, eLpNorm_shiftedFundamentalTube hu (k + 1),
              ← two_mul]
  refine ⟨⟨hMeas, ?_⟩, hBound⟩
  apply (ENNReal.rpow_lt_rpow_iff (z := (2 : ℝ)) (by norm_num)).1
  rw [ENNReal.top_rpow_of_pos (by norm_num : (0 : ℝ) < 2)]
  exact hBound.trans_lt (ENNReal.mul_lt_top (by simp)
    (ENNReal.rpow_lt_top_of_nonneg (by norm_num) hu.2.ne))

theorem l2Norm_liftedTube_inter_ball_le {L : ℝ} (hL : 0 < L) {h : AddCircle L → ℝ}
    {c : Cartesian} {R : ℝ} (hR : 2 * R ≤ L / 2)
    {F : Type*} [NormedAddCommGroup F] {u : PeriodicSpace L → F}
    (hu : MemLp (liftField L u) 2 (volume.restrict (fundamentalTube h))) :
    l2Norm (liftedTube h ∩ ball c R) (liftField L u) ≤
      2 * l2Norm (fundamentalTube h) (liftField L u) := by
  obtain ⟨hLoc, hPow⟩ := memLp_two_liftedTube_inter_ball hL hR hu
  unfold l2Norm
  have hL_ne : eLpNorm (liftField L u) 2 (volume.restrict (liftedTube h ∩ ball c R)) ≠ ⊤ := hLoc.2.ne
  have hF_ne : eLpNorm (liftField L u) 2 (volume.restrict (fundamentalTube h)) ≠ ⊤ := hu.2.ne
  have hSq : (eLpNorm (liftField L u) 2 (volume.restrict (liftedTube h ∩ ball c R))).toReal ^ 2 ≤
      (2 * (eLpNorm (liftField L u) 2 (volume.restrict (fundamentalTube h))).toReal) ^ 2 := by
    have hR := ENNReal.toReal_mono (ENNReal.mul_ne_top (by simp) (ENNReal.rpow_lt_top_of_nonneg (by norm_num) hF_ne).ne) hPow
    rw [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ← ENNReal.toReal_rpow,
      show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, Real.rpow_natCast] at hR
    have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
    rw [h2] at hR
    nlinarith [sq_nonneg ((eLpNorm (liftField L u) 2 (volume.restrict (fundamentalTube h))).toReal)]
  exact (sq_le_sq₀ ENNReal.toReal_nonneg (mul_nonneg (by norm_num) ENNReal.toReal_nonneg)).mp hSq

theorem holderData_restrict {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U V : Set E} (hV : IsOpen V) (hVU : V ⊆ U)
    {f : E → F} {k : ℕ} {β B : ℝ} (hf : HolderData U f k β B) :
    HolderData V f k β B := by
  obtain ⟨J, M, H, hBound, hSum⟩ := hf
  exact ⟨J.restrict hV hVU, M, H, hBound.restrict hV hVU, hSum⟩

theorem littleData_restrict {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U V : Set E} (hV : IsOpen V) (hVU : V ⊆ U)
    {f : E → F} {k : ℕ} {β : ℝ} (hf : LittleData U f k β) :
    LittleData V f k β := by
  obtain ⟨J, hL⟩ := hf
  exact ⟨J.restrict hV hVU, littleTop_restrict J hL hV hVU⟩

theorem forceBound_restrict {U V : Set Cartesian} (hV : IsOpen V) (hVU : V ⊆ U)
    {β : ℝ} {f : Cartesian → Cartesian} {Bf : ℝ} {k : ℕ}
    (hf : ForceBound U β f Bf k) : ForceBound V β f Bf k := by
  cases k with
  | zero =>
    exact ⟨hf.1, hf.2.1.mono_measure (Measure.restrict_mono_set _ hVU),
      ae_restrict_of_ae_restrict_of_subset hVU hf.2.2⟩
  | succ n =>
    exact holderData_restrict hV hVU hf

theorem forceLittle_restrict {U V : Set Cartesian} (hV : IsOpen V) (hVU : V ⊆ U)
    {β : ℝ} {f : Cartesian → Cartesian} {k : ℕ}
    (hf : ForceLittle U β f k) : ForceLittle V β f k := by
  cases k with
  | zero => trivial
  | succ n => exact littleData_restrict hV hVU hf

private theorem holderData_memLp_top_on {U : Set Cartesian} {F : Type}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : Cartesian → F} {k : ℕ} {β B : ℝ}
    (hg : HolderData U g k β B) {V : Set Cartesian} (hVU : V ⊆ U) :
    MemLp g ⊤ (volume.restrict V) := by
  obtain ⟨J, M, H, hBound, hSum⟩ := hg
  have hM0_le : M 0 ≤ B := by
    have hMnn : ∀ j ∈ Finset.range (k + 1), 0 ≤ M j := fun j hj =>
      hBound.M_nonneg j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
    have := Finset.single_le_sum hMnn (Finset.mem_range.mpr (Nat.zero_lt_succ k))
    linarith [hBound.H_nonneg]
  have hContU : ContinuousOn g U :=
    (closedPatchJets_value_continuousOn J).mono subset_closure |>.congr fun x hx => (J.value_eq hx).symm
  have hMeas : AEStronglyMeasurable g (volume.restrict V) :=
    (hContU.aestronglyMeasurable J.isOpen.measurableSet).mono_measure
      (Measure.restrict_mono_set _ hVU)
  refine memLp_top_of_bound hMeas B ?_
  filter_upwards [ae_restrict_of_ae_restrict_of_subset hVU (ae_restrict_mem J.isOpen.measurableSet)]
    with x hx
  rw [← J.value_eq hx, value_eq_curryFin0 J x, LinearIsometryEquiv.norm_map]
  exact (hBound.jet_le 0 (Nat.zero_le _) x (subset_closure hx)).trans hM0_le

private theorem forceBound_memLp_top_on {U V : Set Cartesian} (hVU : V ⊆ U)
    {β : ℝ} {f : Cartesian → Cartesian} {Bf : ℝ} {k : ℕ}
    (hf : ForceBound U β f Bf k) : MemLp f ⊤ (volume.restrict V) := by
  cases k with
  | zero =>
    exact memLp_top_of_bound (hf.2.1.mono_measure (Measure.restrict_mono_set _ hVU)) Bf
      (ae_restrict_of_ae_restrict_of_subset hVU hf.2.2)
  | succ n =>
    exact holderData_memLp_top_on hf hVU

theorem localWeakSolution_of_tube {η β : ℝ} {k : ℕ} {L : ℝ} [Fact (0 < L)]
    {h : AddCircle L → ℝ} (hh : Continuous h)
    {c : Cartesian} {R : ℝ} (hR : 2 * R ≤ L / 2)
    {u : PeriodicSpace L → Cartesian} {G : PeriodicSpace L → Tensor}
    {p : PeriodicSpace L → ℝ} {f : PeriodicSpace L → Cartesian}
    {Φ : PeriodicSpace L → Tensor} {d : PeriodicSpace L → ℝ}
    {b : PeriodicSpace L → Cartesian} {Bf BΦ : ℝ}
    (hSol : TubeWeakSolution η h u G p f Φ d b)
    (hf : ForceBound (liftedTube h) β (liftField L f) Bf k)
    (hΦ : HolderData (liftedTube h) (liftField L Φ) k β BΦ)
    {wall : (Cartesian → Cartesian) → (Cartesian → Cartesian) → ℝ}
    (hWall : ∀ ψ : Cartesian → Cartesian, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      tsupport ψ ⊆ ball c R →
      wall (liftField L b) ψ = tubeWallPairing L h (liftField L b) (liftField L (periodizeBallTest c ψ))) :
    LocalWeakSolution η (liftedTube h ∩ ball c R) (ball c R) wall
      (liftField L u) (liftField L G) (liftField L p) (liftField L f) (liftField L Φ)
      (liftField L d) (liftField L b) where
  velocity_memLp := (memLp_two_liftedTube_inter_ball Fact.out hR hSol.velocity_memLp).1
  gradient_memLp := (memLp_two_liftedTube_inter_ball Fact.out hR hSol.gradient_memLp).1
  pressure_memLp := (memLp_two_liftedTube_inter_ball Fact.out hR hSol.pressure_memLp).1
  weakGradient := weakDerivative_restrict inter_subset_left hSol.weakGradient
  divergence := ae_restrict_of_ae_restrict_of_subset inter_subset_left hSol.divergence
  momentum := by
    intro ψ hψ hψc hψs
    let ψ_per := periodizeBallTest (L := L) c ψ
    have hψ_per : ContDiff ℝ ∞ (liftField L ψ_per) :=
      contDiff_liftField_periodizeBallTest hR hψ hψc hψs
    have hMom := hSol.momentum ψ_per hψ_per
    let a₀ : ℝ := c 2 - L / 2
    have hL : 0 < L := Fact.out
    have hCmpFund : IsCompact (closure (fundamentalTube h)) :=
      (isBounded_fundamentalTube hL hh).isCompact_closure
    have hΦ2 : MemLp (liftField L Φ) 2 (volume.restrict (fundamentalTube h)) :=
      memLp_two_of_memLp_top_fundamental hL hh
        (holderData_memLp_top_on hΦ inter_subset_left)
    have hDpsi_memLp : MemLp (fderiv ℝ (liftField L ψ_per)) 2 (volume.restrict (fundamentalTube h)) := by
      have hCont : Continuous (fderiv ℝ (liftField L ψ_per)) :=
        (hψ_per.of_le (by simp)).continuous_fderiv one_ne_zero
      obtain ⟨M, hM⟩ := hCmpFund.bddAbove_image hCont.norm.continuousOn
      refine memLp_two_of_memLp_top_fundamental hL hh
        (memLp_top_of_bound hCont.aestronglyMeasurable M ?_)
      filter_upwards [ae_restrict_mem (measurableSet_fundamentalTube hh)] with x hx
      exact hM (mem_image_of_mem _ (subset_closure hx))
    have hPsi_memLp : MemLp (liftField L ψ_per) 2 (volume.restrict (fundamentalTube h)) := by
      have hCont : Continuous (liftField L ψ_per) := hψ_per.continuous
      obtain ⟨M, hM⟩ := hCmpFund.bddAbove_image hCont.norm.continuousOn
      refine memLp_two_of_memLp_top_fundamental hL hh
        (memLp_top_of_bound hCont.aestronglyMeasurable M ?_)
      filter_upwards [ae_restrict_mem (measurableSet_fundamentalTube hh)] with x hx
      exact hM (mem_image_of_mem _ (subset_closure hx))
    have hF_memLp : MemLp (liftField L f) 2 (volume.restrict (fundamentalTube h)) :=
      memLp_two_of_memLp_top_fundamental hL hh (forceBound_memLp_top_on inter_subset_left hf)
    have hIntLHS : IntegrableOn
        (fun x => frobeniusPairing (stress η (liftField L p x) (liftField L G x) + liftField L Φ x)
          (fderiv ℝ (liftField L ψ_per) x)) (fundamentalTube h) :=
      integrable_frobeniusPairing_stress hSol.pressure_memLp hSol.gradient_memLp hΦ2 hDpsi_memLp
    have hIntRHS : IntegrableOn (fun x => ⟪liftField L f x, liftField L ψ_per x⟫_ℝ)
        (fundamentalTube h) :=
      memLp_integrable_inner hF_memLp hPsi_memLp
    have hDiffPer : Differentiable ℝ (liftField L ψ_per) := hψ_per.differentiable (by simp)
    have hFdPer : ∀ m : ℤ, ∀ x,
        fderiv ℝ (liftField L ψ_per) (axialShift (m • L) x) = fderiv ℝ (liftField L ψ_per) x := by
      intro m x
      have hSh : HasFDerivAt (axialShift (m • L)) (ContinuousLinearMap.id ℝ Cartesian) x :=
        (hasFDerivAt_id x).add_const (EuclideanSpace.single 2 (m • L))
      have hCmp := (hDiffPer (axialShift (m • L) x)).hasFDerivAt.comp x hSh
      have hEq : liftField L ψ_per ∘ axialShift (m • L) = liftField L ψ_per :=
        funext (liftField_axialShift ψ_per m)
      rw [hEq, ContinuousLinearMap.comp_id] at hCmp
      exact hCmp.fderiv.symm
    have hPerLHS : ∀ m : ℤ, ∀ x,
        frobeniusPairing (stress η (liftField L p (axialShift (m • L) x))
            (liftField L G (axialShift (m • L) x)) + liftField L Φ (axialShift (m • L) x))
          (fderiv ℝ (liftField L ψ_per) (axialShift (m • L) x)) =
        frobeniusPairing (stress η (liftField L p x) (liftField L G x) + liftField L Φ x)
          (fderiv ℝ (liftField L ψ_per) x) := by
      intro m x
      simp only [liftField_axialShift, hFdPer]
    have hPerRHS : ∀ m : ℤ, ∀ x,
        ⟪liftField L f (axialShift (m • L) x), liftField L ψ_per (axialShift (m • L) x)⟫_ℝ =
          ⟪liftField L f x, liftField L ψ_per x⟫_ℝ := by
      intro m x
      simp only [liftField_axialShift]
    rw [integral_fundamentalTube_eq_Ico_of_integrableOn hL hh hPerLHS a₀ hIntLHS,
      integral_fundamentalTube_eq_Ico_of_integrableOn hL hh hPerRHS a₀ hIntRHS] at hMom
    let I := liftedTube h ∩ {x : Cartesian | x 2 ∈ Ico a₀ (a₀ + L)}
    let Q := liftedTube h ∩ ball c R
    have hQI : Q ⊆ I := fun x ⟨hx1, hx2⟩ => ⟨hx1, Ioo_subset_Ico_self (ball_subset_axialIoo hR hx2)⟩
    have hEqLHS_on : EqOn
        (fun x => frobeniusPairing (stress η (liftField L p x) (liftField L G x) + liftField L Φ x)
          (fderiv ℝ (liftField L ψ_per) x))
        (fun x => frobeniusPairing (stress η (liftField L p x) (liftField L G x) + liftField L Φ x)
          (fderiv ℝ ψ x)) I := by
      intro x hx
      dsimp only [ψ_per]
      rw [fderiv_liftField_periodizeBallTest_eqOn hR hψ hψc hψs hx.2]
    have hEqRHS_on : EqOn (fun x => ⟪liftField L f x, liftField L ψ_per x⟫_ℝ)
        (fun x => ⟪liftField L f x, ψ x⟫_ℝ) I := by
      intro x hx
      dsimp only [ψ_per]
      rw [liftField_periodizeBallTest_eqOn ψ hx.2]
    have hZeroLHS : ∀ x ∈ I \ Q,
        frobeniusPairing (stress η (liftField L p x) (liftField L G x) + liftField L Φ x)
          (fderiv ℝ ψ x) = 0 := by
      intro x ⟨hxI, hxQ⟩
      have hxB : x ∉ ball c R := fun hb => hxQ ⟨hxI.1, hb⟩
      have hFdZero : fderiv ℝ ψ x = 0 := fderiv_of_notMem_tsupport ℝ (fun hs => hxB (hψs hs))
      simp [frobeniusPairing, hFdZero]
    have hZeroRHS : ∀ x ∈ I \ Q, ⟪liftField L f x, ψ x⟫_ℝ = 0 := by
      intro x ⟨hxI, hxQ⟩
      have hxB : x ∉ ball c R := fun hb => hxQ ⟨hxI.1, hb⟩
      have hPsiZero : ψ x = 0 := image_eq_zero_of_notMem_tsupport (fun hs => hxB (hψs hs))
      simp [hPsiZero]
    have hLHS_eq : (∫ x in I, frobeniusPairing (stress η (liftField L p x) (liftField L G x) + liftField L Φ x)
          (fderiv ℝ (liftField L ψ_per) x)) =
        ∫ x in Q, frobeniusPairing (stress η (liftField L p x) (liftField L G x) + liftField L Φ x)
          (fderiv ℝ ψ x) := by
      trans ∫ x in I, frobeniusPairing (stress η (liftField L p x) (liftField L G x) + liftField L Φ x)
          (fderiv ℝ ψ x)
      · refine setIntegral_congr_fun ?_ hEqLHS_on
        exact (isOpen_liftedTube hh).measurableSet.inter
          (measurableSet_Ico.preimage (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 2).measurable)
      · refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero ?_ hQI hZeroLHS
        exact (isOpen_liftedTube hh).measurableSet.inter
          (measurableSet_Ico.preimage (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 2).measurable)
    have hRHS_eq : (∫ x in I, ⟪liftField L f x, liftField L ψ_per x⟫_ℝ) =
        ∫ x in Q, ⟪liftField L f x, ψ x⟫_ℝ := by
      trans ∫ x in I, ⟪liftField L f x, ψ x⟫_ℝ
      · refine setIntegral_congr_fun ?_ hEqRHS_on
        exact (isOpen_liftedTube hh).measurableSet.inter
          (measurableSet_Ico.preimage (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 2).measurable)
      · refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero ?_ hQI hZeroRHS
        exact (isOpen_liftedTube hh).measurableSet.inter
          (measurableSet_Ico.preimage (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 2).measurable)
    rw [hLHS_eq, hRHS_eq, ← hWall ψ hψ hψc hψs] at hMom
    exact hMom

end TubePeriodicTransport

/-! ## Rotated boundary graph charts and wall-pairing identity -/

section TubeBoundaryChart

private def rotLinearEquiv (θ : ℝ) : Cartesian ≃ₗ[ℝ] Cartesian where
  toFun v := WithLp.toLp 2
    ![Real.cos θ * v 0 - Real.sin θ * v 1, Real.sin θ * v 0 + Real.cos θ * v 1, v 2]
  invFun v := WithLp.toLp 2
    ![Real.cos θ * v 0 + Real.sin θ * v 1, -Real.sin θ * v 0 + Real.cos θ * v 1, v 2]
  map_add' u v := by
    ext i
    fin_cases i <;> simp <;> ring
  map_smul' c v := by
    ext i
    fin_cases i <;> simp <;> ring
  left_inv v := by
    have hcs := Real.cos_sq_add_sin_sq θ
    ext i
    fin_cases i
    · change Real.cos θ * (Real.cos θ * v 0 - Real.sin θ * v 1) +
        Real.sin θ * (Real.sin θ * v 0 + Real.cos θ * v 1) = v 0
      calc
        Real.cos θ * (Real.cos θ * v 0 - Real.sin θ * v 1) +
            Real.sin θ * (Real.sin θ * v 0 + Real.cos θ * v 1)
          = (Real.cos θ ^ 2 + Real.sin θ ^ 2) * v 0 := by ring
        _ = v 0 := by rw [hcs, one_mul]
    · change -Real.sin θ * (Real.cos θ * v 0 - Real.sin θ * v 1) +
        Real.cos θ * (Real.sin θ * v 0 + Real.cos θ * v 1) = v 1
      calc
        -Real.sin θ * (Real.cos θ * v 0 - Real.sin θ * v 1) +
            Real.cos θ * (Real.sin θ * v 0 + Real.cos θ * v 1)
          = (Real.cos θ ^ 2 + Real.sin θ ^ 2) * v 1 := by ring
        _ = v 1 := by rw [hcs, one_mul]
    · rfl
  right_inv v := by
    have hcs := Real.cos_sq_add_sin_sq θ
    ext i
    fin_cases i
    · change Real.cos θ * (Real.cos θ * v 0 + Real.sin θ * v 1) -
        Real.sin θ * (-Real.sin θ * v 0 + Real.cos θ * v 1) = v 0
      calc
        Real.cos θ * (Real.cos θ * v 0 + Real.sin θ * v 1) -
            Real.sin θ * (-Real.sin θ * v 0 + Real.cos θ * v 1)
          = (Real.cos θ ^ 2 + Real.sin θ ^ 2) * v 0 := by ring
        _ = v 0 := by rw [hcs, one_mul]
    · change Real.sin θ * (Real.cos θ * v 0 + Real.sin θ * v 1) +
        Real.cos θ * (-Real.sin θ * v 0 + Real.cos θ * v 1) = v 1
      calc
        Real.sin θ * (Real.cos θ * v 0 + Real.sin θ * v 1) +
            Real.cos θ * (-Real.sin θ * v 0 + Real.cos θ * v 1)
          = (Real.cos θ ^ 2 + Real.sin θ ^ 2) * v 1 := by ring
        _ = v 1 := by rw [hcs, one_mul]
    · rfl

/-- Rotation by angle `θ` around the axial axis as a linear isometry equivalence. -/
def rotIsometry (θ : ℝ) : Cartesian ≃ₗᵢ[ℝ] Cartesian where
  toLinearEquiv := rotLinearEquiv θ
  norm_map' v := by
    have hcs := Real.cos_sq_add_sin_sq θ
    have hSq : ‖rotLinearEquiv θ v‖ ^ 2 = ‖v‖ ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
      simp only [Fin.sum_univ_three]
      change (Real.cos θ * v 0 - Real.sin θ * v 1) ^ 2 +
          (Real.sin θ * v 0 + Real.cos θ * v 1) ^ 2 + v 2 ^ 2 =
        v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2
      calc
        (Real.cos θ * v 0 - Real.sin θ * v 1) ^ 2 +
            (Real.sin θ * v 0 + Real.cos θ * v 1) ^ 2 + v 2 ^ 2
          = (Real.cos θ ^ 2 + Real.sin θ ^ 2) * (v 0 ^ 2 + v 1 ^ 2) + v 2 ^ 2 := by ring
        _ = v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 := by rw [hcs, one_mul]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hSq

private def permLinearEquiv : Cartesian ≃ₗ[ℝ] Cartesian where
  toFun v := WithLp.toLp 2 ![v 1, v 2, -v 0]
  invFun w := WithLp.toLp 2 ![-w 2, w 0, w 1]
  map_add' u v := by ext i; fin_cases i <;> simp [add_comm]
  map_smul' c v := by ext i; fin_cases i <;> simp
  left_inv v := by ext i; fin_cases i <;> simp
  right_inv w := by ext i; fin_cases i <;> simp

/-- Coordinate permutation placing `(transverse_y, axial, -transverse_x)` in standard graph order. -/
def permIsometry : Cartesian ≃ₗᵢ[ℝ] Cartesian where
  toLinearEquiv := permLinearEquiv
  norm_map' v := by
    have hSq : ‖permLinearEquiv v‖ ^ 2 = ‖v‖ ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
      simp only [Fin.sum_univ_three]
      change v 1 ^ 2 + v 2 ^ 2 + (-v 0) ^ 2 = v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2
      ring
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hSq

/-- Local chart rotation centered at meridian angle `θ₀`. -/
def tubeFrame (θ₀ : ℝ) : Cartesian ≃ₗᵢ[ℝ] Cartesian :=
  (rotIsometry (-θ₀)).trans permIsometry

@[simp] theorem rotIsometry_apply (θ : ℝ) (v : Cartesian) :
    rotIsometry θ v = WithLp.toLp 2
      ![Real.cos θ * v 0 - Real.sin θ * v 1, Real.sin θ * v 0 + Real.cos θ * v 1, v 2] := rfl

@[simp] theorem rotIsometry_symm_apply (θ : ℝ) (v : Cartesian) :
    (rotIsometry θ).symm v = WithLp.toLp 2
      ![Real.cos θ * v 0 + Real.sin θ * v 1, -Real.sin θ * v 0 + Real.cos θ * v 1, v 2] := rfl

@[simp] theorem permIsometry_apply (v : Cartesian) :
    permIsometry v = WithLp.toLp 2 ![v 1, v 2, -v 0] := rfl

@[simp] theorem permIsometry_symm_apply (w : Cartesian) :
    permIsometry.symm w = WithLp.toLp 2 ![-w 2, w 0, w 1] := rfl

theorem rotIsometry_neg_tubeWallPoint {L : ℝ} (h : AddCircle L → ℝ) (θ₀ z₀ : ℝ) :
    rotIsometry (-θ₀) (tubeWallPoint L h (WithLp.toLp 2 ![θ₀, z₀])) =
      WithLp.toLp 2 ![liftCircle L h z₀, 0, z₀] := by
  have hcs := Real.cos_sq_add_sin_sq θ₀
  ext i
  fin_cases i
  · simp [tubeWallPoint, Real.cos_neg, Real.sin_neg]
    calc
      Real.cos θ₀ * (liftCircle L h z₀ * Real.cos θ₀) +
          Real.sin θ₀ * (liftCircle L h z₀ * Real.sin θ₀)
        = liftCircle L h z₀ * (Real.cos θ₀ ^ 2 + Real.sin θ₀ ^ 2) := by ring
      _ = liftCircle L h z₀ := by rw [hcs, mul_one]
  · simp [tubeWallPoint, Real.cos_neg, Real.sin_neg]
    ring
  · simp [tubeWallPoint]

/-- Boundary graph height in `tubeFrame θ₀` coordinates centered at axial height `z₀`. -/
def tubeChartHeight {L : ℝ} (h : AddCircle L → ℝ) (z₀ : ℝ) (w : Transverse) : ℝ :=
  liftCircle L h z₀ - Real.sqrt (liftCircle L h (z₀ + w 1) ^ 2 - w 0 ^ 2)

private theorem exists_clm_closedPatchJets_ball (T : Transverse →L[ℝ] ℝ) (j : ℕ)
    {R : ℝ} (hR : 0 < R) {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) :
    ∃ J : ClosedPatchJets (ball (0 : Transverse) R) T j,
      HolderBudget J β (4 * (‖T‖ * R + ‖T‖)) ∧ LittleTop J β := by
  let Jc : ClosedPatchJets (ball (0 : Transverse) R) (fun _ : Transverse => T) j :=
    closedPatchJetsConst isOpen_ball T j
  have hJc : HolderBudget Jc β ‖T‖ := holderBudget_closedPatchJetsConst isOpen_ball T j
  have hCont : ContinuousOn T (closure (ball (0 : Transverse) R)) := T.continuous.continuousOn
  have hDeriv : ∀ x ∈ ball (0 : Transverse) R, HasFDerivWithinAt T T (ball (0 : Transverse) R) x :=
    fun x _ => T.hasFDerivAt.hasFDerivWithinAt
  let J_up : ClosedPatchJets (ball (0 : Transverse) R) T (j + 1) :=
    closedPatchJetsOfFDeriv hCont (fun _ _ => rfl) hDeriv Jc
  obtain ⟨M, H, hB, hSum⟩ := hJc
  have hM0 : ∀ x ∈ closure (ball (0 : Transverse) R), ‖T x‖ ≤ ‖T‖ * R := fun x hx => by
    rw [closure_ball (0 : Transverse) hR.ne', mem_closedBall, dist_zero_right] at hx
    exact (T.le_opNorm x).trans (mul_le_mul_of_nonneg_left hx (norm_nonneg T))
  have hBup : J_up.HolderBound β (fun m => match m with | 0 => ‖T‖ * R | m + 1 => M m) H :=
    holderBound_closedPatchJetsOfFDeriv hCont (fun _ _ => rfl) hDeriv hB
      (mul_nonneg (norm_nonneg T) hR.le) hM0
  have hBudgetUp : HolderBudget J_up β (‖T‖ * R + ‖T‖) := by
    refine ⟨_, H, hBup, ?_⟩
    rw [Finset.sum_range_succ']
    dsimp only
    linarith
  have hConv := convex_ball (0 : Transverse) R
  exact ⟨closedPatchJetsOfLe J_up (Nat.le_succ j),
    holderBudget_ofLe_convex hConv J_up hβ₀ hβ₁.le hBudgetUp (Nat.le_succ j),
    littleTop_of_lt_convex hConv J_up hβ₀ hβ₁ hBudgetUp (Nat.lt_succ_self j)⟩

private theorem holderBudget_abs_le_of_univ {f : ℝ → ℝ} {j : ℕ}
    (Jf : ClosedPatchJets (univ : Set ℝ) f j) {β K : ℝ} (hJ : HolderBudget Jf β K)
    (z : ℝ) : |f z| ≤ K := by
  obtain ⟨M, H, hB, hSum⟩ := hJ
  have hM0 : M 0 ≤ K := by
    have hMnn : ∀ i ∈ Finset.range (j + 1), 0 ≤ M i := fun i hi =>
      hB.M_nonneg i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
    have := Finset.single_le_sum hMnn (Finset.mem_range.mpr (Nat.zero_lt_succ j))
    linarith [hB.H_nonneg]
  rw [← Jf.value_eq (mem_univ z), value_eq_curryFin0 Jf z, ← Real.norm_eq_abs,
    LinearIsometryEquiv.norm_map]
  exact (hB.jet_le 0 (Nat.zero_le _) z (subset_closure (mem_univ z))).trans hM0

private theorem holderBudget_transfer {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {U : Set E} {f g : E → V} {k : ℕ}
    {J : ClosedPatchJets U f k} {hEq : Set.EqOn f g U} {β B : ℝ}
    (hJ : HolderBudget J β B) : HolderBudget (J.transfer hEq) β B := by
  obtain ⟨M, H, hB, hSum⟩ := hJ
  exact ⟨M, H, ⟨hB.M_nonneg, hB.H_nonneg, hB.jet_le, hB.increment_le⟩, hSum⟩

private theorem exists_closedPatchJets_cast {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {U : Set E} {f : E → V} {j m : ℕ}
    (hm : j = m) (J : ClosedPatchJets U f j) {β B : ℝ}
    (hB : HolderBudget J β B) (hL : LittleTop J β) :
    ∃ J' : ClosedPatchJets U f m, HolderBudget J' β B ∧ LittleTop J' β := by
  subst hm
  exact ⟨J, hB, hL⟩

theorem exists_tubeChartHeight_budget {L : ℝ} (hL : 0 < L) {h : AddCircle L → ℝ}
    {hmin R K_h β : ℝ} (hhmin_pos : 0 < hmin) (hhmin : ∀ z, hmin ≤ h z)
    (hR : 0 < R) (hRh : R ≤ hmin / 4) (hβ₀ : 0 ≤ β) (hβ₁ : β < 1)
    {j : ℕ} (hj : 1 ≤ j) (Jh : ClosedPatchJets (univ : Set ℝ) (liftCircle L h) j)
    (hJh : HolderBudget Jh β K_h) :
    ∃ K_chart ≥ 0, ∀ z₀ ∈ Icc 0 L,
      ∃ J : ClosedPatchJets (ball (0 : Transverse) R) (tubeChartHeight h z₀) j,
        HolderBudget J β K_chart ∧ (LittleTop Jh β → LittleTop J β) := by
  have hβle : β ≤ 1 := hβ₁.le
  have hKh0 : 0 ≤ K_h := holderBudget_nonneg hJh
  let p0 : Transverse →L[ℝ] ℝ := EuclideanSpace.proj 0
  let p1 : Transverse →L[ℝ] ℝ := EuclideanSpace.proj 1
  have hp0_norm : ‖p0‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w => by
    change |w 0| ≤ 1 * ‖w‖
    rw [one_mul]
    simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le w 0
  have hp1_norm : ‖p1‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w => by
    change |w 1| ≤ 1 * ‖w‖
    rw [one_mul]
    simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le w 1
  let Bz : ℝ := L + 4 * (1 * R + 1)
  have hBz0 : 0 ≤ Bz := by positivity
  let B0 : ℝ := 4 * (1 * R + 1)
  have hB00 : 0 ≤ B0 := by positivity
  obtain ⟨C_comp, hC_comp0, hComp⟩ := exists_closedPatchJets_comp (E := Transverse) (V := ℝ)
    j β Bz hβ₀ hβle hBz0
  obtain ⟨C_bil, hC_bil0, hBil⟩ := exists_closedPatchJets_bilinear (E := Transverse) j
  let B_hComp : ℝ := C_comp * K_h
  let B_hSq : ℝ := C_bil * 1 * B_hComp * B_hComp
  let B_w0Sq : ℝ := C_bil * 1 * B0 * B0
  let B_rad : ℝ := B_hSq + B_w0Sq
  let c₀ : ℝ := (15 / 16 : ℝ) * hmin ^ 2
  have hc₀ : 0 < c₀ := by positivity
  obtain ⟨B_sq, hB_sq0, hSqrt⟩ := exists_closedPatchJets_sqrt (E := Transverse)
    j β c₀ B_rad hβ₀ hβle hc₀ (by positivity)
  refine ⟨K_h + B_sq, add_nonneg hKh0 hB_sq0, fun z₀ hz₀ => ?_⟩
  obtain ⟨Jp0, hJp0_bud, hJp0_lit⟩ := exists_clm_closedPatchJets_ball p0 j hR hβ₀ hβ₁
  obtain ⟨Jp1, hJp1_bud, hJp1_lit⟩ := exists_clm_closedPatchJets_ball p1 j hR hβ₀ hβ₁
  have hJp0_b : HolderBudget Jp0 β B0 := holderBudget_mono hJp0_bud
    (mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_right hp0_norm hR.le) hp0_norm) (by norm_num))
  have hJp1_b : HolderBudget Jp1 β B0 := holderBudget_mono hJp1_bud
    (mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_right hp1_norm hR.le) hp1_norm) (by norm_num))
  let Jz₀ := closedPatchJetsConst (isOpen_ball (x := (0 : Transverse)) (ε := R)) z₀ j
  have hJz₀_b : HolderBudget Jz₀ β L := by
    refine holderBudget_mono (holderBudget_closedPatchJetsConst isOpen_ball z₀ j) ?_
    rw [Real.norm_eq_abs, abs_of_nonneg hz₀.1]
    exact hz₀.2
  have hJz₀_l : LittleTop Jz₀ β := littleTop_closedPatchJetsConst isOpen_ball z₀ j
  let JzMap := closedPatchJetsAdd Jz₀ Jp1
  have hJzMap_b : HolderBudget JzMap β Bz := holderBudget_closedPatchJetsAdd hJz₀_b hJp1_b
  have hJzMap_l : LittleTop JzMap β := littleTop_closedPatchJetsAdd hJz₀_l hJp1_lit
  obtain ⟨JzMap_max, hJzMap_max_b, hJzMap_max_l⟩ :=
    exists_closedPatchJets_cast (max_eq_right hj).symm JzMap hJzMap_b hJzMap_l
  have hConv := convex_ball (0 : Transverse) R
  obtain ⟨JhComp, hJhComp_b⟩ := hComp hConv (mapsTo_univ _ _) JzMap_max Jh hJzMap_max_b hJh
  let mulBilin : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := ContinuousLinearMap.mul ℝ ℝ
  have hMulNorm : ∀ a b : ℝ, ‖mulBilin a b‖ ≤ 1 * ‖a‖ * ‖b‖ := fun a b => by
    simp [mulBilin]
  let negMulBilin : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := (-1 : ℝ) • ContinuousLinearMap.mul ℝ ℝ
  have hNegMulNorm : ∀ a b : ℝ, ‖negMulBilin a b‖ ≤ 1 * ‖a‖ * ‖b‖ := fun a b => by
    simp [negMulBilin]
  obtain ⟨JhSq, hJhSq_b⟩ := hBil mulBilin 1 zero_le_one hMulNorm hConv JhComp JhComp
    hβ₀ hβle hJhComp_b hJhComp_b
  obtain ⟨Jw0Sq, hJw0Sq_b⟩ := hBil negMulBilin 1 zero_le_one hNegMulNorm hConv Jp0 Jp0
    hβ₀ hβle hJp0_b hJp0_b
  let Jrad := closedPatchJetsAdd JhSq Jw0Sq
  have hJrad_b : HolderBudget Jrad β B_rad := holderBudget_closedPatchJetsAdd hJhSq_b hJw0Sq_b
  have hRadLower : ∀ w ∈ closure (ball (0 : Transverse) R), c₀ ≤ Jrad.value w := by
    intro w hw
    have hw_clos : w ∈ closure (ball (0 : Transverse) R) := hw
    rw [closure_ball (0 : Transverse) hR.ne', mem_closedBall, dist_zero_right] at hw
    have hContRad : ContinuousOn (fun y : Transverse => liftCircle L h (z₀ + y 1) ^ 2 - y 0 ^ 2)
        (closure (ball (0 : Transverse) R)) := by
      have hContH : Continuous (liftCircle L h) :=
        continuousOn_univ.mp (Jh.contDiffOn.of_le (by exact_mod_cast le_rfl)).continuousOn
      have hC1 : Continuous (fun y : Transverse => liftCircle L h (z₀ + y 1) ^ 2) :=
        (hContH.comp (continuous_const.add (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 1))).pow 2
      have hC0 : Continuous (fun y : Transverse => y 0 ^ 2) :=
        (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 0).pow 2
      exact (hC1.sub hC0).continuousOn
    have hEqRad : EqOn Jrad.value (fun y : Transverse => liftCircle L h (z₀ + y 1) ^ 2 - y 0 ^ 2)
        (ball (0 : Transverse) R) := fun y hy => by
      rw [Jrad.value_eq hy]
      change mulBilin (liftCircle L h (z₀ + y 1)) (liftCircle L h (z₀ + y 1)) +
          negMulBilin (p0 y) (p0 y) =
        liftCircle L h (z₀ + y 1) ^ 2 - y 0 ^ 2
      simp [mulBilin, negMulBilin, p0]
      ring
    rw [hEqRad.of_subset_closure (closedPatchJets_value_continuousOn Jrad) hContRad
      subset_closure Subset.rfl hw_clos]
    have hMinZ : hmin ≤ liftCircle L h (z₀ + w 1) := hhmin _
    have hW0 : |w 0| ≤ hmin / 4 := by
      have h1 : |w 0| ≤ ‖w‖ := by
        simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le w 0
      exact h1.trans (hw.trans hRh)
    have hSq1 : hmin ^ 2 ≤ liftCircle L h (z₀ + w 1) ^ 2 :=
      (sq_le_sq₀ hhmin_pos.le (hhmin_pos.le.trans hMinZ)).mpr hMinZ
    have hSq0 : w 0 ^ 2 ≤ (hmin / 4) ^ 2 := by
      rw [← sq_abs (w 0)]
      exact (sq_le_sq₀ (abs_nonneg _) (by positivity)).mpr hW0
    dsimp only [c₀]
    nlinarith
  obtain ⟨Jsq, hJsq_b⟩ := hSqrt hConv Jrad hRadLower hJrad_b
  let JcTop := closedPatchJetsConst (isOpen_ball (x := (0 : Transverse)) (ε := R)) (liftCircle L h z₀) j
  have hJcTop_b : HolderBudget JcTop β K_h := by
    refine holderBudget_mono (holderBudget_closedPatchJetsConst isOpen_ball (liftCircle L h z₀) j) ?_
    rw [Real.norm_eq_abs]
    exact holderBudget_abs_le_of_univ Jh hJh z₀
  let negCLM : ℝ →L[ℝ] ℝ := (-1 : ℝ) • ContinuousLinearMap.id ℝ ℝ
  have hNegNorm : ‖negCLM‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun t => ?_
    simp [negCLM]
  let JnegSq := closedPatchJetsCompCLM negCLM Jsq
  have hJnegSq_b : HolderBudget JnegSq β B_sq :=
    holderBudget_mono (holderBudget_closedPatchJetsCompCLM negCLM hJsq_b)
      (mul_le_mul_of_nonneg_right hNegNorm hB_sq0 |>.trans_eq (one_mul _))
  have hFinEq : EqOn
      (fun x : Transverse =>
        liftCircle L h z₀ +
          negCLM (Real.sqrt ((mulBilin (liftCircle L h (z₀ + p1 x)))
            (liftCircle L h (z₀ + p1 x)) + (negMulBilin (p0 x)) (p0 x))))
      (tubeChartHeight h z₀) (ball (0 : Transverse) R) := fun w _ => by
    change liftCircle L h z₀ + (-1 : ℝ) *
        Real.sqrt (liftCircle L h (z₀ + w 1) * liftCircle L h (z₀ + w 1) +
          (-1 : ℝ) * (w 0 * w 0)) =
      tubeChartHeight h z₀ w
    rw [tubeChartHeight, neg_one_mul, neg_one_mul, ← sub_eq_add_neg, ← sub_eq_add_neg,
      ← sq, ← sq]
  let Jfinal := (closedPatchJetsAdd JcTop JnegSq).transfer hFinEq
  refine ⟨Jfinal, holderBudget_transfer (holderBudget_closedPatchJetsAdd hJcTop_b hJnegSq_b),
    fun hL_Jh => ?_⟩
  have hL_hComp : LittleTop JhComp β :=
    littleTop_comp j hConv (mapsTo_univ _ _) JzMap_max Jh JhComp hβ₀ hβ₁ hJzMap_max_b hJh
      hJzMap_max_l hL_Jh
  have hL_hSq : LittleTop JhSq β :=
    littleTop_bilinear j mulBilin 1 zero_le_one hMulNorm hConv JhComp JhComp JhSq
      hβ₀ hβ₁ hJhComp_b hJhComp_b hL_hComp hL_hComp
  have hL_w0Sq : LittleTop Jw0Sq β :=
    littleTop_bilinear j negMulBilin 1 zero_le_one hNegMulNorm hConv Jp0 Jp0 Jw0Sq
      hβ₀ hβ₁ hJp0_b hJp0_b hJp0_lit hJp0_lit
  have hL_rad : LittleTop Jrad β := littleTop_closedPatchJetsAdd hL_hSq hL_w0Sq
  have hL_sq : LittleTop Jsq β :=
    littleTop_sqrt j hConv Jrad Jsq hβ₀ hβ₁ hc₀ hRadLower hJrad_b hL_rad
  have hL_final : LittleTop (closedPatchJetsAdd JcTop JnegSq) β :=
    littleTop_closedPatchJetsAdd (littleTop_closedPatchJetsConst isOpen_ball _ j)
      (littleTop_closedPatchJetsCompCLM negCLM hL_sq)
  exact littleTop_congr (closedPatchJetsAdd JcTop JnegSq) Jfinal hFinEq hL_final

/-- Construct the `BoundaryChart` at the wall point `(θ₀, z₀)`. -/
def tubeBoundaryChart {L : ℝ} {h : AddCircle L → ℝ} {hmin R K_chart β : ℝ}
    (hhmin_pos : 0 < hmin) (hhmin : ∀ z, hmin ≤ h z) (hRh : R ≤ hmin / 4)
    (θ₀ z₀ : ℝ) {j : ℕ}
    (J_a : ClosedPatchJets (ball (0 : Transverse) R) (tubeChartHeight h z₀) j)
    (hBudget : HolderBudget J_a β K_chart) :
    BoundaryChart (liftedTube h) (tubeWallPoint L h (WithLp.toLp 2 ![θ₀, z₀])) R j β K_chart where
  e := tubeFrame θ₀
  a := tubeChartHeight h z₀
  jets := J_a
  budget := hBudget
  domain := by
    let c := tubeWallPoint L h (WithLp.toLp 2 ![θ₀, z₀])
    ext x
    rw [mem_inter_iff, mem_ofPred_eq, and_comm]
    refine and_congr_right fun hxBall => ?_
    let y : Cartesian := rotIsometry (-θ₀) x
    have hcRot : rotIsometry (-θ₀) c = WithLp.toLp 2 ![liftCircle L h z₀, 0, z₀] :=
      rotIsometry_neg_tubeWallPoint h θ₀ z₀
    have hDistY : ‖y - rotIsometry (-θ₀) c‖ < R := by
      rw [← (rotIsometry (-θ₀)).map_sub, LinearIsometryEquiv.norm_map]
      simpa only [mem_ball, dist_eq_norm] using hxBall
    have hY0_diff : |y 0 - liftCircle L h z₀| < R := by
      have h1 : |y 0 - liftCircle L h z₀| ≤ ‖y - rotIsometry (-θ₀) c‖ := by
        have := PiLp.norm_apply_le (y - rotIsometry (-θ₀) c) 0
        simpa only [Real.norm_eq_abs, PiLp.sub_apply, hcRot, Matrix.cons_val_zero] using this
      exact h1.trans_lt hDistY
    have hY0_pos : 0 < y 0 := by
      have hAbs := (abs_lt.mp hY0_diff).1
      have hHz₀ : hmin ≤ liftCircle L h z₀ := hhmin _
      linarith
    have hY1_abs : |y 1| < R := by
      have h1 : |y 1| ≤ ‖y - rotIsometry (-θ₀) c‖ := by
        have := PiLp.norm_apply_le (y - rotIsometry (-θ₀) c) 1
        simpa only [Real.norm_eq_abs, PiLp.sub_apply, hcRot, Matrix.cons_val_one,
          Matrix.cons_val_zero, sub_zero] using this
      exact h1.trans_lt hDistY
    have hHz_pos : 0 < liftCircle L h (x 2) := hhmin_pos.trans_le (hhmin _)
    have hRad_pos : 0 < liftCircle L h (x 2) ^ 2 - y 1 ^ 2 := by
      have h1 : |y 1| ≤ hmin / 4 := hY1_abs.le.trans hRh
      have h2 : y 1 ^ 2 ≤ (hmin / 4) ^ 2 := by
        rw [← sq_abs (y 1)]
        exact (sq_le_sq₀ (abs_nonneg _) (by positivity)).mpr h1
      have h3 : hmin ^ 2 ≤ liftCircle L h (x 2) ^ 2 :=
        (sq_le_sq₀ hhmin_pos.le hHz_pos.le).mpr (hhmin _)
      nlinarith
    have hNormSq : ‖(periodicProjection L x).1‖ ^ 2 = y 0 ^ 2 + y 1 ^ 2 := by
      have hIsom : ‖y‖ ^ 2 = ‖x‖ ^ 2 := by
        rw [(rotIsometry (-θ₀)).norm_map]
      rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq] at hIsom
      have hy2 : y 2 = x 2 := by simp [y]
      rw [EuclideanSpace.real_norm_sq_eq]
      simp only [Fin.sum_univ_three, Fin.sum_univ_two, periodicProjection, Matrix.cons_val_zero,
        Matrix.cons_val_one, hy2] at hIsom ⊢
      linarith
    have hFrame : tubeFrame θ₀ (x - c) =
        WithLp.toLp 2 ![y 1, x 2 - z₀, liftCircle L h z₀ - y 0] := by
      change permIsometry (rotIsometry (-θ₀) (x - c)) = _
      rw [map_sub, hcRot]
      ext i
      fin_cases i <;> simp [y]
    have hHoriz : horizontal (tubeFrame θ₀ (x - c)) = WithLp.toLp 2 ![y 1, x 2 - z₀] := by
      rw [hFrame]; ext i; fin_cases i <;> rfl
    have hLast : (tubeFrame θ₀ (x - c)) 2 = liftCircle L h z₀ - y 0 := by
      rw [hFrame]; rfl
    rw [hHoriz, hLast]
    change ‖(periodicProjection L x).1‖ < liftCircle L h (x 2) ↔
      liftCircle L h z₀ - Real.sqrt (liftCircle L h (z₀ + (x 2 - z₀)) ^ 2 - y 1 ^ 2) <
        liftCircle L h z₀ - y 0
    have hZeq : z₀ + (x 2 - z₀) = x 2 := by ring
    rw [hZeq]
    constructor
    · intro hIn
      have hSq : ‖(periodicProjection L x).1‖ ^ 2 < liftCircle L h (x 2) ^ 2 :=
        (sq_lt_sq₀ (norm_nonneg _) hHz_pos.le).mpr hIn
      rw [hNormSq] at hSq
      have hY0_lt : y 0 < Real.sqrt (liftCircle L h (x 2) ^ 2 - y 1 ^ 2) :=
        Real.lt_sqrt_of_sq_lt (by linarith)
      linarith
    · intro hLt
      have hY0_lt : y 0 < Real.sqrt (liftCircle L h (x 2) ^ 2 - y 1 ^ 2) := by linarith
      have hSqY0 : y 0 ^ 2 < liftCircle L h (x 2) ^ 2 - y 1 ^ 2 := by
        rw [← Real.sqrt_sq hY0_pos.le] at hY0_lt
        exact (Real.sqrt_lt_sqrt_iff (sq_nonneg _)).mp hY0_lt
      have hSq : ‖(periodicProjection L x).1‖ ^ 2 < liftCircle L h (x 2) ^ 2 := by
        rw [hNormSq]; linarith
      exact (sq_lt_sq₀ (norm_nonneg _) hHz_pos.le).mp hSq

private def closedPatchJets_cast {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {U : Set E} {f : E → V} {j m : ℕ}
    (hm : j = m) (J : ClosedPatchJets U f j) : ClosedPatchJets U f m := hm ▸ J

private theorem holderBudget_cast {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {U : Set E} {f : E → V} {j m : ℕ}
    (hm : j = m) {J : ClosedPatchJets U f j} {β B : ℝ} (hB : HolderBudget J β B) :
    HolderBudget (closedPatchJets_cast hm J) β B := by
  subst hm
  exact hB

private theorem littleTop_cast {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {U : Set E} {f : E → V} {j m : ℕ}
    (hm : j = m) {J : ClosedPatchJets U f j} {β : ℝ} (hL : LittleTop J β) :
    LittleTop (closedPatchJets_cast hm J) β := by
  subst hm
  exact hL

/-- Parameter angle-axial coordinates corresponding to horizontal boundary chart point `w`. -/
def tubeChartAngleMap {L : ℝ} (h : AddCircle L → ℝ) (θ₀ z₀ : ℝ) (w : Transverse) : Transverse :=
  WithLp.toLp 2 ![θ₀ + Real.arcsin (w 0 / liftCircle L h (z₀ + w 1)), z₀ + w 1]

/-- Inverse chart map sending angle-axial coordinates `(θ, z)` to horizontal coordinates. -/
def tubeWallToChart {L : ℝ} (h : AddCircle L → ℝ) (θ₀ z₀ : ℝ) (w : Transverse) : Transverse :=
  WithLp.toLp 2 ![liftCircle L h (w 1) * Real.sin (w 0 - θ₀), w 1 - z₀]

theorem tubeBoundaryChart_graphPoint_eq
    {L : ℝ} {h : AddCircle L → ℝ} {hmin R K_chart β : ℝ}
    (hhmin_pos : 0 < hmin) (hhmin : ∀ z, hmin ≤ h z) (hRh : R ≤ hmin / 4)
    (θ₀ z₀ : ℝ) {j : ℕ}
    (J_a : ClosedPatchJets (ball (0 : Transverse) R) (tubeChartHeight h z₀) j)
    (hBudget : HolderBudget J_a β K_chart)
    {w : Transverse} (hw : w ∈ ball (0 : Transverse) R) :
    (tubeBoundaryChart hhmin_pos hhmin hRh θ₀ z₀ J_a hBudget).graphPoint w =
      tubeWallPoint L h (tubeChartAngleMap h θ₀ z₀ w) := by
  have hWnorm : ‖w‖ < R := by simpa only [mem_ball, dist_zero_right] using hw
  have hW0_abs : |w 0| < hmin / 4 := by
    have h0 : |w 0| ≤ ‖w‖ := by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le w 0
    exact (h0.trans_lt hWnorm).trans_le hRh
  have hHz_ge : hmin ≤ liftCircle L h (z₀ + w 1) := hhmin _
  have hHz_pos : 0 < liftCircle L h (z₀ + w 1) := hhmin_pos.trans_le hHz_ge
  have hQ_abs : |w 0 / liftCircle L h (z₀ + w 1)| < 1 / 4 := by
    rw [abs_div, abs_of_pos hHz_pos, div_lt_iff₀ hHz_pos]
    linarith
  have hQ_neg_one : -1 ≤ w 0 / liftCircle L h (z₀ + w 1) := by linarith [(abs_lt.mp hQ_abs).1]
  have hQ_le_one : w 0 / liftCircle L h (z₀ + w 1) ≤ 1 := by linarith [(abs_lt.mp hQ_abs).2]
  set α : ℝ := Real.arcsin (w 0 / liftCircle L h (z₀ + w 1))
  have hSinα : Real.sin α = w 0 / liftCircle L h (z₀ + w 1) :=
    Real.sin_arcsin hQ_neg_one hQ_le_one
  have hCosα : Real.cos α = Real.sqrt (1 - (w 0 / liftCircle L h (z₀ + w 1)) ^ 2) :=
    Real.cos_arcsin _
  have hHsin : liftCircle L h (z₀ + w 1) * Real.sin α = w 0 := by
    rw [hSinα, mul_div_cancel₀ _ hHz_pos.ne']
  have hHcos : liftCircle L h (z₀ + w 1) * Real.cos α =
      Real.sqrt (liftCircle L h (z₀ + w 1) ^ 2 - w 0 ^ 2) := by
    have hQuad : liftCircle L h (z₀ + w 1) ^ 2 * (1 - (w 0 / liftCircle L h (z₀ + w 1)) ^ 2) =
        liftCircle L h (z₀ + w 1) ^ 2 - w 0 ^ 2 := by
      field_simp [hHz_pos.ne']
    calc
      liftCircle L h (z₀ + w 1) * Real.cos α
          = Real.sqrt (liftCircle L h (z₀ + w 1) ^ 2) *
              Real.sqrt (1 - (w 0 / liftCircle L h (z₀ + w 1)) ^ 2) := by
            rw [hCosα, Real.sqrt_sq hHz_pos.le]
      _ = Real.sqrt (liftCircle L h (z₀ + w 1) ^ 2 *
              (1 - (w 0 / liftCircle L h (z₀ + w 1)) ^ 2)) :=
            (Real.sqrt_mul (sq_nonneg _) _).symm
      _ = Real.sqrt (liftCircle L h (z₀ + w 1) ^ 2 - w 0 ^ 2) := by rw [hQuad]
  have hcRot : (rotIsometry (-θ₀)).symm (WithLp.toLp 2 ![liftCircle L h z₀, 0, z₀]) =
      tubeWallPoint L h (WithLp.toLp 2 ![θ₀, z₀]) := by
    have h1 := congrArg (rotIsometry (-θ₀)).symm (rotIsometry_neg_tubeWallPoint h θ₀ z₀)
    simpa only [LinearIsometryEquiv.symm_apply_apply] using h1.symm
  have hGraph :
      (tubeBoundaryChart hhmin_pos hhmin hRh θ₀ z₀ J_a hBudget).graphPoint w =
        (rotIsometry (-θ₀)).symm
          (WithLp.toLp 2 ![Real.sqrt (liftCircle L h (z₀ + w 1) ^ 2 - w 0 ^ 2), w 0, z₀ + w 1]) := by
    change tubeWallPoint L h (WithLp.toLp 2 ![θ₀, z₀]) +
        (tubeFrame θ₀).symm (WithLp.toLp 2 ![w 0, w 1, tubeChartHeight h z₀ w]) = _
    rw [← hcRot]
    change (rotIsometry (-θ₀)).symm (WithLp.toLp 2 ![liftCircle L h z₀, 0, z₀]) +
        (rotIsometry (-θ₀)).symm (permIsometry.symm (WithLp.toLp 2 ![w 0, w 1, tubeChartHeight h z₀ w])) = _
    rw [← map_add]
    congr 1
    ext i
    fin_cases i
    · simp [permIsometry_symm_apply, tubeChartHeight]
    · simp [permIsometry_symm_apply]
    · simp [permIsometry_symm_apply]
  rw [hGraph]
  ext i
  fin_cases i
  · simp [tubeWallPoint, tubeChartAngleMap, Real.cos_neg, Real.sin_neg, Real.cos_add]
    calc
      Real.cos θ₀ * Real.sqrt (liftCircle L h (z₀ + w 1) ^ 2 - w 0 ^ 2) - Real.sin θ₀ * w 0
        = Real.cos θ₀ * (liftCircle L h (z₀ + w 1) * Real.cos α) -
            Real.sin θ₀ * (liftCircle L h (z₀ + w 1) * Real.sin α) := by rw [hHcos, hHsin]
      _ = liftCircle L h (z₀ + w 1) * (Real.cos θ₀ * Real.cos α - Real.sin θ₀ * Real.sin α) := by ring
  · simp [tubeWallPoint, tubeChartAngleMap, Real.cos_neg, Real.sin_neg, Real.sin_add]
    calc
      Real.sin θ₀ * Real.sqrt (liftCircle L h (z₀ + w 1) ^ 2 - w 0 ^ 2) + Real.cos θ₀ * w 0
        = Real.sin θ₀ * (liftCircle L h (z₀ + w 1) * Real.cos α) +
            Real.cos θ₀ * (liftCircle L h (z₀ + w 1) * Real.sin α) := by rw [hHcos, hHsin]
      _ = liftCircle L h (z₀ + w 1) * (Real.sin θ₀ * Real.cos α + Real.cos θ₀ * Real.sin α) := by ring
  · simp [tubeWallPoint, tubeChartAngleMap]

theorem exists_tubeAngleMap_budget {L : ℝ} (hL : 0 < L) {h : AddCircle L → ℝ}
    {hmin R K_h β : ℝ} (hhmin_pos : 0 < hmin) (hhmin : ∀ z, hmin ≤ h z)
    (hR : 0 < R) (hRh : R ≤ hmin / 4) (hβ₀ : 0 ≤ β) (hβ₁ : β < 1)
    (k : ℕ) (Jh : ClosedPatchJets (univ : Set ℝ) (liftCircle L h) (max 2 (k + 1)))
    (hJh : HolderBudget Jh β K_h) :
    ∃ K_ang ≥ 0, ∀ θ₀ z₀ : ℝ, |θ₀| ≤ Real.pi → z₀ ∈ Icc 0 L →
      ∃ J : ClosedPatchJets (ball (0 : Transverse) R) (tubeChartAngleMap h θ₀ z₀) (max 1 k),
        HolderBudget J β K_ang ∧ (LittleTop Jh β → LittleTop J β) := by
  let m : ℕ := max 1 k
  have hm1 : 1 ≤ m := le_max_left 1 k
  have hm_lt : m < max 2 (k + 1) := by
    dsimp only [m]
    rcases k with _ | k
    · norm_num
    · rw [max_eq_right (Nat.succ_pos k)]
      exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right 2 _)
  let Jh_m : ClosedPatchJets (univ : Set ℝ) (liftCircle L h) m := closedPatchJetsOfLe Jh hm_lt.le
  have hJh_m_b : HolderBudget Jh_m β (4 * K_h) :=
    holderBudget_ofLe_convex convex_univ Jh hβ₀ hβ₁.le hJh hm_lt.le
  have hKh0 : 0 ≤ K_h := holderBudget_nonneg hJh
  have hβle : β ≤ 1 := hβ₁.le
  let p0 : Transverse →L[ℝ] ℝ := EuclideanSpace.proj 0
  let p1 : Transverse →L[ℝ] ℝ := EuclideanSpace.proj 1
  have hp0_norm : ‖p0‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w => by
    change |w 0| ≤ 1 * ‖w‖
    rw [one_mul]
    simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le w 0
  have hp1_norm : ‖p1‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w => by
    change |w 1| ≤ 1 * ‖w‖
    rw [one_mul]
    simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le w 1
  let B0 : ℝ := 4 * (1 * R + 1)
  have hB00 : 0 ≤ B0 := by positivity
  let Bz : ℝ := L + B0
  have hBz0 : 0 ≤ Bz := by positivity
  obtain ⟨C_comp_z, hC_comp_z0, hComp_z⟩ := exists_closedPatchJets_comp (E := Transverse) (V := ℝ)
    m β Bz hβ₀ hβle hBz0
  let B_hComp : ℝ := C_comp_z * (4 * K_h)
  have hB_hComp0 : 0 ≤ B_hComp := by positivity
  obtain ⟨B_inv, hB_inv0, hInv⟩ := exists_closedPatchJets_inv (E := Transverse)
    m β hmin B_hComp hβ₀ hβle hhmin_pos hB_hComp0
  obtain ⟨C_bil, hC_bil0, hBil⟩ := exists_closedPatchJets_bilinear (E := Transverse) m
  let B_quot : ℝ := C_bil * 1 * B0 * B_inv
  have hB_quot0 : 0 ≤ B_quot := by positivity
  obtain ⟨B_as, hB_as0, Jas, hJas_b, hJas_l⟩ := exists_arcsin_closedPatchJets m hβ₀ hβ₁
  obtain ⟨C_comp_as, hC_comp_as0, hComp_as⟩ := exists_closedPatchJets_comp (E := Transverse) (V := ℝ)
    m β B_quot hβ₀ hβle hB_quot0
  let B_asComp : ℝ := C_comp_as * B_as
  let B_θ : ℝ := Real.pi + B_asComp
  let e0 : ℝ →L[ℝ] Transverse := ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (WithLp.toLp 2 ![1, 0])
  let e1 : ℝ →L[ℝ] Transverse := ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (WithLp.toLp 2 ![0, 1])
  have he0_norm : ‖e0‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun t => ?_
    have hV : ‖WithLp.toLp 2 (![1, 0] : Fin 2 → ℝ)‖ = 1 := by
      rw [EuclideanSpace.norm_eq]
      simp
    change ‖t • WithLp.toLp 2 (![1, 0] : Fin 2 → ℝ)‖ ≤ 1 * ‖t‖
    rw [norm_smul, hV, mul_one, one_mul]
  have he1_norm : ‖e1‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun t => ?_
    have hV : ‖WithLp.toLp 2 (![0, 1] : Fin 2 → ℝ)‖ = 1 := by
      rw [EuclideanSpace.norm_eq]
      simp
    change ‖t • WithLp.toLp 2 (![0, 1] : Fin 2 → ℝ)‖ ≤ 1 * ‖t‖
    rw [norm_smul, hV, mul_one, one_mul]
  refine ⟨B_θ + Bz, by positivity, fun θ₀ z₀ hθ₀ hz₀ => ?_⟩
  obtain ⟨Jp0, hJp0_bud, hJp0_lit⟩ := exists_clm_closedPatchJets_ball p0 m hR hβ₀ hβ₁
  obtain ⟨Jp1, hJp1_bud, hJp1_lit⟩ := exists_clm_closedPatchJets_ball p1 m hR hβ₀ hβ₁
  have hJp0_b : HolderBudget Jp0 β B0 := holderBudget_mono hJp0_bud
    (mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_right hp0_norm hR.le) hp0_norm) (by norm_num))
  have hJp1_b : HolderBudget Jp1 β B0 := holderBudget_mono hJp1_bud
    (mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_right hp1_norm hR.le) hp1_norm) (by norm_num))
  let Jz₀ := closedPatchJetsConst (isOpen_ball (x := (0 : Transverse)) (ε := R)) z₀ m
  have hJz₀_b : HolderBudget Jz₀ β L := by
    refine holderBudget_mono (holderBudget_closedPatchJetsConst isOpen_ball z₀ m) ?_
    rw [Real.norm_eq_abs, abs_of_nonneg hz₀.1]
    exact hz₀.2
  have hJz₀_l : LittleTop Jz₀ β := littleTop_closedPatchJetsConst isOpen_ball z₀ m
  let JzMap := closedPatchJetsAdd Jz₀ Jp1
  have hJzMap_b : HolderBudget JzMap β Bz := holderBudget_closedPatchJetsAdd hJz₀_b hJp1_b
  have hJzMap_l : LittleTop JzMap β := littleTop_closedPatchJetsAdd hJz₀_l hJp1_lit
  obtain ⟨JzMap_max, hJzMap_max_b, hJzMap_max_l⟩ :=
    exists_closedPatchJets_cast (max_eq_right hm1).symm JzMap hJzMap_b hJzMap_l
  have hConv := convex_ball (0 : Transverse) R
  obtain ⟨JhComp, hJhComp_b⟩ := hComp_z hConv (mapsTo_univ _ _) JzMap_max Jh_m hJzMap_max_b hJh_m_b
  have hMinComp : ∀ w ∈ closure (ball (0 : Transverse) R), hmin ≤ JhComp.value w := by
    intro w hw
    have hw_clos : w ∈ closure (ball (0 : Transverse) R) := hw
    have hContComp : ContinuousOn (fun y : Transverse => liftCircle L h (z₀ + y 1))
        (closure (ball (0 : Transverse) R)) := by
      have hContH : Continuous (liftCircle L h) :=
        continuousOn_univ.mp (Jh.contDiffOn.of_le (by exact_mod_cast le_rfl)).continuousOn
      exact (hContH.comp (continuous_const.add (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 1))).continuousOn
    have hEqComp : EqOn JhComp.value (fun y : Transverse => liftCircle L h (z₀ + y 1))
        (ball (0 : Transverse) R) := fun y hy => JhComp.value_eq hy
    rw [hEqComp.of_subset_closure (closedPatchJets_value_continuousOn JhComp) hContComp
      subset_closure Subset.rfl hw_clos]
    exact hhmin _
  obtain ⟨JhInv, hJhInv_b⟩ := hInv hConv JhComp hMinComp hJhComp_b
  let mulBilin : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := ContinuousLinearMap.mul ℝ ℝ
  have hMulNorm : ∀ a b : ℝ, ‖mulBilin a b‖ ≤ 1 * ‖a‖ * ‖b‖ := fun a b => by simp [mulBilin]
  obtain ⟨Jquot, hJquot_b⟩ := hBil mulBilin 1 zero_le_one hMulNorm hConv Jp0 JhInv
    hβ₀ hβle hJp0_b hJhInv_b
  have hJquot_lit_imp : LittleTop Jh_m β → LittleTop Jquot β := fun hL_Jhm => by
    have hL_hComp : LittleTop JhComp β :=
      littleTop_comp m hConv (mapsTo_univ _ _) JzMap_max Jh_m JhComp hβ₀ hβ₁ hJzMap_max_b hJh_m_b
        hJzMap_max_l hL_Jhm
    have hL_hInv : LittleTop JhInv β :=
      littleTop_inv m hConv JhComp JhInv hβ₀ hβ₁ hhmin_pos hMinComp hJhComp_b hL_hComp
    exact littleTop_bilinear m mulBilin 1 zero_le_one hMulNorm hConv Jp0 JhInv Jquot
      hβ₀ hβ₁ hJp0_b hJhInv_b hJp0_lit hL_hInv
  have hMapBall : MapsTo (fun x : Transverse => mulBilin (p0 x) (liftCircle L h (z₀ + p1 x))⁻¹)
      (ball (0 : Transverse) R) (ball (0 : ℝ) (1 / 2)) := by
    intro w hw
    have hWnorm : ‖w‖ < R := by simpa only [mem_ball, dist_zero_right] using hw
    have hW0_abs : |w 0| < hmin / 4 := by
      have h0 : |w 0| ≤ ‖w‖ := by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le w 0
      exact (h0.trans_lt hWnorm).trans_le hRh
    have hHz_ge : hmin ≤ liftCircle L h (z₀ + w 1) := hhmin _
    have hHz_pos : 0 < liftCircle L h (z₀ + w 1) := hhmin_pos.trans_le hHz_ge
    rw [mem_ball, dist_zero_right, Real.norm_eq_abs]
    change |w 0 * (liftCircle L h (z₀ + w 1))⁻¹| < 1 / 2
    rw [abs_mul, abs_inv, abs_of_pos hHz_pos, ← div_eq_mul_inv, div_lt_iff₀ hHz_pos]
    linarith [hHz_ge]
  let Jquot_max := closedPatchJets_cast (max_eq_right hm1).symm Jquot
  have hJquot_max_b : HolderBudget Jquot_max β B_quot :=
    holderBudget_cast (max_eq_right hm1).symm hJquot_b
  obtain ⟨Jarcsin, hJarcsin_b⟩ := hComp_as hConv hMapBall Jquot_max Jas hJquot_max_b hJas_b
  let Jθ₀ := closedPatchJetsConst (isOpen_ball (x := (0 : Transverse)) (ε := R)) θ₀ m
  have hJθ₀_b : HolderBudget Jθ₀ β Real.pi := by
    refine holderBudget_mono (holderBudget_closedPatchJetsConst isOpen_ball θ₀ m) ?_
    rwa [Real.norm_eq_abs]
  let Jθ := closedPatchJetsAdd Jθ₀ Jarcsin
  have hJθ_b : HolderBudget Jθ β B_θ := holderBudget_closedPatchJetsAdd hJθ₀_b hJarcsin_b
  let Je0 := closedPatchJetsCompCLM e0 Jθ
  have hJe0_b : HolderBudget Je0 β B_θ :=
    holderBudget_mono (holderBudget_closedPatchJetsCompCLM e0 hJθ_b)
      (mul_le_mul_of_nonneg_right he0_norm (by positivity) |>.trans_eq (one_mul _))
  let Je1 := closedPatchJetsCompCLM e1 JzMap
  have hJe1_b : HolderBudget Je1 β Bz :=
    holderBudget_mono (holderBudget_closedPatchJetsCompCLM e1 hJzMap_b)
      (mul_le_mul_of_nonneg_right he1_norm hBz0 |>.trans_eq (one_mul _))
  have hEqAng : EqOn
      (fun w : Transverse =>
        e0 (θ₀ + Real.arcsin (mulBilin (p0 w) (liftCircle L h (z₀ + p1 w))⁻¹)) +
          e1 (z₀ + p1 w))
      (tubeChartAngleMap h θ₀ z₀) (ball (0 : Transverse) R) := by
    intro w _
    ext i
    fin_cases i
    · simp [e0, e1, mulBilin, tubeChartAngleMap, p0, p1, div_eq_mul_inv]
    · simp [e0, e1, tubeChartAngleMap, p1]
  let Jsum := closedPatchJetsAdd Je0 Je1
  let Jfinal := Jsum.transfer hEqAng
  refine ⟨Jfinal, holderBudget_transfer (holderBudget_closedPatchJetsAdd hJe0_b hJe1_b), fun hL_Jh => ?_⟩
  have hL_Jhm : LittleTop Jh_m β :=
    littleTop_of_lt_convex convex_univ Jh hβ₀ hβ₁ hJh hm_lt
  have hL_quot : LittleTop Jquot β := hJquot_lit_imp hL_Jhm
  have hL_quot_max : LittleTop Jquot_max β :=
    littleTop_cast (max_eq_right hm1).symm hL_quot
  have hL_arcsin : LittleTop Jarcsin β :=
    littleTop_comp m hConv hMapBall Jquot_max Jas Jarcsin hβ₀ hβ₁ hJquot_max_b hJas_b
      hL_quot_max hJas_l
  have hL_θ : LittleTop Jθ β :=
    littleTop_closedPatchJetsAdd (littleTop_closedPatchJetsConst isOpen_ball θ₀ m) hL_arcsin
  have hL_sum : LittleTop Jsum β :=
    littleTop_closedPatchJetsAdd (littleTop_closedPatchJetsCompCLM e0 hL_θ)
      (littleTop_closedPatchJetsCompCLM e1 hJzMap_l)
  exact littleTop_congr Jsum Jfinal hEqAng hL_sum

/-- The physical wall parameter patch `wallPatch` is open in `Transverse`. -/
theorem isOpen_wallPatch {U : Set Cartesian} {c : Cartesian} {R : ℝ} {j : ℕ} {β K : ℝ}
    (χ : BoundaryChart U c R j β K) : IsOpen χ.wallPatch := by
  have hContA : ContinuousOn χ.a (ball (0 : Transverse) R) := by
    refine (closedPatchJets_value_continuousOn χ.jets).mono subset_closure |>.congr ?_
    intro w hw
    exact (χ.jets.value_eq hw).symm
  have hContG : ContinuousOn χ.graphPoint (ball (0 : Transverse) R) := by
    refine continuousOn_const.add (χ.e.symm.continuous.comp_continuousOn ?_)
    have hC0 : ContinuousOn (fun w : Transverse => w 0) (ball (0 : Transverse) R) :=
      (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 0).continuousOn
    have hC1 : ContinuousOn (fun w : Transverse => w 1) (ball (0 : Transverse) R) :=
      (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 1).continuousOn
    have hPair : ContinuousOn (fun w : Transverse => (![w 0, w 1, χ.a w] : Fin 3 → ℝ))
        (ball (0 : Transverse) R) := by
      rw [continuousOn_pi]
      intro i
      fin_cases i
      · exact hC0
      · exact hC1
      · exact hContA
    exact (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).symm.toContinuousLinearEquiv.continuous.comp_continuousOn hPair
  rw [isOpen_iff_mem_nhds]
  intro w hw
  have hwBall : w ∈ ball (0 : Transverse) R := hw.1
  have hwG : χ.graphPoint w ∈ ball c R := hw.2
  have hEvBall : ∀ᶠ y in 𝓝 w, y ∈ ball (0 : Transverse) R := isOpen_ball.mem_nhds hwBall
  have hContWithin : ContinuousWithinAt χ.graphPoint (ball (0 : Transverse) R) w := hContG w hwBall
  have hContAt : ContinuousAt χ.graphPoint w :=
    hContWithin.continuousAt (isOpen_ball.mem_nhds hwBall)
  have hEvG : ∀ᶠ y in 𝓝 w, χ.graphPoint y ∈ ball c R :=
    hContAt.preimage_mem_nhds (isOpen_ball.mem_nhds hwG)
  filter_upwards [hEvBall, hEvG] with y hyB hyG
  exact ⟨hyB, hyG⟩

theorem tubeBoundaryChart_traction {L : ℝ} (hL : 0 < L) {h : AddCircle L → ℝ}
    {hmin R K_h β : ℝ} (hhmin_pos : 0 < hmin) (hhmin : ∀ z, hmin ≤ h z)
    (hR : 0 < R) (hRh : R ≤ hmin / 4) (hβ₀ : 0 ≤ β) (hβ₁ : β < 1)
    (k : ℕ) (Jh : ClosedPatchJets (univ : Set ℝ) (liftCircle L h) (max 2 (k + 1)))
    (hJh : HolderBudget Jh β K_h) :
    ∃ C_tr ≥ 0, ∀ (θ₀ z₀ : ℝ) (_hθ₀ : |θ₀| ≤ Real.pi) (_hz₀ : z₀ ∈ Icc 0 L)
      {K_chart : ℝ} (J_a : ClosedPatchJets (ball (0 : Transverse) R) (tubeChartHeight h z₀) (max 2 (k + 1)))
      (hBudget : HolderBudget J_a β K_chart)
      (b₀ : PeriodicSpace L → Cartesian) {Bb : ℝ},
      HolderData (univ : Set Transverse) (liftField L b₀ ∘ tubeWallPoint L h) k β Bb →
        (LocalChart.boundary (tubeBoundaryChart hhmin_pos hhmin hRh θ₀ z₀ J_a hBudget)).TractionData
          (liftField L b₀) k β (C_tr * Bb) ∧
        (1 ≤ k → LittleTop Jh β →
          LittleData (univ : Set Transverse) (liftField L b₀ ∘ tubeWallPoint L h) k β →
          (LocalChart.boundary (tubeBoundaryChart hhmin_pos hhmin hRh θ₀ z₀ J_a hBudget)).TractionLittle
            (liftField L b₀) k) := by
  obtain ⟨K_ang, hKang0, hAng⟩ := exists_tubeAngleMap_budget hL hhmin_pos hhmin hR hRh hβ₀ hβ₁ k Jh hJh
  obtain ⟨C_tr, hCtr0, hComp⟩ := exists_closedPatchJets_comp (E := Transverse) (V := Transverse)
    k β K_ang hβ₀ hβ₁.le hKang0
  refine ⟨C_tr, hCtr0, fun θ₀ z₀ hθ₀ hz₀ K_chart J_a hBudget b₀ Bb hBb => ?_⟩
  obtain ⟨Jang, hJang_b, hJang_l_imp⟩ := hAng θ₀ z₀ hθ₀ hz₀
  obtain ⟨Jb, hJb_b⟩ := hBb
  have hConv := convex_ball (0 : Transverse) R
  obtain ⟨JbBall, hJbBall_b⟩ := hComp hConv (mapsTo_univ _ _) Jang Jb hJang_b hJb_b
  let χ := tubeBoundaryChart hhmin_pos hhmin hRh θ₀ z₀ J_a hBudget
  have hWallOpen : IsOpen χ.wallPatch := isOpen_wallPatch χ
  have hWallSub : χ.wallPatch ⊆ ball (0 : Transverse) R := fun _ hw => hw.1
  have hEqWall : EqOn (fun w => (liftField L b₀ ∘ tubeWallPoint L h) (tubeChartAngleMap h θ₀ z₀ w))
      (liftField L b₀ ∘ χ.graphPoint) χ.wallPatch := fun w hw => by
    dsimp only [Function.comp_apply]
    rw [tubeBoundaryChart_graphPoint_eq hhmin_pos hhmin hRh θ₀ z₀ J_a hBudget hw.1]
  let JbWall := (JbBall.restrict hWallOpen hWallSub).transfer hEqWall
  have hJbWall_b : HolderBudget JbWall β (C_tr * Bb) := by
    obtain ⟨M, H, hB, hSum⟩ := hJbBall_b
    have hBr := hB.restrict hWallOpen hWallSub
    exact ⟨M, H, ⟨hBr.M_nonneg, hBr.H_nonneg, hBr.jet_le, hBr.increment_le⟩, hSum⟩
  refine ⟨⟨JbWall, hJbWall_b⟩, fun hk hL_Jh hL_b => ?_⟩
  obtain ⟨Jb_lit, hJb_lit⟩ := hL_b
  have hL_Jb : LittleTop Jb β :=
    littleTop_congr Jb_lit Jb (fun _ _ => rfl) hJb_lit
  have hL_Jang : LittleTop Jang β := hJang_l_imp hL_Jh
  have hL_JbBall : LittleTop JbBall β :=
    littleTop_comp k hConv (mapsTo_univ _ _) Jang Jb JbBall hβ₀ hβ₁ hJang_b hJb_b hL_Jang hL_Jb
  exact ⟨JbWall, littleTop_congr (JbBall.restrict hWallOpen hWallSub) JbWall hEqWall
    (littleTop_restrict JbBall hL_JbBall hWallOpen hWallSub)⟩

private theorem norm_linear_comb_proj_sq (c₀ c₁ : ℝ) :
    ‖c₀ • (EuclideanSpace.proj 0 : Transverse →L[ℝ] ℝ) +
        c₁ • (EuclideanSpace.proj 1 : Transverse →L[ℝ] ℝ)‖ ^ 2 = c₀ ^ 2 + c₁ ^ 2 := by
  let p0 : Transverse →L[ℝ] ℝ := EuclideanSpace.proj 0
  let p1 : Transverse →L[ℝ] ℝ := EuclideanSpace.proj 1
  let T : Transverse →L[ℝ] ℝ := c₀ • p0 + c₁ • p1
  change ‖T‖ ^ 2 = c₀ ^ 2 + c₁ ^ 2
  have hS : 0 ≤ c₀ ^ 2 + c₁ ^ 2 := by positivity
  have hLe : ‖T‖ ≤ Real.sqrt (c₀ ^ 2 + c₁ ^ 2) := by
    refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun v => ?_
    have hVal : T v = c₀ * v 0 + c₁ * v 1 := by simp [T, p0, p1]
    rw [Real.norm_eq_abs, hVal, ← Real.sqrt_sq (abs_nonneg _), sq_abs,
      ← Real.sqrt_sq (norm_nonneg v), ← Real.sqrt_mul hS]
    refine Real.sqrt_le_sqrt ?_
    have hNorm : ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    rw [hNorm]
    nlinarith [sq_nonneg (c₀ * v 1 - c₁ * v 0)]
  by_cases hZero : c₀ ^ 2 + c₁ ^ 2 = 0
  · have hNorm0 : ‖T‖ ≤ 0 := hLe.trans (by rw [hZero, Real.sqrt_zero])
    have : ‖T‖ = 0 := le_antisymm hNorm0 (norm_nonneg T)
    rw [this, hZero, sq, mul_zero]
  · have hPos : 0 < c₀ ^ 2 + c₁ ^ 2 := lt_of_le_of_ne hS (Ne.symm hZero)
    let v₀ : Transverse := WithLp.toLp 2 ![c₀, c₁]
    have hv₀_sq : ‖v₀‖ ^ 2 = c₀ ^ 2 + c₁ ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
      simp [v₀]
    have hv₀_norm : ‖v₀‖ = Real.sqrt (c₀ ^ 2 + c₁ ^ 2) := by
      rw [← Real.sqrt_sq (norm_nonneg v₀), hv₀_sq]
    have hv₀_pos : 0 < ‖v₀‖ := hv₀_norm ▸ Real.sqrt_pos.mpr hPos
    have hVal0 : ‖T v₀‖ = c₀ ^ 2 + c₁ ^ 2 := by
      have : T v₀ = c₀ ^ 2 + c₁ ^ 2 := by
        simp [T, p0, p1, v₀, sq]
      rw [this, Real.norm_eq_abs, abs_of_nonneg hS]
    have hGe : Real.sqrt (c₀ ^ 2 + c₁ ^ 2) ≤ ‖T‖ := by
      have h1 : Real.sqrt (c₀ ^ 2 + c₁ ^ 2) * ‖v₀‖ = c₀ ^ 2 + c₁ ^ 2 := by
        rw [← hv₀_norm, ← hv₀_sq, sq]
      have h2 := T.le_opNorm v₀
      rw [hVal0, ← h1] at h2
      exact le_of_mul_le_mul_right h2 hv₀_pos
    rw [le_antisymm hLe hGe, Real.sq_sqrt hS]

private theorem fderiv_tubeChartHeight {L : ℝ} {h : AddCircle L → ℝ}
    {hmin R : ℝ} (hhmin_pos : 0 < hmin) (hhmin : ∀ z, hmin ≤ h z) (hRh : R ≤ hmin / 4)
    (hDiffH : Differentiable ℝ (liftCircle L h)) (z₀ : ℝ) {w : Transverse}
    (hw : w ∈ ball (0 : Transverse) R) :
    let S := Real.sqrt (liftCircle L h (z₀ + w 1) ^ 2 - w 0 ^ 2)
    fderiv ℝ (tubeChartHeight h z₀) w =
      (w 0 / S) • (EuclideanSpace.proj 0 : Transverse →L[ℝ] ℝ) +
        (-(liftCircle L h (z₀ + w 1) * deriv (liftCircle L h) (z₀ + w 1) / S)) •
          (EuclideanSpace.proj 1 : Transverse →L[ℝ] ℝ) := by
  intro S
  have hWnorm : ‖w‖ < R := by simpa only [mem_ball, dist_zero_right] using hw
  have hW0_abs : |w 0| < hmin / 4 := by
    have h0 : |w 0| ≤ ‖w‖ := by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le w 0
    exact (h0.trans_lt hWnorm).trans_le hRh
  have hHz_pos : 0 < liftCircle L h (z₀ + w 1) := hhmin_pos.trans_le (hhmin _)
  have hSq1 : hmin ^ 2 ≤ liftCircle L h (z₀ + w 1) ^ 2 :=
    (sq_le_sq₀ hhmin_pos.le hHz_pos.le).mpr (hhmin _)
  have hSq0 : w 0 ^ 2 ≤ (hmin / 4) ^ 2 := by
    rw [← sq_abs (w 0)]
    exact (sq_le_sq₀ (abs_nonneg _) (by positivity)).mpr hW0_abs.le
  have hRad_pos : 0 < liftCircle L h (z₀ + w 1) ^ 2 - w 0 ^ 2 := by nlinarith
  have hS_pos : 0 < S := Real.sqrt_pos.mpr hRad_pos
  let p0 : Transverse →L[ℝ] ℝ := EuclideanSpace.proj 0
  let p1 : Transverse →L[ℝ] ℝ := EuclideanSpace.proj 1
  have hz := (p1.hasFDerivAt (x := w)).const_add z₀
  have hh := (hDiffH (z₀ + w 1)).hasDerivAt.comp_hasFDerivAt w hz
  have hh2 := hh.fun_mul hh
  have hw02 := (p0.hasFDerivAt (x := w)).fun_mul (p0.hasFDerivAt (x := w))
  have hRad := hh2.fun_sub hw02
  have hRad_ne : (liftCircle L h ∘ fun x : Transverse => z₀ + p1 x) w *
      (liftCircle L h ∘ fun x : Transverse => z₀ + p1 x) w - p0 w * p0 w ≠ 0 := by
    change liftCircle L h (z₀ + w 1) * liftCircle L h (z₀ + w 1) - w 0 * w 0 ≠ 0
    simpa only [← pow_two] using hRad_pos.ne'
  have hSqrt := (Real.hasDerivAt_sqrt hRad_ne).comp_hasFDerivAt w hRad
  have hFull := (hSqrt.const_sub (liftCircle L h z₀)).congr_of_eventuallyEq
    (Eventually.of_forall fun y =>
      (by
        change tubeChartHeight h z₀ y =
          liftCircle L h z₀ - Real.sqrt ((liftCircle L h (z₀ + y 1)) * (liftCircle L h (z₀ + y 1)) -
            y 0 * y 0)
        simp only [tubeChartHeight, pow_two] :
        tubeChartHeight h z₀ y =
          liftCircle L h z₀ - Real.sqrt (((liftCircle L h ∘ fun x : Transverse => z₀ + p1 x) y *
            (liftCircle L h ∘ fun x : Transverse => z₀ + p1 x) y) - p0 y * p0 y)))
  refine hFull.fderiv.trans (ContinuousLinearMap.ext fun v => ?_)
  simp only [neg_apply, add_apply, sub_apply, smul_apply, smul_eq_mul, Function.comp_apply]
  rw [show Real.sqrt (liftCircle L h (z₀ + p1 w) * liftCircle L h (z₀ + p1 w) - p0 w * p0 w) = S by
    dsimp only [S, p0, p1]
    simp only [pow_two]
    rfl]
  change -(1 / (2 * S) * (liftCircle L h (z₀ + w 1) * (deriv (liftCircle L h) (z₀ + w 1) * v 1) +
      liftCircle L h (z₀ + w 1) * (deriv (liftCircle L h) (z₀ + w 1) * v 1) -
    (w 0 * v 0 + w 0 * v 0))) =
    (w 0 / S) * v 0 + -(liftCircle L h (z₀ + w 1) * deriv (liftCircle L h) (z₀ + w 1) / S) * v 1
  field_simp [hS_pos.ne']
  ring

private def transversePair : Transverse ≃L[ℝ] ℝ × ℝ :=
  ((WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).trans
    { toFun := fun x => (x 0, x 1)
      invFun := fun x => ![x.1, x.2]
      left_inv := fun x => by funext j; fin_cases j <;> rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }).toContinuousLinearEquiv

private theorem measurePreserving_transversePair :
    MeasurePreserving transversePair (volume : Measure Transverse)
      ((volume : Measure ℝ).prod volume) :=
  (volume_preserving_finTwoArrow ℝ).comp (PiLp.volume_preserving_ofLp (Fin 2))

private theorem transversePair_symm_apply (p : ℝ × ℝ) :
    transversePair.symm p = WithLp.toLp 2 ![p.1, p.2] := rfl

private theorem periodic_deriv {f : ℝ → ℝ} {L : ℝ} (hf : Function.Periodic f L)
    (hDiff : Differentiable ℝ f) (z : ℝ) : deriv f (z + L) = deriv f z := by
  have h1 := ((hDiff (z + L)).hasDerivAt.comp z ((hasDerivAt_id z).add_const L)).deriv
  simp only [Function.comp_def, id_eq, mul_one] at h1
  rw [show (fun x : ℝ => f (x + L)) = f from funext hf] at h1
  exact h1.symm

private theorem hasFDerivAt_tubeWallToChart {L : ℝ} {h : AddCircle L → ℝ}
    (hDiffH : Differentiable ℝ (liftCircle L h)) (θ₀ z₀ : ℝ) (y : Transverse) :
    let vec0 : Transverse := WithLp.toLp 2 ![1, 0]
    let vec1 : Transverse := WithLp.toLp 2 ![0, 1]
    let p0 : Transverse →L[ℝ] ℝ := EuclideanSpace.proj 0
    let p1 : Transverse →L[ℝ] ℝ := EuclideanSpace.proj 1
    let T := ((liftCircle L h (y 1) * Real.cos (y 0 - θ₀)) • p0 +
      (deriv (liftCircle L h) (y 1) * Real.sin (y 0 - θ₀)) • p1).smulRight vec0 + p1.smulRight vec1
    DifferentiableAt ℝ (tubeWallToChart h θ₀ z₀) y ∧
      fderiv ℝ (tubeWallToChart h θ₀ z₀) y = T := by
  intro vec0 vec1 p0 p1 T
  have hSub := (p0.hasFDerivAt (x := y)).sub_const θ₀
  have h0 := (Real.hasDerivAt_sin (y 0 - θ₀)).comp_hasFDerivAt y hSub
  have h1 := (hDiffH (y 1)).hasDerivAt.comp_hasFDerivAt y (p1.hasFDerivAt (x := y))
  have hProd := h1.fun_mul h0
  have hComp0 := hProd.smul_const vec0
  have hComp1 := ((p1.hasFDerivAt (x := y)).sub_const z₀).smul_const vec1
  have hSum := (hComp0.fun_add hComp1).congr_of_eventuallyEq
    (Eventually.of_forall fun x => by
      change tubeWallToChart h θ₀ z₀ x =
        (liftCircle L h (x 1) * Real.sin (x 0 - θ₀)) • vec0 + (x 1 - z₀) • vec1
      ext i
      fin_cases i <;> simp [tubeWallToChart, vec0, vec1])
  refine ⟨hSum.differentiableAt, hSum.fderiv.trans (ContinuousLinearMap.ext fun v => ?_)⟩
  ext i
  simp only [add_apply, ContinuousLinearMap.smulRight_apply, smul_apply, smul_eq_mul,
    PiLp.add_apply, PiLp.smul_apply]
  fin_cases i
  · simp [T, p0, p1, vec0, vec1]; ring
  · simp [T, p0, p1, vec0, vec1]

private theorem det_tubeWallToChart_deriv {L : ℝ} {h : AddCircle L → ℝ}
    (θ₀ : ℝ) (y : Transverse) :
    let vec0 : Transverse := WithLp.toLp 2 ![1, 0]
    let vec1 : Transverse := WithLp.toLp 2 ![0, 1]
    let p0 : Transverse →L[ℝ] ℝ := EuclideanSpace.proj 0
    let p1 : Transverse →L[ℝ] ℝ := EuclideanSpace.proj 1
    let T : Transverse →L[ℝ] Transverse :=
      ((liftCircle L h (y 1) * Real.cos (y 0 - θ₀)) • p0 +
        (deriv (liftCircle L h) (y 1) * Real.sin (y 0 - θ₀)) • p1).smulRight vec0 + p1.smulRight vec1
    T.det = liftCircle L h (y 1) * Real.cos (y 0 - θ₀) := by
  intro vec0 vec1 p0 p1 T
  let b := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  have hb0 : b 0 = vec0 := by
    ext i; fin_cases i <;> simp [b, vec0, EuclideanSpace.basisFun_apply]
  have hb1 : b 1 = vec1 := by
    ext i; fin_cases i <;> simp [b, vec1, EuclideanSpace.basisFun_apply]
  have hT0 : T vec0 = (liftCircle L h (y 1) * Real.cos (y 0 - θ₀)) • vec0 := by
    ext k
    fin_cases k <;> simp [T, vec0, vec1, p0, p1]
  have hT1 : T vec1 = (deriv (liftCircle L h) (y 1) * Real.sin (y 0 - θ₀)) • vec0 + vec1 := by
    ext k
    fin_cases k <;> simp [T, vec0, vec1, p0, p1]
  let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of
    ![![liftCircle L h (y 1) * Real.cos (y 0 - θ₀),
         deriv (liftCircle L h) (y 1) * Real.sin (y 0 - θ₀)],
      ![0, 1]]
  have hM : ∀ i j : Fin 2, LinearMap.toMatrix b b T.toLinearMap i j = M i j := by
    intro i j
    rw [LinearMap.toMatrix_apply, ContinuousLinearMap.coe_coe]
    have hRepr : ∀ v : Transverse, ∀ k : Fin 2, b.repr v k = v k := fun v k => by
      simp [b, EuclideanSpace.basisFun_repr]
    rw [hRepr]
    fin_cases j
    · change (T (b 0)).ofLp i = M i 0
      rw [hb0, hT0]
      fin_cases i <;> simp [M, vec0]
    · change (T (b 1)).ofLp i = M i 1
      rw [hb1, hT1]
      fin_cases i <;> simp [M, vec0, vec1]
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix b, Matrix.ext hM, Matrix.det_fin_two]
  simp [M]

theorem tubeBoundaryChart_wallPairing_eq
    {L : ℝ} [Fact (0 < L)] {h : AddCircle L → ℝ}
    {hmin R K_chart β : ℝ} (hhmin_pos : 0 < hmin) (hhmin : ∀ z, hmin ≤ h z)
    (hRh : R ≤ hmin / 4) (hR_pos : 0 < R) (hRL : 2 * R ≤ L / 2)
    (hDiffH : Differentiable ℝ (liftCircle L h))
    (hContDerivH : Continuous (deriv (liftCircle L h)))
    (θ₀ z₀ : ℝ) {j : ℕ}
    (J_a : ClosedPatchJets (ball (0 : Transverse) R) (tubeChartHeight h z₀) j)
    (hBudget : HolderBudget J_a β K_chart)
    (b₀ : PeriodicSpace L → Cartesian)
    (hb : Continuous (liftField L b₀ ∘ tubeWallPoint L h))
    (ψ : Cartesian → Cartesian)
    (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ)
    (hψs : tsupport ψ ⊆ ball (tubeWallPoint L h (WithLp.toLp 2 ![θ₀, z₀])) R) :
    (tubeBoundaryChart hhmin_pos hhmin hRh θ₀ z₀ J_a hBudget).wallPairing (liftField L b₀) ψ =
      tubeWallPairing L h (liftField L b₀)
        (liftField L (periodizeBallTest (tubeWallPoint L h (WithLp.toLp 2 ![θ₀, z₀])) ψ)) := by
  have hL : 0 < L := Fact.out
  let c := tubeWallPoint L h (WithLp.toLp 2 ![θ₀, z₀])
  let χ := tubeBoundaryChart hhmin_pos hhmin hRh θ₀ z₀ J_a hBudget
  let Φ := tubeWallToChart h θ₀ z₀
  let S_par : Set Transverse :=
    {y : Transverse | y 0 ∈ Ioo (θ₀ - Real.pi) (θ₀ + Real.pi) ∧
      y 1 ∈ Ioo (z₀ - L / 2) (z₀ + L / 2) ∧ tubeWallPoint L h y ∈ ball c R}
  let B_box : Set Transverse :=
    {y : Transverse | y 0 ∈ Ico (θ₀ - Real.pi) (θ₀ + Real.pi) ∧
      y 1 ∈ Ico (z₀ - L / 2) (z₀ + L / 2)}
  let B_open : Set Transverse :=
    {y : Transverse | y 0 ∈ Ioo (θ₀ - Real.pi) (θ₀ + Real.pi) ∧
      y 1 ∈ Ioo (z₀ - L / 2) (z₀ + L / 2)}
  have hContH : Continuous (liftCircle L h) := hDiffH.continuous
  have hContWall : Continuous (tubeWallPoint L h) := by
    have h0 : Continuous (fun y : Transverse => liftCircle L h (y 1) * Real.cos (y 0)) :=
      (hContH.comp (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 1)).mul
        (Real.continuous_cos.comp (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 0))
    have h1 : Continuous (fun y : Transverse => liftCircle L h (y 1) * Real.sin (y 0)) :=
      (hContH.comp (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 1)).mul
        (Real.continuous_sin.comp (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 0))
    have h2 : Continuous (fun y : Transverse => y 1) :=
      PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 1
    have hArr : Continuous (fun y : Transverse =>
        ![liftCircle L h (y 1) * Real.cos (y 0), liftCircle L h (y 1) * Real.sin (y 0), y 1]) := by
      refine continuous_pi fun i => ?_
      fin_cases i <;> assumption
    exact (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).symm.toContinuousLinearEquiv.continuous.comp hArr
  have hS_par_open : IsOpen S_par := by
    dsimp only [S_par]
    exact (isOpen_Ioo.preimage (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 0)).inter
      ((isOpen_Ioo.preimage (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 1)).inter
        (isOpen_ball.preimage hContWall))
  have hRotWall : ∀ y : Transverse, rotIsometry (-θ₀) (tubeWallPoint L h y) =
      WithLp.toLp 2 ![liftCircle L h (y 1) * Real.cos (y 0 - θ₀),
        liftCircle L h (y 1) * Real.sin (y 0 - θ₀), y 1] := by
    intro y
    ext i
    fin_cases i
    · simp [tubeWallPoint, Real.cos_neg, Real.sin_neg, Real.cos_sub]
      ring
    · simp [tubeWallPoint, Real.cos_neg, Real.sin_neg, Real.sin_sub]
      ring
    · simp [tubeWallPoint]
  have hcRot : rotIsometry (-θ₀) c = WithLp.toLp 2 ![liftCircle L h z₀, 0, z₀] :=
    rotIsometry_neg_tubeWallPoint h θ₀ z₀
  have hBoxBall : ∀ y : Transverse, y 0 ∈ Icc (θ₀ - Real.pi) (θ₀ + Real.pi) →
      y 1 ∈ Icc (z₀ - L / 2) (z₀ + L / 2) → tubeWallPoint L h y ∈ ball c R →
      0 < Real.cos (y 0 - θ₀) ∧ y 0 - θ₀ ∈ Ioo (-Real.pi / 2) (Real.pi / 2) ∧
      Φ y ∈ ball (0 : Transverse) R ∧ χ.graphPoint (Φ y) = tubeWallPoint L h y ∧
      tubeChartAngleMap h θ₀ z₀ (Φ y) = y := by
    intro y hyθ hyz hyBall
    have hDistRot : ‖rotIsometry (-θ₀) (tubeWallPoint L h y) - rotIsometry (-θ₀) c‖ < R := by
      rw [← map_sub, LinearIsometryEquiv.norm_map]
      simpa only [mem_ball, dist_eq_norm] using hyBall
    have hDiff0 : |liftCircle L h (y 1) * Real.cos (y 0 - θ₀) - liftCircle L h z₀| < R := by
      have h1 := PiLp.norm_apply_le (rotIsometry (-θ₀) (tubeWallPoint L h y) - rotIsometry (-θ₀) c) 0
      simpa only [Real.norm_eq_abs, PiLp.sub_apply, hRotWall y, hcRot, Matrix.cons_val_zero] using
        h1.trans_lt hDistRot
    have hHcosPos : 0 < liftCircle L h (y 1) * Real.cos (y 0 - θ₀) := by
      have h1 := (abs_lt.mp hDiff0).1
      have hHz₀ : hmin ≤ liftCircle L h z₀ := hhmin _
      linarith [hRh, hHz₀]
    have hHzPos : 0 < liftCircle L h (y 1) := hhmin_pos.trans_le (hhmin _)
    have hCosPos : 0 < Real.cos (y 0 - θ₀) := pos_of_mul_pos_right hHcosPos hHzPos.le
    have hIccDiff : y 0 - θ₀ ∈ Icc (-Real.pi) Real.pi := ⟨by linarith [hyθ.1], by linarith [hyθ.2]⟩
    have hDiffHalf : y 0 - θ₀ ∈ Ioo (-Real.pi / 2) (Real.pi / 2) := by
      constructor
      · by_contra hLe
        have hNeg : -(y 0 - θ₀) ∈ Icc (Real.pi / 2) Real.pi :=
          ⟨by linarith, by linarith [hIccDiff.1]⟩
        have hNonpos : Real.cos (-(y 0 - θ₀)) ≤ 0 := by
          simpa only [Real.cos_pi_div_two] using
            Real.strictAntiOn_cos.antitoneOn ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
              ⟨by linarith [hNeg.1, Real.pi_pos], hNeg.2⟩ hNeg.1
        rw [Real.cos_neg] at hNonpos
        linarith
      · by_contra hLe
        have hPosI : y 0 - θ₀ ∈ Icc (Real.pi / 2) Real.pi := ⟨not_lt.mp hLe, hIccDiff.2⟩
        have hNonpos : Real.cos (y 0 - θ₀) ≤ 0 := by
          simpa only [Real.cos_pi_div_two] using
            Real.strictAntiOn_cos.antitoneOn ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
              ⟨by linarith [hPosI.1, Real.pi_pos], hPosI.2⟩ hPosI.1
        linarith
    have hPhiBall : Φ y ∈ ball (0 : Transverse) R := by
      rw [mem_ball, dist_zero_right]
      have hSqPhi : ‖Φ y‖ ^ 2 ≤ ‖rotIsometry (-θ₀) (tubeWallPoint L h y) - rotIsometry (-θ₀) c‖ ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
          Fin.sum_univ_two, Fin.sum_univ_three]
        simp [Φ, tubeWallToChart, hRotWall y, hcRot]
        nlinarith [sq_nonneg (liftCircle L h (y 1) * Real.cos (y 0 - θ₀) - liftCircle L h z₀)]
      have hNormLe : ‖Φ y‖ ≤ ‖rotIsometry (-θ₀) (tubeWallPoint L h y) - rotIsometry (-θ₀) c‖ :=
        (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hSqPhi
      exact hNormLe.trans_lt hDistRot
    have hAng : tubeChartAngleMap h θ₀ z₀ (Φ y) = y := by
      have hSin : Real.arcsin ((Φ y) 0 / liftCircle L h (z₀ + (Φ y) 1)) = y 0 - θ₀ := by
        change Real.arcsin ((liftCircle L h (y 1) * Real.sin (y 0 - θ₀)) /
            liftCircle L h (z₀ + (y 1 - z₀))) = y 0 - θ₀
        rw [show z₀ + (y 1 - z₀) = y 1 by ring, mul_div_cancel_left₀ _ hHzPos.ne',
          Real.arcsin_sin (by linarith [hDiffHalf.1]) (by linarith [hDiffHalf.2])]
      ext i
      fin_cases i
      · simp [tubeChartAngleMap, hSin]
      · simp [tubeChartAngleMap, Φ, tubeWallToChart]
    have hGraphEq : χ.graphPoint (Φ y) = tubeWallPoint L h y := by
      rw [tubeBoundaryChart_graphPoint_eq hhmin_pos hhmin hRh θ₀ z₀ J_a hBudget hPhiBall, hAng]
    exact ⟨hCosPos, hDiffHalf, hPhiBall, hGraphEq, hAng⟩
  have hS_par_of_box : ∀ y : Transverse, y 0 ∈ Icc (θ₀ - Real.pi) (θ₀ + Real.pi) →
      y 1 ∈ Icc (z₀ - L / 2) (z₀ + L / 2) → tubeWallPoint L h y ∈ ball c R → y ∈ S_par := by
    intro y hyθ hyz hyBall
    obtain ⟨_, hDiffHalf, hPhiBall, _, _⟩ := hBoxBall y hyθ hyz hyBall
    have hY1_abs : |y 1 - z₀| < R := by
      have h1 := PiLp.norm_apply_le (Φ y) 1
      simpa only [Real.norm_eq_abs, Φ, tubeWallToChart, Matrix.cons_val_one, Matrix.cons_val_zero] using
        h1.trans_lt (by simpa only [mem_ball, dist_zero_right] using hPhiBall)
    have hRL_strict : R < L / 2 := by linarith
    refine ⟨⟨by linarith [hDiffHalf.1, Real.pi_pos], by linarith [hDiffHalf.2, Real.pi_pos]⟩,
      ⟨by linarith [(abs_lt.mp hY1_abs).1, hRL_strict],
        by linarith [(abs_lt.mp hY1_abs).2, hRL_strict]⟩, hyBall⟩
  have hImg : Φ '' S_par = χ.wallPatch := by
    ext w
    simp only [mem_image]
    constructor
    · rintro ⟨y, ⟨hyθ, hyz, hyBall⟩, rfl⟩
      obtain ⟨_, _, hPhiBall, hGraphEq, _⟩ := hBoxBall y (Ioo_subset_Icc_self hyθ)
        (Ioo_subset_Icc_self hyz) hyBall
      exact ⟨hPhiBall, hGraphEq.symm ▸ hyBall⟩
    · intro hw
      let y := tubeChartAngleMap h θ₀ z₀ w
      have hWnorm : ‖w‖ < R := by simpa only [mem_ball, dist_zero_right] using hw.1
      have hW0_abs : |w 0| < hmin / 4 := by
        have h0 : |w 0| ≤ ‖w‖ := by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le w 0
        exact (h0.trans_lt hWnorm).trans_le hRh
      have hW1_abs : |w 1| < L / 2 := by
        have h1 : |w 1| ≤ ‖w‖ := by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le w 1
        exact lt_trans (h1.trans_lt hWnorm) (by linarith)
      have hHz_ge : hmin ≤ liftCircle L h (z₀ + w 1) := hhmin _
      have hHz_pos : 0 < liftCircle L h (z₀ + w 1) := hhmin_pos.trans_le hHz_ge
      have hQ_abs : |w 0 / liftCircle L h (z₀ + w 1)| < 1 / 4 := by
        rw [abs_div, abs_of_pos hHz_pos, div_lt_iff₀ hHz_pos]
        linarith
      have hAs_bnd : |Real.arcsin (w 0 / liftCircle L h (z₀ + w 1))| ≤ Real.pi / 2 :=
        abs_le.mpr ⟨Real.neg_pi_div_two_le_arcsin _, Real.arcsin_le_pi_div_two _⟩
      have hyθ : y 0 ∈ Ioo (θ₀ - Real.pi) (θ₀ + Real.pi) := by
        change θ₀ + Real.arcsin (w 0 / liftCircle L h (z₀ + w 1)) ∈ _
        have hPiPos := Real.pi_pos
        exact ⟨by linarith [(abs_le.mp hAs_bnd).1], by linarith [(abs_le.mp hAs_bnd).2]⟩
      have hyz : y 1 ∈ Ioo (z₀ - L / 2) (z₀ + L / 2) := by
        change z₀ + w 1 ∈ _
        exact ⟨by linarith [(abs_lt.mp hW1_abs).1], by linarith [(abs_lt.mp hW1_abs).2]⟩
      have hyBall : tubeWallPoint L h y ∈ ball c R := by
        rw [← tubeBoundaryChart_graphPoint_eq hhmin_pos hhmin hRh θ₀ z₀ J_a hBudget hw.1]
        exact hw.2
      have hPhiY : Φ y = w := by
        have hSin := Real.sin_arcsin
          (by linarith [(abs_lt.mp hQ_abs).1] : -1 ≤ w 0 / liftCircle L h (z₀ + w 1))
          (by linarith [(abs_lt.mp hQ_abs).2] : w 0 / liftCircle L h (z₀ + w 1) ≤ 1)
        ext i
        fin_cases i
        · simp [Φ, tubeWallToChart, y, tubeChartAngleMap, hSin, mul_div_cancel₀ _ hHz_pos.ne']
        · simp [Φ, tubeWallToChart, y, tubeChartAngleMap]
      exact ⟨y, ⟨hyθ, hyz, hyBall⟩, hPhiY⟩
  have hInj : InjOn Φ S_par := by
    intro y₁ hy₁ y₂ hy₂ hEq
    have h1 := (hBoxBall y₁ (Ioo_subset_Icc_self hy₁.1) (Ioo_subset_Icc_self hy₁.2.1) hy₁.2.2).2.2.2.2
    have h2 := (hBoxBall y₂ (Ioo_subset_Icc_self hy₂.1) (Ioo_subset_Icc_self hy₂.2.1) hy₂.2.2).2.2.2.2
    rw [← h1, hEq, h2]
  let F₀ : Transverse → ℝ := fun y =>
    ⟪liftField L b₀ (tubeWallPoint L h y), ψ (tubeWallPoint L h y)⟫_ℝ *
      (liftCircle L h (y 1) * Real.sqrt (1 + deriv (liftCircle L h) (y 1) ^ 2))
  have hWallJac : χ.wallPairing (liftField L b₀) ψ = ∫ y in S_par, F₀ y := by
    rw [BoundaryChart.wallPairing, ← hImg]
    rw [integral_image_eq_integral_abs_det_fderiv_smul volume hS_par_open.measurableSet
      (fun y _ => (hasFDerivAt_tubeWallToChart hDiffH θ₀ z₀ y).1.hasFDerivAt.hasFDerivWithinAt) hInj]
    refine setIntegral_congr_fun hS_par_open.measurableSet fun y hy => ?_
    obtain ⟨hCosPos, _, hPhiBall, hGraphEq, _⟩ :=
      hBoxBall y (Ioo_subset_Icc_self hy.1) (Ioo_subset_Icc_self hy.2.1) hy.2.2
    have hFdPhi : fderiv ℝ Φ y = _ := (hasFDerivAt_tubeWallToChart hDiffH θ₀ z₀ y).2
    have hDet : (fderiv ℝ Φ y).det = liftCircle L h (y 1) * Real.cos (y 0 - θ₀) := by
      rw [hFdPhi]
      exact det_tubeWallToChart_deriv θ₀ y
    have hHzPos : 0 < liftCircle L h (y 1) := hhmin_pos.trans_le (hhmin _)
    have hDetAbs : |(fderiv ℝ Φ y).det| = liftCircle L h (y 1) * Real.cos (y 0 - θ₀) := by
      rw [hDet, abs_of_pos (mul_pos hHzPos hCosPos)]
    have hSrad : Real.sqrt (liftCircle L h (z₀ + (Φ y) 1) ^ 2 - (Φ y) 0 ^ 2) =
        liftCircle L h (y 1) * Real.cos (y 0 - θ₀) := by
      have hQuad : liftCircle L h (z₀ + (Φ y) 1) ^ 2 - (Φ y) 0 ^ 2 =
          (liftCircle L h (y 1) * Real.cos (y 0 - θ₀)) ^ 2 := by
        change liftCircle L h (z₀ + (y 1 - z₀)) ^ 2 - (liftCircle L h (y 1) * Real.sin (y 0 - θ₀)) ^ 2 = _
        rw [show z₀ + (y 1 - z₀) = y 1 by ring]
        calc
          liftCircle L h (y 1) ^ 2 - (liftCircle L h (y 1) * Real.sin (y 0 - θ₀)) ^ 2
            = liftCircle L h (y 1) ^ 2 * (1 - Real.sin (y 0 - θ₀) ^ 2) := by ring
          _ = liftCircle L h (y 1) ^ 2 * Real.cos (y 0 - θ₀) ^ 2 := by
              rw [← Real.cos_sq' (y 0 - θ₀)]
          _ = (liftCircle L h (y 1) * Real.cos (y 0 - θ₀)) ^ 2 := by ring
      rw [hQuad, Real.sqrt_sq (mul_pos hHzPos hCosPos).le]
    have hArea : χ.areaDensity (Φ y) =
        Real.sqrt (1 + deriv (liftCircle L h) (y 1) ^ 2) / Real.cos (y 0 - θ₀) := by
      rw [BoundaryChart.areaDensity]
      have hFda : fderiv ℝ χ.a (Φ y) = _ :=
        fderiv_tubeChartHeight hhmin_pos hhmin hRh hDiffH z₀ hPhiBall
      rw [hFda, norm_linear_comb_proj_sq, hSrad, show z₀ + (Φ y) 1 = y 1 by
        simp [Φ, tubeWallToChart]]
      have hPhi0 : (Φ y) 0 = liftCircle L h (y 1) * Real.sin (y 0 - θ₀) := rfl
      rw [hPhi0]
      have hInnerQuad : 1 + (liftCircle L h (y 1) * Real.sin (y 0 - θ₀) /
            (liftCircle L h (y 1) * Real.cos (y 0 - θ₀))) ^ 2 +
          (-(liftCircle L h (y 1) * deriv (liftCircle L h) (y 1) /
            (liftCircle L h (y 1) * Real.cos (y 0 - θ₀)))) ^ 2 =
          (1 + deriv (liftCircle L h) (y 1) ^ 2) / Real.cos (y 0 - θ₀) ^ 2 := by
        have hcs := Real.cos_sq_add_sin_sq (y 0 - θ₀)
        field_simp [hHzPos.ne', hCosPos.ne']
        linarith
      rw [← add_assoc, hInnerQuad, Real.sqrt_div (by positivity), Real.sqrt_sq hCosPos.le]
    rw [smul_eq_mul, hDetAbs, hGraphEq, hArea]
    dsimp only [F₀]
    field_simp [hCosPos.ne']
  -- Continuity and compact support of `S_par.indicator F₀` on `Transverse`
  have hContF0 : Continuous F₀ := by
    have hCb : Continuous (fun y : Transverse => liftField L b₀ (tubeWallPoint L h y)) := hb
    have hCψ : Continuous (fun y : Transverse => ψ (tubeWallPoint L h y)) :=
      hψ.continuous.comp hContWall
    have hCh : Continuous (fun y : Transverse => liftCircle L h (y 1)) :=
      hContH.comp (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 1)
    have hCdh : Continuous (fun y : Transverse => deriv (liftCircle L h) (y 1)) :=
      hContDerivH.comp (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 1)
    exact (hCb.inner hCψ).mul (hCh.mul (continuous_const.add (hCdh.pow 2)).sqrt)
  let B_clos : Set Transverse :=
    {y : Transverse | y 0 ∈ Icc (θ₀ - Real.pi) (θ₀ + Real.pi) ∧
      y 1 ∈ Icc (z₀ - L / 2) (z₀ + L / 2)}
  have hContG : Continuous (S_par.indicator F₀) := by
    rw [continuous_iff_continuousAt]
    intro y
    by_cases hyS : y ∈ S_par
    · refine (hContF0.continuousAt).congr ?_
      filter_upwards [hS_par_open.mem_nhds hyS] with z hz
      exact (indicator_of_mem hz F₀).symm
    · by_cases hyC : y ∈ B_clos
      · have hyNotBall : tubeWallPoint L h y ∉ ball c R := by
          intro hIn
          exact hyS (hS_par_of_box y hyC.1 hyC.2 hIn)
        have hyNotSupp : tubeWallPoint L h y ∉ tsupport ψ := fun hIn => hyNotBall (hψs hIn)
        have hOpenNot : IsOpen (tubeWallPoint L h ⁻¹' (tsupport ψ)ᶜ) :=
          (isClosed_tsupport ψ).isOpen_compl.preimage hContWall
        refine (continuousAt_const (y := (0 : ℝ))).congr ?_
        filter_upwards [hOpenNot.mem_nhds hyNotSupp] with z hz
        have hψz : ψ (tubeWallPoint L h z) = 0 := image_eq_zero_of_notMem_tsupport hz
        have hF0z : F₀ z = 0 := by simp [F₀, hψz]
        by_cases hzS : z ∈ S_par
        · rw [indicator_of_mem hzS, hF0z]
        · rw [indicator_of_notMem hzS]
      · have hB_clos_closed : IsClosed B_clos :=
          (isClosed_Icc.preimage (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 0)).inter
            (isClosed_Icc.preimage (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 1))
        refine (continuousAt_const (y := (0 : ℝ))).congr ?_
        filter_upwards [hB_clos_closed.isOpen_compl.mem_nhds hyC] with z hz
        have hzNotS : z ∉ S_par := fun hIn => hz ⟨Ioo_subset_Icc_self hIn.1, Ioo_subset_Icc_self hIn.2.1⟩
        exact (indicator_of_notMem hzNotS F₀).symm
  have hCompactB_clos : IsCompact B_clos := by
    have hPre : B_clos = transversePair ⁻¹' (Icc (θ₀ - Real.pi) (θ₀ + Real.pi) ×ˢ
        Icc (z₀ - L / 2) (z₀ + L / 2)) := by
      ext y; rfl
    rw [hPre]
    exact transversePair.toHomeomorph.isCompact_preimage.mpr (isCompact_Icc.prod isCompact_Icc)
  have hSuppG : HasCompactSupport (S_par.indicator F₀) :=
    HasCompactSupport.of_support_subset_isCompact hCompactB_clos fun y hy => by
      have hyS : y ∈ S_par := by
        by_contra hNot
        exact hy (indicator_of_notMem hNot F₀)
      exact ⟨Ioo_subset_Icc_self hyS.1, Ioo_subset_Icc_self hyS.2.1⟩
  have hIntG : Integrable (S_par.indicator F₀) volume :=
    hContG.integrable_of_hasCompactSupport hSuppG
  -- Convert `(∫ y in S_par, F₀ y)` to nested `z` and `θ` integrals over shifted intervals
  let tME : Transverse ≃ᵐ ℝ × ℝ := transversePair.toHomeomorph.toMeasurableEquiv
  have htME_mp : MeasurePreserving tME volume ((volume : Measure ℝ).prod volume) :=
    measurePreserving_transversePair
  let G_pair : ℝ × ℝ → ℝ := fun p => S_par.indicator F₀ (WithLp.toLp 2 ![p.1, p.2])
  have hIntPair : Integrable G_pair volume := by
    have hEmb := htME_mp.symm.integrable_comp_emb tME.symm.measurableEmbedding (g := S_par.indicator F₀)
    exact (hEmb.mpr hIntG).congr (Eventually.of_forall fun p => by
      rw [Function.comp_apply]
      rfl)
  have hTransToFubini : (∫ y in S_par, F₀ y) = ∫ z : ℝ, ∫ θ : ℝ, G_pair (θ, z) := by
    rw [← integral_indicator hS_par_open.measurableSet]
    have hComp := (htME_mp.symm.integral_comp tME.symm.measurableEmbedding
      (S_par.indicator F₀)).symm
    have hP1 : (∫ y : Transverse, S_par.indicator F₀ y) = ∫ p : ℝ × ℝ, G_pair p :=
      hComp.trans (integral_congr_ae (Eventually.of_forall fun p => rfl))
    exact hP1.trans (integral_prod_symm G_pair hIntPair)
  have hOuterIco : (∫ z : ℝ, ∫ θ : ℝ, G_pair (θ, z)) =
      ∫ z in Ico (z₀ - L / 2) (z₀ + L / 2), ∫ θ in Ico (θ₀ - Real.pi) (θ₀ + Real.pi),
        F₀ (WithLp.toLp 2 ![θ, z]) := by
    have hZ0 : ∀ z : ℝ, z ∉ Ico (z₀ - L / 2) (z₀ + L / 2) → (∫ θ : ℝ, G_pair (θ, z)) = 0 := by
      intro z hz
      have hInner0 : ∀ θ : ℝ, G_pair (θ, z) = 0 := fun θ => by
        refine indicator_of_notMem ?_ F₀
        intro hMem
        exact hz (Ioo_subset_Ico_self hMem.2.1)
      simp [hInner0]
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hZ0]
    refine setIntegral_congr_fun measurableSet_Ico fun z hz => ?_
    have hθ0 : ∀ θ : ℝ, θ ∉ Ico (θ₀ - Real.pi) (θ₀ + Real.pi) → G_pair (θ, z) = 0 := by
      intro θ hθ
      refine indicator_of_notMem ?_ F₀
      intro hMem
      exact hθ (Ioo_subset_Ico_self hMem.1)
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hθ0]
    refine setIntegral_congr_fun measurableSet_Ico fun θ hθ => ?_
    by_cases hyS : WithLp.toLp 2 ![θ, z] ∈ S_par
    · exact indicator_of_mem hyS F₀
    · rw [show G_pair (θ, z) = (S_par.indicator F₀) (WithLp.toLp 2 ![θ, z]) from rfl,
        indicator_of_notMem hyS]
      have hyNotBall : tubeWallPoint L h (WithLp.toLp 2 ![θ, z]) ∉ ball c R := fun hIn =>
        hyS (hS_par_of_box _ (Ico_subset_Icc_self hθ) (Ico_subset_Icc_self hz) hIn)
      have hψ0 : ψ (tubeWallPoint L h (WithLp.toLp 2 ![θ, z])) = 0 :=
        image_eq_zero_of_notMem_tsupport fun hIn => hyNotBall (hψs hIn)
      simp [F₀, hψ0]
  -- Replace `ψ` by `liftField L (periodizeBallTest c ψ)` on `z ∈ Ico (z₀ - L / 2) (z₀ + L / 2)`
  let ψ_lift := liftField L (periodizeBallTest c ψ)
  let F_per (z θ : ℝ) : ℝ :=
    ⟪liftField L b₀ (tubeWallPoint L h (WithLp.toLp 2 ![θ, z])),
        ψ_lift (tubeWallPoint L h (WithLp.toLp 2 ![θ, z]))⟫_ℝ *
      (liftCircle L h z * Real.sqrt (1 + deriv (liftCircle L h) z ^ 2))
  have hSwapPsi : (∫ z in Ico (z₀ - L / 2) (z₀ + L / 2),
        ∫ θ in Ico (θ₀ - Real.pi) (θ₀ + Real.pi), F₀ (WithLp.toLp 2 ![θ, z])) =
      ∫ z in Ico (z₀ - L / 2) (z₀ + L / 2),
        ∫ θ in Ico (θ₀ - Real.pi) (θ₀ + Real.pi), F_per z θ := by
    refine setIntegral_congr_fun measurableSet_Ico fun z hz => ?_
    refine setIntegral_congr_fun measurableSet_Ico fun θ _ => ?_
    have hz_c : tubeWallPoint L h (WithLp.toLp 2 ![θ, z]) ∈
        {x : Cartesian | x 2 ∈ Ico (c 2 - L / 2) (c 2 - L / 2 + L)} := by
      change z ∈ Ico (c 2 - L / 2) (c 2 - L / 2 + L)
      have hc2 : c 2 = z₀ := rfl
      rw [hc2]
      exact ⟨hz.1, by linarith [hz.2]⟩
    dsimp only [F₀, F_per, ψ_lift]
    change ⟪liftField L b₀ (tubeWallPoint L h (WithLp.toLp 2 ![θ, z])),
          ψ (tubeWallPoint L h (WithLp.toLp 2 ![θ, z]))⟫_ℝ *
        (liftCircle L h z * Real.sqrt (1 + deriv (liftCircle L h) z ^ 2)) =
      ⟪liftField L b₀ (tubeWallPoint L h (WithLp.toLp 2 ![θ, z])),
          ψ_lift (tubeWallPoint L h (WithLp.toLp 2 ![θ, z]))⟫_ℝ *
        (liftCircle L h z * Real.sqrt (1 + deriv (liftCircle L h) z ^ 2))
    rw [show ψ_lift = liftField L (periodizeBallTest c ψ) from rfl,
      liftField_periodizeBallTest_eqOn ψ hz_c]
  -- Shift `z` from `Ico 0 L` to `Ico (z₀ - L / 2) (z₀ + L / 2)`, then `θ` from `Ico 0 (2π)` to `Ico (θ₀ - π) (θ₀ + π)`
  have hCont_ψ_lift : Continuous ψ_lift :=
    (contDiff_liftField_periodizeBallTest hRL hψ hψc hψs).continuous
  have hContF_per : Continuous (fun p : ℝ × ℝ => F_per p.1 p.2) := by
    have hSwapPair : Continuous (fun p : ℝ × ℝ => WithLp.toLp 2 ![p.2, p.1]) := by
      refine (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).symm.toContinuousLinearEquiv.continuous.comp
        (continuous_pi fun i => ?_)
      fin_cases i
      · exact continuous_snd
      · exact continuous_fst
    have hWallP : Continuous (fun p : ℝ × ℝ => tubeWallPoint L h (WithLp.toLp 2 ![p.2, p.1])) :=
      hContWall.comp hSwapPair
    have hB : Continuous (fun p : ℝ × ℝ => liftField L b₀ (tubeWallPoint L h (WithLp.toLp 2 ![p.2, p.1]))) :=
      hb.comp hSwapPair
    have hP : Continuous (fun p : ℝ × ℝ => ψ_lift (tubeWallPoint L h (WithLp.toLp 2 ![p.2, p.1]))) :=
      hCont_ψ_lift.comp hWallP
    exact (hB.inner hP).mul ((hContH.comp continuous_fst).mul
      (continuous_const.add ((hContDerivH.comp continuous_fst).pow 2)).sqrt)
  have hPerF_θ : ∀ z : ℝ, Function.Periodic (fun θ => F_per z θ) (2 * Real.pi) := by
    intro z θ
    have hW : tubeWallPoint L h (WithLp.toLp 2 ![θ + 2 * Real.pi, z]) =
        tubeWallPoint L h (WithLp.toLp 2 ![θ, z]) := by
      ext i
      fin_cases i
      · change liftCircle L h z * Real.cos (θ + 2 * Real.pi) = liftCircle L h z * Real.cos θ
        rw [Real.cos_add_two_pi]
      · change liftCircle L h z * Real.sin (θ + 2 * Real.pi) = liftCircle L h z * Real.sin θ
        rw [Real.sin_add_two_pi]
      · rfl
    dsimp only [F_per]
    rw [hW]
  have hInnerShift : ∀ z : ℝ, (∫ θ in Ico 0 (2 * Real.pi), F_per z θ) =
      ∫ θ in Ico (θ₀ - Real.pi) (θ₀ + Real.pi), F_per z θ := by
    intro z
    have hContθ : Continuous (fun θ => F_per z θ) :=
      Continuous.comp (g := fun p : ℝ × ℝ => F_per p.1 p.2) (f := fun θ : ℝ => (z, θ))
        hContF_per (continuous_const.prodMk continuous_id)
    rw [integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi),
      ← zero_add (2 * Real.pi), (hPerF_θ z).intervalIntegral_add_eq 0 (θ₀ - Real.pi),
      show (θ₀ - Real.pi) + 2 * Real.pi = θ₀ + Real.pi by ring,
      intervalIntegral.integral_of_le (by linarith [Real.pi_pos] : θ₀ - Real.pi ≤ θ₀ + Real.pi),
      ← integral_Ico_eq_integral_Ioc]
  have hPerF_z : Function.Periodic (fun z => ∫ θ in Ico (θ₀ - Real.pi) (θ₀ + Real.pi), F_per z θ) L := by
    intro z
    refine setIntegral_congr_fun measurableSet_Ico fun θ _ => ?_
    have hLift : liftCircle L h (z + L) = liftCircle L h z := liftCircle_periodic h z
    have hW : tubeWallPoint L h (WithLp.toLp 2 ![θ, z + L]) =
        axialShift (1 • L) (tubeWallPoint L h (WithLp.toLp 2 ![θ, z])) := by
      ext i
      fin_cases i
      · change liftCircle L h (z + L) * Real.cos θ = liftCircle L h z * Real.cos θ + 0
        rw [hLift, add_zero]
      · change liftCircle L h (z + L) * Real.sin θ = liftCircle L h z * Real.sin θ + 0
        rw [hLift, add_zero]
      · change z + L = z + (1 : ℤ) • L
        rw [one_zsmul]
    have hDeriv : deriv (liftCircle L h) (z + L) = deriv (liftCircle L h) z :=
      periodic_deriv (liftCircle_periodic h) hDiffH z
    have hLiftB : liftField L b₀ (axialShift (1 • L) (tubeWallPoint L h (WithLp.toLp 2 ![θ, z]))) =
        liftField L b₀ (tubeWallPoint L h (WithLp.toLp 2 ![θ, z])) := liftField_axialShift b₀ 1 _
    have hLiftPsi : ψ_lift (axialShift (1 • L) (tubeWallPoint L h (WithLp.toLp 2 ![θ, z]))) =
        ψ_lift (tubeWallPoint L h (WithLp.toLp 2 ![θ, z])) := liftField_axialShift _ 1 _
    dsimp only [F_per]
    rw [hW, hLiftB, hLiftPsi, hLift, hDeriv]
  have hIntOuter : IntervalIntegrable (fun z => ∫ θ in Ico (θ₀ - Real.pi) (θ₀ + Real.pi), F_per z θ)
      volume 0 L := by
    have hContOut : Continuous (fun z => ∫ θ in (θ₀ - Real.pi)..(θ₀ + Real.pi), F_per z θ) :=
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hContF_per _ _
    have hEqOut : (fun z => ∫ θ in Ico (θ₀ - Real.pi) (θ₀ + Real.pi), F_per z θ) =
        fun z => ∫ θ in (θ₀ - Real.pi)..(θ₀ + Real.pi), F_per z θ := by
      funext z
      rw [integral_Ico_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos] : θ₀ - Real.pi ≤ θ₀ + Real.pi)]
    rw [hEqOut]
    exact hContOut.intervalIntegrable 0 L
  have hOuterShift : (∫ z in Ico 0 L, ∫ θ in Ico (θ₀ - Real.pi) (θ₀ + Real.pi), F_per z θ) =
      ∫ z in Ico (z₀ - L / 2) (z₀ + L / 2), ∫ θ in Ico (θ₀ - Real.pi) (θ₀ + Real.pi), F_per z θ := by
    rw [integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le hL.le]
    conv_lhs =>
      rw [← zero_add L, hPerF_z.intervalIntegral_add_eq 0 (z₀ - L / 2),
        show (z₀ - L / 2) + L = z₀ + L / 2 by ring]
    rw [intervalIntegral.integral_of_le (by linarith : z₀ - L / 2 ≤ z₀ + L / 2),
      ← integral_Ico_eq_integral_Ioc]
  rw [hWallJac, hTransToFubini, hOuterIco, hSwapPsi, ← hOuterShift]
  refine setIntegral_congr_fun measurableSet_Ico fun z _ => ?_
  exact (hInnerShift z).symm

end TubeBoundaryChart

/-! ## Compact covering of the periodic tube and global `ClosedPatchJets` gluing -/

section TubeCoverGluing

private theorem forceBound_nonneg_liftedTube {L : ℝ} (_hL : 0 < L) {h : AddCircle L → ℝ}
    (_hh : Continuous h) (_hpos : ∀ z, 0 < h z) {β : ℝ} {f : Cartesian → Cartesian}
    {Bf : ℝ} {k : ℕ} (hf : ForceBound (liftedTube h) β f Bf k) : 0 ≤ Bf := by
  cases k with
  | zero => exact hf.1
  | succ _n => exact holderBudget_nonneg hf.choose_spec

private theorem tubeWallPairing_periodizeBallTest_eq_zero {L : ℝ} [Fact (0 < L)]
    {h : AddCircle L → ℝ} (_hh : Continuous h) {c : Cartesian} {R : ℝ}
    (hBall : ball c R ⊆ liftedTube h) (b : Cartesian → Cartesian)
    {ψ : Cartesian → Cartesian} (hψs : tsupport ψ ⊆ ball c R) :
    tubeWallPairing L h b (liftField L (periodizeBallTest c ψ)) = 0 := by
  have hL : 0 < L := Fact.out
  have hZero : ∀ z θ : ℝ, liftField L (periodizeBallTest c ψ)
      (tubeWallPoint L h (WithLp.toLp 2 ![θ, z])) = 0 := by
    intro z θ
    let x := tubeWallPoint L h (WithLp.toLp 2 ![θ, z])
    let n : ℤ := toIcoDiv hL (c 2 - L / 2) (x 2)
    let y := axialShift ((-n) • L) x
    have hyI : y ∈ {w : Cartesian | w 2 ∈ Ico (c 2 - L / 2) (c 2 - L / 2 + L)} := by
      have hMod := toIcoMod_mem_Ico hL (c 2 - L / 2) (x 2)
      have hEq := toIcoMod_add_toIcoDiv_zsmul hL (c 2 - L / 2) (x 2)
      change toIcoMod hL (c 2 - L / 2) (x 2) ∈ Ico (c 2 - L / 2) (c 2 - L / 2 + L) at hMod
      change y 2 ∈ Ico (c 2 - L / 2) (c 2 - L / 2 + L)
      have hy2 : y 2 = x 2 + (-n) • L := by simp [y, axialShift_apply]
      rw [hy2, neg_zsmul, show x 2 + -(n • L) = toIcoMod hL (c 2 - L / 2) (x 2) by linarith]
      exact hMod
    have hxNotTube : x ∉ liftedTube h := by
      intro hxIn
      change ‖(periodicProjection L x).1‖ < liftCircle L h (x 2) at hxIn
      have hNorm : ‖(periodicProjection L x).1‖ = |liftCircle L h z| := by
        have hSq : ‖(periodicProjection L x).1‖ ^ 2 = liftCircle L h z ^ 2 := by
          rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
          have hcs := Real.cos_sq_add_sin_sq θ
          change (liftCircle L h z * Real.cos θ) ^ 2 + (liftCircle L h z * Real.sin θ) ^ 2 = _
          calc
            (liftCircle L h z * Real.cos θ) ^ 2 + (liftCircle L h z * Real.sin θ) ^ 2
              = liftCircle L h z ^ 2 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by ring
            _ = liftCircle L h z ^ 2 := by rw [hcs, mul_one]
        rw [← sq_abs (liftCircle L h z)] at hSq
        exact (sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _)).mp hSq
      have hx2 : x 2 = z := rfl
      rw [hNorm, hx2] at hxIn
      exact absurd hxIn (not_lt_of_ge (le_abs_self _))
    have hyNotTube : y ∉ liftedTube h := fun hyIn =>
      hxNotTube ((mem_liftedTube_axialShift h (-n) x).mp hyIn)
    have hyNotBall : y ∉ ball c R := fun hIn => hyNotTube (hBall hIn)
    have hyNotSupp : y ∉ tsupport ψ := fun hIn => hyNotBall (hψs hIn)
    have hShiftPsi : liftField L (periodizeBallTest c ψ) x =
        liftField L (periodizeBallTest c ψ) y := by
      simpa only [y, ← neg_zsmul] using (liftField_axialShift (periodizeBallTest c ψ) (-n) x).symm
    rw [hShiftPsi, liftField_periodizeBallTest_eqOn ψ hyI, image_eq_zero_of_notMem_tsupport hyNotSupp]
  simp only [tubeWallPairing, hZero, inner_zero_right, zero_mul, integral_zero]

private theorem closure_inter_open_subset {E : Type*} [TopologicalSpace E]
    {U B : Set E} (hB : IsOpen B) : closure U ∩ B ⊆ closure (U ∩ B) := by
  intro x ⟨hxU, hxB⟩
  rw [_root_.mem_closure_iff]
  intro s hs hxs
  obtain ⟨y, ⟨hys, hyB⟩, hyU⟩ := _root_.mem_closure_iff.mp hxU (s ∩ B) (hs.inter hB) ⟨hxs, hxB⟩
  exact ⟨y, hys, hyU, hyB⟩

private theorem iteratedFDerivWithin_eq_jet_shift {L : ℝ} {U V : Set Cartesian}
    (hU : IsOpen U) (hV : IsOpen V) {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] {f g : Cartesian → F} {m : ℕ} (J : ClosedPatchJets V g m)
    {n : ℤ} {x₀ : Cartesian} {O : Set Cartesian} (hO : IsOpen O) (hx₀ : x₀ ∈ O) (hOU : O ⊆ U)
    (hOV : ∀ w ∈ O, axialShift ((-n) • L) w ∈ V)
    (hEq : ∀ w ∈ O, f w = J.value (axialShift ((-n) • L) w))
    {q : ℕ} (hq : q ≤ m) :
    iteratedFDerivWithin ℝ q f U x₀ = J.jet q (axialShift ((-n) • L) x₀) := by
  let a : Cartesian := EuclideanSpace.single 2 ((-n) • L)
  have hx₀U : x₀ ∈ U := hOU hx₀
  have hShiftEq : ∀ w ∈ O, f w = J.value (a + w) := fun w hw => by
    rw [hEq w hw]
    change J.value (w + a) = J.value (a + w)
    rw [add_comm w a]
  rw [iteratedFDerivWithin_of_isOpen q hU hx₀U,
    ← iteratedFDerivWithin_of_isOpen q hO hx₀,
    iteratedFDerivWithin_congr hShiftEq hx₀ q,
    iteratedFDerivWithin_of_isOpen q hO hx₀,
    iteratedFDeriv_comp_add_left]
  have hV_mem : a + x₀ ∈ V := by
    rw [add_comm a x₀]
    exact hOV x₀ hx₀
  rw [← iteratedFDerivWithin_of_isOpen q hV hV_mem,
    iteratedFDerivWithin_congr (fun z hz => J.value_eq hz) hV_mem q,
    ← J.agree q hq hV_mem]
  congr 1
  exact add_comm a x₀

private theorem glue_tube_patch_family
    {L : ℝ} [Fact (0 < L)] {h : AddCircle L → ℝ} (hh : Continuous h) (hpos : ∀ z, 0 < h z)
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {m : ℕ} {β : ℝ} (hβ₀ : 0 ≤ β) (_hβ₁ : β < 1)
    {I : Type} [Fintype I] (c : I → Cartesian) (r : I → ℝ) (hr : ∀ idx, 0 < r idx)
    {δ_step : ℝ} (hδ_pos : 0 < δ_step) (hδ_le : ∀ idx, δ_step ≤ r idx / 2)
    (hCov : {x : Cartesian | x 2 ∈ Icc 0 L ∧ ‖(periodicProjection L x).1‖ ≤ liftCircle L h (x 2)} ⊆
      ⋃ idx, ball (c idx) (r idx / 2))
    (w_per : PeriodicSpace L → F)
    (loc : I → Cartesian → F)
    (J_loc : ∀ idx, ClosedPatchJets (liftedTube h ∩ ball (c idx) (r idx)) (loc idx) m)
    (hAe : ∀ idx, loc idx =ᵐ[volume.restrict (liftedTube h ∩ ball (c idx) (r idx))] liftField L w_per)
    {B_loc : ℝ} (hB_nn : 0 ≤ B_loc) (hBud : ∀ idx, HolderBudget (J_loc idx) β B_loc) :
    ∃ (w_glob : Cartesian → F) (J_glob : ClosedPatchJets (liftedTube h) w_glob m),
      w_glob =ᵐ[volume.restrict (liftedTube h)] liftField L w_per ∧
      HolderBudget J_glob β (((m + 1 : ℝ) + max 1 (2 / δ_step ^ β)) * B_loc) ∧
      ((∀ idx, LittleTop (J_loc idx) β) → LittleTop J_glob β) := by
  have hL : 0 < L := Fact.out
  classical
  let V : I → Set Cartesian := fun idx => liftedTube h ∩ ball (c idx) (r idx)
  have hV_open : ∀ idx, IsOpen (V idx) := fun idx => (isOpen_liftedTube hh).inter isOpen_ball
  let S_per : Set Cartesian :=
    {x : Cartesian | x 2 ∈ Icc 0 L ∧ ‖(periodicProjection L x).1‖ ≤ liftCircle L h (x 2)}
  let shiftDiv : Cartesian → ℤ := fun x => toIcoDiv hL 0 (x 2)
  let shiftPer : Cartesian → Cartesian := fun x => axialShift ((-shiftDiv x) • L) x
  have hShiftPer_mem_S_per : ∀ {x : Cartesian}, x ∈ closure (liftedTube h) → shiftPer x ∈ S_per := by
    intro x hx
    rw [closure_liftedTube hh hpos] at hx
    have hMod := toIcoMod_mem_Ico hL 0 (x 2)
    have hEq := toIcoMod_add_toIcoDiv_zsmul hL 0 (x 2)
    have hz2 : (shiftPer x) 2 = x 2 + (-shiftDiv x) • L := by simp [shiftPer, axialShift_apply]
    have hzMod : (shiftPer x) 2 = toIcoMod hL 0 (x 2) := by
      rw [hz2, neg_zsmul]
      linarith
    have hIcc : (shiftPer x) 2 ∈ Icc 0 L := by
      rw [hzMod]
      simpa only [zero_add] using Ico_subset_Icc_self hMod
    have hProj : periodicProjection L (shiftPer x) = periodicProjection L x :=
      periodicProjection_axialShift L (-shiftDiv x) x
    have hRad : ‖(periodicProjection L (shiftPer x)).1‖ ≤ liftCircle L h ((shiftPer x) 2) := by
      change ‖(periodicProjection L (shiftPer x)).1‖ ≤ h (((shiftPer x) 2 : ℝ) : AddCircle L)
      have hSec : ((periodicProjection L (shiftPer x)).2) = (((shiftPer x) 2 : ℝ) : AddCircle L) := rfl
      have hSecX : ((periodicProjection L x).2) = ((x 2 : ℝ) : AddCircle L) := rfl
      rw [← hSec, hProj, hSecX]
      exact hx
    exact ⟨hIcc, hRad⟩
  let U_cov : Set Cartesian := ⋃ idx, ball (c idx) (r idx / 2)
  let idxOf : ∀ x : Cartesian, shiftPer x ∈ U_cov → I := fun _ hx =>
    Classical.choose (mem_iUnion.mp hx)
  have hIdxOf : ∀ x (hx : shiftPer x ∈ U_cov),
      shiftPer x ∈ ball (c (idxOf x hx)) (r (idxOf x hx) / 2) := fun x hx =>
    Classical.choose_spec (mem_iUnion.mp hx)
  let w_glob : Cartesian → F := fun x =>
    if hx : shiftPer x ∈ U_cov then loc (idxOf x hx) (shiftPer x) else 0
  let jet_glob : ∀ q : ℕ, Cartesian → (Cartesian [×q]→L[ℝ] F) := fun q x =>
    if hx : shiftPer x ∈ U_cov then (J_loc (idxOf x hx)).jet q (shiftPer x) else 0
  have hAeShift : ∀ (n : ℤ) (idx : I),
      volume (axialShift ((-n) • L) ⁻¹' {z ∈ V idx | loc idx z ≠ liftField L w_per z}) = 0 := by
    intro n idx
    let N := {z ∈ V idx | loc idx z ≠ liftField L w_per z}
    have hNull : volume N = 0 := by
      have hAeV := (ae_restrict_iff' (hV_open idx).measurableSet).mp (hAe idx)
      rw [ae_iff] at hAeV
      have hEqN : N = {z | ¬(z ∈ V idx → loc idx z = liftField L w_per z)} := by
        ext z
        simp [N, not_imp]
      rwa [hEqN]
    have hMP := measurePreserving_add_right (volume : Measure Cartesian) (EuclideanSpace.single 2 ((-n) • L))
    exact (hMP.measure_preimage (NullMeasurableSet.of_null hNull)).trans hNull
  have hOverlap : ∀ (n₁ n₂ : ℤ) (idx₁ idx₂ : I) {x : Cartesian},
      x ∈ liftedTube h → axialShift ((-n₁) • L) x ∈ V idx₁ → axialShift ((-n₂) • L) x ∈ V idx₂ →
      loc idx₁ (axialShift ((-n₁) • L) x) = loc idx₂ (axialShift ((-n₂) • L) x) ∧
      ∀ q ≤ m, (J_loc idx₁).jet q (axialShift ((-n₁) • L) x) =
        (J_loc idx₂).jet q (axialShift ((-n₂) • L) x) := by
    intro n₁ n₂ idx₁ idx₂ x hxTube hx₁ hx₂
    let O := liftedTube h ∩ (axialShift ((-n₁) • L) ⁻¹' V idx₁) ∩ (axialShift ((-n₂) • L) ⁻¹' V idx₂)
    have hO_open : IsOpen O :=
      ((isOpen_liftedTube hh).inter ((hV_open idx₁).preimage (continuous_add_const _))).inter
        ((hV_open idx₂).preimage (continuous_add_const _))
    have hxO : x ∈ O := ⟨⟨hxTube, hx₁⟩, hx₂⟩
    have hAe1 : (fun w => loc idx₁ (axialShift ((-n₁) • L) w)) =ᵐ[volume.restrict O] liftField L w_per := by
      refine (ae_restrict_iff' hO_open.measurableSet).mpr ?_
      rw [ae_iff]
      refine measure_mono_null (fun w hw => ?_) (hAeShift n₁ idx₁)
      have hwO : w ∈ O := by
        by_contra hNot
        exact hw (fun hIn => False.elim (hNot hIn))
      have hwNe : loc idx₁ (axialShift ((-n₁) • L) w) ≠ liftField L w_per w := fun hEq => hw (fun _ => hEq)
      refine ⟨hwO.1.2, ?_⟩
      simpa only [liftField_axialShift] using hwNe
    have hAe2 : (fun w => loc idx₂ (axialShift ((-n₂) • L) w)) =ᵐ[volume.restrict O] liftField L w_per := by
      refine (ae_restrict_iff' hO_open.measurableSet).mpr ?_
      rw [ae_iff]
      refine measure_mono_null (fun w hw => ?_) (hAeShift n₂ idx₂)
      have hwO : w ∈ O := by
        by_contra hNot
        exact hw (fun hIn => False.elim (hNot hIn))
      have hwNe : loc idx₂ (axialShift ((-n₂) • L) w) ≠ liftField L w_per w := fun hEq => hw (fun _ => hEq)
      refine ⟨hwO.2, ?_⟩
      simpa only [liftField_axialShift] using hwNe
    have hCont1 : ContinuousOn (fun w => loc idx₁ (axialShift ((-n₁) • L) w)) O := by
      have hContJ : ContinuousOn (loc idx₁) (V idx₁) :=
        ((closedPatchJets_value_continuousOn (J_loc idx₁)).mono subset_closure).congr fun z hz =>
          ((J_loc idx₁).value_eq hz).symm
      exact hContJ.comp (continuous_add_const _).continuousOn fun w hw => hw.1.2
    have hCont2 : ContinuousOn (fun w => loc idx₂ (axialShift ((-n₂) • L) w)) O := by
      have hContJ : ContinuousOn (loc idx₂) (V idx₂) :=
        ((closedPatchJets_value_continuousOn (J_loc idx₂)).mono subset_closure).congr fun z hz =>
          ((J_loc idx₂).value_eq hz).symm
      exact hContJ.comp (continuous_add_const _).continuousOn fun w hw => hw.2
    have hEqO : EqOn (fun w => loc idx₁ (axialShift ((-n₁) • L) w))
        (fun w => loc idx₂ (axialShift ((-n₂) • L) w)) O :=
      eqOn_open_of_ae_eq hO_open hCont1 hCont2 (hAe1.trans hAe2.symm)
    refine ⟨hEqO hxO, fun q hq => ?_⟩
    have hEqVal1 : ∀ w ∈ O, loc idx₁ (axialShift ((-n₁) • L) w) =
        (J_loc idx₁).value (axialShift ((-n₁) • L) w) := fun w hw =>
      ((J_loc idx₁).value_eq hw.1.2).symm
    have hEqVal2 : ∀ w ∈ O, loc idx₁ (axialShift ((-n₁) • L) w) =
        (J_loc idx₂).value (axialShift ((-n₂) • L) w) := fun w hw =>
      (hEqO hw).trans ((J_loc idx₂).value_eq hw.2).symm
    have hJ1 := iteratedFDerivWithin_eq_jet_shift hO_open (hV_open idx₁) (J_loc idx₁)
      hO_open hxO Subset.rfl (fun _ hw => hw.1.2) hEqVal1 hq
    have hJ2 := iteratedFDerivWithin_eq_jet_shift hO_open (hV_open idx₂) (J_loc idx₂)
      hO_open hxO Subset.rfl (fun _ hw => hw.2) hEqVal2 hq
    exact hJ1.symm.trans hJ2
  have hW_mem_V : ∀ {x : Cartesian}, x ∈ liftedTube h →
      ∃ hx : shiftPer x ∈ U_cov, shiftPer x ∈ V (idxOf x hx) := by
    intro x hx
    have hS : shiftPer x ∈ S_per := hShiftPer_mem_S_per (subset_closure hx)
    have hU : shiftPer x ∈ U_cov := hCov hS
    refine ⟨hU, (mem_liftedTube_axialShift h (-shiftDiv x) x).mpr hx, ?_⟩
    exact ball_subset_ball (by linarith [hr (idxOf x hU)]) (hIdxOf x hU)
  have hAgreeOn : ∀ (n : ℤ) (idx : I) {w : Cartesian},
      w ∈ liftedTube h → axialShift ((-n) • L) w ∈ V idx →
      w_glob w = loc idx (axialShift ((-n) • L) w) ∧
      ∀ q ≤ m, jet_glob q w = (J_loc idx).jet q (axialShift ((-n) • L) w) := by
    intro n idx w hwTube hwV
    obtain ⟨hU, hw0⟩ := hW_mem_V hwTube
    have hOv := hOverlap (shiftDiv w) n (idxOf w hU) idx hwTube hw0 hwV
    refine ⟨?_, fun q hq => ?_⟩
    · dsimp only [w_glob]
      rw [dite_eq_left hU]
      exact hOv.1
    · dsimp only [jet_glob]
      rw [dite_eq_left hU]
      exact hOv.2 q hq
  have hContDiff : ContDiffOn ℝ m w_glob (liftedTube h) := by
    intro x hx
    obtain ⟨hU, hx0⟩ := hW_mem_V hx
    let idx := idxOf x hU
    let n := shiftDiv x
    let O := liftedTube h ∩ (axialShift ((-n) • L) ⁻¹' V idx)
    have hO_open : IsOpen O := (isOpen_liftedTube hh).inter ((hV_open idx).preimage (continuous_add_const _))
    have hxO : x ∈ O := ⟨hx, hx0⟩
    have hContV : ContDiffOn ℝ m (fun w => loc idx (axialShift ((-n) • L) w)) O :=
      ((J_loc idx).contDiffOn.of_le (by exact_mod_cast le_rfl)).comp
        ((contDiff_id.add contDiff_const).contDiffOn) (fun _ hw => hw.2)
    have hContO : ContDiffOn ℝ m w_glob O :=
      hContV.congr (fun w hw => (hAgreeOn n idx hw.1 hw.2).1)
    exact ((hContO x hxO).contDiffAt (hO_open.mem_nhds hxO)).contDiffWithinAt
  have hAgree : ∀ q ≤ m, ∀ x ∈ liftedTube h,
      jet_glob q x = iteratedFDerivWithin ℝ q w_glob (liftedTube h) x := by
    intro q hq x hx
    obtain ⟨hU, hx0⟩ := hW_mem_V hx
    let idx := idxOf x hU
    let n := shiftDiv x
    let O := liftedTube h ∩ (axialShift ((-n) • L) ⁻¹' V idx)
    have hO_open : IsOpen O := (isOpen_liftedTube hh).inter ((hV_open idx).preimage (continuous_add_const _))
    have hxO : x ∈ O := ⟨hx, hx0⟩
    have hEqVal : ∀ w ∈ O, w_glob w = (J_loc idx).value (axialShift ((-n) • L) w) := fun w hw =>
      (hAgreeOn n idx hw.1 hw.2).1.trans ((J_loc idx).value_eq hw.2).symm
    have hJetEq := iteratedFDerivWithin_eq_jet_shift (isOpen_liftedTube hh) (hV_open idx)
      (J_loc idx) hO_open hxO (fun _ hw => hw.1) (fun _ hw => hw.2) hEqVal hq
    dsimp only [jet_glob]
    rw [dite_eq_left hU]
    exact hJetEq.symm
  have hExt_jet : ∀ x ∈ closure (liftedTube h),
      ∃ (hx : shiftPer x ∈ U_cov),
        (∀ z ∈ closure (liftedTube h) ∩ ball x δ_step,
          axialShift ((-shiftDiv x) • L) z ∈ closure (V (idxOf x hx)) ∧
          ∀ q ≤ m, jet_glob q z = (J_loc (idxOf x hx)).jet q (axialShift ((-shiftDiv x) • L) z)) := by
    intro x hx
    have hU : shiftPer x ∈ U_cov := hCov (hShiftPer_mem_S_per hx)
    refine ⟨hU, fun z ⟨hzClos, hzBall⟩ => ?_⟩
    let idx := idxOf x hU
    let n := shiftDiv x
    have hBallShift : axialShift ((-n) • L) z ∈ ball (c idx) (r idx) := by
      have hDist1 : dist (axialShift ((-n) • L) z) (shiftPer x) < δ_step := by
        simpa only [dist_eq_norm, shiftPer, axialShift, n, add_sub_add_right_eq_sub] using
          (mem_ball.mp hzBall)
      have hDist2 : dist (shiftPer x) (c idx) < r idx / 2 := mem_ball.mp (hIdxOf x hU)
      exact mem_ball.mpr ((dist_triangle _ _ _).trans_lt (by linarith [hδ_le idx]))
    have hShiftClos : axialShift ((-n) • L) z ∈ closure (liftedTube h) := by
      rw [closure_liftedTube hh hpos] at hzClos ⊢
      have hProj := periodicProjection_axialShift L (-n) z
      have hSec : (periodicProjection L (axialShift ((-n) • L) z)).2 =
          ((axialShift ((-n) • L) z 2 : ℝ) : AddCircle L) := rfl
      have hSecZ : (periodicProjection L z).2 = ((z 2 : ℝ) : AddCircle L) := rfl
      change ‖(periodicProjection L (axialShift ((-n) • L) z)).1‖ ≤
        h (((axialShift ((-n) • L) z 2 : ℝ) : AddCircle L))
      rw [← hSec, hProj, hSecZ]
      exact hzClos
    have hV_clos : axialShift ((-n) • L) z ∈ closure (V idx) :=
      closure_inter_open_subset isOpen_ball ⟨hShiftClos, hBallShift⟩
    refine ⟨hV_clos, fun q hq => ?_⟩
    have hUz : shiftPer z ∈ U_cov := hCov (hShiftPer_mem_S_per hzClos)
    let idxZ := idxOf z hUz
    let nZ := shiftDiv z
    let W_open := ball x δ_step ∩ ball z δ_step
    have hW_open : IsOpen W_open := isOpen_ball.inter isOpen_ball
    let U_int := liftedTube h ∩ W_open
    have hzW : z ∈ W_open := ⟨hzBall, mem_ball_self hδ_pos⟩
    have hzClosInt : z ∈ closure U_int := closure_inter_open_subset hW_open ⟨hzClos, hzW⟩
    have hMap1 : MapsTo (axialShift ((-n) • L)) (closure U_int) (closure (V idx)) := by
      intro w hw
      have hwTube : w ∈ closure (liftedTube h) := closure_mono inter_subset_left hw
      have hwBall : w ∈ closedBall x δ_step := by
        have : closure U_int ⊆ closure (ball x δ_step) :=
          closure_mono (inter_subset_right.trans inter_subset_left)
        rw [closure_ball x hδ_pos.ne'] at this
        exact this hw
      have hDistW : dist (axialShift ((-n) • L) w) (shiftPer x) ≤ δ_step := by
        simpa only [dist_eq_norm, shiftPer, axialShift, n, add_sub_add_right_eq_sub] using
          (mem_closedBall.mp hwBall)
      have hDistC : dist (shiftPer x) (c idx) < r idx / 2 := mem_ball.mp (hIdxOf x hU)
      have hW_ball : axialShift ((-n) • L) w ∈ ball (c idx) (r idx) :=
        mem_ball.mpr ((dist_triangle _ _ _).trans_lt (by linarith [hδ_le idx]))
      have hW_closTube : axialShift ((-n) • L) w ∈ closure (liftedTube h) := by
        rw [closure_liftedTube hh hpos] at hwTube ⊢
        have hProj := periodicProjection_axialShift L (-n) w
        have hSec : (periodicProjection L (axialShift ((-n) • L) w)).2 =
            ((axialShift ((-n) • L) w 2 : ℝ) : AddCircle L) := rfl
        have hSecW : (periodicProjection L w).2 = ((w 2 : ℝ) : AddCircle L) := rfl
        change ‖(periodicProjection L (axialShift ((-n) • L) w)).1‖ ≤
          h (((axialShift ((-n) • L) w 2 : ℝ) : AddCircle L))
        rw [← hSec, hProj, hSecW]
        exact hwTube
      exact closure_inter_open_subset isOpen_ball ⟨hW_closTube, hW_ball⟩
    have hMap2 : MapsTo (axialShift ((-nZ) • L)) (closure U_int) (closure (V idxZ)) := by
      intro w hw
      have hwTube : w ∈ closure (liftedTube h) := closure_mono inter_subset_left hw
      have hwBall : w ∈ closedBall z δ_step := by
        have : closure U_int ⊆ closure (ball z δ_step) :=
          closure_mono (inter_subset_right.trans inter_subset_right)
        rw [closure_ball z hδ_pos.ne'] at this
        exact this hw
      have hDistW : dist (axialShift ((-nZ) • L) w) (shiftPer z) ≤ δ_step := by
        simpa only [dist_eq_norm, shiftPer, axialShift, nZ, add_sub_add_right_eq_sub] using
          (mem_closedBall.mp hwBall)
      have hDistC : dist (shiftPer z) (c idxZ) < r idxZ / 2 := mem_ball.mp (hIdxOf z hUz)
      have hW_ball : axialShift ((-nZ) • L) w ∈ ball (c idxZ) (r idxZ) :=
        mem_ball.mpr ((dist_triangle _ _ _).trans_lt (by linarith [hδ_le idxZ]))
      have hW_closTube : axialShift ((-nZ) • L) w ∈ closure (liftedTube h) := by
        rw [closure_liftedTube hh hpos] at hwTube ⊢
        have hProj := periodicProjection_axialShift L (-nZ) w
        have hSec : (periodicProjection L (axialShift ((-nZ) • L) w)).2 =
            ((axialShift ((-nZ) • L) w 2 : ℝ) : AddCircle L) := rfl
        have hSecW : (periodicProjection L w).2 = ((w 2 : ℝ) : AddCircle L) := rfl
        change ‖(periodicProjection L (axialShift ((-nZ) • L) w)).1‖ ≤
          h (((axialShift ((-nZ) • L) w 2 : ℝ) : AddCircle L))
        rw [← hSec, hProj, hSecW]
        exact hwTube
      exact closure_inter_open_subset isOpen_ball ⟨hW_closTube, hW_ball⟩
    have hC1 : ContinuousOn (fun w => (J_loc idx).jet q (axialShift ((-n) • L) w)) (closure U_int) :=
      ((J_loc idx).continuous q hq).comp (continuous_add_const _).continuousOn hMap1
    have hC2 : ContinuousOn (fun w => (J_loc idxZ).jet q (axialShift ((-nZ) • L) w)) (closure U_int) :=
      ((J_loc idxZ).continuous q hq).comp (continuous_add_const _).continuousOn hMap2
    have hEqU : EqOn (fun w => (J_loc idx).jet q (axialShift ((-n) • L) w))
        (fun w => (J_loc idxZ).jet q (axialShift ((-nZ) • L) w)) U_int := by
      intro w ⟨hwTube, hwBall⟩
      have hwV1 : axialShift ((-n) • L) w ∈ V idx := by
        refine ⟨(mem_liftedTube_axialShift h (-n) w).mpr hwTube, ?_⟩
        have hDist1 : dist (axialShift ((-n) • L) w) (shiftPer x) < δ_step := by
          simpa only [dist_eq_norm, shiftPer, axialShift, n, add_sub_add_right_eq_sub] using
            (mem_ball.mp hwBall.1)
        exact mem_ball.mpr ((dist_triangle _ _ _).trans_lt
          (by linarith [mem_ball.mp (hIdxOf x hU), hδ_le idx]))
      have hwV2 : axialShift ((-nZ) • L) w ∈ V idxZ := by
        refine ⟨(mem_liftedTube_axialShift h (-nZ) w).mpr hwTube, ?_⟩
        have hDist1 : dist (axialShift ((-nZ) • L) w) (shiftPer z) < δ_step := by
          simpa only [dist_eq_norm, shiftPer, axialShift, nZ, add_sub_add_right_eq_sub] using
            (mem_ball.mp hwBall.2)
        exact mem_ball.mpr ((dist_triangle _ _ _).trans_lt
          (by linarith [mem_ball.mp (hIdxOf z hUz), hδ_le idxZ]))
      exact (hOverlap n nZ idx idxZ hwTube hwV1 hwV2).2 q hq
    have hEqZ := hEqU.of_subset_closure hC1 hC2 subset_closure Subset.rfl hzClosInt
    dsimp only [jet_glob]
    rw [dite_eq_left hUz]
    exact hEqZ.symm
  have hContJet : ∀ q ≤ m, ContinuousOn (jet_glob q) (closure (liftedTube h)) := by
    intro q hq x hx
    obtain ⟨hxU, hxLoc⟩ := hExt_jet x hx
    let idx := idxOf x hxU
    let n := shiftDiv x
    have hMap : MapsTo (axialShift ((-n) • L)) (closure (liftedTube h) ∩ ball x δ_step)
        (closure (V idx)) := fun z hz => (hxLoc z hz).1
    have hContShift : ContinuousOn (fun z => (J_loc idx).jet q (axialShift ((-n) • L) z))
        (closure (liftedTube h) ∩ ball x δ_step) :=
      ((J_loc idx).continuous q hq).comp (continuous_add_const _).continuousOn hMap
    have hCw : ContinuousWithinAt (fun z => (J_loc idx).jet q (axialShift ((-n) • L) z))
        (closure (liftedTube h) ∩ ball x δ_step) x :=
      hContShift x ⟨hx, mem_ball_self hδ_pos⟩
    have hCw2 : ContinuousWithinAt (jet_glob q) (closure (liftedTube h) ∩ ball x δ_step) x := by
      refine hCw.congr (fun z hz => (hxLoc z hz).2 q hq) ?_
      exact (hxLoc x ⟨hx, mem_ball_self hδ_pos⟩).2 q hq
    exact (continuousWithinAt_inter'
      (mem_nhdsWithin_of_mem_nhds (isOpen_ball.mem_nhds (mem_ball_self hδ_pos)))).mp hCw2
  let J_glob : ClosedPatchJets (liftedTube h) w_glob m :=
    { isOpen := isOpen_liftedTube hh
      contDiffOn := hContDiff
      jet := jet_glob
      agree := hAgree
      continuous := hContJet }
  have hAeGlob : w_glob =ᵐ[volume.restrict (liftedTube h)] liftField L w_per := by
    refine (ae_restrict_iff' (isOpen_liftedTube hh).measurableSet).mpr (ae_iff.mpr ?_)
    refine measure_mono_null (s := {x : Cartesian | ¬(x ∈ liftedTube h → w_glob x = liftField L w_per x)})
      (t := ⋃ p : ℤ × I, axialShift ((-p.1) • L) ⁻¹' {z ∈ V p.2 | loc p.2 z ≠ liftField L w_per z})
      ?_ (measure_iUnion_null fun p => hAeShift p.1 p.2)
    intro x hx
    have hxTube : x ∈ liftedTube h := by
      by_contra hNot
      exact hx (fun hIn => False.elim (hNot hIn))
    have hxNe : w_glob x ≠ liftField L w_per x := fun hEq => hx (fun _ => hEq)
    obtain ⟨hxU, hx0⟩ := hW_mem_V hxTube
    refine mem_iUnion.mpr ⟨(shiftDiv x, idxOf x hxU), hx0, ?_⟩
    dsimp only [w_glob] at hxNe
    rw [dite_eq_left hxU] at hxNe
    simpa only [liftField_axialShift] using hxNe
  have hBudGlob : HolderBudget J_glob β (((m + 1 : ℝ) + max 1 (2 / δ_step ^ β)) * B_loc) := by
    let M_tot : ℕ → ℝ := fun _ => B_loc
    let H_tot : ℝ := max 1 (2 / δ_step ^ β) * B_loc
    have hH_nn : 0 ≤ H_tot := mul_nonneg (le_trans zero_le_one (le_max_left _ _)) hB_nn
    refine ⟨M_tot, H_tot, ⟨fun _ _ => hB_nn, hH_nn, ?_, ?_⟩, ?_⟩
    · intro q hq x hx
      obtain ⟨hxU, hxLoc⟩ := hExt_jet x hx
      obtain ⟨M_i, H_i, hB_i, hSum_i⟩ := hBud (idxOf x hxU)
      have hMi_le : M_i q ≤ B_loc := by
        have hMnn : ∀ j ∈ Finset.range (m + 1), 0 ≤ M_i j := fun j hj =>
          hB_i.M_nonneg j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
        have := Finset.single_le_sum hMnn (Finset.mem_range.mpr (Nat.lt_succ_of_le hq))
        linarith [hB_i.H_nonneg]
      change ‖jet_glob q x‖ ≤ M_tot q
      rw [(hxLoc x ⟨hx, mem_ball_self hδ_pos⟩).2 q hq]
      exact (hB_i.jet_le q hq _ (hxLoc x ⟨hx, mem_ball_self hδ_pos⟩).1).trans hMi_le
    · intro x hx y hy hxy
      by_cases hNear : dist x y < δ_step
      · obtain ⟨hxU, hxLoc⟩ := hExt_jet x hx
        obtain ⟨M_i, H_i, hB_i, hSum_i⟩ := hBud (idxOf x hxU)
        have hHi_le : H_i ≤ B_loc := by
          have hS : 0 ≤ ∑ j ∈ Finset.range (m + 1), M_i j := Finset.sum_nonneg fun j hj =>
            hB_i.M_nonneg j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
          linarith
        have hyBall : y ∈ ball x δ_step := mem_ball.mpr (by rwa [dist_comm])
        change ‖jet_glob m x - jet_glob m y‖ ≤ H_tot * dist x y ^ β
        rw [(hxLoc x ⟨hx, mem_ball_self hδ_pos⟩).2 m le_rfl,
          (hxLoc y ⟨hy, hyBall⟩).2 m le_rfl]
        have hShiftNe : shiftPer x ≠ axialShift ((-shiftDiv x) • L) y := fun hEq => by
          apply hxy
          change x + EuclideanSpace.single 2 ((-shiftDiv x) • L) =
            y + EuclideanSpace.single 2 ((-shiftDiv x) • L) at hEq
          exact add_right_cancel hEq
        have hInc := hB_i.increment_le _ (hxLoc x ⟨hx, mem_ball_self hδ_pos⟩).1 _
          (hxLoc y ⟨hy, hyBall⟩).1 hShiftNe
        have hDistEq : dist (shiftPer x) (axialShift ((-shiftDiv x) • L) y) = dist x y := by
          simp only [dist_eq_norm, shiftPer, axialShift, add_sub_add_right_eq_sub]
        rw [hDistEq] at hInc
        calc
          ‖(J_loc (idxOf x hxU)).jet m (shiftPer x) -
              (J_loc (idxOf x hxU)).jet m (axialShift ((-shiftDiv x) • L) y)‖
              ≤ H_i * dist x y ^ β := hInc
          _ ≤ B_loc * dist x y ^ β :=
              mul_le_mul_of_nonneg_right hHi_le (Real.rpow_nonneg dist_nonneg _)
          _ = 1 * B_loc * dist x y ^ β := by ring
          _ ≤ H_tot * dist x y ^ β :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right (le_max_left _ _) hB_nn)
                (Real.rpow_nonneg dist_nonneg _)
      · have hFar : δ_step ≤ dist x y := not_lt.mp hNear
        have hPow : δ_step ^ β ≤ dist x y ^ β := Real.rpow_le_rpow hδ_pos.le hFar hβ₀
        have hPowPos : 0 < δ_step ^ β := Real.rpow_pos_of_pos hδ_pos β
        obtain ⟨hxU, hxLoc⟩ := hExt_jet x hx
        obtain ⟨M_x, H_x, hB_x, hSum_x⟩ := hBud (idxOf x hxU)
        have hMx_le : M_x m ≤ B_loc := by
          have hMnn : ∀ j ∈ Finset.range (m + 1), 0 ≤ M_x j := fun j hj =>
            hB_x.M_nonneg j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
          have := Finset.single_le_sum hMnn (Finset.mem_range.mpr (Nat.lt_succ_self m))
          linarith [hB_x.H_nonneg]
        obtain ⟨hyU, hyLoc⟩ := hExt_jet y hy
        obtain ⟨M_y, H_y, hB_y, hSum_y⟩ := hBud (idxOf y hyU)
        have hMy_le : M_y m ≤ B_loc := by
          have hMnn : ∀ j ∈ Finset.range (m + 1), 0 ≤ M_y j := fun j hj =>
            hB_y.M_nonneg j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
          have := Finset.single_le_sum hMnn (Finset.mem_range.mpr (Nat.lt_succ_self m))
          linarith [hB_y.H_nonneg]
        have hNx : ‖J_glob.jet m x‖ ≤ B_loc := by
          change ‖jet_glob m x‖ ≤ B_loc
          rw [(hxLoc x ⟨hx, mem_ball_self hδ_pos⟩).2 m le_rfl]
          exact (hB_x.jet_le m le_rfl _ (hxLoc x ⟨hx, mem_ball_self hδ_pos⟩).1).trans hMx_le
        have hNy : ‖J_glob.jet m y‖ ≤ B_loc := by
          change ‖jet_glob m y‖ ≤ B_loc
          rw [(hyLoc y ⟨hy, mem_ball_self hδ_pos⟩).2 m le_rfl]
          exact (hB_y.jet_le m le_rfl _ (hyLoc y ⟨hy, mem_ball_self hδ_pos⟩).1).trans hMy_le
        calc
          ‖J_glob.jet m x - J_glob.jet m y‖ ≤ ‖J_glob.jet m x‖ + ‖J_glob.jet m y‖ := norm_sub_le _ _
          _ ≤ 2 * B_loc := by linarith
          _ = (2 / δ_step ^ β) * B_loc * δ_step ^ β := by
              field_simp [hPowPos.ne']
          _ ≤ (2 / δ_step ^ β) * B_loc * dist x y ^ β :=
              mul_le_mul_of_nonneg_left hPow (by positivity)
          _ ≤ H_tot * dist x y ^ β :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right (le_max_right _ _) hB_nn)
                (Real.rpow_nonneg dist_nonneg _)
    · simp only [M_tot, Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one,
        H_tot]
      linarith
  refine ⟨w_glob, J_glob, hAeGlob, hBudGlob, fun hL_loc => ?_⟩
  intro ε hε
  choose δ_i hδ_i_pos hMod_i using fun idx : I => hL_loc idx ε hε
  let δ : ℝ := min δ_step (Finset.univ.inf'
    (by
      have hx0 : (0 : Cartesian) ∈ S_per := by
        refine ⟨⟨le_rfl, hL.le⟩, ?_⟩
        have hZero : (periodicProjection L (0 : Cartesian)).1 = 0 := by
          ext i; fin_cases i <;> rfl
        rw [hZero, norm_zero]
        exact (hpos _).le
      obtain ⟨idx0, _⟩ := mem_iUnion.mp (hCov hx0)
      exact ⟨idx0, Finset.mem_univ idx0⟩) δ_i)
  have hδ_min_pos : 0 < δ := by
    refine lt_min hδ_pos ((Finset.lt_inf'_iff _).mpr fun idx _ => hδ_i_pos idx)
  refine ⟨δ, hδ_min_pos, fun x hx y hy hxy => ?_⟩
  have hNear : dist x y < δ_step := hxy.trans_le (min_le_left _ _)
  obtain ⟨hxU, hxLoc⟩ := hExt_jet x hx
  have hyBall : y ∈ ball x δ_step := mem_ball.mpr (by rwa [dist_comm])
  change ‖jet_glob m x - jet_glob m y‖ ≤ ε * dist x y ^ β
  rw [(hxLoc x ⟨hx, mem_ball_self hδ_pos⟩).2 m le_rfl, (hxLoc y ⟨hy, hyBall⟩).2 m le_rfl]
  have hDistEq : dist (shiftPer x) (axialShift ((-shiftDiv x) • L) y) = dist x y := by
    simp only [dist_eq_norm, shiftPer, axialShift, add_sub_add_right_eq_sub]
  have hLtIdx : dist (shiftPer x) (axialShift ((-shiftDiv x) • L) y) < δ_i (idxOf x hxU) := by
    rw [hDistEq]
    exact hxy.trans_le ((min_le_right _ _).trans (Finset.inf'_le _ (Finset.mem_univ _)))
  have hBound := hMod_i (idxOf x hxU) (shiftPer x) (hxLoc x ⟨hx, mem_ball_self hδ_pos⟩).1
    (axialShift ((-shiftDiv x) • L) y) (hxLoc y ⟨hy, hyBall⟩).1 hLtIdx
  rwa [hDistEq] at hBound

end TubeCoverGluing

/-- Periodic `tubeStatement` of Lemma A.5 follows from `localStatement` by covering
one period of the tube with finitely many uniform rotated boundary charts and interior balls. -/
theorem tubeStatement_of_local (hloc : localStatement) : tubeStatement := by
  intro η β hη hβ₀ hβ₁ k L hLfact h Jh hh_pos ⟨K_h, hJh⟩
  have hL : 0 < L := Fact.out
  let hl := liftCircle L h
  have hContH : Continuous hl :=
    continuousOn_univ.mp (Jh.contDiffOn.of_le (by exact_mod_cast le_rfl)).continuousOn
  have hh : Continuous h := continuous_coinduced_dom.mpr hContH
  have hCd2 : ContDiff ℝ 2 hl :=
    contDiffOn_univ.mp (Jh.contDiffOn.of_le (by exact_mod_cast le_max_left 2 (k + 1)))
  have hDiffH : Differentiable ℝ hl := hCd2.differentiable (by decide)
  have hContDerivH : Continuous (deriv hl) := by
    have hDf : Continuous (fderiv ℝ hl) := hCd2.continuous_fderiv (by decide)
    have hEq : deriv hl = fun z => fderiv ℝ hl z 1 := funext fun z => by
      have h1 := ((hDiffH z).hasFDerivAt.comp_hasDerivAt z (hasDerivAt_id z)).deriv
      simpa only [Function.comp_id] using h1
    rw [hEq]
    exact hDf.clm_apply continuous_const
  obtain ⟨zmin, _, hIsMin⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hh.continuousOn
  obtain ⟨zmax, _, hIsMax⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hh.continuousOn
  let hmin : ℝ := h zmin
  let hmax : ℝ := h zmax
  have hhmin_pos : 0 < hmin := hh_pos zmin
  have hhmin : ∀ z, hmin ≤ h z := fun z => hIsMin (mem_univ z)
  have hhmax : ∀ z, h z ≤ hmax := fun z => hIsMax (mem_univ z)
  let R₁ : ℝ := min (hmin / 4) (L / 4)
  have hR₁_pos : 0 < R₁ := lt_min (by positivity) (by positivity)
  have hRh₁ : R₁ ≤ hmin / 4 := min_le_left _ _
  have hRL₁ : 2 * R₁ ≤ L / 2 := by linarith [min_le_right (hmin / 4) (L / 4)]
  let r₁ : ℝ := R₁ / 2
  have hr₁_pos : 0 < r₁ := half_pos hR₁_pos
  have hr₁_lt : r₁ < R₁ := half_lt_self hR₁_pos
  -- Boundary height chart budget & traction budget (uniform over `(θ₀, z₀)`)
  have hj1 : 1 ≤ max 2 (k + 1) := le_trans (by decide : 1 ≤ 2) (le_max_left 2 (k + 1))
  obtain ⟨K_chart, hKchart_nn, hChartBud⟩ := exists_tubeChartHeight_budget hL hhmin_pos hhmin
    hR₁_pos hRh₁ hβ₀.le hβ₁ hj1 Jh hJh
  obtain ⟨C_tr, hCtr0, hTraction⟩ := tubeBoundaryChart_traction hL hhmin_pos hhmin
    hR₁_pos hRh₁ hβ₀.le hβ₁ k Jh hJh
  -- Compact period cell `S_per` and wall `S_wall`
  let S_per : Set Cartesian :=
    {x : Cartesian | x 2 ∈ Icc 0 L ∧ ‖(periodicProjection L x).1‖ ≤ hl (x 2)}
  have hClosed_S_per : IsClosed S_per := by
    refine (isClosed_Icc.preimage (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 2)).inter ?_
    have hContProj : Continuous (fun x : Cartesian => ‖(periodicProjection L x).1‖) := by
      have hArr : Continuous (fun x : Cartesian => (periodicProjection L x).1) :=
        (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).symm.toContinuousLinearEquiv.continuous.comp
          (continuous_pi fun i => by fin_cases i <;> exact PiLp.continuous_apply 2 _ _)
      exact hArr.norm
    exact isClosed_le hContProj (hContH.comp (PiLp.continuous_apply 2 _ 2))
  have hBdd_S_per : S_per ⊆ closedBall (0 : Cartesian) (hmax + L) := by
    intro x ⟨hx2, hxR⟩
    rw [mem_closedBall, dist_zero_right]
    have hSq : ‖x‖ ^ 2 ≤ (hmax + L) ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
      have hNormP : ‖(periodicProjection L x).1‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
        rfl
      have hHmax_ge : hmin ≤ hmax := hhmin zmax
      have hRx : x 0 ^ 2 + x 1 ^ 2 ≤ hmax ^ 2 := by
        rw [← hNormP]
        exact (sq_le_sq₀ (norm_nonneg _) (hhmin_pos.le.trans hHmax_ge)).mpr
          (hxR.trans (hhmax _))
      have hZx : x 2 ^ 2 ≤ L ^ 2 := (sq_le_sq₀ hx2.1 hL.le).mpr hx2.2
      nlinarith [hhmin_pos]
    exact (sq_le_sq₀ (norm_nonneg x) (by linarith [hhmin_pos.le.trans (hhmin zmax)])).mp hSq
  have hCompact_S_per : IsCompact S_per :=
    (isCompact_closedBall (0 : Cartesian) (hmax + L)).of_isClosed_subset hClosed_S_per hBdd_S_per
  let S_wall : Set Cartesian :=
    {x : Cartesian | x ∈ S_per ∧ ‖(periodicProjection L x).1‖ = hl (x 2)}
  have hClosed_S_wall : IsClosed S_wall :=
    hClosed_S_per.inter (isClosed_eq
      ((WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).symm.toContinuousLinearEquiv.continuous.comp
        (continuous_pi fun i => by fin_cases i <;> exact PiLp.continuous_apply 2 _ _)).norm
      (hContH.comp (PiLp.continuous_apply 2 _ 2)))
  have hCompact_S_wall : IsCompact S_wall :=
    hCompact_S_per.of_isClosed_subset hClosed_S_wall fun _ hx => hx.1
  let WallParam := {p : ℝ × ℝ // |p.1| ≤ Real.pi ∧ p.2 ∈ Icc 0 L}
  have hWallCover : S_wall ⊆ ⋃ p : WallParam,
      ball (tubeWallPoint L h (WithLp.toLp 2 ![p.1.1, p.1.2])) (r₁ / 2) := by
    intro x ⟨hxPer, hxEq⟩
    let ζ : ℂ := ⟨x 0, x 1⟩
    have hζNorm : ‖ζ‖ = hl (x 2) := by
      have hC : ‖ζ‖ = ‖(periodicProjection L x).1‖ := by
        have hSq : ‖ζ‖ ^ 2 = ‖(periodicProjection L x).1‖ ^ 2 := by
          rw [Complex.norm_def, Real.sq_sqrt (Complex.normSq_nonneg ζ),
            EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
          simp [ζ, Complex.normSq_apply, periodicProjection, sq]
        exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hSq
      exact hC.trans hxEq
    have hζPos : 0 < ‖ζ‖ := hζNorm.symm ▸ (hhmin_pos.trans_le (hhmin _))
    have hζNe : ζ ≠ 0 := norm_pos_iff.mp hζPos
    let θ := Complex.arg ζ
    have hθAbs : |θ| ≤ Real.pi :=
      abs_le.mpr ⟨(Complex.neg_pi_lt_arg ζ).le, Complex.arg_le_pi ζ⟩
    have hWallPt : tubeWallPoint L h (WithLp.toLp 2 ![θ, x 2]) = x := by
      have hCos := Complex.cos_arg hζNe
      have hSin := Complex.sin_arg ζ
      ext i
      fin_cases i
      · change hl (x 2) * Real.cos θ = x 0
        rw [hCos, ← hζNorm, mul_div_cancel₀ _ hζPos.ne']
      · change hl (x 2) * Real.sin θ = x 1
        rw [hSin, ← hζNorm, mul_div_cancel₀ _ hζPos.ne']
      · rfl
    refine mem_iUnion.mpr ⟨⟨(θ, x 2), hθAbs, hxPer.1⟩, ?_⟩
    rw [hWallPt]
    exact mem_ball_self (half_pos hr₁_pos)
  obtain ⟨t_b, ht_b⟩ := hCompact_S_wall.elim_finite_subcover
    (fun p : WallParam => ball (tubeWallPoint L h (WithLp.toLp 2 ![p.1.1, p.1.2])) (r₁ / 2))
    (fun _ => isOpen_ball) hWallCover
  let N_b : ℕ := t_b.card
  let p_b : Fin N_b → WallParam := fun i => (t_b.equivFin.symm i).1
  let θ_b : Fin N_b → ℝ := fun i => (p_b i).1.1
  let z_b : Fin N_b → ℝ := fun i => (p_b i).1.2
  let c_b : Fin N_b → Cartesian := fun i => tubeWallPoint L h (WithLp.toLp 2 ![θ_b i, z_b i])
  have hS_wall_fin : S_wall ⊆ ⋃ i : Fin N_b, ball (c_b i) (r₁ / 2) := by
    intro x hx
    obtain ⟨p, hp, hxp⟩ := mem_iUnion₂.mp (ht_b hx)
    refine mem_iUnion.mpr ⟨t_b.equivFin ⟨p, hp⟩, ?_⟩
    simpa only [c_b, θ_b, z_b, p_b, Equiv.symm_apply_apply] using hxp
  -- Compact interior remainder `S_int := S_per \ ⋃ i, ball (c_b i) (r₁ / 2)`
  let S_int : Set Cartesian := S_per \ ⋃ i : Fin N_b, ball (c_b i) (r₁ / 2)
  have hCompact_S_int : IsCompact S_int :=
    hCompact_S_per.diff (isOpen_iUnion fun _ => isOpen_ball)
  have hS_int_sub : S_int ⊆ liftedTube h := by
    intro x ⟨hxPer, hxNotB⟩
    have hNe : ‖(periodicProjection L x).1‖ ≠ hl (x 2) := fun hEq =>
      hxNotB (hS_wall_fin ⟨hxPer, hEq⟩)
    exact lt_of_le_of_ne hxPer.2 hNe
  choose ρ hρ_pos hρ_sub using fun x : {x : Cartesian // x ∈ S_int} =>
    Metric.isOpen_iff.mp (isOpen_liftedTube hh) x.1 (hS_int_sub x.2)
  obtain ⟨t_ρ, ht_ρ⟩ := hCompact_S_int.elim_finite_subcover
    (fun x : {x : Cartesian // x ∈ S_int} => ball x.1 (ρ x / 2)) (fun _ => isOpen_ball)
    fun y hy => mem_iUnion.mpr ⟨⟨y, hy⟩, mem_ball_self (half_pos (hρ_pos ⟨y, hy⟩))⟩
  let R_int : ℝ := if hne : t_ρ.Nonempty then t_ρ.inf' hne (fun x => ρ x / 2) else 1
  have hR_int_pos : 0 < R_int := by
    dsimp only [R_int]
    split_ifs with hne
    · exact (Finset.lt_inf'_iff hne).mpr fun x _ => half_pos (hρ_pos x)
    · exact zero_lt_one
  let R₂ : ℝ := min R₁ R_int
  have hR₂_pos : 0 < R₂ := lt_min hR₁_pos hR_int_pos
  have hRL₂ : 2 * R₂ ≤ L / 2 := by linarith [min_le_left R₁ R_int]
  let r₂ : ℝ := R₂ / 2
  have hr₂_pos : 0 < r₂ := half_pos hR₂_pos
  have hr₂_lt : r₂ < R₂ := half_lt_self hR₂_pos
  have hS_int_ball_sub : ∀ y ∈ S_int, ball y R₂ ⊆ liftedTube h := by
    intro y hy z hz
    obtain ⟨x₀, hx₀, hyBall⟩ := mem_iUnion₂.mp (ht_ρ hy)
    have hne : t_ρ.Nonempty := ⟨x₀, hx₀⟩
    have hR₂_le : R₂ ≤ ρ x₀ / 2 := by
      refine (min_le_right R₁ R_int).trans ?_
      dsimp only [R_int]
      rw [dite_eq_left hne]
      exact Finset.inf'_le (fun x => ρ x / 2) hx₀
    have hDist : dist z x₀.1 < ρ x₀ :=
      (dist_triangle z y x₀.1).trans_lt (by linarith [mem_ball.mp hz, mem_ball.mp hyBall])
    exact hρ_sub x₀ (mem_ball.mpr hDist)
  obtain ⟨t_int, ht_int⟩ := hCompact_S_int.elim_finite_subcover
    (fun x : {x : Cartesian // x ∈ S_int} => ball x.1 (r₂ / 2)) (fun _ => isOpen_ball)
    fun y hy => mem_iUnion.mpr ⟨⟨y, hy⟩, mem_ball_self (half_pos hr₂_pos)⟩
  let N_int : ℕ := t_int.card
  let c_int : Fin N_int → Cartesian := fun j => (t_int.equivFin.symm j).1.1
  have hSub_int : ∀ j : Fin N_int, ball (c_int j) R₂ ⊆ liftedTube h := fun j =>
    hS_int_ball_sub _ (t_int.equivFin.symm j).1.2
  have hS_int_fin : S_int ⊆ ⋃ j : Fin N_int, ball (c_int j) (r₂ / 2) := by
    intro x hx
    obtain ⟨p, hp, hxp⟩ := mem_iUnion₂.mp (ht_int hx)
    refine mem_iUnion.mpr ⟨t_int.equivFin ⟨p, hp⟩, ?_⟩
    simpa only [c_int, Equiv.symm_apply_apply] using hxp
  -- Two uniform calls to `localStatement`: boundary `(r₁, R₁, K_chart)` and interior `(r₂, R₂, 0)`
  obtain ⟨C_b, hCb0, hloc_b⟩ := hloc η β hη hβ₀ hβ₁ k r₁ R₁ K_chart hr₁_pos hr₁_lt
  obtain ⟨C_int, hCint0, hloc_int⟩ := hloc η β hη hβ₀ hβ₁ k r₂ R₂ 0 hr₂_pos hr₂_lt
  let δ_step : ℝ := min (r₁ / 2) (r₂ / 2)
  have hδ_pos : 0 < δ_step := lt_min (half_pos hr₁_pos) (half_pos hr₂_pos)
  let C_scale : ℝ := max 2 C_tr
  let C_max : ℝ := max C_b C_int
  let C_glue_u : ℝ := ((k + 1 : ℕ) + 1 : ℝ) + max 1 (2 / δ_step ^ β)
  let C_glue_p : ℝ := (k + 1 : ℝ) + max 1 (2 / δ_step ^ β)
  let C_tot : ℝ := (C_glue_u + C_glue_p) * (C_max * C_scale)
  have hCscale_ge2 : 2 ≤ C_scale := le_max_left 2 C_tr
  have hCscale_ge1 : 1 ≤ C_scale := by linarith
  have hCmax0 : 0 ≤ C_max := le_trans hCb0 (le_max_left _ _)
  have hCgu0 : 0 ≤ C_glue_u := by positivity
  have hCgp0 : 0 ≤ C_glue_p := by positivity
  refine ⟨C_tot, mul_nonneg (add_nonneg hCgu0 hCgp0) (mul_nonneg hCmax0 (by linarith)), ?_⟩
  intro u G p f Φ d b Bf BΦ Bd Bb hSol hf hΦ hd hb
  have hBf0 : 0 ≤ Bf := forceBound_nonneg_liftedTube hL hh hh_pos hf
  have hBΦ0 : 0 ≤ BΦ := holderBudget_nonneg hΦ.choose_spec
  have hBd0 : 0 ≤ Bd := holderBudget_nonneg hd.choose_spec
  have hBb0 : 0 ≤ Bb := holderBudget_nonneg hb.choose_spec
  have hL2u0 : 0 ≤ l2Norm (fundamentalTube h) (liftField L u) := ENNReal.toReal_nonneg
  have hL2p0 : 0 ≤ l2Norm (fundamentalTube h) (liftField L p) := ENNReal.toReal_nonneg
  have hContB_clean : Continuous (liftField L b ∘ tubeWallPoint L h) :=
    continuousOn_univ.mp (((closedPatchJets_value_continuousOn hb.choose).mono subset_closure).congr
      fun w _ => (hb.choose.value_eq (mem_univ w)).symm)
  -- Boundary patches
  have hBdryPatches : ∀ i : Fin N_b,
      ∃ (ub : Cartesian → Cartesian) (pb : Cartesian → ℝ) (Bub Bpb : ℝ),
        ub =ᵐ[volume.restrict (liftedTube h ∩ ball (c_b i) r₁)] liftField L u ∧
        pb =ᵐ[volume.restrict (liftedTube h ∩ ball (c_b i) r₁)] liftField L p ∧
        HolderData (liftedTube h ∩ ball (c_b i) r₁) ub (k + 1) β Bub ∧
        HolderData (liftedTube h ∩ ball (c_b i) r₁) pb k β Bpb ∧
        Bub + Bpb ≤ C_b * (Bf + BΦ + Bd + C_tr * Bb +
          2 * l2Norm (fundamentalTube h) (liftField L u) +
          2 * l2Norm (fundamentalTube h) (liftField L p)) ∧
        (1 ≤ k → LittleTop Jh β → ForceLittle (liftedTube h) β (liftField L f) k →
          LittleData (liftedTube h) (liftField L Φ) k β →
          LittleData (liftedTube h) (liftField L d) k β →
          LittleData (univ : Set Transverse) (liftField L b ∘ tubeWallPoint L h) k β →
          LittleData (liftedTube h ∩ ball (c_b i) r₁) ub (k + 1) β ∧
          LittleData (liftedTube h ∩ ball (c_b i) r₁) pb k β) := by
    intro i
    obtain ⟨J_a, hJa_b, hJa_l⟩ := hChartBud (z_b i) (p_b i).2.2
    let χb := tubeBoundaryChart hhmin_pos hhmin hRh₁ (θ_b i) (z_b i) J_a hJa_b
    let χ := LocalChart.boundary χb
    have hWallEq : ∀ ψ : Cartesian → Cartesian, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
        tsupport ψ ⊆ ball (c_b i) R₁ →
        χ.wallPairing (liftField L b) ψ =
          tubeWallPairing L h (liftField L b) (liftField L (periodizeBallTest (c_b i) ψ)) :=
      fun ψ hψ hψc hψs => tubeBoundaryChart_wallPairing_eq hhmin_pos hhmin hRh₁ hR₁_pos hRL₁
        hDiffH hContDerivH (θ_b i) (z_b i) J_a hJa_b b hContB_clean ψ hψ hψc hψs
    have hLocSol := localWeakSolution_of_tube hh hRL₁ hSol hf hΦ hWallEq
    have hF_r := forceBound_restrict (V := liftedTube h ∩ ball (c_b i) R₁)
      (isOpen_liftedTube hh |>.inter isOpen_ball) inter_subset_left hf
    have hΦ_r := holderData_restrict (V := liftedTube h ∩ ball (c_b i) R₁)
      (isOpen_liftedTube hh |>.inter isOpen_ball) inter_subset_left hΦ
    have hd_r := holderData_restrict (V := liftedTube h ∩ ball (c_b i) R₁)
      (isOpen_liftedTube hh |>.inter isOpen_ball) inter_subset_left hd
    obtain ⟨hTrData, hTrLit⟩ := hTraction (θ_b i) (z_b i) (p_b i).2.1 (p_b i).2.2 J_a hJa_b b hb
    obtain ⟨ub, pb, Bub, Bpb, haeu, haep, hBub, hBpb, hSum, hLit⟩ :=
      hloc_b (liftedTube h) (c_b i) χ (liftField L u) (liftField L G) (liftField L p)
        (liftField L f) (liftField L Φ) (liftField L d) (liftField L b)
        Bf BΦ Bd (C_tr * Bb) hLocSol hF_r hΦ_r hd_r hTrData
    have hl2u := l2Norm_liftedTube_inter_ball_le hL hRL₁ (c := c_b i) hSol.velocity_memLp
    have hl2p := l2Norm_liftedTube_inter_ball_le hL hRL₁ (c := c_b i) hSol.pressure_memLp
    have hSum' : Bub + Bpb ≤ C_b * (Bf + BΦ + Bd + C_tr * Bb +
        2 * l2Norm (fundamentalTube h) (liftField L u) +
        2 * l2Norm (fundamentalTube h) (liftField L p)) :=
      hSum.trans (mul_le_mul_of_nonneg_left (by linarith) hCb0)
    refine ⟨ub, pb, Bub, Bpb, haeu, haep, hBub, hBpb, hSum', fun hk hL_Jh hLf hLΦ hLd hLb => ?_⟩
    exact hLit hk (hJa_l hL_Jh)
      (forceLittle_restrict (isOpen_liftedTube hh |>.inter isOpen_ball) inter_subset_left hLf)
      (littleData_restrict (isOpen_liftedTube hh |>.inter isOpen_ball) inter_subset_left hLΦ)
      (littleData_restrict (isOpen_liftedTube hh |>.inter isOpen_ball) inter_subset_left hLd)
      (hTrLit hk hL_Jh hLb)
  -- Interior patches
  have hIntPatches : ∀ j : Fin N_int,
      ∃ (ui : Cartesian → Cartesian) (pi : Cartesian → ℝ) (Bui Bpi : ℝ),
        ui =ᵐ[volume.restrict (liftedTube h ∩ ball (c_int j) r₂)] liftField L u ∧
        pi =ᵐ[volume.restrict (liftedTube h ∩ ball (c_int j) r₂)] liftField L p ∧
        HolderData (liftedTube h ∩ ball (c_int j) r₂) ui (k + 1) β Bui ∧
        HolderData (liftedTube h ∩ ball (c_int j) r₂) pi k β Bpi ∧
        Bui + Bpi ≤ C_int * (Bf + BΦ + Bd + Bb +
          2 * l2Norm (fundamentalTube h) (liftField L u) +
          2 * l2Norm (fundamentalTube h) (liftField L p)) ∧
        (1 ≤ k → ForceLittle (liftedTube h) β (liftField L f) k →
          LittleData (liftedTube h) (liftField L Φ) k β →
          LittleData (liftedTube h) (liftField L d) k β →
          LittleData (liftedTube h ∩ ball (c_int j) r₂) ui (k + 1) β ∧
          LittleData (liftedTube h ∩ ball (c_int j) r₂) pi k β) := by
    intro j
    let χ : LocalChart (liftedTube h) (c_int j) R₂ (max 2 (k + 1)) β 0 :=
      LocalChart.interior (hSub_int j)
    have hWallEq : ∀ ψ : Cartesian → Cartesian, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
        tsupport ψ ⊆ ball (c_int j) R₂ →
        χ.wallPairing (liftField L b) ψ =
          tubeWallPairing L h (liftField L b) (liftField L (periodizeBallTest (c_int j) ψ)) :=
      fun ψ _ _ hψs => (tubeWallPairing_periodizeBallTest_eq_zero hh (hSub_int j) _ hψs).symm
    have hLocSol := localWeakSolution_of_tube hh hRL₂ hSol hf hΦ hWallEq
    have hF_r := forceBound_restrict (V := liftedTube h ∩ ball (c_int j) R₂)
      (isOpen_liftedTube hh |>.inter isOpen_ball) inter_subset_left hf
    have hΦ_r := holderData_restrict (V := liftedTube h ∩ ball (c_int j) R₂)
      (isOpen_liftedTube hh |>.inter isOpen_ball) inter_subset_left hΦ
    have hd_r := holderData_restrict (V := liftedTube h ∩ ball (c_int j) R₂)
      (isOpen_liftedTube hh |>.inter isOpen_ball) inter_subset_left hd
    have hTrData : χ.TractionData (liftField L b) k β Bb := hBb0
    obtain ⟨ui, pi, Bui, Bpi, haeu, haep, hBui, hBpi, hSum, hLit⟩ :=
      hloc_int (liftedTube h) (c_int j) χ (liftField L u) (liftField L G) (liftField L p)
        (liftField L f) (liftField L Φ) (liftField L d) (liftField L b)
        Bf BΦ Bd Bb hLocSol hF_r hΦ_r hd_r hTrData
    have hl2u := l2Norm_liftedTube_inter_ball_le hL hRL₂ (c := c_int j) hSol.velocity_memLp
    have hl2p := l2Norm_liftedTube_inter_ball_le hL hRL₂ (c := c_int j) hSol.pressure_memLp
    have hSum' : Bui + Bpi ≤ C_int * (Bf + BΦ + Bd + Bb +
        2 * l2Norm (fundamentalTube h) (liftField L u) +
        2 * l2Norm (fundamentalTube h) (liftField L p)) :=
      hSum.trans (mul_le_mul_of_nonneg_left (by linarith) hCint0)
    refine ⟨ui, pi, Bui, Bpi, haeu, haep, hBui, hBpi, hSum', fun hk hLf hLΦ hLd => ?_⟩
    exact hLit hk trivial
      (forceLittle_restrict (isOpen_liftedTube hh |>.inter isOpen_ball) inter_subset_left hLf)
      (littleData_restrict (isOpen_liftedTube hh |>.inter isOpen_ball) inter_subset_left hLΦ)
      (littleData_restrict (isOpen_liftedTube hh |>.inter isOpen_ball) inter_subset_left hLd) trivial
  choose ub pb Bub Bpb hub_ae hpb_ae hBub hBpb hSumB hLitB using hBdryPatches
  choose ui pi Bui Bpi hui_ae hpi_ae hBui hBpi hSumI hLitI using hIntPatches
  -- Unify boundary + interior patches under `I := Fin N_b ⊕ Fin N_int`
  let c_all : Fin N_b ⊕ Fin N_int → Cartesian := Sum.elim c_b c_int
  let r_all : Fin N_b ⊕ Fin N_int → ℝ := Sum.elim (fun _ => r₁) (fun _ => r₂)
  have hr_all : ∀ idx, 0 < r_all idx := fun idx => match idx with | Sum.inl _ => hr₁_pos | Sum.inr _ => hr₂_pos
  have hδ_le_all : ∀ idx, δ_step ≤ r_all idx / 2 := fun idx => match idx with
    | Sum.inl _ => min_le_left _ _
    | Sum.inr _ => min_le_right _ _
  have hCov_all : S_per ⊆ ⋃ idx, ball (c_all idx) (r_all idx / 2) := by
    intro x hx
    by_cases hU : x ∈ ⋃ i : Fin N_b, ball (c_b i) (r₁ / 2)
    · obtain ⟨i, hi⟩ := mem_iUnion.mp hU
      exact mem_iUnion.mpr ⟨Sum.inl i, hi⟩
    · obtain ⟨j, hj⟩ := mem_iUnion.mp (hS_int_fin ⟨hx, hU⟩)
      exact mem_iUnion.mpr ⟨Sum.inr j, hj⟩
  let u_all : Fin N_b ⊕ Fin N_int → Cartesian → Cartesian := Sum.elim ub ui
  let p_all : Fin N_b ⊕ Fin N_int → Cartesian → ℝ := Sum.elim pb pi
  let Ju_all : ∀ idx, ClosedPatchJets (liftedTube h ∩ ball (c_all idx) (r_all idx)) (u_all idx) (k + 1) :=
    fun idx => match idx with
      | Sum.inl i => (hBub i).choose
      | Sum.inr j => (hBui j).choose
  let Jp_all : ∀ idx, ClosedPatchJets (liftedTube h ∩ ball (c_all idx) (r_all idx)) (p_all idx) k :=
    fun idx => match idx with
      | Sum.inl i => (hBpb i).choose
      | Sum.inr j => (hBpi j).choose
  have hu_ae_all : ∀ idx, u_all idx =ᵐ[volume.restrict (liftedTube h ∩ ball (c_all idx) (r_all idx))]
      liftField L u := fun idx => match idx with
    | Sum.inl i => hub_ae i
    | Sum.inr j => hui_ae j
  have hp_ae_all : ∀ idx, p_all idx =ᵐ[volume.restrict (liftedTube h ∩ ball (c_all idx) (r_all idx))]
      liftField L p := fun idx => match idx with
    | Sum.inl i => hpb_ae i
    | Sum.inr j => hpi_ae j
  let dataSum : ℝ := Bf + BΦ + Bd + Bb +
    l2Norm (fundamentalTube h) (liftField L u) +
    l2Norm (fundamentalTube h) (liftField L p)
  have hDataSum0 : 0 ≤ dataSum := by linarith
  let B_loc : ℝ := C_max * (C_scale * dataSum)
  have hBloc0 : 0 ≤ B_loc := mul_nonneg hCmax0 (mul_nonneg (by linarith) hDataSum0)
  have hBoundB : Bf + BΦ + Bd + C_tr * Bb +
      2 * l2Norm (fundamentalTube h) (liftField L u) +
      2 * l2Norm (fundamentalTube h) (liftField L p) ≤ C_scale * dataSum := by
    have hCtr_le : C_tr * Bb ≤ C_scale * Bb := mul_le_mul_of_nonneg_right (le_max_right 2 C_tr) hBb0
    nlinarith [le_max_left 2 C_tr]
  have hBoundI : Bf + BΦ + Bd + Bb +
      2 * l2Norm (fundamentalTube h) (liftField L u) +
      2 * l2Norm (fundamentalTube h) (liftField L p) ≤ C_scale * dataSum := by
    nlinarith
  have hu_bud_all : ∀ idx, HolderBudget (Ju_all idx) β B_loc := fun idx => match idx with
    | Sum.inl i => by
      have hBub_nn : 0 ≤ Bub i := holderBudget_nonneg (hBub i).choose_spec
      have hBpb_nn : 0 ≤ Bpb i := holderBudget_nonneg (hBpb i).choose_spec
      have hB_le : Bub i ≤ B_loc := by
        have h1 := (hSumB i).trans (mul_le_mul_of_nonneg_left hBoundB hCb0)
        have h2 : C_b * (C_scale * dataSum) ≤ C_max * (C_scale * dataSum) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (mul_nonneg (by linarith) hDataSum0)
        linarith
      exact holderBudget_mono (hBub i).choose_spec hB_le
    | Sum.inr j => by
      have hBpi_nn : 0 ≤ Bpi j := holderBudget_nonneg (hBpi j).choose_spec
      have hB_le : Bui j ≤ B_loc := by
        have h1 := (hSumI j).trans (mul_le_mul_of_nonneg_left hBoundI hCint0)
        have h2 : C_int * (C_scale * dataSum) ≤ C_max * (C_scale * dataSum) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (mul_nonneg (by linarith) hDataSum0)
        linarith
      exact holderBudget_mono (hBui j).choose_spec hB_le
  have hp_bud_all : ∀ idx, HolderBudget (Jp_all idx) β B_loc := fun idx => match idx with
    | Sum.inl i => by
      have hBub_nn : 0 ≤ Bub i := holderBudget_nonneg (hBub i).choose_spec
      have hB_le : Bpb i ≤ B_loc := by
        have h1 := (hSumB i).trans (mul_le_mul_of_nonneg_left hBoundB hCb0)
        have h2 : C_b * (C_scale * dataSum) ≤ C_max * (C_scale * dataSum) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (mul_nonneg (by linarith) hDataSum0)
        linarith
      exact holderBudget_mono (hBpb i).choose_spec hB_le
    | Sum.inr j => by
      have hBui_nn : 0 ≤ Bui j := holderBudget_nonneg (hBui j).choose_spec
      have hB_le : Bpi j ≤ B_loc := by
        have h1 := (hSumI j).trans (mul_le_mul_of_nonneg_left hBoundI hCint0)
        have h2 : C_int * (C_scale * dataSum) ≤ C_max * (C_scale * dataSum) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (mul_nonneg (by linarith) hDataSum0)
        linarith
      exact holderBudget_mono (hBpi j).choose_spec hB_le
  obtain ⟨ur, Jur, hur_ae, hur_bud, hur_lit⟩ := glue_tube_patch_family hh hh_pos hβ₀.le hβ₁
    c_all r_all hr_all hδ_pos hδ_le_all hCov_all u u_all Ju_all hu_ae_all hBloc0 hu_bud_all
  obtain ⟨pr, Jpr, hpr_ae, hpr_bud, hpr_lit⟩ := glue_tube_patch_family hh hh_pos hβ₀.le hβ₁
    c_all r_all hr_all hδ_pos hδ_le_all hCov_all p p_all Jp_all hp_ae_all hBloc0 hp_bud_all
  refine ⟨ur, pr, C_glue_u * B_loc, C_glue_p * B_loc, hur_ae, hpr_ae, ⟨Jur, hur_bud⟩, ⟨Jpr, hpr_bud⟩, ?_, ?_⟩
  · change C_glue_u * B_loc + C_glue_p * B_loc ≤ C_tot * dataSum
    dsimp only [C_tot, B_loc]
    ring_nf
    exact le_rfl
  · intro hk hL_Jh hLf hLΦ hLd hLb
    refine ⟨⟨Jur, hur_lit fun idx => ?_⟩, ⟨Jpr, hpr_lit fun idx => ?_⟩⟩
    · rcases idx with i | j
      · obtain ⟨Ju_l, _⟩ := hLitB i hk hL_Jh hLf hLΦ hLd hLb
        exact littleTop_congr Ju_l.choose (Ju_all (Sum.inl i)) (fun _ _ => rfl) Ju_l.choose_spec
      · obtain ⟨Ju_l, _⟩ := hLitI j hk hLf hLΦ hLd
        exact littleTop_congr Ju_l.choose (Ju_all (Sum.inr j)) (fun _ _ => rfl) Ju_l.choose_spec
    · rcases idx with i | j
      · obtain ⟨_, Jp_l⟩ := hLitB i hk hL_Jh hLf hLΦ hLd hLb
        exact littleTop_congr Jp_l.choose (Jp_all (Sum.inl i)) (fun _ _ => rfl) Jp_l.choose_spec
      · obtain ⟨_, Jp_l⟩ := hLitI j hk hLf hLΦ hLd
        exact littleTop_congr Jp_l.choose (Jp_all (Sum.inr j)) (fun _ _ => rfl) Jp_l.choose_spec

end

end DropFormation.Manuscript.AppA.Lemma05TubeCover
