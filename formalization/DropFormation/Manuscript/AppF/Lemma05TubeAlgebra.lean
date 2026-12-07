import DropFormation.Definitions.ClosedPatchHolder
import DropFormation.Definitions.LittleHolderEstimates
import DropFormation.Manuscript.AppA.Lemma05Statement
import DropFormation.Manuscript.AppA.Lemma05ClosedPatchAlgebra
import DropFormation.Manuscript.AppC.Prop01GraphChange
import DropFormation.Manuscript.S07.Lemma02Statement
import DropFormation.Manuscript.S07.Lemma02HolderBridge
import DropFormation.Manuscript.S07.Lemma03HolderProduct

/-!
# Closed-patch Hölder jet algebra on periodic tubes for Lemma F.5

Extends the `ClosedPatchJets` and `HolderBudget` calculus of
`AppA.Lemma05ClosedPatchAlgebra` from convex open patches to any open patch
satisfying a quasiconvex mean-value bound `QuasiconvexMVT U K_q`, and verifies
`QuasiconvexMVT` on `liftedTube h` for every positive `C¹` periodic profile `h`.
Also provides `HolderProfile` -> `ClosedPatchJets` conversions, radial graph-chart
jets (with linear dependence on `a - 1`), and closed-tube norm comparison lemmas.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace DropFormation.Manuscript.AppF.Lemma05TubeAlgebra

open Filter MeasureTheory Metric Set ContinuousLinearMap
open scoped BigOperators ContDiff ENNReal Topology

open DropFormation.Manuscript.AppA.Lemma05Statement
open DropFormation.Manuscript.AppA.Lemma05ClosedPatchAlgebra
open DropFormation.Manuscript.AppC.Prop01GraphChange
open DropFormation.Manuscript.S07.Lemma02Statement
open DropFormation.Manuscript.S07.Lemma02HolderBridge
open DropFormation.Manuscript.S07.Lemma03HolderProduct

noncomputable section

section QuasiconvexMVT

/-- An open set `U` has the quasiconvex mean-value property with constant `K_q ≥ 0`
if every `ClosedPatchJets` of order `k` on `U` satisfies a Lipschitz bound for
lower jets `j < k` on `closure U` with constant `K_q * M (j + 1)`. -/
structure QuasiconvexMVT {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (U : Set E) (K_q : ℝ) : Prop where
  nonneg : 0 ≤ K_q
  bound : ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {k : ℕ}
    (J : ClosedPatchJets U f k) {β H : ℝ} {M : ℕ → ℝ},
    J.HolderBound β M H → ∀ {j : ℕ}, j + 1 ≤ k →
    ∀ {x y : E}, x ∈ closure U → y ∈ closure U →
    ‖J.jet j x - J.jet j y‖ ≤ K_q * M (j + 1) * dist x y

theorem quasiconvexMVT_of_convex {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set E} (hConv : Convex ℝ U) : QuasiconvexMVT U 1 where
  nonneg := zero_le_one
  bound := by
    intro F _ _ f k J β H M hB j hj x y hx hy
    simpa only [one_mul] using norm_jet_sub_le_lipschitz_of_convex hConv J hB hj hx hy

private theorem value_eq_curryFin0 {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {U : Set E} {f : E → F} {k : ℕ}
    (J : ClosedPatchJets U f k) (x : E) :
    J.value x = (continuousMultilinearCurryFin0 ℝ E F) (J.jet 0 x) :=
  congrArg (J.jet 0 x) (Subsingleton.elim _ _)

theorem norm_value_sub_le_lipschitz_of_mvt {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {U : Set E} {K_q : ℝ}
    (hMVT : QuasiconvexMVT U K_q) {f : E → F} {k : ℕ} (J : ClosedPatchJets U f k)
    {β B : ℝ} (hJ : HolderBudget J β B) (hk : 1 ≤ k)
    {x y : E} (hx : x ∈ closure U) (hy : y ∈ closure U) :
    ‖J.value x - J.value y‖ ≤ K_q * B * dist x y := by
  obtain ⟨M, H, hBound, hSum⟩ := hJ
  have hSub : J.value x - J.value y =
      (continuousMultilinearCurryFin0 ℝ E F) (J.jet 0 x - J.jet 0 y) := by
    rw [value_eq_curryFin0 J x, value_eq_curryFin0 J y, ← map_sub]
  rw [hSub, LinearIsometryEquiv.norm_map]
  have hM1_le : M 1 ≤ B := by
    have h1 : M 1 ≤ ∑ j ∈ Finset.range (k + 1), M j :=
      Finset.single_le_sum (fun j hj => hBound.M_nonneg j
        (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)))
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))
    linarith [hBound.H_nonneg]
  exact (hMVT.bound J hBound hk hx hy).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hM1_le hMVT.nonneg) dist_nonneg)

theorem holderBudget_ofLe_mvt {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {U : Set E} {K_q : ℝ}
    (hMVT : QuasiconvexMVT U K_q) {f : E → F} {k : ℕ} (J : ClosedPatchJets U f k)
    {β B : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β ≤ 1) (hB : HolderBudget J β B)
    {m : ℕ} (hm : m ≤ k) :
    HolderBudget (closedPatchJetsOfLe J hm) β ((3 + K_q) * B) := by
  have hB_nn : 0 ≤ B := holderBudget_nonneg hB
  obtain ⟨M, H, hBound, hSum⟩ := hB
  let H' : ℝ := if m < k then 2 * M m + K_q * M (m + 1) else H
  refine ⟨M, H', ⟨fun j hj => hBound.M_nonneg j (hj.trans hm), ?_,
    fun j hj => hBound.jet_le j (hj.trans hm), ?_⟩, ?_⟩
  · dsimp [H']
    split_ifs with hlt
    · exact add_nonneg (mul_nonneg (by norm_num) (hBound.M_nonneg m hm))
        (mul_nonneg hMVT.nonneg (hBound.M_nonneg (m + 1) hlt))
    · exact hBound.H_nonneg
  · intro x hx y hy hxy
    dsimp [H']
    split_ifs with hlt
    · change ‖J.jet m x - J.jet m y‖ ≤ (2 * M m + K_q * M (m + 1)) * dist x y ^ β
      have hMnn : 0 ≤ M m := hBound.M_nonneg m hm
      have hM1nn : 0 ≤ K_q * M (m + 1) := mul_nonneg hMVT.nonneg (hBound.M_nonneg (m + 1) hlt)
      by_cases hd : dist x y ≤ 1
      · have hLip := hMVT.bound J hBound hlt hx hy
        have hDistPos : 0 < dist x y := dist_pos.mpr hxy
        have hPow : dist x y ≤ dist x y ^ β := by
          simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hDistPos hd hβ₁
        calc
          ‖J.jet m x - J.jet m y‖ ≤ K_q * M (m + 1) * dist x y := hLip
          _ ≤ K_q * M (m + 1) * dist x y ^ β := mul_le_mul_of_nonneg_left hPow hM1nn
          _ ≤ (2 * M m + K_q * M (m + 1)) * dist x y ^ β :=
              mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg dist_nonneg _)
      · have hd1 : 1 ≤ dist x y := (not_le.mp hd).le
        have hPow : 1 ≤ dist x y ^ β := Real.one_le_rpow hd1 hβ₀
        have hSup : ‖J.jet m x - J.jet m y‖ ≤ 2 * M m :=
          (norm_sub_le _ _).trans (by linarith [hBound.jet_le m hm x hx, hBound.jet_le m hm y hy])
        calc
          ‖J.jet m x - J.jet m y‖ ≤ 2 * M m := hSup
          _ ≤ (2 * M m) * dist x y ^ β := le_mul_of_one_le_right (by positivity) hPow
          _ ≤ (2 * M m + K_q * M (m + 1)) * dist x y ^ β :=
              mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg dist_nonneg _)
    · obtain rfl : m = k := le_antisymm hm (not_lt.mp hlt)
      exact hBound.increment_le x hx y hy hxy
  · have hSub : ∑ j ∈ Finset.range (m + 1), M j ≤ ∑ j ∈ Finset.range (k + 1), M j :=
      Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.range_mono (Nat.succ_le_succ hm))
        fun j hj _ => hBound.M_nonneg j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
    dsimp [H']
    split_ifs with hlt
    · have hMm_le : M m ≤ B := by
        calc
          M m ≤ ∑ j ∈ Finset.range (k + 1), M j :=
              Finset.single_le_sum (fun j hj => hBound.M_nonneg j
                (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)))
                (Finset.mem_range.mpr (Nat.lt_succ_of_le hm))
          _ ≤ B := by linarith [hBound.H_nonneg]
      have hMm1_le : M (m + 1) ≤ B := by
        calc
          M (m + 1) ≤ ∑ j ∈ Finset.range (k + 1), M j :=
              Finset.single_le_sum (fun j hj => hBound.M_nonneg j
                (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)))
                (Finset.mem_range.mpr (Nat.lt_succ_iff.mpr hlt))
          _ ≤ B := by linarith [hBound.H_nonneg]
      have hSum_le : ∑ j ∈ Finset.range (m + 1), M j ≤ B :=
        hSub.trans (by linarith [hBound.H_nonneg])
      have hK_le : K_q * M (m + 1) ≤ K_q * B :=
        mul_le_mul_of_nonneg_left hMm1_le hMVT.nonneg
      linarith
    · calc
        ∑ j ∈ Finset.range (m + 1), M j + H
            ≤ ∑ j ∈ Finset.range (k + 1), M j + H := add_le_add hSub le_rfl
        _ ≤ B := hSum
        _ ≤ (3 + K_q) * B := le_mul_of_one_le_left hB_nn (by linarith [hMVT.nonneg])

theorem exists_closedPatchJets_bilinear_mvt {E : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {K_q : ℝ} (hKq : 0 ≤ K_q) :
    ∀ k : ℕ, ∃ C ≥ 0, ∀ {U₁ U₂ W : Type}
      [NormedAddCommGroup U₁] [NormedSpace ℝ U₁]
      [NormedAddCommGroup U₂] [NormedSpace ℝ U₂]
      [NormedAddCommGroup W] [NormedSpace ℝ W]
      (B : U₁ →L[ℝ] U₂ →L[ℝ] W) (Bnorm : ℝ), 0 ≤ Bnorm →
      (∀ u v, ‖B u v‖ ≤ Bnorm * ‖u‖ * ‖v‖) →
      ∀ {U : Set E}, QuasiconvexMVT U K_q → ∀ {f : E → U₁} {g : E → U₂}
      (Jf : ClosedPatchJets U f k) (Jg : ClosedPatchJets U g k)
      {β Bf Bg : ℝ}, 0 ≤ β → β ≤ 1 → HolderBudget Jf β Bf → HolderBudget Jg β Bg →
      ∃ J : ClosedPatchJets U (fun x => B (f x) (g x)) k,
        HolderBudget J β (C * Bnorm * Bf * Bg) := by
  intro k
  induction k with
  | zero =>
    refine ⟨4, by norm_num, ?_⟩
    intro U₁ U₂ W _ _ _ _ _ _ B Bnorm hBnorm0 hBnorm U _hMVT f g Jf Jg β Bf Bg _hβ₀ _hβ₁ hJf hJg
    obtain ⟨Mf, Hf, hBf, hSumF⟩ := hJf
    obtain ⟨Mg, Hg, hBg, hSumG⟩ := hJg
    simp only [Nat.zero_add, Finset.sum_range_one] at hSumF hSumG
    have hMf0 : 0 ≤ Mf 0 := hBf.M_nonneg 0 le_rfl
    have hMg0 : 0 ≤ Mg 0 := hBg.M_nonneg 0 le_rfl
    have hMf0_le : Mf 0 ≤ Bf := by linarith [hBf.H_nonneg]
    have hMg0_le : Mg 0 ≤ Bg := by linarith [hBg.H_nonneg]
    have hHf_le : Hf ≤ Bf := by linarith
    have hHg_le : Hg ≤ Bg := by linarith
    have hCont : ContinuousOn (fun x => B (Jf.value x) (Jg.value x)) (closure U) :=
      B.continuous₂.comp_continuousOn
        ((closedPatchJets_value_continuousOn Jf).prodMk (closedPatchJets_value_continuousOn Jg))
    have hEq₀ : EqOn (fun x => B (Jf.value x) (Jg.value x)) (fun x => B (f x) (g x)) U :=
      fun x hx => by dsimp only; rw [Jf.value_eq hx, Jg.value_eq hx]
    let J := closedPatchJetsZero Jf.isOpen hCont hEq₀
    have hH_nn : 0 ≤ Bnorm * (Mf 0 * Hg + Hf * Mg 0) :=
      mul_nonneg hBnorm0 (add_nonneg (mul_nonneg hMf0 hBg.H_nonneg) (mul_nonneg hBf.H_nonneg hMg0))
    refine ⟨J, fun _ => Bnorm * Mf 0 * Mg 0, Bnorm * (Mf 0 * Hg + Hf * Mg 0),
      holderBound_closedPatchJetsZero Jf.isOpen hCont hEq₀
        (mul_nonneg (mul_nonneg hBnorm0 hMf0) hMg0) hH_nn ?_ ?_, ?_⟩
    · intro x hx
      have hfx : ‖Jf.value x‖ ≤ Mf 0 := by
        rw [value_eq_curryFin0 Jf x, LinearIsometryEquiv.norm_map]
        exact hBf.jet_le 0 le_rfl x hx
      have hgx : ‖Jg.value x‖ ≤ Mg 0 := by
        rw [value_eq_curryFin0 Jg x, LinearIsometryEquiv.norm_map]
        exact hBg.jet_le 0 le_rfl x hx
      calc
        ‖B (Jf.value x) (Jg.value x)‖ ≤ Bnorm * ‖Jf.value x‖ * ‖Jg.value x‖ := hBnorm _ _
        _ ≤ Bnorm * Mf 0 * Mg 0 :=
            mul_le_mul (mul_le_mul_of_nonneg_left hfx hBnorm0) hgx (norm_nonneg _) (by positivity)
    · intro x hx y hy hxy
      have hfx : ‖Jf.value x‖ ≤ Mf 0 := by
        rw [value_eq_curryFin0 Jf x, LinearIsometryEquiv.norm_map]
        exact hBf.jet_le 0 le_rfl x hx
      have hgy : ‖Jg.value y‖ ≤ Mg 0 := by
        rw [value_eq_curryFin0 Jg y, LinearIsometryEquiv.norm_map]
        exact hBg.jet_le 0 le_rfl y hy
      have hfx_y : ‖Jf.value x - Jf.value y‖ ≤ Hf * dist x y ^ β := by
        have hSub : Jf.value x - Jf.value y =
            (continuousMultilinearCurryFin0 ℝ E U₁) (Jf.jet 0 x - Jf.jet 0 y) := by
          rw [value_eq_curryFin0 Jf x, value_eq_curryFin0 Jf y, ← map_sub]
        rw [hSub, LinearIsometryEquiv.norm_map]
        exact hBf.increment_le x hx y hy hxy
      have hgx_y : ‖Jg.value x - Jg.value y‖ ≤ Hg * dist x y ^ β := by
        have hSub : Jg.value x - Jg.value y =
            (continuousMultilinearCurryFin0 ℝ E U₂) (Jg.jet 0 x - Jg.jet 0 y) := by
          rw [value_eq_curryFin0 Jg x, value_eq_curryFin0 Jg y, ← map_sub]
        rw [hSub, LinearIsometryEquiv.norm_map]
        exact hBg.increment_le x hx y hy hxy
      have hSplit : B (Jf.value x) (Jg.value x) - B (Jf.value y) (Jg.value y) =
          B (Jf.value x) (Jg.value x - Jg.value y) + B (Jf.value x - Jf.value y) (Jg.value y) := by
        simp [map_sub]
      rw [hSplit]
      calc
        ‖B (Jf.value x) (Jg.value x - Jg.value y) + B (Jf.value x - Jf.value y) (Jg.value y)‖
            ≤ ‖B (Jf.value x) (Jg.value x - Jg.value y)‖ +
                ‖B (Jf.value x - Jf.value y) (Jg.value y)‖ := norm_add_le _ _
        _ ≤ Bnorm * ‖Jf.value x‖ * ‖Jg.value x - Jg.value y‖ +
              Bnorm * ‖Jf.value x - Jf.value y‖ * ‖Jg.value y‖ :=
            add_le_add (hBnorm _ _) (hBnorm _ _)
        _ ≤ Bnorm * Mf 0 * (Hg * dist x y ^ β) + Bnorm * (Hf * dist x y ^ β) * Mg 0 :=
            add_le_add
              (mul_le_mul (mul_le_mul_of_nonneg_left hfx hBnorm0) hgx_y (norm_nonneg _)
                (mul_nonneg hBnorm0 hMf0))
              (mul_le_mul (mul_le_mul_of_nonneg_left hfx_y hBnorm0) hgy (norm_nonneg _)
                (mul_nonneg hBnorm0 (mul_nonneg hBf.H_nonneg (Real.rpow_nonneg dist_nonneg _))))
        _ = Bnorm * (Mf 0 * Hg + Hf * Mg 0) * dist x y ^ β := by ring
    · simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
      have h1 : Bnorm * Mf 0 * Mg 0 ≤ Bnorm * Bf * Bg :=
        mul_le_mul (mul_le_mul_of_nonneg_left hMf0_le hBnorm0) hMg0_le hMg0
          (mul_nonneg hBnorm0 (hMf0.trans hMf0_le))
      have h2 : Bnorm * (Mf 0 * Hg) ≤ Bnorm * Bf * Bg := by
        rw [← mul_assoc]
        exact mul_le_mul (mul_le_mul_of_nonneg_left hMf0_le hBnorm0) hHg_le hBg.H_nonneg
          (mul_nonneg hBnorm0 (hMf0.trans hMf0_le))
      have h3 : Bnorm * (Hf * Mg 0) ≤ Bnorm * Bf * Bg := by
        rw [← mul_assoc]
        exact mul_le_mul (mul_le_mul_of_nonneg_left hHf_le hBnorm0) hMg0_le hMg0
          (mul_nonneg hBnorm0 (hBf.H_nonneg.trans hHf_le))
      have h4 : 0 ≤ Bnorm * Bf * Bg :=
        mul_nonneg (mul_nonneg hBnorm0 (hMf0.trans hMf0_le)) (hMg0.trans hMg0_le)
      linarith
  | succ k ih =>
    obtain ⟨C, hC, hIH⟩ := ih
    refine ⟨1 + 2 * (3 + K_q) * C, by positivity, ?_⟩
    intro U₁ U₂ W _ _ _ _ _ _ B Bnorm hBnorm0 hBnorm U hMVT f g Jf Jg β Bf Bg hβ₀ hβ₁ hJf hJg
    have hBf_nn : 0 ≤ Bf := holderBudget_nonneg hJf
    have hBg_nn : 0 ≤ Bg := holderBudget_nonneg hJg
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
    have hJfLe : HolderBudget (closedPatchJetsOfLe Jf (Nat.le_succ k)) β ((3 + K_q) * Bf) :=
      holderBudget_ofLe_mvt hMVT Jf hβ₀ hβ₁ hJf (Nat.le_succ k)
    have hJgLe : HolderBudget (closedPatchJetsOfLe Jg (Nat.le_succ k)) β ((3 + K_q) * Bg) :=
      holderBudget_ofLe_mvt hMVT Jg hβ₀ hβ₁ hJg (Nat.le_succ k)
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
    obtain ⟨J₁, hJ₁⟩ := hIH B₁ Bnorm hBnorm0 hB₁_norm hMVT
      (closedPatchJetsOfLe Jf (Nat.le_succ k)) Jg.derivative hβ₀ hβ₁ hJfLe hJgD
    obtain ⟨J₂, hJ₂⟩ := hIH B₂ Bnorm hBnorm0 hB₂_norm hMVT
      (closedPatchJetsOfLe Jg (Nat.le_succ k)) Jf.derivative hβ₀ hβ₁ hJgLe hJfD
    let J' := closedPatchJetsAdd J₁ J₂
    have hJ' : HolderBudget J' β (2 * (3 + K_q) * C * Bnorm * Bf * Bg) := by
      have hSum := holderBudget_closedPatchJetsAdd hJ₁ hJ₂
      have h1 : C * Bnorm * ((3 + K_q) * Bf) * Bg = (3 + K_q) * C * Bnorm * Bf * Bg := by ring
      have h2 : C * Bnorm * ((3 + K_q) * Bg) * Bf = (3 + K_q) * C * Bnorm * Bf * Bg := by ring
      exact holderBudget_mono hSum (by linarith)
    have hCont0 : ContinuousOn (fun x => B (Jf.value x) (Jg.value x)) (closure U) :=
      B.continuous₂.comp_continuousOn
        ((closedPatchJets_value_continuousOn Jf).prodMk (closedPatchJets_value_continuousOn Jg))
    have hEq0 : EqOn (fun x => B (Jf.value x) (Jg.value x)) (fun x => B (f x) (g x)) U :=
      fun x hx => by dsimp only; rw [Jf.value_eq hx, Jg.value_eq hx]
    have hDeriv : ∀ x ∈ U, HasFDerivWithinAt (fun y => B (f y) (g y))
        (B₁ (f x) (fderivWithin ℝ g U x) + B₂ (g x) (fderivWithin ℝ f U x)) U x := by
      intro x hx
      have hfx := (Jf.contDiffOn.of_le (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le k))
        |>.differentiableOn one_ne_zero x hx).hasFDerivWithinAt
      have hgx := (Jg.contDiffOn.of_le (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le k))
        |>.differentiableOn one_ne_zero x hx).hasFDerivWithinAt
      have hBxy := (B.isBoundedBilinearMap.hasFDerivAt (f x, g x)).hasFDerivWithinAt (s := Set.univ)
      have hComp := hBxy.comp x (hfx.prodMk hgx) (fun _ _ => mem_univ _)
      refine hComp.congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
      simp [B₁, B₂, ContinuousLinearMap.compL_apply, IsBoundedBilinearMap.deriv_apply]
    obtain ⟨M', H', hB', hSum'⟩ := hJ'
    obtain ⟨Mf, Hf, hBf, hSumF⟩ := hJf
    obtain ⟨Mg, Hg, hBg, hSumG⟩ := hJg
    have hMf0_le : Mf 0 ≤ Bf := by
      have : Mf 0 ≤ ∑ j ∈ Finset.range (k + 2), Mf j :=
        Finset.single_le_sum (fun j hj => hBf.M_nonneg j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)))
          (Finset.mem_range.mpr (Nat.zero_lt_succ _))
      linarith [hBf.H_nonneg]
    have hMg0_le : Mg 0 ≤ Bg := by
      have : Mg 0 ≤ ∑ j ∈ Finset.range (k + 2), Mg j :=
        Finset.single_le_sum (fun j hj => hBg.M_nonneg j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)))
          (Finset.mem_range.mpr (Nat.zero_lt_succ _))
      linarith [hBg.H_nonneg]
    have hM₀_bd : ∀ x ∈ closure U, ‖B (Jf.value x) (Jg.value x)‖ ≤ Bnorm * Bf * Bg := by
      intro x hx
      have hfx : ‖Jf.value x‖ ≤ Mf 0 := by
        rw [value_eq_curryFin0 Jf x, LinearIsometryEquiv.norm_map]
        exact hBf.jet_le 0 (Nat.zero_le _) x hx
      have hgx : ‖Jg.value x‖ ≤ Mg 0 := by
        rw [value_eq_curryFin0 Jg x, LinearIsometryEquiv.norm_map]
        exact hBg.jet_le 0 (Nat.zero_le _) x hx
      calc
        ‖B (Jf.value x) (Jg.value x)‖ ≤ Bnorm * ‖Jf.value x‖ * ‖Jg.value x‖ := hBnorm _ _
        _ ≤ Bnorm * Bf * Bg :=
            mul_le_mul (mul_le_mul_of_nonneg_left (hfx.trans hMf0_le) hBnorm0)
              (hgx.trans hMg0_le) (norm_nonneg _) (by positivity)
    let J := closedPatchJetsOfFDeriv hCont0 hEq0 hDeriv J'
    refine ⟨J, fun j => match j with | 0 => Bnorm * Bf * Bg | m + 1 => M' m, H',
      holderBound_closedPatchJetsOfFDeriv hCont0 hEq0 hDeriv hB' (by positivity) hM₀_bd, ?_⟩
    rw [Finset.sum_range_succ']
    dsimp only
    linarith

theorem exists_closedPatchJets_comp_mvt {E V : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] :
    ∀ k : ℕ, ∀ (β K_q Kφ : ℝ), 0 ≤ β → β ≤ 1 → 0 ≤ K_q → 0 ≤ Kφ →
      ∃ C ≥ 0, ∀ {W_sp : Type} [NormedAddCommGroup W_sp] [NormedSpace ℝ W_sp]
        {U : Set E} {W : Set V}, QuasiconvexMVT U K_q →
        ∀ {φ : E → V} {g : V → W_sp},
        MapsTo φ U W →
        ∀ (Jφ : ClosedPatchJets U φ (max 1 k)) (Jg : ClosedPatchJets W g k)
        {Bg : ℝ}, HolderBudget Jφ β Kφ → HolderBudget Jg β Bg →
        ∃ J : ClosedPatchJets U (fun x => g (φ x)) k,
          HolderBudget J β (C * Bg) := by
  intro k
  induction k with
  | zero =>
    intro β K_q Kφ hβ₀ hβ₁ hKq hKφ
    refine ⟨1 + (K_q * Kφ) ^ β, by positivity, ?_⟩
    intro W_sp _ _ U W hMVT φ g hMap Jφ Jg Bg hJφ hJg
    obtain ⟨Mg, Hg, hBg, hSumG⟩ := hJg
    simp only [Nat.zero_add, Finset.sum_range_one] at hSumG
    have hMg0 : 0 ≤ Mg 0 := hBg.M_nonneg 0 le_rfl
    have hBg_nn : 0 ≤ Bg := by linarith [hBg.H_nonneg]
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
    let J := closedPatchJetsZero Jφ.isOpen hCont hEq0
    refine ⟨J, fun _ => Mg 0, Hg * (K_q * Kφ) ^ β,
      holderBound_closedPatchJetsZero Jφ.isOpen hCont hEq0 hMg0
        (mul_nonneg hBg.H_nonneg (Real.rpow_nonneg (mul_nonneg hKq hKφ) _)) ?_ ?_, ?_⟩
    · intro x hx
      rw [value_eq_curryFin0 Jg (Jφ.value x), LinearIsometryEquiv.norm_map]
      exact hBg.jet_le 0 le_rfl (Jφ.value x) (hImage hx)
    · intro x hx y hy _hxy
      have hLip := norm_value_sub_le_lipschitz_of_mvt hMVT Jφ hJφ le_rfl hx hy
      have hPow : ‖Jφ.value x - Jφ.value y‖ ^ β ≤ (K_q * Kφ * dist x y) ^ β :=
        Real.rpow_le_rpow (norm_nonneg _) hLip hβ₀
      rw [Real.mul_rpow (mul_nonneg hKq hKφ) dist_nonneg] at hPow
      by_cases hEqv : Jφ.value x = Jφ.value y
      · simp only [hEqv, sub_self, norm_zero]
        exact mul_nonneg (mul_nonneg hBg.H_nonneg (Real.rpow_nonneg (mul_nonneg hKq hKφ) _))
          (Real.rpow_nonneg dist_nonneg _)
      · have hInc : ‖Jg.value (Jφ.value x) - Jg.value (Jφ.value y)‖ ≤
            Hg * dist (Jφ.value x) (Jφ.value y) ^ β := by
          have hSub : Jg.value (Jφ.value x) - Jg.value (Jφ.value y) =
              (continuousMultilinearCurryFin0 ℝ V W_sp)
                (Jg.jet 0 (Jφ.value x) - Jg.jet 0 (Jφ.value y)) := by
            rw [value_eq_curryFin0 Jg (Jφ.value x), value_eq_curryFin0 Jg (Jφ.value y), ← map_sub]
          rw [hSub, LinearIsometryEquiv.norm_map]
          exact hBg.increment_le (Jφ.value x) (hImage hx) (Jφ.value y) (hImage hy) hEqv
        rw [dist_eq_norm] at hInc
        calc
          ‖Jg.value (Jφ.value x) - Jg.value (Jφ.value y)‖
              ≤ Hg * ‖Jφ.value x - Jφ.value y‖ ^ β := hInc
          _ ≤ Hg * ((K_q * Kφ) ^ β * dist x y ^ β) :=
              mul_le_mul_of_nonneg_left hPow hBg.H_nonneg
          _ = Hg * (K_q * Kφ) ^ β * dist x y ^ β := by ring
    · simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
      have h1 : Mg 0 ≤ Bg := by linarith [hBg.H_nonneg]
      have h2 : Hg ≤ Bg := by linarith
      have h3 : Hg * (K_q * Kφ) ^ β ≤ Bg * (K_q * Kφ) ^ β :=
        mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg (mul_nonneg hKq hKφ) _)
      linarith
  | succ k ih =>
    intro β K_q Kφ hβ₀ hβ₁ hKq hKφ
    obtain ⟨C_ih, hC_ih, hIH⟩ := ih β K_q ((3 + K_q) * Kφ) hβ₀ hβ₁ hKq (by positivity)
    obtain ⟨C_bil, hC_bil, hBil⟩ := exists_closedPatchJets_bilinear_mvt (E := E) hKq k
    refine ⟨1 + C_bil * C_ih * Kφ, by positivity, ?_⟩
    intro W_sp _ _ U W hMVT φ g hMap Jφ Jg Bg hJφ hJg
    have hBg_nn : 0 ≤ Bg := holderBudget_nonneg hJg
    have hm : max 1 k ≤ max 1 (k + 1) := max_le_max_left 1 (Nat.le_succ k)
    have hJφLe : HolderBudget (closedPatchJetsOfLe Jφ hm) β ((3 + K_q) * Kφ) :=
      holderBudget_ofLe_mvt hMVT Jφ hβ₀ hβ₁ hJφ hm
    have hJgD : HolderBudget Jg.derivative β Bg := by
      obtain ⟨M, H, hB, hSum⟩ := hJg
      refine ⟨fun j => M (j + 1), H, hB.derivative, ?_⟩
      rw [Finset.sum_range_succ'] at hSum
      linarith [hB.M_nonneg 0 (Nat.zero_le _)]
    obtain ⟨JgComp, hJgComp⟩ := hIH hMVT hMap (closedPatchJetsOfLe Jφ hm) Jg.derivative hJφLe hJgD
    have hk1_eq : max 1 (k + 1) = k + 1 := max_eq_right (Nat.succ_pos k)
    let Jφ_exact : ClosedPatchJets U φ (k + 1) := hk1_eq ▸ Jφ
    have hJφD : HolderBudget Jφ_exact.derivative β Kφ := by
      have hJφ_cast : HolderBudget Jφ_exact β Kφ := by
        cases hk1_eq
        exact hJφ
      obtain ⟨M, H, hB, hSum⟩ := hJφ_cast
      refine ⟨fun j => M (j + 1), H, hB.derivative, ?_⟩
      rw [Finset.sum_range_succ'] at hSum
      linarith [hB.M_nonneg 0 (Nat.zero_le _)]
    let compBilin : (V →L[ℝ] W_sp) →L[ℝ] (E →L[ℝ] V) →L[ℝ] (E →L[ℝ] W_sp) :=
      ContinuousLinearMap.compL ℝ E V W_sp
    have hCompNorm : ∀ A : V →L[ℝ] W_sp, ∀ B : E →L[ℝ] V, ‖compBilin A B‖ ≤ 1 * ‖A‖ * ‖B‖ :=
      fun A B => by
        rw [one_mul]
        exact ContinuousLinearMap.opNorm_comp_le A B
    obtain ⟨J', hJ'⟩ := hBil compBilin 1 zero_le_one hCompNorm hMVT JgComp Jφ_exact.derivative
      hβ₀ hβ₁ hJgComp hJφD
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
    have hCont0 : ContinuousOn (fun x => Jg.value (Jφ.value x)) (closure U) :=
      (closedPatchJets_value_continuousOn Jg).comp hContφ hImage
    have hEq0 : EqOn (fun x => Jg.value (Jφ.value x)) (fun x => g (φ x)) U := fun x hx => by
      dsimp only
      rw [Jφ.value_eq hx, Jg.value_eq (hMap hx)]
    have hDeriv : ∀ x ∈ U, HasFDerivWithinAt (fun y => g (φ y))
        (compBilin (fderivWithin ℝ g W (φ x)) (fderivWithin ℝ φ U x)) U x := by
      intro x hx
      have hφx := (Jφ_exact.contDiffOn.of_le (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le k))
        |>.differentiableOn one_ne_zero x hx).hasFDerivWithinAt
      have hgx := (Jg.contDiffOn.of_le (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le k))
        |>.differentiableOn one_ne_zero (φ x) (hMap hx)).hasFDerivWithinAt
      exact hgx.comp x hφx hMap
    obtain ⟨M', H', hB', hSum'⟩ := hJ'
    obtain ⟨Mg, Hg, hBg, hSumG⟩ := hJg
    have hMg0_le : Mg 0 ≤ Bg := by
      have : Mg 0 ≤ ∑ j ∈ Finset.range (k + 2), Mg j :=
        Finset.single_le_sum (fun j hj => hBg.M_nonneg j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)))
          (Finset.mem_range.mpr (Nat.zero_lt_succ _))
      linarith [hBg.H_nonneg]
    have hM₀_bd : ∀ x ∈ closure U, ‖Jg.value (Jφ.value x)‖ ≤ Bg := fun x hx => by
      have hgx : ‖Jg.value (Jφ.value x)‖ ≤ Mg 0 := by
        rw [value_eq_curryFin0 Jg (Jφ.value x), LinearIsometryEquiv.norm_map]
        exact hBg.jet_le 0 (Nat.zero_le _) (Jφ.value x) (hImage hx)
      exact hgx.trans hMg0_le
    let J := closedPatchJetsOfFDeriv hCont0 hEq0 hDeriv J'
    refine ⟨J, fun j => match j with | 0 => Bg | m + 1 => M' m, H',
      holderBound_closedPatchJetsOfFDeriv hCont0 hEq0 hDeriv hB' hBg_nn hM₀_bd, ?_⟩
    rw [Finset.sum_range_succ']
    dsimp only
    linarith

end QuasiconvexMVT

section TubeMVT

/-- Open infinite strip of transverse radius `R`. -/
def openStrip (R : ℝ) : Set Cartesian :=
  {x : Cartesian | ‖(WithLp.toLp 2 ![x 0, x 1] : Transverse)‖ < R}

private def transverseProj (x : Cartesian) : Transverse :=
  WithLp.toLp 2 ![x 0, x 1]

private theorem continuous_transverseProj : Continuous transverseProj := by
  apply (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).comp
  apply continuous_pi
  intro i
  fin_cases i
  · exact (EuclideanSpace.proj (0 : Fin 3)).continuous
  · exact (EuclideanSpace.proj (1 : Fin 3)).continuous

private def transverseProjCLM : Cartesian →L[ℝ] Transverse where
  toFun := transverseProj
  map_add' _ _ := by ext i; fin_cases i <;> rfl
  map_smul' _ _ := by ext i; fin_cases i <;> rfl
  cont := continuous_transverseProj

theorem isOpen_openStrip (R : ℝ) : IsOpen (openStrip R) :=
  isOpen_lt continuous_transverseProj.norm continuous_const

theorem convex_openStrip (R : ℝ) : Convex ℝ (openStrip R) := by
  have hEq : openStrip R = transverseProjCLM ⁻¹' Metric.ball (0 : Transverse) R := by
    ext x
    simp only [mem_preimage, Metric.mem_ball, dist_zero_right]
    rfl
  rw [hEq]
  exact (convex_ball (0 : Transverse) R).linear_preimage transverseProjCLM.toLinearMap

theorem convex_unitTube {L : ℝ} : Convex ℝ (liftedTube (fun _ : AddCircle L => (1 : ℝ))) := by
  have hEq : liftedTube (fun _ : AddCircle L => (1 : ℝ)) = openStrip 1 := by
    ext x
    change ‖(periodicProjection L x).1‖ < 1 ↔ ‖transverseProj x‖ < 1
    rfl
  rw [hEq]
  exact convex_openStrip 1

theorem mem_openStrip_iff {R : ℝ} {x : Cartesian} :
    x ∈ openStrip R ↔ ‖(WithLp.toLp 2 ![x 0, x 1] : Transverse)‖ < R := Iff.rfl

theorem mem_closure_openStrip_of_le {R : ℝ} {x : Cartesian}
    (hx : ‖(WithLp.toLp 2 ![x 0, x 1] : Transverse)‖ ≤ R) (hR : 0 < R) :
    x ∈ closure (openStrip R) := by
  rcases eq_or_lt_of_le hx with heq | hlt
  · rw [Metric.mem_closure_iff]
    intro ε hε
    let t : ℝ := max (1 - ε / (2 * (R + 1))) 0
    have ht0 : 0 ≤ t := le_max_right _ _
    have ht1 : t < 1 := max_lt (sub_lt_self _ (div_pos hε (by positivity))) zero_lt_one
    have h1mt : 1 - t ≤ ε / (2 * (R + 1)) := by
      have : 1 - ε / (2 * (R + 1)) ≤ t := le_max_left _ _
      linarith
    have heq' : ‖transverseProj x‖ = R := heq
    let z : Cartesian := WithLp.toLp 2 ![t * x 0, t * x 1, x 2]
    refine ⟨z, ?_, ?_⟩
    · change ‖transverseProj z‖ < R
      have hz : transverseProj z = t • transverseProj x := by
        ext i; fin_cases i <;> rfl
      rw [hz, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht0, heq']
      nlinarith
    · rw [dist_eq_norm]
      have hdiff : x - z = WithLp.toLp 2 ![(1 - t) * x 0, (1 - t) * x 1, 0] := by
        ext i; fin_cases i <;> simp [z] <;> ring
      have hnorm : ‖x - z‖ = (1 - t) * ‖transverseProj x‖ := by
        apply (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (sub_nonneg.mpr ht1.le) (norm_nonneg _))).mp
        rw [hdiff, mul_pow]
        simp only [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, Fin.sum_univ_two, transverseProj]
        change ((1 - t) * x 0) ^ 2 + ((1 - t) * x 1) ^ 2 + (0 : ℝ) ^ 2 =
          (1 - t) ^ 2 * (x 0 ^ 2 + x 1 ^ 2)
        ring
      rw [hnorm, heq']
      have h1 : (1 - t) * R ≤ (ε / (2 * (R + 1))) * R := mul_le_mul_of_nonneg_right h1mt hR.le
      have h2 : (ε / (2 * (R + 1))) * R < ε := by
        rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
        nlinarith
      exact h1.trans_lt h2
  · exact subset_closure hlt

theorem liftedClosedTube_subset_openStrip {L : ℝ} {h : AddCircle L → ℝ} {R : ℝ}
    (hc : Continuous h) (hp : ∀ z, 0 < h z) (hR : ∀ z : ℝ, liftCircle L h z < R) :
    liftedClosedTube h ⊆ openStrip R := by
  intro x hx
  rw [mem_liftedClosedTube_iff_definingFunction_le hc hp, tubeDefiningFunction, sub_nonpos] at hx
  have hHor : ‖transverseProj x‖ ≤ liftCircle L h (x 2) := by
    have hPos : 0 ≤ liftCircle L h (x 2) := (hp _).le
    rw [EuclideanSpace.norm_eq, Real.sqrt_le_iff]
    refine ⟨hPos, ?_⟩
    simpa only [Fin.sum_univ_two, transverseProj, Real.norm_eq_abs, sq_abs,
      Matrix.cons_val_zero, Matrix.cons_val_one] using hx
  exact hHor.trans_lt (hR (x 2))

theorem norm_radialDifferential_le {a₀ b₀ R : ℝ} (hR : 0 ≤ R) {z : Cartesian}
    (hz : ‖(WithLp.toLp 2 ![z 0, z 1] : Transverse)‖ ≤ R) :
    ‖radialDifferential a₀ b₀ z‖ ≤ 2 * (|a₀| + R * |b₀| + 1) := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  let w := radialDifferential a₀ b₀ z v
  have hz0 : |z 0| ≤ R := (PiLp.norm_apply_le (WithLp.toLp 2 ![z 0, z 1] : Transverse) 0).trans hz
  have hz1 : |z 1| ≤ R := (PiLp.norm_apply_le (WithLp.toLp 2 ![z 0, z 1] : Transverse) 1).trans hz
  have hv0 : |v 0| ≤ ‖v‖ := PiLp.norm_apply_le v 0
  have hv1 : |v 1| ≤ ‖v‖ := PiLp.norm_apply_le v 1
  have hv2 : |v 2| ≤ ‖v‖ := PiLp.norm_apply_le v 2
  have hw0 : |w 0| ≤ (|a₀| + R * |b₀|) * ‖v‖ := by
    change |a₀ * v 0 + b₀ * z 0 * v 2| ≤ _
    calc |a₀ * v 0 + b₀ * z 0 * v 2|
        ≤ |a₀ * v 0| + |b₀ * z 0 * v 2| := abs_add_le _ _
      _ = |a₀| * |v 0| + |b₀| * |z 0| * |v 2| := by simp [abs_mul]
      _ ≤ |a₀| * ‖v‖ + |b₀| * R * ‖v‖ := by gcongr
      _ = (|a₀| + R * |b₀|) * ‖v‖ := by ring
  have hw1 : |w 1| ≤ (|a₀| + R * |b₀|) * ‖v‖ := by
    change |a₀ * v 1 + b₀ * z 1 * v 2| ≤ _
    calc |a₀ * v 1 + b₀ * z 1 * v 2|
        ≤ |a₀ * v 1| + |b₀ * z 1 * v 2| := abs_add_le _ _
      _ = |a₀| * |v 1| + |b₀| * |z 1| * |v 2| := by simp [abs_mul]
      _ ≤ |a₀| * ‖v‖ + |b₀| * R * ‖v‖ := by gcongr
      _ = (|a₀| + R * |b₀|) * ‖v‖ := by ring
  have hw2 : |w 2| ≤ ‖v‖ := by
    change |v 2| ≤ ‖v‖; exact hv2
  have hw_norm : ‖w‖ ≤ |w 0| + |w 1| + |w 2| := by
    have hSum : w = ∑ i : Fin 3, w i • (EuclideanSpace.single i (1 : ℝ) : Cartesian) := by
      simpa [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply] using
        ((EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr w).symm
    have hN (i : Fin 3) : ‖w i • (EuclideanSpace.single i (1 : ℝ) : Cartesian)‖ = |w i| := by
      rw [norm_smul, Real.norm_eq_abs, PiLp.norm_single, norm_one, mul_one]
    calc ‖w‖ = ‖∑ i : Fin 3, w i • (EuclideanSpace.single i (1 : ℝ) : Cartesian)‖ := by rw [← hSum]
      _ ≤ ∑ i : Fin 3, ‖w i • (EuclideanSpace.single i (1 : ℝ) : Cartesian)‖ := norm_sum_le _ _
      _ = |w 0| + |w 1| + |w 2| := by simp [Fin.sum_univ_three, hN, add_assoc]
  linarith [norm_nonneg v]

theorem quasiconvexMVT_liftedTube_of_bounds {L : ℝ} {h : AddCircle L → ℝ}
    (hh : ContDiff ℝ 1 (liftCircle L h)) (hp : ∀ z, 0 < h z)
    {h_min h_max M_h : ℝ} (hh_min_pos : 0 < h_min) (hh_le : h_min ≤ h_max) (hMh : 0 ≤ M_h)
    (hMin : ∀ z : ℝ, h_min ≤ liftCircle L h z)
    (hMax : ∀ z : ℝ, liftCircle L h z ≤ h_max)
    (hDeriv : ∀ z : ℝ, |deriv (liftCircle L h) z| ≤ M_h) :
    QuasiconvexMVT (liftedTube h)
      (4 * (h_max + M_h + 1) * (h_min⁻¹ + (h_max + 1) * M_h * h_min⁻¹ ^ 2 + 1)) := by
  have hc0 : Continuous h := continuous_coinduced_dom.mpr hh.continuous
  have hCl : closure (liftedTube h) = liftedClosedTube h := (liftedClosedTube_eq_closure hc0 hp).symm
  have hh_max_nn : 0 ≤ h_max := hh_min_pos.le.trans hh_le
  let K₁ : ℝ := 2 * (h_max + M_h + 1)
  let K₂ : ℝ := 2 * (h_min⁻¹ + (h_max + 1) * M_h * h_min⁻¹ ^ 2 + 1)
  let K_q : ℝ := 4 * (h_max + M_h + 1) * (h_min⁻¹ + (h_max + 1) * M_h * h_min⁻¹ ^ 2 + 1)
  have hKq_eq : K_q = K₁ * K₂ := by dsimp [K_q, K₁, K₂]; ring
  have hK₁_nn : 0 ≤ K₁ := by dsimp [K₁]; positivity
  have hK₂_nn : 0 ≤ K₂ := by dsimp [K₂]; positivity
  have hKq_nn : 0 ≤ K_q := by rw [hKq_eq]; exact mul_nonneg hK₁_nn hK₂_nn
  refine ⟨hKq_nn, ?_⟩
  intro F _ _ f k J β H M hB j hj x y hx hy
  let φ : Cartesian → Cartesian := radialMap (liftCircle L h)
  let ψ : Cartesian → Cartesian := radialMap (fun z => (liftCircle L h z)⁻¹)
  have hPhiDiff : ContDiff ℝ 1 φ := contDiff_radialMap hh
  have hPsiDiff : ContDiff ℝ 1 ψ := contDiff_radialMap (hh.inv fun z => (hh_min_pos.trans_le (hMin z)).ne')
  have hPsi_lip : ∀ a ∈ liftedTube h, ∀ b ∈ liftedTube h, ‖ψ b - ψ a‖ ≤ K₂ * ‖b - a‖ := by
    intro a ha b hb
    let S := openStrip (h_max + 1)
    have haS : a ∈ S := liftedClosedTube_subset_openStrip hc0 hp
      (fun z => (hMax z).trans_lt (lt_add_one h_max)) (subset_closure ha)
    have hbS : b ∈ S := liftedClosedTube_subset_openStrip hc0 hp
      (fun z => (hMax z).trans_lt (lt_add_one h_max)) (subset_closure hb)
    have hBound : ∀ z ∈ S, ‖fderivWithin ℝ ψ S z‖ ≤ K₂ := by
      intro z hz
      have hInvAt : HasDerivAt (fun w => (liftCircle L h w)⁻¹)
          (-(deriv (liftCircle L h) (z 2)) / (liftCircle L h (z 2)) ^ 2) (z 2) := by
        have hd := ((hh.differentiable one_ne_zero (z 2)).hasDerivAt).inv
          (hh_min_pos.trans_le (hMin (z 2))).ne'
        change HasDerivAt (fun w => (liftCircle L h w)⁻¹) _ (z 2) at hd
        simpa [neg_div] using hd
      have hFd := (hasFDerivAt_radialMap hInvAt).fderiv
      rw [fderivWithin_of_isOpen (isOpen_openStrip _) hz, hFd]
      have hzNorm : ‖(WithLp.toLp 2 ![z 0, z 1] : Transverse)‖ ≤ h_max + 1 :=
        (mem_openStrip_iff.mp hz).le
      refine (norm_radialDifferential_le (by linarith [hh_min_pos, hh_le]) hzNorm).trans ?_
      have hAbs0 : |(liftCircle L h (z 2))⁻¹| ≤ h_min⁻¹ := by
        rw [abs_inv, abs_of_pos (hh_min_pos.trans_le (hMin (z 2)))]
        exact inv_anti₀ hh_min_pos (hMin (z 2))
      have hAbs1 : |-(deriv (liftCircle L h) (z 2)) / (liftCircle L h (z 2)) ^ 2| ≤
          M_h * h_min⁻¹ ^ 2 := by
        have hMinInv_nn : 0 ≤ h_min⁻¹ := inv_nonneg.mpr hh_min_pos.le
        rw [abs_div, abs_neg, abs_of_pos (sq_pos_of_pos (hh_min_pos.trans_le (hMin (z 2)))),
          div_eq_mul_inv, ← inv_pow]
        have hLiftInv_nn : 0 ≤ (liftCircle L h (z 2))⁻¹ :=
          inv_nonneg.mpr (hh_min_pos.trans_le (hMin (z 2))).le
        exact mul_le_mul (hDeriv (z 2))
          (pow_le_pow_left₀ hLiftInv_nn (inv_anti₀ hh_min_pos (hMin (z 2))) 2)
          (pow_nonneg hLiftInv_nn 2) hMh
      have hTerm : (h_max + 1) * |-(deriv (liftCircle L h) (z 2)) / (liftCircle L h (z 2)) ^ 2| ≤
          (h_max + 1) * M_h * h_min⁻¹ ^ 2 := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left hAbs1 (by linarith [hh_max_nn])
      dsimp [K₂]
      linarith
    exact (convex_openStrip (h_max + 1)).norm_image_sub_le_of_norm_fderivWithin_le
      (fun z _ => (hPsiDiff.differentiable one_ne_zero z).differentiableWithinAt)
      hBound haS hbS
  have hOnU : ∀ a ∈ liftedTube h, ∀ b ∈ liftedTube h, ‖J.jet j a - J.jet j b‖ ≤ K_q * M (j + 1) * dist a b := by
    intro a ha b hb
    let U₁ := liftedTube (fun _ : AddCircle L => (1 : ℝ))
    have hPsi_mem : ∀ z ∈ liftedTube h, ψ z ∈ U₁ := by
      intro z hz
      change ‖(periodicProjection L (ψ z)).1‖ < 1
      have hHz : 0 < liftCircle L h (z 2) := hp ((periodicProjection L z).2)
      have hZ : ‖(periodicProjection L z).1‖ < liftCircle L h (z 2) := hz
      have hEq : (periodicProjection L (ψ z)).1 = (liftCircle L h (z 2))⁻¹ • (periodicProjection L z).1 := by
        ext i; fin_cases i <;> rfl
      rw [hEq, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hHz)]
      calc (liftCircle L h (z 2))⁻¹ * ‖(periodicProjection L z).1‖
          < (liftCircle L h (z 2))⁻¹ * liftCircle L h (z 2) :=
            mul_lt_mul_of_pos_left hZ (inv_pos.mpr hHz)
        _ = 1 := inv_mul_cancel₀ hHz.ne'
    have hPhi_mem : ∀ w ∈ U₁, φ w ∈ liftedTube h := by
      intro w hw
      change ‖(periodicProjection L (φ w)).1‖ < liftCircle L h (w 2)
      have hHz : 0 < liftCircle L h (w 2) := hp ((periodicProjection L w).2)
      have hW : ‖(periodicProjection L w).1‖ < 1 := hw
      have hEq : (periodicProjection L (φ w)).1 = liftCircle L h (w 2) • (periodicProjection L w).1 := by
        ext i; fin_cases i <;> rfl
      rw [hEq, norm_smul, Real.norm_eq_abs, abs_of_pos hHz]
      nlinarith
    have hPhi_psi (z : Cartesian) : φ (ψ z) = z := by
      ext i
      have hne : liftCircle L h (z 2) ≠ 0 := (hp _).ne'
      fin_cases i <;> simp [φ, ψ, hne]
    let c : ℝ → Cartesian := fun t => (1 - t) • ψ a + t • ψ b
    let γ : ℝ → Cartesian := fun t => φ (c t)
    have hc_mem (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : c t ∈ U₁ :=
      convex_unitTube (hPsi_mem a ha) (hPsi_mem b hb) (sub_nonneg.mpr ht.2) ht.1 (by ring)
    have hγ_mem (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : γ t ∈ liftedTube h :=
      hPhi_mem (c t) (hc_mem t ht)
    have hDerivBound (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
        ‖fderiv ℝ φ (c t) (ψ b - ψ a)‖ ≤ K_q * dist a b := by
      have hPhiAt : HasDerivAt (liftCircle L h) (deriv (liftCircle L h) ((c t) 2)) ((c t) 2) :=
        (hh.differentiable one_ne_zero _).hasDerivAt
      have hFd := (hasFDerivAt_radialMap hPhiAt).fderiv
      have hcNorm : ‖(WithLp.toLp 2 ![(c t) 0, (c t) 1] : Transverse)‖ ≤ 1 := (hc_mem t ht).le
      have hN : ‖fderiv ℝ φ (c t)‖ ≤ K₁ := by
        rw [hFd]
        refine (norm_radialDifferential_le zero_le_one hcNorm).trans ?_
        have hAbs0 : |liftCircle L h ((c t) 2)| ≤ h_max := by
          rw [abs_of_pos (hh_min_pos.trans_le (hMin _))]
          exact hMax _
        have hAbs1 : |deriv (liftCircle L h) ((c t) 2)| ≤ M_h := hDeriv _
        dsimp [K₁]
        linarith
      calc ‖fderiv ℝ φ (c t) (ψ b - ψ a)‖
          ≤ ‖fderiv ℝ φ (c t)‖ * ‖ψ b - ψ a‖ := (fderiv ℝ φ (c t)).le_opNorm _
        _ ≤ K₁ * (K₂ * ‖b - a‖) :=
            mul_le_mul hN (hPsi_lip a ha b hb) (norm_nonneg _) hK₁_nn
        _ = K_q * dist a b := by
            rw [hKq_eq, mul_assoc, dist_eq_norm, norm_sub_rev]
            dsimp [K₁, K₂]
            ring
    have hJetDeriv (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
        HasDerivWithinAt (fun s => J.jet j (γ s))
          (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j + 1) => Cartesian) F
            (J.jet (j + 1) (γ t)) (fderiv ℝ φ (c t) (ψ b - ψ a))) (Icc (0 : ℝ) 1) t := by
      have hcDiff : HasDerivAt c (ψ b - ψ a) t := by
        have h1 : HasDerivAt (fun s => (1 - s) • ψ a) ((-1 : ℝ) • ψ a) t :=
          ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).smul_const (ψ a) |>.congr_deriv (by simp)
        have h2 : HasDerivAt (fun s => s • ψ b) ((1 : ℝ) • ψ b) t :=
          (hasDerivAt_id t).smul_const (ψ b)
        refine (h1.add h2).congr_deriv ?_
        simp [sub_eq_add_neg, add_comm]
      have hφDiff : HasFDerivAt φ (fderiv ℝ φ (c t)) (c t) :=
        ((hPhiDiff.differentiable one_ne_zero (c t)).hasFDerivAt)
      have hγDiff : HasDerivAt γ (fderiv ℝ φ (c t) (ψ b - ψ a)) t :=
        hφDiff.comp_hasDerivAt t hcDiff
      have hJAt : HasFDerivAt (J.jet j)
          (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j + 1) => Cartesian) F
            (J.jet (j + 1) (γ t))) (γ t) :=
        (hasFDerivWithinAt_jet J hj (hγ_mem t ht)).hasFDerivAt
          ((isOpen_liftedTube hc0).mem_nhds (hγ_mem t ht))
      exact (hJAt.comp_hasDerivAt t hγDiff).hasDerivWithinAt
    have hMV := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_derivWithin_le
      (fun t ht => (hJetDeriv t ht).differentiableWithinAt)
      (fun t ht => by
        rw [(hJetDeriv t ht).derivWithin ((uniqueDiffOn_Icc zero_lt_one) t ht)]
        calc ‖continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j + 1) => Cartesian) F
              (J.jet (j + 1) (γ t)) (fderiv ℝ φ (c t) (ψ b - ψ a))‖
            ≤ ‖continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j + 1) => Cartesian) F
                (J.jet (j + 1) (γ t))‖ * ‖fderiv ℝ φ (c t) (ψ b - ψ a)‖ :=
              ContinuousLinearMap.le_opNorm _ _
          _ ≤ M (j + 1) * (K_q * dist a b) := by
              rw [LinearIsometryEquiv.norm_map]
              exact mul_le_mul (hB.jet_le (j + 1) hj (γ t) (subset_closure (hγ_mem t ht)))
                (hDerivBound t ht) (norm_nonneg _) (hB.M_nonneg (j + 1) hj)
          _ = K_q * M (j + 1) * dist a b := by ring)
      (right_mem_Icc.mpr zero_le_one) (left_mem_Icc.mpr zero_le_one)
    have hγ0 : γ 0 = a := by
      change φ ((1 - 0 : ℝ) • ψ a + (0 : ℝ) • ψ b) = a
      simp [hPhi_psi]
    have hγ1 : γ 1 = b := by
      change φ ((1 - 1 : ℝ) • ψ a + (1 : ℝ) • ψ b) = b
      simp [hPhi_psi]
    rw [hγ0, hγ1] at hMV
    have h01 : ‖(0 : ℝ) - 1‖ = 1 := by norm_num
    rw [h01, mul_one] at hMV
    exact hMV
  obtain ⟨ax, hax_mem, hax_tend⟩ := mem_closure_iff_seq_limit.mp hx
  obtain ⟨by_, hby_mem, hby_tend⟩ := mem_closure_iff_seq_limit.mp hy
  have hContX : Tendsto (fun n => J.jet j (ax n)) atTop (𝓝 (J.jet j x)) :=
    ((J.continuous j (Nat.le_of_succ_le hj)).continuousWithinAt hx).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hax_tend
        (Eventually.of_forall fun n => subset_closure (hax_mem n)))
  have hContY : Tendsto (fun n => J.jet j (by_ n)) atTop (𝓝 (J.jet j y)) :=
    ((J.continuous j (Nat.le_of_succ_le hj)).continuousWithinAt hy).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hby_tend
        (Eventually.of_forall fun n => subset_closure (hby_mem n)))
  have hL : Tendsto (fun n => ‖J.jet j (ax n) - J.jet j (by_ n)‖) atTop
      (𝓝 ‖J.jet j x - J.jet j y‖) := (hContX.sub hContY).norm
  have hR : Tendsto (fun n => K_q * M (j + 1) * dist (ax n) (by_ n)) atTop
      (𝓝 (K_q * M (j + 1) * dist x y)) :=
    tendsto_const_nhds.mul (hax_tend.dist hby_tend)
  exact le_of_tendsto_of_tendsto hL hR
    (Eventually.of_forall fun n => hOnU (ax n) (hax_mem n) (by_ n) (hby_mem n))

end TubeMVT

section ProfileAndMapJets

private theorem dist_addCircle_coe_le (L x y : ℝ) :
    dist (x : AddCircle L) (y : AddCircle L) ≤ dist x y := by
  rw [dist_eq_norm, dist_eq_norm, ← QuotientAddGroup.mk_sub]
  simpa using (QuotientAddGroup.norm_mk_le_norm :
    ‖((x - y : ℝ) : AddCircle L)‖ ≤ ‖x - y‖)

private theorem norm_iteratedFDeriv_real_eq_abs {f : ℝ → ℝ} (j : ℕ) (x : ℝ) :
    ‖iteratedFDeriv ℝ j f x‖ = |iteratedDeriv j f x| := by
  rw [iteratedDeriv_eq_iteratedFDeriv]
  apply le_antisymm
  · rw [ContinuousMultilinearMap.opNorm_le_iff (abs_nonneg _)]
    intro m
    have hm : m = fun i => m i • (1 : ℝ) :=
      funext fun i => ((smul_eq_mul (m i) 1).trans (mul_one (m i))).symm
    conv_lhs => rw [hm]
    rw [ContinuousMultilinearMap.map_smul_univ, norm_smul, Real.norm_eq_abs, Finset.abs_prod,
      mul_comm]
    simp only [Real.norm_eq_abs, le_rfl]
  · simpa only [Real.norm_eq_abs, abs_one, Finset.prod_const_one, mul_one] using
      (iteratedFDeriv ℝ j f x).le_opNorm (fun _ => (1 : ℝ))

/-- Construct `ClosedPatchJets (univ : Set ℝ) (liftCircle L f.val) k` directly
from `f : HolderProfile L k ν` with `HolderBudget` linear in `‖f‖`. -/
def closedPatchJets_of_holderProfile {L ν : ℝ} [Fact (0 < L)] {k : ℕ}
    (_hν₀ : 0 ≤ ν) (f : HolderProfile L k ν) :
    ClosedPatchJets (univ : Set ℝ) (liftCircle L f.val) k where
  isOpen := isOpen_univ
  contDiffOn := f.property.1.contDiffOn
  jet j x := iteratedFDeriv ℝ j (liftCircle L f.val) x
  agree j _ x _ := (iteratedFDerivWithin_univ (𝕜 := ℝ) (f := liftCircle L f.val) ▸ rfl)
  continuous j hj := (f.property.1.continuous_iteratedFDeriv (by exact_mod_cast hj)).continuousOn

theorem holderBudget_closedPatchJets_of_holderProfile {L ν : ℝ} [Fact (0 < L)] {k : ℕ}
    (hν₀ : 0 ≤ ν) (f : HolderProfile L k ν) :
    HolderBudget (closedPatchJets_of_holderProfile hν₀ f) ν (((k : ℝ) + 2) * ‖f‖) := by
  refine ⟨fun _ => ‖f‖, ‖f‖, ⟨fun _ _ => norm_nonneg f, norm_nonneg f, ?_, ?_⟩, ?_⟩
  · intro j hj x _
    change ‖iteratedFDeriv ℝ j (liftCircle L f.val) x‖ ≤ ‖f‖
    rw [norm_iteratedFDeriv_real_eq_abs]
    exact abs_circleJet_le_norm f hj x
  · intro x _ y _ _
    change ‖iteratedFDeriv ℝ k (liftCircle L f.val) x -
      iteratedFDeriv ℝ k (liftCircle L f.val) y‖ ≤ ‖f‖ * dist x y ^ ν
    have hDiffNorm : ‖iteratedFDeriv ℝ k (liftCircle L f.val) x -
        iteratedFDeriv ℝ k (liftCircle L f.val) y‖ =
        |circleJet L k f.val x - circleJet L k f.val y| := by
      change _ = |iteratedDeriv k (liftCircle L f.val) x - iteratedDeriv k (liftCircle L f.val) y|
      rw [iteratedDeriv_eq_iteratedFDeriv, iteratedDeriv_eq_iteratedFDeriv]
      apply le_antisymm
      · rw [ContinuousMultilinearMap.opNorm_le_iff (abs_nonneg _)]
        intro m
        have hm : m = fun i => m i • (1 : ℝ) :=
          funext fun i => ((smul_eq_mul (m i) 1).trans (mul_one (m i))).symm
        conv_lhs => rw [hm]
        rw [sub_apply, ContinuousMultilinearMap.map_smul_univ,
          ContinuousMultilinearMap.map_smul_univ, ← smul_sub, norm_smul, Real.norm_eq_abs,
          Finset.abs_prod, mul_comm]
        simp only [Real.norm_eq_abs, le_rfl]
      · simpa only [← sub_apply, Real.norm_eq_abs, abs_one,
          Finset.prod_const_one, mul_one] using
          (iteratedFDeriv ℝ k (liftCircle L f.val) x -
            iteratedFDeriv ℝ k (liftCircle L f.val) y).le_opNorm (fun _ => (1 : ℝ))
    rw [hDiffNorm]
    refine (abs_circleJet_sub_le_norm f x y).trans ?_
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow dist_nonneg (dist_addCircle_coe_le L x y) hν₀) (norm_nonneg f)
  · simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
    linarith

/-- Pullback of `ClosedPatchJets` along a continuous linear map `L : E →L[ℝ] V` with `‖L‖ ≤ 1`. -/
def closedPatchJetsCompLinear {E V F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U : Set E} {W : Set V} {g : V → F} {k : ℕ}
    (hU : IsOpen U) (L : E →L[ℝ] V) (hMap : MapsTo L U W)
    (J : ClosedPatchJets W g k) : ClosedPatchJets U (g ∘ L) k where
  isOpen := hU
  contDiffOn := J.contDiffOn.comp L.contDiff.contDiffOn hMap
  jet j x := (J.jet j (L x)).compContinuousLinearMap (fun _ => L)
  agree := fun j hj x hx => by
    change (J.jet j (L x)).compContinuousLinearMap (fun _ => L) =
      iteratedFDerivWithin ℝ j (g ∘ L) U x
    have hPreOpen : IsOpen (L ⁻¹' W) := J.isOpen.preimage L.continuous
    have hSub : U ⊆ L ⁻¹' W := hMap
    have hEqPre : iteratedFDerivWithin ℝ j (g ∘ L) (L ⁻¹' W) x =
        iteratedFDerivWithin ℝ j (g ∘ L) U x :=
      (iteratedFDerivWithin_subset hSub hU.uniqueDiffOn hPreOpen.uniqueDiffOn
        (J.contDiffOn.of_le (by exact_mod_cast hj) |>.comp L.contDiff.contDiffOn
          (fun _ hy => hy)) hx).symm
    rw [J.agree j hj (hMap hx), ← hEqPre]
    exact (L.iteratedFDerivWithin_comp_right J.contDiffOn J.isOpen.uniqueDiffOn
      hPreOpen.uniqueDiffOn (hMap hx) (by exact_mod_cast hj)).symm
  continuous := fun j hj => by
    let compMap : SpatialJet V F j →L[ℝ] SpatialJet E F j :=
      { toFun := fun S => S.compContinuousLinearMap (fun _ => L)
        map_add' := fun _ _ => by ext m; simp
        map_smul' := fun _ _ => by ext m; simp
        cont := by
          let lm : SpatialJet V F j →ₗ[ℝ] SpatialJet E F j :=
            { toFun := fun S => S.compContinuousLinearMap (fun _ => L)
              map_add' := fun _ _ => by ext m; simp
              map_smul' := fun _ _ => by ext m; simp }
          exact (lm.mkContinuous (‖L‖ ^ j) fun S => by
            calc ‖lm S‖ ≤ ‖S‖ * ∏ _i : Fin j, ‖L‖ :=
                  S.norm_compContinuousLinearMap_le (fun _ => L)
              _ = ‖L‖ ^ j * ‖S‖ := by
                  simp [Finset.prod_const, mul_comm]).continuous }
    have hMapCl : MapsTo L (closure U) (closure W) := fun x hx =>
      closure_mono hMap.image_subset (L.continuous.continuousOn.image_closure (mem_image_of_mem L hx))
    exact compMap.continuous.comp_continuousOn ((J.continuous j hj).comp L.continuous.continuousOn hMapCl)

theorem holderBudget_closedPatchJetsCompLinear {E V F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U : Set E} {W : Set V} {g : V → F} {k : ℕ}
    (hU : IsOpen U) (L : E →L[ℝ] V) (hL : ‖L‖ ≤ 1) (hMap : MapsTo L U W)
    {J : ClosedPatchJets W g k} {β B : ℝ} (hβ₀ : 0 ≤ β) (hJ : HolderBudget J β B) :
    HolderBudget (closedPatchJetsCompLinear hU L hMap J) β B := by
  obtain ⟨M, H, hB, hSum⟩ := hJ
  have hMapCl : MapsTo L (closure U) (closure W) := fun x hx =>
    closure_mono hMap.image_subset (L.continuous.continuousOn.image_closure (mem_image_of_mem L hx))
  refine ⟨M, H, ⟨hB.M_nonneg, hB.H_nonneg, ?_, ?_⟩, hSum⟩
  · intro j hj x hx
    change ‖(J.jet j (L x)).compContinuousLinearMap (fun _ => L)‖ ≤ M j
    have hPow : (∏ _i : Fin j, ‖L‖) ≤ 1 := by
      simp only [Finset.prod_const, Finset.card_fin]
      exact pow_le_one₀ (norm_nonneg L) hL
    exact ((J.jet j (L x)).norm_compContinuousLinearMap_le (fun _ => L)).trans
      ((mul_le_of_le_one_right (norm_nonneg _) hPow).trans (hB.jet_le j hj (L x) (hMapCl hx)))
  · intro x hx y hy _hxy
    change ‖(J.jet k (L x)).compContinuousLinearMap (fun _ => L) -
      (J.jet k (L y)).compContinuousLinearMap (fun _ => L)‖ ≤ H * dist x y ^ β
    have hSub : (J.jet k (L x)).compContinuousLinearMap (fun _ => L) -
        (J.jet k (L y)).compContinuousLinearMap (fun _ => L) =
        (J.jet k (L x) - J.jet k (L y)).compContinuousLinearMap (fun _ => L) := by
      ext m; simp
    have hPow : (∏ _i : Fin k, ‖L‖) ≤ 1 := by
      simp only [Finset.prod_const, Finset.card_fin]
      exact pow_le_one₀ (norm_nonneg L) hL
    rw [hSub]
    refine ((J.jet k (L x) - J.jet k (L y)).norm_compContinuousLinearMap_le (fun _ => L)).trans ?_
    refine (mul_le_of_le_one_right (norm_nonneg _) hPow).trans ?_
    by_cases hEq : L x = L y
    · simp only [hEq, sub_self, norm_zero]
      exact mul_nonneg hB.H_nonneg (Real.rpow_nonneg dist_nonneg _)
    · refine (hB.increment_le (L x) (hMapCl hx) (L y) (hMapCl hy) hEq).trans ?_
      have hDist : dist (L x) (L y) ≤ dist x y := by
        rw [dist_eq_norm, dist_eq_norm, ← map_sub]
        exact (L.le_opNorm (x - y)).trans (mul_le_of_le_one_left (norm_nonneg _) hL)
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow dist_nonneg hDist hβ₀) hB.H_nonneg

private def transverseCoordCLM (i : Fin 2) : Cartesian →L[ℝ] ℝ :=
  EuclideanSpace.proj (⟨i.1, by omega⟩ : Fin 3)

private theorem norm_transverseCoordCLM_le (i : Fin 2) : ‖transverseCoordCLM i‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro v
  rw [one_mul, Real.norm_eq_abs]
  exact PiLp.norm_apply_le v ⟨i.1, by omega⟩

private theorem norm_transverseCoord_le_of_mem_closure_openStrip {R : ℝ} (_hR : 0 ≤ R)
    (i : Fin 2) {x : Cartesian} (hx : x ∈ closure (openStrip R)) :
    |x ⟨i.1, by omega⟩| ≤ R := by
  have hCl : closure (openStrip R) ⊆ {y : Cartesian | ‖transverseProj y‖ ≤ R} :=
    closure_minimal (fun y hy => (mem_openStrip_iff.mp hy).le)
      (isClosed_le continuous_transverseProj.norm continuous_const)
  have hLe : ‖transverseProj x‖ ≤ R := hCl hx
  have hi : |x ⟨i.1, by omega⟩| = |transverseProj x i| := by
    fin_cases i <;> rfl
  rw [hi]
  exact (PiLp.norm_apply_le (transverseProj x) i).trans hLe

private theorem iteratedFDeriv_clm_eq_zero_of_two_le {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (T : E →L[ℝ] F) : ∀ {j : ℕ}, 2 ≤ j → ∀ (x : E), iteratedFDeriv ℝ j T x = 0 := by
  intro j hj x
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hj
  rw [Nat.add_comm]
  induction m generalizing x with
  | zero =>
    rw [zero_add, iteratedFDeriv_succ_eq_comp_left]
    have hConst : iteratedFDeriv ℝ 1 T = fun _ =>
        (continuousMultilinearCurryFin1 ℝ E F).symm T := by
      funext y
      ext v
      simp [iteratedFDeriv_one_apply]
    change (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin 2 => E) F).symm
        (fderiv ℝ (iteratedFDeriv ℝ 1 T) x) = 0
    rw [hConst, (hasFDerivAt_const _ x).fderiv]
    ext v
    simp
  | succ m ih =>
    have h0 : iteratedFDeriv ℝ (m + 2) T = fun _ => 0 := funext fun y => ih y (by omega)
    rw [iteratedFDeriv_succ_eq_comp_left]
    dsimp only [Function.comp_apply]
    rw [h0, (hasFDerivAt_const _ x).fderiv]
    ext v
    simp

/-- Jets of the bounded transverse coordinate `x ↦ x i` (`i = 0, 1`) on `openStrip R`. -/
def closedPatchJets_transverseCoord {R : ℝ} (_hR : 0 < R) (i : Fin 2) (k : ℕ) :
    ClosedPatchJets (openStrip R) (fun x : Cartesian => x ⟨i.1, by omega⟩) k where
  isOpen := isOpen_openStrip R
  contDiffOn := (transverseCoordCLM i).contDiff.contDiffOn
  jet j x := match j with
    | 0 => (continuousMultilinearCurryFin0 ℝ Cartesian ℝ).symm (x ⟨i.1, by omega⟩)
    | 1 => (continuousMultilinearCurryFin1 ℝ Cartesian ℝ).symm (transverseCoordCLM i)
    | _ + 2 => 0
  agree j _ x hx := by
    rw [iteratedFDerivWithin_of_isOpen j (isOpen_openStrip R) hx]
    cases j with
    | zero => ext m; simp [iteratedFDeriv_zero_apply]
    | succ j =>
      cases j with
      | zero =>
        change (continuousMultilinearCurryFin1 ℝ Cartesian ℝ).symm (transverseCoordCLM i) =
            iteratedFDeriv ℝ 1 (⇑(transverseCoordCLM i)) x
        ext m
        rw [iteratedFDeriv_one_apply]
        change (transverseCoordCLM i) (m 0) = (fderiv ℝ (⇑(transverseCoordCLM i)) x) (m 0)
        rw [(transverseCoordCLM i).hasFDerivAt.fderiv]
      | succ j => exact (iteratedFDeriv_clm_eq_zero_of_two_le (transverseCoordCLM i) (by omega) x).symm
  continuous j _ := by
    cases j with
    | zero =>
      exact (continuousMultilinearCurryFin0 ℝ Cartesian ℝ).symm.continuous.comp_continuousOn
        (transverseCoordCLM i).continuous.continuousOn
    | succ j =>
      cases j with
      | zero => exact continuousOn_const
      | succ _ => exact continuousOn_const

theorem holderBudget_closedPatchJets_transverseCoord {R ν : ℝ} (hR : 0 < R)
    (hν₀ : 0 ≤ ν) (hν₁ : ν ≤ 1) (i : Fin 2) (k : ℕ) :
    HolderBudget (closedPatchJets_transverseCoord hR i k) ν (3 * R + 2) := by
  refine ⟨fun j => match j with | 0 => R | 1 => 1 | _ + 2 => 0,
    if k = 0 then 2 * R + 1 else 0, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · intro j _
    rcases j with _ | _ | j <;> simp [hR.le]
  · split_ifs <;> positivity
  · intro j _ x hx
    cases j with
    | zero =>
      change ‖(continuousMultilinearCurryFin0 ℝ Cartesian ℝ).symm (x ⟨i.1, by omega⟩)‖ ≤ R
      rw [LinearIsometryEquiv.norm_map, Real.norm_eq_abs]
      exact norm_transverseCoord_le_of_mem_closure_openStrip hR.le i hx
    | succ j =>
      cases j with
      | zero =>
        change ‖(continuousMultilinearCurryFin1 ℝ Cartesian ℝ).symm (transverseCoordCLM i)‖ ≤ 1
        rw [LinearIsometryEquiv.norm_map]
        exact norm_transverseCoordCLM_le i
      | succ j =>
        change ‖(0 : SpatialJet Cartesian ℝ (j + 2))‖ ≤ 0
        rw [norm_zero]
  · intro x hx y hy hxy
    cases k with
    | zero =>
      change ‖(continuousMultilinearCurryFin0 ℝ Cartesian ℝ).symm (x ⟨i.1, by omega⟩) -
          (continuousMultilinearCurryFin0 ℝ Cartesian ℝ).symm (y ⟨i.1, by omega⟩)‖ ≤
          (2 * R + 1) * dist x y ^ ν
      rw [← LinearIsometryEquiv.map_sub, LinearIsometryEquiv.norm_map, Real.norm_eq_abs]
      by_cases hd : dist x y ≤ 1
      · have hDiff : |x ⟨i.1, by omega⟩ - y ⟨i.1, by omega⟩| ≤ dist x y := by
          rw [← Real.norm_eq_abs, ← PiLp.sub_apply]
          exact (PiLp.norm_apply_le (x - y) ⟨i.1, by omega⟩).trans_eq (dist_eq_norm x y).symm
        have hPow : dist x y ≤ dist x y ^ ν := by
          simpa only [Real.rpow_one] using
            Real.rpow_le_rpow_of_exponent_ge (dist_pos.mpr hxy) hd hν₁
        exact hDiff.trans ((hPow.trans (le_mul_of_one_le_left (Real.rpow_nonneg dist_nonneg _)
          (by linarith [hR.le]))))
      · have hd1 : 1 ≤ dist x y := (not_le.mp hd).le
        have hPow : 1 ≤ dist x y ^ ν := Real.one_le_rpow hd1 hν₀
        have hxB := norm_transverseCoord_le_of_mem_closure_openStrip hR.le i hx
        have hyB := norm_transverseCoord_le_of_mem_closure_openStrip hR.le i hy
        have hBd : |x ⟨i.1, by omega⟩ - y ⟨i.1, by omega⟩| ≤ 2 * R := by
          calc |x ⟨i.1, by omega⟩ - y ⟨i.1, by omega⟩|
              ≤ |x ⟨i.1, by omega⟩| + |y ⟨i.1, by omega⟩| := abs_sub _ _
            _ ≤ R + R := add_le_add hxB hyB
            _ = 2 * R := by ring
        calc |x ⟨i.1, by omega⟩ - y ⟨i.1, by omega⟩| ≤ 2 * R := hBd
          _ ≤ 2 * R + 1 := by linarith
          _ = (2 * R + 1) * 1 := by ring
          _ ≤ (2 * R + 1) * dist x y ^ ν := mul_le_mul_of_nonneg_left hPow (by positivity)
    | succ k =>
      change ‖(closedPatchJets_transverseCoord hR i (k + 1)).jet (k + 1) x -
          (closedPatchJets_transverseCoord hR i (k + 1)).jet (k + 1) y‖ ≤ _
      cases k with
      | zero =>
        change ‖(continuousMultilinearCurryFin1 ℝ Cartesian ℝ).symm (transverseCoordCLM i) -
            (continuousMultilinearCurryFin1 ℝ Cartesian ℝ).symm (transverseCoordCLM i)‖ ≤ _
        simp only [sub_self, norm_zero]
        positivity
      | succ k =>
        change ‖(0 : SpatialJet Cartesian ℝ (k + 2)) - 0‖ ≤ _
        simp only [sub_self, norm_zero]
        positivity
  · cases k with
    | zero =>
      simp only [↓reduceIte, Nat.zero_add, Finset.sum_range_one]
      linarith
    | succ k =>
      have hSum : (∑ j ∈ Finset.range (k + 2), match j with | 0 => R | 1 => 1 | _ + 2 => (0 : ℝ)) =
          R + 1 := by
        rw [Finset.sum_range_succ']
        simp only [Finset.sum_range_succ']
        simp
        ring
      simp only [Nat.succ_ne_zero, ↓reduceIte, add_zero, hSum]
      linarith

/-- On `openStrip R`, `(radialMap a - id)` has `ClosedPatchJets` of order `k`
with `HolderBudget` linearly proportional to a `HolderBudget` of `a - 1` on `ℝ`. -/
theorem exists_closedPatchJets_radialMap_sub_id {R ν : ℝ} (hR : 0 < R)
    (hν₀ : 0 ≤ ν) (hν₁ : ν ≤ 1) (k : ℕ) :
    ∃ C ≥ 0, ∀ {a : ℝ → ℝ} (Ja1 : ClosedPatchJets (univ : Set ℝ) (fun z => a z - 1) k)
      {Ba1 : ℝ}, HolderBudget Ja1 ν Ba1 →
      ∃ J : ClosedPatchJets (openStrip R) (fun x => radialMap a x - x) k,
        HolderBudget J ν (C * Ba1) := by
  let zProj : Cartesian →L[ℝ] ℝ := EuclideanSpace.proj (2 : Fin 3)
  have hzNorm : ‖zProj‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro v
    rw [one_mul, Real.norm_eq_abs]
    exact PiLp.norm_apply_le v 2
  obtain ⟨C_bil, hC_bil, hBil⟩ := exists_closedPatchJets_bilinear (E := Cartesian) k
  let Bmul : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := ContinuousLinearMap.mul ℝ ℝ
  have hBmul : ∀ u v : ℝ, ‖Bmul u v‖ ≤ 1 * ‖u‖ * ‖v‖ := fun u v => by simp [Bmul]
  let toCart : (Cartesian × Cartesian) →L[ℝ] Cartesian :=
    ContinuousLinearMap.fst ℝ Cartesian Cartesian +
      (ContinuousLinearMap.snd ℝ Cartesian Cartesian)
  let e0 : ℝ →L[ℝ] Cartesian :=
    ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) (EuclideanSpace.single 0 1)
  let e1 : ℝ →L[ℝ] Cartesian :=
    ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) (EuclideanSpace.single 1 1)
  have he0 : ‖e0‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun r => by
    rw [show e0 r = r • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) from rfl,
      norm_smul, Real.norm_eq_abs, PiLp.norm_single, norm_one, mul_one]
    exact le_mul_of_one_le_left (abs_nonneg r) le_rfl
  have he1 : ‖e1‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun r => by
    rw [show e1 r = r • EuclideanSpace.single (1 : Fin 3) (1 : ℝ) from rfl,
      norm_smul, Real.norm_eq_abs, PiLp.norm_single, norm_one, mul_one]
    exact le_mul_of_one_le_left (abs_nonneg r) le_rfl
  refine ⟨2 * (C_bil * 1 * (3 * R + 2)), by positivity, fun {a} Ja1 {Ba1} hBa1 => ?_⟩
  have hBa1_nn : 0 ≤ Ba1 := holderBudget_nonneg hBa1
  let JaZ := closedPatchJetsCompLinear (isOpen_openStrip R) zProj (fun _ _ => mem_univ _) Ja1
  have hJaZ : HolderBudget JaZ ν Ba1 :=
    holderBudget_closedPatchJetsCompLinear (isOpen_openStrip R) zProj hzNorm _ hν₀ hBa1
  let Jx0 := closedPatchJets_transverseCoord hR 0 k
  let Jx1 := closedPatchJets_transverseCoord hR 1 k
  have hJx0 : HolderBudget Jx0 ν (3 * R + 2) :=
    holderBudget_closedPatchJets_transverseCoord hR hν₀ hν₁ 0 k
  have hJx1 : HolderBudget Jx1 ν (3 * R + 2) :=
    holderBudget_closedPatchJets_transverseCoord hR hν₀ hν₁ 1 k
  obtain ⟨J0, hJ0⟩ := hBil Bmul 1 zero_le_one hBmul (convex_openStrip R) JaZ Jx0
    hν₀ hν₁ hJaZ hJx0
  obtain ⟨J1, hJ1⟩ := hBil Bmul 1 zero_le_one hBmul (convex_openStrip R) JaZ Jx1
    hν₀ hν₁ hJaZ hJx1
  let Jv0 := closedPatchJetsCompCLM e0 J0
  let Jv1 := closedPatchJetsCompCLM e1 J1
  have hJv0 : HolderBudget Jv0 ν (C_bil * 1 * Ba1 * (3 * R + 2)) :=
    holderBudget_mono (holderBudget_closedPatchJetsCompCLM e0 hJ0)
      (mul_le_of_le_one_left (by positivity) he0)
  have hJv1 : HolderBudget Jv1 ν (C_bil * 1 * Ba1 * (3 * R + 2)) :=
    holderBudget_mono (holderBudget_closedPatchJetsCompCLM e1 hJ1)
      (mul_le_of_le_one_left (by positivity) he1)
  let Jsum := closedPatchJetsAdd Jv0 Jv1
  have hJsum : HolderBudget Jsum ν (2 * (C_bil * 1 * (3 * R + 2)) * Ba1) := by
    have hB := holderBudget_closedPatchJetsAdd hJv0 hJv1
    exact holderBudget_mono hB (by ring_nf; rfl)
  have hEqOn : EqOn (fun x => e0 (Bmul (a (zProj x) - 1) (x 0)) +
      e1 (Bmul (a (zProj x) - 1) (x 1))) (fun x => radialMap a x - x) (openStrip R) := by
    intro x _
    ext i
    fin_cases i <;> simp [e0, e1, Bmul, zProj, radialMap]
  obtain ⟨M, H, hB, hSum⟩ := hJsum
  exact ⟨Jsum.transfer hEqOn, ⟨M, H, ⟨hB.M_nonneg, hB.H_nonneg, hB.jet_le, hB.increment_le⟩, hSum⟩⟩

/-- General composition with a map `φ` whose derivative `fderiv ℝ φ` has a `ClosedPatchJets`
and `HolderBudget` (without needing `φ` itself to be bounded on `closure U`). -/
theorem exists_closedPatchJets_comp_of_derivBudget {E V : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] :
    ∀ k : ℕ, ∀ (β K_q K_lip K_d : ℝ), 0 ≤ β → β ≤ 1 → 0 ≤ K_q → 0 ≤ K_lip → 0 ≤ K_d →
      ∃ C ≥ 0, ∀ {W_sp : Type} [NormedAddCommGroup W_sp] [NormedSpace ℝ W_sp]
        {U : Set E} {W : Set V}, QuasiconvexMVT U K_q →
        ∀ {φ : E → V} {g : V → W_sp},
        MapsTo φ U W → ContinuousOn φ (closure U) →
        (∀ x ∈ closure U, ∀ y ∈ closure U, ‖φ x - φ y‖ ≤ K_lip * dist x y) →
        (∀ x ∈ U, HasFDerivAt φ (fderiv ℝ φ x) x) →
        ∀ (Jφ' : ClosedPatchJets U (fderiv ℝ φ) k) (Jg : ClosedPatchJets W g k)
        {Bg : ℝ}, HolderBudget Jφ' β K_d → HolderBudget Jg β Bg →
        ∃ J : ClosedPatchJets U (fun x => g (φ x)) k,
          HolderBudget J β (C * Bg) := by
  intro k
  induction k with
  | zero =>
    intro β K_q K_lip K_d hβ₀ hβ₁ hKq hKlip hKd
    refine ⟨1 + K_lip ^ β, by positivity, ?_⟩
    intro W_sp _ _ U W _hMVT φ g hMap hContPhi hLipPhi _hDeriv Jφ' Jg Bg _hJφ' hJg
    obtain ⟨Mg, Hg, hBg, hSumG⟩ := hJg
    simp only [Nat.zero_add, Finset.sum_range_one] at hSumG
    have hMg0 : 0 ≤ Mg 0 := hBg.M_nonneg 0 le_rfl
    have hImage : MapsTo φ (closure U) (closure W) := by
      intro x hx
      exact closure_mono hMap.image_subset (hContPhi.image_closure (mem_image_of_mem φ hx))
    have hCont : ContinuousOn (fun x => Jg.value (φ x)) (closure U) :=
      (closedPatchJets_value_continuousOn Jg).comp hContPhi hImage
    have hEq0 : EqOn (fun x => Jg.value (φ x)) (fun x => g (φ x)) U := fun x hx =>
      Jg.value_eq (hMap hx)
    let J : ClosedPatchJets U (fun x => g (φ x)) 0 :=
      closedPatchJetsZero Jφ'.isOpen hCont hEq0
    refine ⟨J, fun _ => Mg 0, Hg * K_lip ^ β,
      holderBound_closedPatchJetsZero Jφ'.isOpen hCont hEq0 hMg0
        (mul_nonneg hBg.H_nonneg (Real.rpow_nonneg hKlip _)) ?_ ?_, ?_⟩
    · intro x hx
      rw [value_eq_curryFin0 Jg (φ x), LinearIsometryEquiv.norm_map]
      exact hBg.jet_le 0 le_rfl (φ x) (hImage hx)
    · intro x hx y hy _hxy
      have hPow : ‖φ x - φ y‖ ^ β ≤ (K_lip * dist x y) ^ β :=
        Real.rpow_le_rpow (norm_nonneg _) (hLipPhi x hx y hy) hβ₀
      rw [Real.mul_rpow hKlip dist_nonneg] at hPow
      by_cases hEqv : φ x = φ y
      · simp only [hEqv, sub_self, norm_zero]
        exact mul_nonneg (mul_nonneg hBg.H_nonneg (Real.rpow_nonneg hKlip _))
          (Real.rpow_nonneg dist_nonneg _)
      · have hInc : ‖Jg.value (φ x) - Jg.value (φ y)‖ ≤ Hg * dist (φ x) (φ y) ^ β := by
          have hSub : Jg.value (φ x) - Jg.value (φ y) =
              (continuousMultilinearCurryFin0 ℝ V W_sp)
                (Jg.jet 0 (φ x) - Jg.jet 0 (φ y)) := by
            rw [value_eq_curryFin0 Jg (φ x), value_eq_curryFin0 Jg (φ y), ← map_sub]
          rw [hSub, LinearIsometryEquiv.norm_map]
          exact hBg.increment_le (φ x) (hImage hx) (φ y) (hImage hy) hEqv
        rw [dist_eq_norm] at hInc
        calc ‖Jg.value (φ x) - Jg.value (φ y)‖ ≤ Hg * ‖φ x - φ y‖ ^ β := hInc
          _ ≤ Hg * (K_lip ^ β * dist x y ^ β) := mul_le_mul_of_nonneg_left hPow hBg.H_nonneg
          _ = Hg * K_lip ^ β * dist x y ^ β := by ring
    · simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
      have h1 : Mg 0 ≤ Bg := by linarith [hBg.H_nonneg]
      have h2 : Hg ≤ Bg := by linarith
      have h3 : Hg * K_lip ^ β ≤ Bg * K_lip ^ β :=
        mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg hKlip _)
      linarith
  | succ k ih =>
    intro β K_q K_lip K_d hβ₀ hβ₁ hKq hKlip hKd
    obtain ⟨C_ih, hC_ih, hIH⟩ := ih β K_q K_lip ((3 + K_q) * K_d) hβ₀ hβ₁ hKq hKlip (by positivity)
    obtain ⟨C_bil, hC_bil, hBil⟩ := exists_closedPatchJets_bilinear_mvt (E := E) hKq k
    refine ⟨1 + C_bil * C_ih * ((3 + K_q) * K_d), by positivity, ?_⟩
    intro W_sp _ _ U W hMVT φ g hMap hContPhi hLipPhi hDerivPhi Jφ' Jg Bg hJφ' hJg
    have hBg_nn : 0 ≤ Bg := holderBudget_nonneg hJg
    have hJφ'Le : HolderBudget (closedPatchJetsOfLe Jφ' (Nat.le_succ k)) β ((3 + K_q) * K_d) :=
      holderBudget_ofLe_mvt hMVT Jφ' hβ₀ hβ₁ hJφ' (Nat.le_succ k)
    have hJgD : HolderBudget Jg.derivative β Bg := by
      obtain ⟨M, H, hB, hSum⟩ := hJg
      refine ⟨fun j => M (j + 1), H, hB.derivative, ?_⟩
      rw [Finset.sum_range_succ'] at hSum
      linarith [hB.M_nonneg 0 (Nat.zero_le _)]
    obtain ⟨JgComp, hJgComp⟩ := hIH hMVT hMap hContPhi hLipPhi hDerivPhi
      (closedPatchJetsOfLe Jφ' (Nat.le_succ k)) Jg.derivative hJφ'Le hJgD
    let compBilin : (V →L[ℝ] W_sp) →L[ℝ] (E →L[ℝ] V) →L[ℝ] (E →L[ℝ] W_sp) :=
      ContinuousLinearMap.compL ℝ E V W_sp
    have hCompNorm : ∀ A : V →L[ℝ] W_sp, ∀ B : E →L[ℝ] V, ‖compBilin A B‖ ≤ 1 * ‖A‖ * ‖B‖ :=
      fun A B => by rw [one_mul]; exact ContinuousLinearMap.opNorm_comp_le A B
    obtain ⟨J', hJ'⟩ := hBil compBilin 1 zero_le_one hCompNorm hMVT JgComp
      (closedPatchJetsOfLe Jφ' (Nat.le_succ k)) hβ₀ hβ₁ hJgComp hJφ'Le
    have hImage : MapsTo φ (closure U) (closure W) := by
      intro x hx
      exact closure_mono hMap.image_subset (hContPhi.image_closure (mem_image_of_mem φ hx))
    have hCont0 : ContinuousOn (fun x => Jg.value (φ x)) (closure U) :=
      (closedPatchJets_value_continuousOn Jg).comp hContPhi hImage
    have hEq0 : EqOn (fun x => Jg.value (φ x)) (fun x => g (φ x)) U := fun x hx =>
      Jg.value_eq (hMap hx)
    have hDerivComp : ∀ x ∈ U, HasFDerivWithinAt (fun y => g (φ y))
        (compBilin (fderivWithin ℝ g W (φ x)) (fderiv ℝ φ x)) U x := by
      intro x hx
      have hgx := (Jg.contDiffOn.of_le (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le k))
        |>.differentiableOn one_ne_zero (φ x) (hMap hx)).hasFDerivWithinAt
      exact hgx.comp x (hDerivPhi x hx).hasFDerivWithinAt hMap
    obtain ⟨M', H', hB', hSum'⟩ := hJ'
    obtain ⟨Mg, Hg, hBg, hSumG⟩ := hJg
    have hMg0_le : Mg 0 ≤ Bg := by
      have : Mg 0 ≤ ∑ j ∈ Finset.range (k + 2), Mg j :=
        Finset.single_le_sum (fun j hj => hBg.M_nonneg j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)))
          (Finset.mem_range.mpr (Nat.zero_lt_succ _))
      linarith [hBg.H_nonneg]
    have hM₀_bd : ∀ x ∈ closure U, ‖Jg.value (φ x)‖ ≤ Bg := fun x hx => by
      have hgx : ‖Jg.value (φ x)‖ ≤ Mg 0 := by
        rw [value_eq_curryFin0 Jg (φ x), LinearIsometryEquiv.norm_map]
        exact hBg.jet_le 0 (Nat.zero_le _) (φ x) (hImage hx)
      exact hgx.trans hMg0_le
    let J := closedPatchJetsOfFDeriv hCont0 hEq0 hDerivComp J'
    refine ⟨J, fun j => match j with | 0 => Bg | m + 1 => M' m, H',
      holderBound_closedPatchJetsOfFDeriv hCont0 hEq0 hDerivComp hB' hBg_nn hM₀_bd, ?_⟩
    rw [Finset.sum_range_succ']
    dsimp only
    linarith

end ProfileAndMapJets

section NormComparison

theorem hasClosedTubeHolder_of_eqOn {L : ℝ} {h : AddCircle L → ℝ} {k : ℕ} {ν : ℝ}
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f g : PeriodicSpace L → F}
    (hc : Continuous h) (hp : ∀ z, 0 < h z) (hfg : EqOn f g (closure (tube h))) :
    (HasClosedTubeHolder L h k ν f ↔ HasClosedTubeHolder L h k ν g) ∧
      closedTubeHolderNorm L h k ν f = closedTubeHolderNorm L h k ν g := by
  have hLift : EqOn (liftField L f) (liftField L g) (liftedClosedTube h) := fun x hx =>
    hfg hx
  have hOpen : EqOn (liftField L f) (liftField L g) (liftedTube h) :=
    hLift.mono (fun _ hx => (liftedClosedTube_eq_closure hc hp).symm ▸ subset_closure hx)
  constructor
  · constructor
    · rintro ⟨J, hVal, M, H, hB⟩
      refine ⟨J.transfer hOpen, ?_, M, H, ⟨hB.M_nonneg, hB.H_nonneg, hB.jet_le, hB.increment_le⟩⟩
      intro x hx
      exact (hVal hx).trans (hLift hx)
    · rintro ⟨J, hVal, M, H, hB⟩
      refine ⟨J.transfer hOpen.symm, ?_, M, H, ⟨hB.M_nonneg, hB.H_nonneg, hB.jet_le, hB.increment_le⟩⟩
      intro x hx
      exact (hVal hx).trans (hLift hx).symm
  · unfold closedTubeHolderNorm
    congr 1
    ext r
    constructor
    · rintro ⟨J, hVal, rfl⟩
      exact ⟨J.transfer hOpen, fun x hx => (hVal hx).trans (hLift hx), rfl⟩
    · rintro ⟨J, hVal, rfl⟩
      exact ⟨J.transfer hOpen.symm, fun x hx => (hVal hx).trans (hLift hx).symm, rfl⟩

theorem norm_jet_sub_le_closedTubeHolderNorm {L : ℝ} {h : AddCircle L → ℝ} {k : ℕ} {ν : ℝ}
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {g₁ g₂ : PeriodicSpace L → F}
    (hc : Continuous h) (hp : ∀ z, 0 < h z)
    {J₁ : ClosedPatchJets (liftedTube h) (liftField L g₁) k}
    (_hV₁ : EqOn J₁.value (liftField L g₁) (liftedClosedTube h))
    {J₂ : ClosedPatchJets (liftedTube h) (liftField L g₂) k}
    (_hV₂ : EqOn J₂.value (liftField L g₂) (liftedClosedTube h))
    (hSub : HasClosedTubeHolder L h k ν (g₁ - g₂))
    {j : ℕ} (hj : j ≤ k) {x : Cartesian} (hx : x ∈ liftedClosedTube h) :
    ‖J₁.jet j x - J₂.jet j x‖ ≤ closedTubeHolderNorm L h k ν (g₁ - g₂) := by
  have hCl : x ∈ closure (liftedTube h) := (liftedClosedTube_eq_closure hc hp).symm ▸ hx
  let Jneg := smulClosedPatchJets (-1 : ℝ) J₂
  let Jdiff := addClosedPatchJets J₁ Jneg
  have hEqDiff : EqOn (liftField L g₁ + (-1 : ℝ) • liftField L g₂) (liftField L (g₁ - g₂))
      (liftedTube h) := fun y _ => by
    simp [liftField, sub_eq_add_neg]
  let Jcomb := Jdiff.transfer hEqDiff
  rcases id hSub with ⟨J₀, _, _, _, _⟩
  have hAgree := closedPatchJets_jet_eqOn Jcomb J₀ hj hCl
  have hJcombEq : Jcomb.jet j x = J₁.jet j x - J₂.jet j x := by
    change J₁.jet j x + (-1 : ℝ) • J₂.jet j x = J₁.jet j x - J₂.jet j x
    simp [sub_eq_add_neg]
  rw [← hJcombEq, hAgree]
  obtain ⟨J₀', hBud⟩ := holderData_of_hasClosedTubeHolder (ν := ν) hSub
  obtain ⟨M, H, hB, hSum⟩ := hBud
  have hAgree0 := closedPatchJets_jet_eqOn J₀ J₀' hj hCl
  rw [hAgree0]
  have hMj : M j ≤ closedTubeHolderNorm L h k ν (g₁ - g₂) := by
    have hSingle := Finset.single_le_sum
      (fun i hi => hB.M_nonneg i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)))
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))
    linarith [hB.H_nonneg]
  exact (hB.jet_le j hj x hCl).trans hMj

end NormComparison

end

end DropFormation.Manuscript.AppF.Lemma05TubeAlgebra

