import DropFormation.Manuscript.AppA.Lemma05WeakApprox
import DropFormation.Manuscript.AppA.Lemma05CurvedApriori

/-! Cutoff and mollification of little Hölder data on the normalized cap. -/

namespace DropFormation.Manuscript.AppA.Lemma05CurvedApriori

open Filter MeasureTheory Metric Set
open scoped BigOperators ContDiff ENNReal InnerProductSpace Topology
open DropFormation.Manuscript.AppA
open Lemma05Statement Lemma05ClosedPatchAlgebra Lemma05CurvedFlattening
open Lemma05HalfSpaceTraction Lemma03LocalMollify AppC.Lemma02Stress

noncomputable section

/-- Rescale the supported little-Hölder approximation to a ball of radius
at most three. Both the approximation and its support are measured back
in the original coordinates. -/
theorem exists_supported_little_mollify_ball
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {k : ℕ} {R β B : ℝ} (hR : 0 < R) (hR₃ : R ≤ 3)
    (hβ₀ : 0 < β) (hβ₁ : β < 1)
    {f : E → F} (hSupp : ∀ x : E, (2 * R / 3) ≤ ‖x‖ → f x = 0)
    (hHold : HolderData (ball (0 : E) R) f k β B)
    (hLittle : LittleData (ball (0 : E) R) f k β)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ f_ε : E → F, ContDiff ℝ ∞ f_ε ∧ HasCompactSupport f_ε ∧
      (∀ x : E, (5 * R / 6 : ℝ) ≤ ‖x‖ → f_ε x = 0) ∧
      HolderData (ball (0 : E) R) (fun x => f x - f_ε x) k β ε := by
  let σ := R / 3
  have hσ : 0 < σ := by dsimp [σ]; positivity
  have hσle : σ ≤ 1 := by dsimp [σ]; linarith
  let L : E →L[ℝ] E := σ • ContinuousLinearMap.id ℝ E
  let L_inv : E →L[ℝ] E := σ⁻¹ • ContinuousLinearMap.id ℝ E
  have hLnorm : ‖L‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro x
    change ‖σ • x‖ ≤ 1 * ‖x‖
    rw [norm_smul, Real.norm_of_nonneg hσ.le, one_mul]
    exact mul_le_of_le_one_left (norm_nonneg x) hσle
  have hLNormAt (x : E) : ‖L x‖ = σ * ‖x‖ := by
    change ‖σ • x‖ = _
    rw [norm_smul, Real.norm_of_nonneg hσ.le]
  have hLiNormAt (x : E) : ‖L_inv x‖ = σ⁻¹ * ‖x‖ := by
    change ‖σ⁻¹ • x‖ = _
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hσ.le)]
  have hLBall : MapsTo L (ball (0 : E) 3) (ball (0 : E) R) := by
    intro x hx
    have hx' := mem_ball_zero_iff.mp hx
    rw [mem_ball_zero_iff, hLNormAt]
    calc σ * ‖x‖ < σ * 3 := mul_lt_mul_of_pos_left hx' hσ
      _ = R := by dsimp [σ]; ring
  have hLClosed : MapsTo L (closure (ball (0 : E) 3)) (closure (ball (0 : E) R)) := by
    intro x hx
    rw [closure_ball _ (by norm_num : (3 : ℝ) ≠ 0), mem_closedBall_zero_iff] at hx
    rw [closure_ball _ hR.ne', mem_closedBall_zero_iff, hLNormAt]
    calc σ * ‖x‖ ≤ σ * 3 := mul_le_mul_of_nonneg_left hx hσ.le
      _ = R := by dsimp [σ]; ring
  let g : E → F := f ∘ L
  have hG : HolderData (ball (0 : E) 3) g k β B :=
    Lemma05CurvedFlattening.holderData_compLinear L hLnorm hβ₀.le hLBall hLClosed hHold
  have hGL : LittleData (ball (0 : E) 3) g k β :=
    Lemma05CurvedFlattening.littleData_compLinear L hLnorm hβ₀.le hLBall hLClosed hLittle
  have hGS : ∀ x : E, (2 : ℝ) ≤ ‖x‖ → g x = 0 := by
    intro x hx
    change f (L x) = 0
    apply hSupp
    rw [hLNormAt]
    calc 2 * R / 3 = σ * 2 := by dsimp [σ]; ring
      _ ≤ σ * ‖x‖ := mul_le_mul_of_nonneg_left hx hσ.le
  have hInvMaps : MapsTo L_inv (ball (0 : E) R) (ball (0 : E) 3) := by
    intro x hx
    have hx' := mem_ball_zero_iff.mp hx
    rw [mem_ball_zero_iff, hLiNormAt]
    calc σ⁻¹ * ‖x‖ < σ⁻¹ * R := mul_lt_mul_of_pos_left hx' (inv_pos.mpr hσ)
      _ = 3 := by dsimp [σ]; field_simp
  obtain ⟨B_L, hBL, hL_inv_H⟩ :=
    _root_.DropFormation.Manuscript.AppA.Lemma05WeakApprox.holderData_of_contDiff (E := E) (F := E) isOpen_ball isBounded_ball (convex_ball 0 R)
      L_inv.contDiff (max 1 k) hβ₀.le hβ₁.le
  obtain ⟨C, hC, hComp⟩ :=
    Lemma05CurvedFlattening.holderData_comp (E := E) (V := E)
      k β B_L hβ₀.le hβ₁.le hBL
  have hε' : 0 < ε / (C + 1) := div_pos hε (by positivity)
  obtain ⟨g_ε, hg_cd, hgC, hgS, _, hgD⟩ :=
    holderData_and_littleData_mollify hβ₀ hβ₁ hGS hG hGL hε'
  let f_ε : E → F := g_ε ∘ L_inv
  have hfS : ∀ x : E, (5 * R / 6 : ℝ) ≤ ‖x‖ → f_ε x = 0 := by
    intro x hx
    change g_ε (L_inv x) = 0
    apply hgS
    rw [hLiNormAt]
    calc (5 / 2 : ℝ) = σ⁻¹ * (5 * R / 6) := by dsimp [σ]; field_simp; norm_num
      _ ≤ σ⁻¹ * ‖x‖ := mul_le_mul_of_nonneg_left hx (inv_nonneg.mpr hσ.le)
  have hfC : HasCompactSupport f_ε :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : E) (5 * R / 6))
      (fun x hx => mem_closedBall_zero_iff.mpr (le_of_not_ge fun h => hx (hfS x h)))
  refine ⟨f_ε, hg_cd.comp L_inv.contDiff, hfC, hfS, ?_⟩
  have hCompB := hComp (convex_ball (0 : E) R) hInvMaps hL_inv_H hgD
  have hLeft (x : E) : L (L_inv x) = x := by
    change σ • (σ⁻¹ • x) = x
    rw [smul_smul, mul_inv_cancel₀ hσ.ne', one_smul]
  refine Lemma05CurvedFlattening.holderData_mono
    (Lemma05CurvedFlattening.holderData_congr (fun x _ => ?_) hCompB) ?_
  · change f (L (L_inv x)) - g_ε (L_inv x) = f x - g_ε (L_inv x)
    rw [hLeft]
  · calc C * (ε / (C + 1)) ≤ (C + 1) * (ε / (C + 1)) :=
          mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hε'.le
      _ = ε := by field_simp [show C + 1 ≠ 0 by positivity]
private lemma holderData_ball_extend_zero_to_radius {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {R : ℝ} (_hR : 0 < R) (R_out : ℝ) {S : Set E}
    {δ_gap : ℝ} (hδ : 0 < δ_gap) (hSub : ∀ x ∈ S, ‖x‖ + δ_gap ≤ R) {m : ℕ} {β B : ℝ}
    (hβ₀ : 0 ≤ β) {g : E → F} (hg : ContDiff ℝ m g)
    (hSupp : tsupport g ⊆ S) (hHold : HolderData (ball (0 : E) R) g m β B) :
    HolderData (ball (0 : E) R_out) g m β ((1 + 1 / δ_gap ^ β) * B) := by
  classical
  obtain ⟨J, M, H, hBound, hSum⟩ := hHold
  have hAgree_open : ∀ q ≤ m, ∀ x ∈ ball (0 : E) R, iteratedFDeriv ℝ q g x = J.jet q x := by
    intro q hq x hx
    rw [J.agree q hq hx]
    exact (iteratedFDerivWithin_eq_iteratedFDeriv isOpen_ball.uniqueDiffOn
      (hg.contDiffAt.of_le (by exact_mod_cast hq)) hx).symm
  have hZero_out : ∀ q ≤ m, ∀ x : E, x ∉ S → iteratedFDeriv ℝ q g x = 0 := by
    intro q _ x hxS
    have hNot : x ∉ tsupport g := fun ht => hxS (hSupp ht)
    have hEv : g =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp hNot
    have hEq : iteratedFDeriv ℝ q g =ᶠ[𝓝 x] iteratedFDeriv ℝ q (0 : E → F) := hEv.iteratedFDeriv ℝ q
    rw [hEq.eq_of_nhds]
    simp
  let J_ext : ClosedPatchJets (ball (0 : E) R_out) g m :=
    { isOpen := isOpen_ball
      contDiffOn := hg.contDiffOn
      jet := fun q x => iteratedFDeriv ℝ q g x
      agree := fun q hq x hx => (iteratedFDerivWithin_eq_iteratedFDeriv isOpen_ball.uniqueDiffOn
        (hg.contDiffAt.of_le (by exact_mod_cast hq)) hx).symm
      continuous := fun q hq =>
        (hg.continuous_iteratedFDeriv (by exact_mod_cast hq)).continuousOn }
  have hJet_le_M : ∀ q ≤ m, ∀ x : E, ‖iteratedFDeriv ℝ q g x‖ ≤ M q := by
    intro q hq x
    by_cases hxR : x ∈ ball (0 : E) R
    · rw [hAgree_open q hq x hxR]
      exact hBound.jet_le q hq x (subset_closure hxR)
    · have hxNotS : x ∉ S := fun hxS => hxR (mem_ball_zero_iff.mpr (by linarith [hSub x hxS]))
      rw [hZero_out q hq x hxNotS, norm_zero]
      exact hBound.M_nonneg q hq
  let H' : ℝ := max H (M m / δ_gap ^ β)
  have hH'_nn : 0 ≤ H' := le_max_of_le_left hBound.H_nonneg
  have hBound' : J_ext.HolderBound β M H' := by
    refine ⟨hBound.M_nonneg, hH'_nn, fun q hq x _ => hJet_le_M q hq x, fun x _ y _ hxy => ?_⟩
    change ‖iteratedFDeriv ℝ m g x - iteratedFDeriv ℝ m g y‖ ≤ H' * dist x y ^ β
    by_cases hxR : x ∈ ball (0 : E) R <;> by_cases hyR : y ∈ ball (0 : E) R
    · rw [hAgree_open m le_rfl x hxR, hAgree_open m le_rfl y hyR]
      exact (hBound.increment_le x (subset_closure hxR) y (subset_closure hyR) hxy).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg dist_nonneg _))
    · by_cases hxS : x ∈ S
      · have hyNotS : y ∉ S := fun hyS => hyR (mem_ball_zero_iff.mpr (by linarith [hSub y hyS]))
        have hy_norm : R ≤ ‖y‖ := by simpa [mem_ball_zero_iff] using hyR
        have hDist : δ_gap ≤ dist x y := by
          rw [dist_eq_norm]
          have h1 : ‖y‖ - ‖x‖ ≤ ‖x - y‖ := by
            rw [norm_sub_rev]
            exact norm_sub_norm_le y x
          linarith [hSub x hxS]
        have hPow : δ_gap ^ β ≤ dist x y ^ β := Real.rpow_le_rpow hδ.le hDist hβ₀
        have hδPow : 0 < δ_gap ^ β := Real.rpow_pos_of_pos hδ β
        rw [hZero_out m le_rfl y hyNotS, sub_zero]
        calc ‖iteratedFDeriv ℝ m g x‖ ≤ M m := hJet_le_M m le_rfl x
          _ = (M m / δ_gap ^ β) * δ_gap ^ β := by field_simp [hδPow.ne']
          _ ≤ (M m / δ_gap ^ β) * dist x y ^ β :=
              mul_le_mul_of_nonneg_left hPow (div_nonneg (hBound.M_nonneg m le_rfl) hδPow.le)
          _ ≤ H' * dist x y ^ β :=
              mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg dist_nonneg _)
      · have hyNotS : y ∉ S := fun hyS => hyR (mem_ball_zero_iff.mpr (by linarith [hSub y hyS]))
        rw [hZero_out m le_rfl x hxS, hZero_out m le_rfl y hyNotS, sub_self, norm_zero]
        exact mul_nonneg hH'_nn (Real.rpow_nonneg dist_nonneg _)
    · by_cases hyS : y ∈ S
      · have hxNotS : x ∉ S := fun hxS => hxR (mem_ball_zero_iff.mpr (by linarith [hSub x hxS]))
        have hx_norm : R ≤ ‖x‖ := by simpa [mem_ball_zero_iff] using hxR
        have hDist : δ_gap ≤ dist x y := by
          rw [dist_eq_norm]
          have h1 : ‖x‖ - ‖y‖ ≤ ‖x - y‖ := norm_sub_norm_le x y
          linarith [hSub y hyS]
        have hPow : δ_gap ^ β ≤ dist x y ^ β := Real.rpow_le_rpow hδ.le hDist hβ₀
        have hδPow : 0 < δ_gap ^ β := Real.rpow_pos_of_pos hδ β
        rw [hZero_out m le_rfl x hxNotS, zero_sub, norm_neg]
        calc ‖iteratedFDeriv ℝ m g y‖ ≤ M m := hJet_le_M m le_rfl y
          _ = (M m / δ_gap ^ β) * δ_gap ^ β := by field_simp [hδPow.ne']
          _ ≤ (M m / δ_gap ^ β) * dist x y ^ β :=
              mul_le_mul_of_nonneg_left hPow (div_nonneg (hBound.M_nonneg m le_rfl) hδPow.le)
          _ ≤ H' * dist x y ^ β :=
              mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg dist_nonneg _)
      · have hxNotS : x ∉ S := fun hxS => hxR (mem_ball_zero_iff.mpr (by linarith [hSub x hxS]))
        rw [hZero_out m le_rfl x hxNotS, hZero_out m le_rfl y hyS, sub_self, norm_zero]
        exact mul_nonneg hH'_nn (Real.rpow_nonneg dist_nonneg _)
    · have hxNotS : x ∉ S := fun hxS => hxR (mem_ball_zero_iff.mpr (by linarith [hSub x hxS]))
      have hyNotS : y ∉ S := fun hyS => hyR (mem_ball_zero_iff.mpr (by linarith [hSub y hyS]))
      rw [hZero_out m le_rfl x hxNotS, hZero_out m le_rfl y hyNotS, sub_self, norm_zero]
      exact mul_nonneg hH'_nn (Real.rpow_nonneg dist_nonneg _)
  refine ⟨J_ext, M, H', hBound', ?_⟩
  have hM_nn : ∀ q ∈ Finset.range (m + 1), 0 ≤ M q := fun q hq =>
    hBound.M_nonneg q (Nat.lt_succ_iff.mp (Finset.mem_range.mp hq))
  have hSumM_nn : 0 ≤ ∑ q ∈ Finset.range (m + 1), M q := Finset.sum_nonneg hM_nn
  have hB_nn : 0 ≤ B := by linarith [hBound.H_nonneg]
  have hSumM_le : ∑ q ∈ Finset.range (m + 1), M q ≤ B := by linarith [hBound.H_nonneg]
  have hMm_le : M m ≤ B :=
    (Finset.single_le_sum hM_nn (Finset.mem_range.mpr (Nat.lt_succ_self m))).trans hSumM_le
  have hδPow : 0 < δ_gap ^ β := Real.rpow_pos_of_pos hδ β
  have hDiv_le : M m / δ_gap ^ β ≤ B / δ_gap ^ β := by
    rw [div_eq_mul_inv, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right hMm_le (inv_nonneg.mpr hδPow.le)
  have hEq : (1 + 1 / δ_gap ^ β) * B = B + B / δ_gap ^ β := by ring
  rcases le_total H (M m / δ_gap ^ β) with hle | hle
  · have hH'eq : H' = M m / δ_gap ^ β := max_eq_right hle
    linarith
  · have hH'eq : H' = H := max_eq_left hle
    have hDiv_nn : 0 ≤ B / δ_gap ^ β := div_nonneg hB_nn hδPow.le
    linarith


/-- Uniform smooth graph approximation near a wall parameter of a
little-Hölder chart. Full Hölder convergence holds for the cut graph on the
translated local ball. Each smooth graph also has a uniform budget over the
entire original chart ball. -/
theorem exists_wall_centered_little_graph
    {R ρ β B : ℝ} (hR : 0 < R) (hρ : 0 < ρ) (hρ₃ : ρ ≤ 3)
    (hβ₀ : 0 < β) (hβ₁ : β < 1) (hB : 0 ≤ B) (j : ℕ) :
    ∃ B_ext : ℝ, 0 ≤ B_ext ∧
      ∀ {w₀ : Transverse}, ball w₀ ρ ⊆ ball (0 : Transverse) R →
      ∀ {a : Transverse → ℝ},
        HolderData (ball (0 : Transverse) R) a j β B →
        LittleData (ball (0 : Transverse) R) a j β →
        ∃ (a_ext : Transverse → ℝ) (a_n : ℕ → Transverse → ℝ),
          ContDiff ℝ j a_ext ∧ HasCompactSupport a_ext ∧
          EqOn a_ext a (closedBall w₀ (ρ / 3)) ∧
          LittleData (ball w₀ ρ) a_ext j β ∧
          (∀ n, ContDiff ℝ ∞ (a_n n)) ∧
          (∀ n, HolderData (ball (0 : Transverse) R) (a_n n) j β B_ext) ∧
          (∀ n, HolderData (ball w₀ ρ) (fun w => a_ext w - a_n n w)
            j β (1 / ((n : ℝ) + 1))) := by
  classical
  let χ : ContDiffBump (0 : Transverse) := ⟨ρ / 3, ρ / 2, by positivity, by linarith⟩
  obtain ⟨Bχ, hBχ, hχ, hχ_little⟩ := holderData_and_littleData_of_contDiff_compactSupport
    (isOpen_ball : IsOpen (ball (0 : Transverse) ρ)) (convex_ball _ _)
    χ.contDiff χ.hasCompactSupport hβ₀ hβ₁ j
  obtain ⟨C, hC, hBil⟩ := holderData_bilinear (E := Transverse) j
  let mulL : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := ContinuousLinearMap.mul ℝ ℝ
  have hNorm : ∀ x y : ℝ, ‖mulL x y‖ ≤ 1 * ‖x‖ * ‖y‖ := fun x y => by
    simp [mulL, norm_mul]
  let B_loc := C * 1 * Bχ * B
  have hB_loc : 0 ≤ B_loc := by dsimp only [B_loc]; positivity
  let B_ext := (1 + 1 / (ρ / 6) ^ β) * (B_loc + 1)
  have hB_ext : 0 ≤ B_ext := by dsimp only [B_ext]; positivity
  refine ⟨B_ext, hB_ext, ?_⟩
  intro w₀ hw₀ a ha haL
  have hTransSub : ball (0 : Transverse) ρ ⊆ translatePreimage w₀ (ball (0 : Transverse) R) := by
    intro w hw
    apply hw₀
    simpa [mem_ball, dist_eq_norm] using hw
  let a_trans : Transverse → ℝ := fun w => a (w₀ + w)
  have hAT : HolderData (ball (0 : Transverse) ρ) a_trans j β B :=
    holderData_restrict isOpen_ball hTransSub (holderData_translate w₀ ha)
  have hATL : LittleData (ball (0 : Transverse) ρ) a_trans j β :=
    littleData_restrict isOpen_ball hTransSub (littleData_translate w₀ haL)
  let a_cut : Transverse → ℝ := fun w => χ w * a_trans w
  have hCutSupp : tsupport a_cut ⊆ tsupport (χ : Transverse → ℝ) := tsupport_mul_subset_left
  have hSuppχ : tsupport (χ : Transverse → ℝ) ⊆ ball (0 : Transverse) ρ := by
    rw [χ.tsupport_eq]
    exact closedBall_subset_ball (by change ρ / 2 < ρ; linarith)
  have hCutReg : ContDiff ℝ j a_cut := by
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x ∈ ball (0 : Transverse) ρ
    · exact ((χ.contDiff : ContDiff ℝ j χ).contDiffAt).mul
        (hAT.choose.contDiffOn.contDiffAt (isOpen_ball.mem_nhds hx))
    · exact contDiffAt_const.congr_of_eventuallyEq
        (notMem_tsupport_iff_eventuallyEq.mp fun h => hx (hSuppχ (hCutSupp h)))
  have hCutCS : HasCompactSupport a_cut :=
    IsCompact.of_isClosed_subset χ.hasCompactSupport (isClosed_tsupport _) hCutSupp
  have hCutOne (w : Transverse) (hw : w ∈ closedBall (0 : Transverse) (ρ / 3)) :
      a_cut w = a_trans w := by
    have hOne : χ w = 1 := χ.one_of_mem_closedBall hw
    simp [a_cut, hOne]
  have hCutZero (w : Transverse) (hw : 2 * ρ / 3 ≤ ‖w‖) : a_cut w = 0 := by
    have hχ0 : χ w = 0 := Function.notMem_support.mp fun h => by
      rw [χ.support_eq, mem_ball_zero_iff] at h
      change ‖w‖ < ρ / 2 at h
      linarith
    simp [a_cut, hχ0]
  have hCutH : HolderData (ball (0 : Transverse) ρ) a_cut j β B_loc :=
    holderData_congr (fun _ _ => rfl)
      (hBil mulL 1 zero_le_one hNorm (convex_ball _ _) hβ₀.le hβ₁.le hχ hAT)
  have hCutL : LittleData (ball (0 : Transverse) ρ) a_cut j β :=
    littleData_congr (fun _ _ => rfl)
      (littleData_bilinear j mulL 1 zero_le_one hNorm (convex_ball _ _) hβ₀.le hβ₁ hχ hAT hχ_little hATL)
  have hEach (n : ℕ) : ∃ g : Transverse → ℝ, ContDiff ℝ ∞ g ∧
      HasCompactSupport g ∧ (∀ w, (5 * ρ / 6 : ℝ) ≤ ‖w‖ → g w = 0) ∧
      HolderData (ball (0 : Transverse) ρ) (fun w => a_cut w - g w) j β (1 / ((n : ℝ) + 1)) :=
    exists_supported_little_mollify_ball hρ hρ₃ hβ₀ hβ₁ hCutZero hCutH hCutL (by positivity)
  choose g_n hReg hCS hSupp hDiff using hEach
  let a_ext : Transverse → ℝ := fun w => a_cut (w - w₀)
  let a_n : ℕ → Transverse → ℝ := fun n w => g_n n (w - w₀)
  have hBigSub : ball (0 : Transverse) R ⊆ ball w₀ (2 * R) := by
    have hw₀R : w₀ ∈ ball (0 : Transverse) R := hw₀ (mem_ball_self hρ)
    intro w hw
    rw [mem_ball, dist_eq_norm]
    exact (norm_sub_le w w₀).trans_lt (by linarith [mem_ball_zero_iff.mp hw, mem_ball_zero_iff.mp hw₀R])
  refine ⟨a_ext, a_n, hCutReg.comp (contDiff_id.sub contDiff_const), ?_, ?_,
    littleData_translateSub_ball w₀ hρ hCutL,
    fun n => (hReg n).comp (contDiff_id.sub contDiff_const), ?_, ?_⟩
  · exact hCutCS.comp_homeomorph (Homeomorph.addRight (-w₀))
  · intro w hw
    change a_cut (w - w₀) = a w
    rw [hCutOne (w - w₀) (by simpa [mem_closedBall, dist_eq_norm] using hw)]
    change a (w₀ + (w - w₀)) = a w
    rw [add_comm, sub_add_cancel]
  · intro n
    have hErr : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 :=
      div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by positivity)
    have hLocal : HolderData (ball (0 : Transverse) ρ) (g_n n) j β (B_loc + 1) :=
      holderData_mono
        (holderData_congr (fun w _ => sub_sub_cancel (a_cut w) (g_n n w)) (holderData_sub hCutH (hDiff n)))
        (add_le_add le_rfl hErr)
    have hSupport : tsupport (g_n n) ⊆ closedBall (0 : Transverse) (5 * ρ / 6) := by
      refine closure_minimal ?_ isClosed_closedBall
      intro w hw
      exact mem_closedBall_zero_iff.mpr (le_of_not_ge fun h => hw (hSupp n w h))
    have hGap : ∀ w ∈ closedBall (0 : Transverse) (5 * ρ / 6), ‖w‖ + ρ / 6 ≤ ρ := by
      intro w hw
      linarith [mem_closedBall_zero_iff.mp hw]
    have hBigger := holderData_ball_extend_zero_to_radius hρ (2 * R) (by positivity : 0 < ρ / 6)
      hGap hβ₀.le ((hReg n).of_le (by simp)) hSupport hLocal
    exact holderData_restrict isOpen_ball hBigSub
      (holderData_translateSub_ball w₀ (by positivity : 0 < 2 * R) hBigger)
  · intro n
    exact holderData_translateSub_ball w₀ hρ (hDiff n)

/-- A transverse cutoff can be mollified in the full little Hölder norm
on its wall ball. The compact support also yields uniform convergence on
the whole transverse plane, for the volume representation of the wall term. -/
theorem exists_little_transverse_cutoff_approximation
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (k : ℕ) {R β B : ℝ} (hR : 0 < R) (hR₃ : R ≤ 3)
    (hβ₀ : 0 < β) (hβ₁ : β < 1)
    (ψ₀ : ContDiffBump (0 : Transverse)) (hψ : ψ₀.rOut ≤ 2 * R / 3)
    {w₀ : Transverse} {b : Transverse → F}
    (hb : HolderData (ball w₀ R) b k β B) (hbL : LittleData (ball w₀ R) b k β) :
    let ψ := (⟨ψ₀.rIn, ψ₀.rOut, ψ₀.rIn_pos, ψ₀.rIn_lt_rOut⟩ : ContDiffBump w₀)
    ∃ B_out : ℝ, 0 ≤ B_out ∧ ∃ b_n : ℕ → Transverse → F,
      (∀ n, ContDiff ℝ ∞ (b_n n)) ∧
      (∀ n, HolderData (ball w₀ R) (b_n n) k β B_out) ∧
      (∀ n, HolderData (ball w₀ R) (fun w => ψ w • b w - b_n n w) k β (1 / ((n : ℝ) + 1))) ∧
      TendstoUniformlyOn b_n (fun w => ψ w • b w) atTop univ := by
  intro ψ
  let b_shift : Transverse → F := fun w => b (w₀ + w)
  have hSub : ball (0 : Transverse) R ⊆ translatePreimage w₀ (ball w₀ R) := by
    intro w hw
    exact (show w₀ + w ∈ ball w₀ R from by simpa [mem_ball, dist_eq_norm] using hw)
  have hShift : HolderData (ball (0 : Transverse) R) b_shift k β B :=
    holderData_restrict isOpen_ball hSub (holderData_translate w₀ hb)
  have hShiftL : LittleData (ball (0 : Transverse) R) b_shift k β :=
    littleData_restrict isOpen_ball hSub (littleData_translate w₀ hbL)
  let b_cut : Transverse → F := fun w => ψ₀ w • b_shift w
  obtain ⟨Bψ, hBψ, hψH, hψL⟩ := holderData_and_littleData_of_contDiff_compactSupport
    (isOpen_ball : IsOpen (ball (0 : Transverse) R)) (convex_ball _ _)
    ψ₀.contDiff ψ₀.hasCompactSupport hβ₀ hβ₁ k
  obtain ⟨C, hC, hBil⟩ := holderData_bilinear (E := Transverse) k
  let smulL : ℝ →L[ℝ] F →L[ℝ] F := ContinuousLinearMap.lsmul ℝ ℝ
  have hNorm : ∀ (r : ℝ) (v : F), ‖smulL r v‖ ≤ 1 * ‖r‖ * ‖v‖ := fun r v => by
    simp [smulL, norm_smul]
  let B_cut := C * 1 * Bψ * B
  have hCutH : HolderData (ball (0 : Transverse) R) b_cut k β B_cut :=
    holderData_congr (fun _ _ => rfl)
      (hBil smulL 1 zero_le_one hNorm (convex_ball _ _) hβ₀.le hβ₁.le hψH hShift)
  have hCutL : LittleData (ball (0 : Transverse) R) b_cut k β :=
    littleData_congr (fun _ _ => rfl)
      (littleData_bilinear k smulL 1 zero_le_one hNorm (convex_ball _ _) hβ₀.le hβ₁
        hψH hShift hψL hShiftL)
  have hCutZero (w : Transverse) (hw : 2 * R / 3 ≤ ‖w‖) : b_cut w = 0 := by
    have hψ0 : ψ₀ w = 0 := Function.notMem_support.mp fun h => by
      rw [ψ₀.support_eq, mem_ball_zero_iff] at h
      linarith
    simp [b_cut, hψ0]
  have hEach (n : ℕ) : ∃ g : Transverse → F, ContDiff ℝ ∞ g ∧
      HasCompactSupport g ∧ (∀ w, (5 * R / 6 : ℝ) ≤ ‖w‖ → g w = 0) ∧
      HolderData (ball (0 : Transverse) R) (fun w => b_cut w - g w)
        k β (1 / ((n : ℝ) + 1)) :=
    exists_supported_little_mollify_ball hR hR₃ hβ₀ hβ₁ hCutZero hCutH hCutL (by positivity)
  choose g_n hReg hCS hSupp hDiff using hEach
  let b_n : ℕ → Transverse → F := fun n w => g_n n (w - w₀)
  have hCutEq (w : Transverse) : b_cut (w - w₀) = ψ w • b w := by
    have hw : w₀ + (w - w₀) = w := by abel
    have hψEq : ψ₀ (w - w₀) = ψ w := by
      rw [ContDiffBump.apply, ContDiffBump.apply, sub_zero]
    simp only [b_cut, b_shift, hw, hψEq]
  refine ⟨B_cut + 1, by linarith [holderBudget_nonneg hCutH.choose_spec], b_n,
    fun n => (hReg n).comp (contDiff_id.sub contDiff_const), ?_, ?_, ?_⟩
  · intro n
    refine holderData_translateSub_ball w₀ hR (holderData_mono
      (holderData_congr (fun w _ => sub_sub_cancel (b_cut w) (g_n n w)) (holderData_sub hCutH (hDiff n))) ?_)
    exact add_le_add le_rfl
      (div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by positivity))
  · intro n
    exact holderData_congr (fun w _ => by rw [hCutEq])
      (holderData_translateSub_ball w₀ hR (hDiff n))
  · rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    have hE : ∀ᶠ n : ℕ in atTop, 1 / ((n : ℝ) + 1) < ε :=
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually (Iio_mem_nhds hε)
    refine hE.mono fun n hn w _ => ?_
    rw [dist_eq_norm, ← hCutEq]
    change ‖b_cut (w - w₀) - g_n n (w - w₀)‖ < ε
    by_cases hw : w - w₀ ∈ ball (0 : Transverse) R
    · exact (norm_le_of_holderData (hDiff n) hw).trans_lt hn
    · have hw' : R ≤ ‖w - w₀‖ := by simpa only [mem_ball_zero_iff, not_lt] using hw
      rw [hCutZero _ (by linarith), hSupp n _ (by linarith), sub_zero, norm_zero]
      exact hε

/-- Smooth a centered cap channel in the full Hölder norm on its inner
half-ball. The collar is approximated in (L^2) and stays zero on the inner
ball, so it contributes no error there. -/
theorem exists_little_cap_volume_approximation
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] [FiniteDimensional ℝ F]
    {k : ℕ} {R r_core β B : ℝ}
    (hR : 0 < R) (hR₃ : R ≤ 3) (hCore : 0 < r_core) (hCoreR : r_core ≤ R)
    (hβ₀ : 0 < β) (hβ₁ : β < 1)
    (ψ : ContDiffBump (0 : Cartesian)) (hψR : ψ.rOut < R) (hψ₂ : ψ.rOut < 2)
    {f h : Cartesian → F}
    (hf : HolderData (halfSpace ∩ ball (0 : Cartesian) R) f k β B)
    (hfL : LittleData (halfSpace ∩ ball (0 : Cartesian) R) f k β)
    (hh : MemLp h 2 (volume.restrict (halfSpace ∩ ball (0 : Cartesian) R)))
    (hhZero : EqOn h 0 (halfSpace ∩ ball (0 : Cartesian) r_core)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ f_n : ℕ → Cartesian → F,
      (∀ n, ContDiff ℝ ∞ (f_n n)) ∧
      (∀ n, HolderData (ball (0 : Cartesian) (r_core / 2)) (f_n n) k β C) ∧
      (∀ n, HolderData (halfSpace ∩ ball (0 : Cartesian) (r_core / 2))
        (fun x => ψ x • f x - f_n n x) k β (1 / ((n : ℝ) + 1))) ∧
      Tendsto (fun n => eLpNorm (fun x => f_n n x - (ψ x • f x + h x)) 2
        (volume.restrict (halfSpace ∩ ball (0 : Cartesian) R))) atTop (𝓝 0) := by
  let Q := halfSpace ∩ ball (0 : Cartesian) R
  have hQ : IsOpen Q := isOpen_halfSpace.inter isOpen_ball
  have hQb : Bornology.IsBounded Q := isBounded_ball.subset inter_subset_right
  have hQconv : Convex ℝ Q := Lemma05CurvedFlattening.convex_flatQ R
  obtain ⟨Bψ, _, hψH, hψL⟩ := holderData_and_littleData_of_contDiff_compactSupport
    (isOpen_ball : IsOpen (ball (0 : Cartesian) R)) (convex_ball _ _)
    ψ.contDiff ψ.hasCompactSupport hβ₀ hβ₁ k
  obtain ⟨C_s, _, hSmul⟩ := holderData_bilinear (E := Cartesian) k
  let smulL : ℝ →L[ℝ] F →L[ℝ] F := ContinuousLinearMap.lsmul ℝ ℝ
  have hNorm : ∀ (r : ℝ) (v : F), ‖smulL r v‖ ≤ 1 * ‖r‖ * ‖v‖ := fun r v => by
    simp [smulL, norm_smul]
  let f_cut : Cartesian → F := fun x => ψ x • f x
  have hCutH : HolderData Q f_cut k β (C_s * 1 * Bψ * B) :=
    holderData_congr (fun _ _ => rfl)
      (hSmul smulL 1 zero_le_one hNorm hQconv hβ₀.le hβ₁.le
        (holderData_restrict hQ inter_subset_right hψH) hf)
  have hCutL : LittleData Q f_cut k β :=
    littleData_congr (fun _ _ => rfl)
      (littleData_bilinear k smulL 1 zero_le_one hNorm hQconv hβ₀.le hβ₁
        (holderData_restrict hQ inter_subset_right hψH) hf (littleData_restrict hQ inter_subset_right hψL) hfL)
  obtain ⟨J, hJ, hJL⟩ := holderBudget_and_littleTop_of hCutH hCutL
  have hCutZero (x : Cartesian) (_hx : x ∈ halfSpace) (hx : ψ.rOut ≤ ‖x‖) : f_cut x = 0 := by
    have hψ0 : ψ x = 0 := Function.notMem_support.mp fun h => by
      rw [ψ.support_eq, mem_ball_zero_iff] at h
      exact not_lt_of_ge hx h
    simp [f_cut, hψ0]
  obtain ⟨C, hC, v_n, hvn, _, hVHold, hVDiff⟩ :=
    exists_supported_halfSpace_little_mollify hR ψ.rOut_pos hψR hψ₂ hR₃ hβ₀ hβ₁ J hJ hJL hCutZero
  obtain ⟨w_n, hwn, hWZero, hWT⟩ := _root_.DropFormation.Manuscript.AppA.Lemma05WeakApprox.collar_mollify_zero hCore hQ hh
    (fun z hz => hhZero ⟨hz.2, hz.1⟩) inter_subset_left
  let f_n : ℕ → Cartesian → F := fun n x => v_n n x + w_n n x
  have hMid : r_core / 2 ≤ R := (half_lt_self hCore).le.trans hCoreR
  let V := halfSpace ∩ ball (0 : Cartesian) (r_core / 2)
  have hV : IsOpen V := isOpen_halfSpace.inter isOpen_ball
  refine ⟨C, hC, f_n, fun n => (hvn n).add (hwn n), ?_, ?_, ?_⟩
  · intro n
    refine holderData_congr (fun z hz => ?_)
      (holderData_restrict isOpen_ball (ball_subset_ball (hMid.trans hR₃)) (hVHold n))
    change v_n n z = v_n n z + w_n n z
    rw [hWZero n z hz, add_zero]
  · intro n
    refine holderData_congr (fun z hz => ?_)
      (holderData_restrict hV (inter_subset_inter_right halfSpace (ball_subset_ball hMid)) (hVDiff n))
    change f_cut z - v_n n z = f_cut z - (v_n n z + w_n n z)
    rw [hWZero n z hz.2, add_zero]
  · have hVT_unif : TendstoUniformlyOn v_n f_cut atTop Q := by
      rw [Metric.tendstoUniformlyOn_iff]
      intro ε hε
      have hErr : ∀ᶠ n : ℕ in atTop, 1 / ((n : ℝ) + 1) < ε :=
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually
          (Iio_mem_nhds hε)
      exact hErr.mono fun n hn x hx => by
        rw [dist_eq_norm]
        exact (norm_le_of_holderData (hVDiff n) hx).trans_lt hn
    have hCutMeas : AEStronglyMeasurable f_cut (volume.restrict Q) :=
      (hCutH.choose.contDiffOn.continuousOn).aestronglyMeasurable hQ.measurableSet
    have hVT := _root_.DropFormation.Manuscript.AppA.Lemma05WeakApprox.tendsto_eLpNorm_of_tendstoUniformlyOn hQ.measurableSet hQb
      (fun n => (hvn n).continuous.aestronglyMeasurable) hCutMeas hVT_unif
    have hBound (n : ℕ) : eLpNorm (fun x => f_n n x - (f_cut x + h x)) 2 (volume.restrict Q) ≤
        eLpNorm (fun x => v_n n x - f_cut x) 2 (volume.restrict Q) +
          eLpNorm (fun x => w_n n x - h x) 2 (volume.restrict Q) := by
      have hEq : (fun x => f_n n x - (f_cut x + h x)) =
          fun x => (v_n n x - f_cut x) + (w_n n x - h x) := by
        funext x
        dsimp only [f_n]
        abel
      rw [hEq]
      exact eLpNorm_add_le
        ((hvn n).continuous.aestronglyMeasurable.sub hCutMeas)
        ((hwn n).continuous.aestronglyMeasurable.sub hh.aestronglyMeasurable) (by norm_num)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa only [add_zero] using hVT.add hWT) (fun _ => zero_le) hBound

/-- The little Hölder volume approximation on a cap whose center lies on the
flat wall. Both the full-cap (L^2) convergence and the inner Hölder error
are in the unshifted cap coordinates. -/
theorem exists_translated_little_cap_volume_approximation
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] [FiniteDimensional ℝ F]
    {k : ℕ} {R r_core β B : ℝ} {z₀ : Cartesian} (hz₀ : z₀ 2 = 0)
    (hR : 0 < R) (hR₃ : R ≤ 3) (hCore : 0 < r_core) (hCoreR : r_core ≤ R)
    (hβ₀ : 0 < β) (hβ₁ : β < 1)
    (ψ₀ : ContDiffBump (0 : Cartesian)) (hψR : ψ₀.rOut < R) (hψ₂ : ψ₀.rOut < 2)
    {f h : Cartesian → F} :
    let U := ball z₀ R ∩ halfSpace
    let V := ball z₀ (r_core / 2) ∩ halfSpace
    let ψ : ContDiffBump z₀ := ⟨ψ₀.rIn, ψ₀.rOut, ψ₀.rIn_pos, ψ₀.rIn_lt_rOut⟩
    HolderData U f k β B → LittleData U f k β →
    MemLp h 2 (volume.restrict U) → EqOn h 0 (ball z₀ r_core ∩ halfSpace) →
    ∃ C : ℝ, 0 ≤ C ∧ ∃ f_n : ℕ → Cartesian → F,
      (∀ n, ContDiff ℝ ∞ (f_n n)) ∧
      (∀ n, HolderData (ball z₀ (r_core / 2)) (f_n n) k β C) ∧
      (∀ n, HolderData V (fun x => ψ x • f x - f_n n x) k β (1 / ((n : ℝ) + 1))) ∧
      Tendsto (fun n => eLpNorm (fun x => f_n n x - (ψ x • f x + h x)) 2
        (volume.restrict U)) atTop (𝓝 0) := by
  intro U V ψ hf hfL hh hhZero
  let S (r : ℝ) := halfSpace ∩ ball (0 : Cartesian) r
  have hVert (x : Cartesian) : (z₀ + x) 2 = x 2 := by
    simp only [PiLp.add_apply, hz₀, zero_add]
  have hPre (r : ℝ) :
      Lemma05CurvedFlattening.translatePreimage z₀ (ball z₀ r ∩ halfSpace) = S r := by
    ext x
    change (z₀ + x ∈ ball z₀ r ∧ 0 < (z₀ + x) 2) ↔ (0 < x 2 ∧ x ∈ ball 0 r)
    rw [hVert, mem_ball, mem_ball, dist_eq_norm, dist_eq_norm, add_comm z₀ x,
      add_sub_cancel_right, sub_zero, and_comm]
  have hMP : MeasurePreserving (fun x : Cartesian => z₀ + x)
      (volume.restrict (S R)) (volume.restrict U) := by
    have hEmb : MeasurableEmbedding (fun x : Cartesian => z₀ + x) := by
      convert (Homeomorph.addRight z₀).toMeasurableEquiv.measurableEmbedding using 1
      funext x
      exact add_comm _ _
    have hPre' : (fun x : Cartesian => z₀ + x) ⁻¹' U = S R := hPre R
    simpa only [hPre'] using (measurePreserving_add_left volume z₀).restrict_preimage_emb hEmb U
  let f_shift := fun x => f (z₀ + x)
  let h_shift := fun x => h (z₀ + x)
  have hf_shift : HolderData (S R) f_shift k β B := by
    rw [← hPre]
    exact Lemma05CurvedFlattening.holderData_translate z₀ hf
  have hf_shift_L : LittleData (S R) f_shift k β := by
    rw [← hPre]
    exact Lemma05CurvedFlattening.littleData_translate z₀ hfL
  have hh_shift : MemLp h_shift 2 (volume.restrict (S R)) :=
    hh.comp_measurePreserving hMP
  have hh_shift_zero : EqOn h_shift 0 (S r_core) := by
    intro x hx
    apply hhZero
    rw [← hPre] at hx
    exact hx
  obtain ⟨C, hC, g_n, hgn, hgH, hgD, hgT⟩ :=
    exists_little_cap_volume_approximation hR hR₃ hCore hCoreR hβ₀ hβ₁ ψ₀ hψR hψ₂
      hf_shift hf_shift_L hh_shift hh_shift_zero
  let f_n : ℕ → Cartesian → F := fun n x => g_n n (x - z₀)
  have hSmall : 0 < r_core / 2 := half_pos hCore
  have hψEq (x : Cartesian) : ψ (z₀ + x) = ψ₀ x := by
    rw [ContDiffBump.apply, ContDiffBump.apply, add_comm z₀ x, add_sub_cancel_right, sub_zero]
  refine ⟨C, hC, f_n, fun n => (hgn n).comp (contDiff_id.sub contDiff_const),
    fun n => Lemma05CurvedFlattening.holderData_translateSub_ball z₀ hSmall (hgH n),
    ?_, ?_⟩
  · intro n
    have hPreV : V ⊆ Lemma05CurvedFlattening.translatePreimage (-z₀) (S (r_core / 2)) := by
      intro x hx
      change (-z₀ + x) ∈ S (r_core / 2)
      have hInv : z₀ + (-z₀ + x) = x := by abel
      rw [← hPre]
      change z₀ + (-z₀ + x) ∈ V
      rwa [hInv]
    refine Lemma05CurvedFlattening.holderData_congr (fun x _ => ?_)
      (Lemma05CurvedFlattening.holderData_restrict
        (isOpen_ball.inter isOpen_halfSpace) hPreV
        (Lemma05CurvedFlattening.holderData_translate (-z₀) (hgD n)))
    change ψ₀ (-z₀ + x) • f (z₀ + (-z₀ + x)) - g_n n (-z₀ + x) =
      ψ x • f x - g_n n (x - z₀)
    have hInv : z₀ + (-z₀ + x) = x := by abel
    rw [← hψEq, hInv, neg_add_eq_sub]
  · refine hgT.congr fun n => ?_
    have hfMeas : AEStronglyMeasurable f (volume.restrict U) :=
      hf.choose.contDiffOn.continuousOn.aestronglyMeasurable
        (isOpen_ball.inter isOpen_halfSpace).measurableSet
    have hMeas : AEStronglyMeasurable (fun x => f_n n x - (ψ x • f x + h x)) (volume.restrict U) :=
      ((hgn n).continuous.comp (continuous_id.sub continuous_const)).aestronglyMeasurable.sub
        ((ψ.continuous.aestronglyMeasurable.smul hfMeas).add hh.aestronglyMeasurable)
    rw [← eLpNorm_comp_measurePreserving hMeas hMP]
    refine eLpNorm_congr_ae (Eventually.of_forall fun x => ?_)
    change g_n n x - (ψ₀ x • f (z₀ + x) + h (z₀ + x)) =
      g_n n (z₀ + x - z₀) - (ψ (z₀ + x) • f (z₀ + x) + h (z₀ + x))
    have hInv : z₀ + x - z₀ = x := by abel
    rw [hψEq, hInv]

end
end DropFormation.Manuscript.AppA.Lemma05CurvedApriori
