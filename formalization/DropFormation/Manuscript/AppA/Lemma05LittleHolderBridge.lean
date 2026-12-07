import DropFormation.Definitions.LittleHolderEstimates
import DropFormation.Manuscript.AppA.Lemma05Statement
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Bridge between `LittleTop` and `LittleHolder` on the periodic tube

This module bridges the closed-patch little Hölder predicate
`AppA.Lemma05Statement.LittleTop` on the universal real lift of a periodic
profile with the classical closure-of-smooth-profiles space
`Definitions.LittleHolder` (`LittleHolder L k α`) used in S07 and Appendix G.
-/

namespace DropFormation.Manuscript.AppA.Lemma05LittleHolderBridge

open Filter MeasureTheory Metric Set
open DropFormation.Manuscript.AppA.Lemma05Statement
open scoped BigOperators ContDiff Convolution ENNReal Topology

noncomputable section

private theorem abs_circleJet_sub_eq_norm_jet_sub
    {L : ℝ} {h : AddCircle L → ℝ} {k : ℕ}
    (J : ClosedPatchJets (univ : Set ℝ) (liftCircle L h) k) (x y : ℝ) :
    |circleJet L k h x - circleJet L k h y| = ‖J.jet k x - J.jet k y‖ := by
  have h1 : J.jet k x = iteratedFDeriv ℝ k (liftCircle L h) x := by
    rw [← iteratedFDerivWithin_univ (𝕜 := ℝ)]
    exact J.agree k le_rfl (mem_univ x)
  have h2 : J.jet k y = iteratedFDeriv ℝ k (liftCircle L h) y := by
    rw [← iteratedFDerivWithin_univ (𝕜 := ℝ)]
    exact J.agree k le_rfl (mem_univ y)
  rw [h1, h2]
  change |iteratedDeriv k (liftCircle L h) x - iteratedDeriv k (liftCircle L h) y| =
    ‖iteratedFDeriv ℝ k (liftCircle L h) x - iteratedFDeriv ℝ k (liftCircle L h) y‖
  rw [iteratedDeriv_eq_iteratedFDeriv, iteratedDeriv_eq_iteratedFDeriv]
  apply le_antisymm
  · simpa only [← sub_apply, Real.norm_eq_abs, abs_one, Finset.prod_const_one, mul_one] using
      (iteratedFDeriv ℝ k (liftCircle L h) x -
        iteratedFDeriv ℝ k (liftCircle L h) y).le_opNorm (fun _ => (1 : ℝ))
  · rw [ContinuousMultilinearMap.opNorm_le_iff (abs_nonneg _)]
    intro m
    have hm : m = fun i => m i • (1 : ℝ) :=
      funext fun i => ((smul_eq_mul (m i) 1).trans (mul_one (m i))).symm
    rw [hm, sub_apply, ContinuousMultilinearMap.map_smul_univ,
      ContinuousMultilinearMap.map_smul_univ, ← smul_sub, norm_smul, Real.norm_eq_abs,
      Finset.abs_prod, mul_comm]
    simp only [Real.norm_eq_abs, smul_eq_mul, mul_one, le_rfl]

private theorem nearest_lift_dist (L x y : ℝ) :
    dist (x : AddCircle L) (y : AddCircle L) =
      dist x (y + round (L⁻¹ * (x - y)) • L) := by
  rw [dist_eq_norm, ← QuotientAddGroup.mk_sub, AddCircle.norm_eq, Real.dist_eq,
    sub_add_eq_sub_sub, zsmul_eq_mul]

private theorem iteratedDeriv_zero_fun (j : ℕ) (z : ℝ) :
    iteratedDeriv j (fun _ : ℝ => (0 : ℝ)) z = 0 := by
  induction j generalizing z with
  | zero => simp
  | succ j ih =>
    rw [iteratedDeriv_succ']
    simp [ih]

/-- A periodic profile whose universal `ClosedPatchJets` has a `HolderBudget`
determines an element of `HolderProfile L k α`. -/
def holderProfileOfClosedPatchJets {L : ℝ} [Fact (0 < L)] {h : AddCircle L → ℝ} {k : ℕ} {α B : ℝ}
    (_hα₀ : 0 ≤ α)
    (J : ClosedPatchJets (univ : Set ℝ) (liftCircle L h) k)
    (hJ : HolderBudget J α B) :
    HolderProfile L k α := by
  refine ⟨h, contDiffOn_univ.mp J.contDiffOn, ?_⟩
  obtain ⟨M, H, hBound, hSum⟩ := hJ
  have hJet : holderJetEDist L k h 0 ≤ ENNReal.ofReal (∑ j ∈ Finset.range (k + 1), M j) := by
    unfold holderJetEDist
    have hM : ∀ j ∈ Finset.range (k + 1), 0 ≤ M j := fun j hj =>
      hBound.M_nonneg j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
    rw [ENNReal.ofReal_sum_of_nonneg hM]
    refine Finset.sum_le_sum fun j hj => iSup_le fun z => ?_
    have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hZero : circleJet L j 0 z = 0 := by
      change iteratedDeriv j (fun _ : ℝ => (0 : ℝ)) z = 0
      exact iteratedDeriv_zero_fun j z
    rw [edist_dist, Real.dist_eq, show circleJet L j h z = iteratedDeriv j (liftCircle L h) z from rfl,
      hZero, sub_zero]
    have hEval : |iteratedDeriv j (liftCircle L h) z| ≤ ‖J.jet j z‖ := by
      rw [iteratedDeriv_eq_iteratedFDeriv, ← iteratedFDerivWithin_of_isOpen j J.isOpen (mem_univ z),
        ← J.agree j hjk (mem_univ z)]
      simpa only [Real.norm_eq_abs, abs_one, Finset.prod_const_one, mul_one] using
        (J.jet j z).le_opNorm (fun _ => (1 : ℝ))
    exact ENNReal.ofReal_le_ofReal (hEval.trans (hBound.jet_le j hjk z (by simp)))
  have hInc : holderIncrementEDist L k α h 0 ≤ ENNReal.ofReal H := by
    unfold holderIncrementEDist
    refine iSup_le fun x => iSup_le fun y => ?_
    split_ifs with hxy
    · exact zero_le
    · let n := round (L⁻¹ * (x - y))
      let y' := y + n • L
      have hd : 0 < dist (x : AddCircle L) (y : AddCircle L) := dist_pos.mpr hxy
      have hpow : 0 < dist (x : AddCircle L) (y : AddCircle L) ^ α := Real.rpow_pos_of_pos hd _
      have hxy' : x ≠ y' := by
        intro heq
        apply hxy
        rw [heq, QuotientAddGroup.eq, AddSubgroup.mem_zmultiples_iff]
        refine ⟨-n, ?_⟩
        dsimp [y']
        ring
      have hZeroX : circleJet L k 0 x = 0 := by
        change iteratedDeriv k (fun _ : ℝ => (0 : ℝ)) x = 0
        exact iteratedDeriv_zero_fun k x
      have hZeroY : circleJet L k 0 y = 0 := by
        change iteratedDeriv k (fun _ : ℝ => (0 : ℝ)) y = 0
        exact iteratedDeriv_zero_fun k y
      rw [edist_dist, Real.dist_eq]
      change ENNReal.ofReal |(circleJet L k h x - circleJet L k h y) -
          (circleJet L k 0 x - circleJet L k 0 y)| /
          ENNReal.ofReal (dist (x : AddCircle L) (y : AddCircle L) ^ α) ≤ ENNReal.ofReal H
      rw [hZeroX, hZeroY, sub_zero, sub_zero, ← ENNReal.ofReal_div_of_pos hpow]
      apply ENNReal.ofReal_le_ofReal
      rw [div_le_iff₀ hpow]
      have hper : circleJet L k h y' = circleJet L k h y := (circleJet_periodic L k h).zsmul n y
      rw [← hper, abs_circleJet_sub_eq_norm_jet_sub J x y', nearest_lift_dist L x y]
      exact hBound.increment_le x (by simp) y' (by simp) hxy'
  have hEDist : holderEDist L k α h 0 ≤ ENNReal.ofReal ((∑ j ∈ Finset.range (k + 1), M j) + H) := by
    unfold holderEDist
    rw [ENNReal.ofReal_add (Finset.sum_nonneg fun j hj =>
      hBound.M_nonneg j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))) hBound.H_nonneg]
    exact add_le_add hJet hInc
  exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hEDist.trans (ENNReal.ofReal_le_ofReal hSum))

@[simp]
theorem holderProfileOfClosedPatchJets_val {L : ℝ} [Fact (0 < L)] {h : AddCircle L → ℝ}
    {k : ℕ} {α B : ℝ} (hα₀ : 0 ≤ α)
    (J : ClosedPatchJets (univ : Set ℝ) (liftCircle L h) k)
    (hJ : HolderBudget J α B) :
    (holderProfileOfClosedPatchJets hα₀ J hJ).val = h := rfl

private theorem periodic_iteratedDeriv_bound {L : ℝ} (hL : 0 < L) {f : ℝ → ℝ}
    (hf : ContDiff ℝ 1 f) (hPer : Function.Periodic f L) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ z : ℝ, ‖deriv f z‖ ≤ M := by
  have hPerD : Function.Periodic (deriv f) L := by
    intro x
    have hEq := congrFun (iteratedDeriv_comp_add_const 1 f L) x
    have hShift : (fun y => f (y + L)) = f := funext hPer
    rw [hShift] at hEq
    simpa only [iteratedDeriv_one] using hEq.symm
  obtain ⟨M, hM⟩ :=
    (hPerD.isBounded_of_continuous hL.ne' (hf.continuous_deriv le_rfl)).exists_norm_le
  exact ⟨max 0 M, le_max_left _ _, fun z => (hM _ (mem_range_self z)).trans (le_max_right _ _)⟩

private theorem hasDerivAt_mollify_real {L : ℝ} (hL : 0 < L) {K f : ℝ → ℝ}
    (hK : Integrable K volume) (hKcont : Continuous K)
    (hf : ContDiff ℝ 1 f) (hPer : Function.Periodic f L) (x₀ : ℝ) :
    HasDerivAt (K ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] f)
      ((K ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] deriv f) x₀) x₀ := by
  obtain ⟨M, _hM₀, hM⟩ := periodic_iteratedDeriv_bound hL hf hPer
  obtain ⟨B, hB⟩ := (hPer.isBounded_of_continuous hL.ne' hf.continuous).exists_norm_le
  let M₀ : ℝ := max 0 B
  have hM₀_bd : ∀ z : ℝ, ‖f z‖ ≤ M₀ := fun z => (hB _ (mem_range_self z)).trans (le_max_right _ _)
  let F : ℝ → ℝ → ℝ := fun x t => K t * f (x - t)
  let F' : ℝ → ℝ → ℝ := fun x t => K t * deriv f (x - t)
  have hF_meas : ∀ᶠ x in 𝓝 x₀, AEStronglyMeasurable (F x) volume :=
    Eventually.of_forall fun x =>
      (hKcont.mul (hf.continuous.comp (continuous_const.sub continuous_id))).aestronglyMeasurable
  have hF_int : Integrable (F x₀) volume := by
    refine hK.norm.const_mul M₀ |>.mono'
      (hKcont.mul (hf.continuous.comp (continuous_const.sub continuous_id))).aestronglyMeasurable
      (Eventually.of_forall fun t => ?_)
    rw [norm_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (hM₀_bd (x₀ - t)) (norm_nonneg _)
  have hF'_meas : AEStronglyMeasurable (F' x₀) volume :=
    (hKcont.mul ((hf.continuous_deriv le_rfl).comp
      (continuous_const.sub continuous_id))).aestronglyMeasurable
  have h_bound : ∀ᵐ t ∂volume, ∀ x ∈ (univ : Set ℝ), ‖F' x t‖ ≤ ‖K t‖ * M :=
    Eventually.of_forall fun t x _ => by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hM (x - t)) (norm_nonneg _)
  have h_diff : ∀ᵐ t ∂volume, ∀ x ∈ (univ : Set ℝ), HasDerivAt (fun y => F y t) (F' x t) x :=
    Eventually.of_forall fun t x _ => by
      have hd : HasDerivAt (fun y => f (y - t)) (deriv f (x - t)) x := by
        simpa only [Function.comp_def, id_eq, mul_one] using
          (hf.differentiable one_ne_zero (x - t)).hasDerivAt.comp x
            ((hasDerivAt_id x).sub_const t)
      exact hd.const_mul (K t)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le univ_mem hF_meas hF_int hF'_meas
    h_bound (hK.norm.mul_const M) h_diff).2

private theorem contDiff_one_iteratedDeriv {k j : ℕ} {f : ℝ → ℝ}
    (hf : ContDiff ℝ k f) (hj : j + 1 ≤ k) :
    ContDiff ℝ 1 (iteratedDeriv j f) := by
  refine contDiff_one_iff_deriv.mpr ⟨?_, ?_⟩
  · have hlt : (j : ℕ∞) < k := by exact_mod_cast Nat.lt_of_succ_le hj
    exact (contDiff_iff_iteratedDeriv.mp hf).2 j hlt
  · rw [← iteratedDeriv_succ]
    exact hf.continuous_iteratedDeriv (j + 1) (by exact_mod_cast hj)

private theorem iteratedDeriv_mollify_real {L : ℝ} (hL : 0 < L) {K f : ℝ → ℝ}
    (hK : Integrable K volume) (hKcont : Continuous K)
    {k : ℕ} (hf : ContDiff ℝ k f) (hPer : Function.Periodic f L) :
    ∀ j ≤ k, iteratedDeriv j (K ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] f) =
      K ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] iteratedDeriv j f := by
  intro j
  induction j with
  | zero => intro _; simp [iteratedDeriv_zero]
  | succ j ih =>
    intro hj
    have hjk : j ≤ k := Nat.le_of_succ_le hj
    have hfJ : ContDiff ℝ 1 (iteratedDeriv j f) := contDiff_one_iteratedDeriv hf hj
    have hPerJ : Function.Periodic (iteratedDeriv j f) L := by
      intro x
      have hEq := congrFun (iteratedDeriv_comp_add_const j f L) x
      rw [show (fun y => f (y + L)) = f from funext hPer] at hEq
      exact hEq.symm
    rw [iteratedDeriv_succ, ih hjk]
    funext x
    rw [(hasDerivAt_mollify_real hL hK hKcont hfJ hPerJ x).deriv, ← iteratedDeriv_succ]

private theorem mollify_periodic {L : ℝ} {K f : ℝ → ℝ} (hPer : Function.Periodic f L) :
    Function.Periodic (K ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] f) L := by
  intro x
  change (∫ t, K t * f (x + L - t)) = ∫ t, K t * f (x - t)
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  dsimp only
  rw [show x + L - t = (x - t) + L by ring, hPer]

private theorem norm_mollify_sub_self_le {K u : ℝ → ℝ} {x δ η : ℝ}
    (hK : Integrable K volume) (hKpos : ∀ t, 0 ≤ K t)
    (hKint : ∫ t, K t = 1) (hKsupp : Function.support K ⊆ ball 0 δ)
    (hUint : Integrable (fun t => K t * u (x - t)))
    (_hη : 0 ≤ η) (hBound : ∀ t, |t| < δ → |u x - u (x - t)| ≤ η) :
    |u x - (K ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] u) x| ≤ η := by
  have h1 : u x = ∫ t, K t * u x := by
    rw [integral_mul_const, hKint, one_mul]
  have hDiff : u x - (K ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] u) x =
      ∫ t, K t * (u x - u (x - t)) := by
    nth_rw 1 [h1]
    change (∫ t, K t * u x) - ∫ t, K t * u (x - t) = _
    rw [← integral_sub (hK.mul_const (u x)) hUint]
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    change K t * u x - K t * u (x - t) = K t * (u x - u (x - t))
    ring
  have hDiffInt : Integrable (fun t => K t * (u x - u (x - t))) volume :=
    ((hK.mul_const (u x)).sub hUint).congr
      (Eventually.of_forall fun t => show K t * u x - K t * u (x - t) = K t * (u x - u (x - t)) by ring)
  have hPoint : ∀ t : ℝ, ‖K t * (u x - u (x - t))‖ ≤ K t * η := by
    intro t
    by_cases hKt : K t = 0
    · simp [hKt]
    · have ht : |t| < δ := by
        have hmem : t ∈ ball (0 : ℝ) δ := hKsupp (Function.mem_support.mpr hKt)
        simpa only [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] using hmem
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (hKpos t)]
      exact mul_le_mul_of_nonneg_left (hBound t ht) (hKpos t)
  calc
    |u x - (K ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] u) x|
        = ‖∫ t, K t * (u x - u (x - t))‖ := by rw [hDiff, Real.norm_eq_abs]
    _ ≤ ∫ t, ‖K t * (u x - u (x - t))‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ t, K t * η :=
        integral_mono hDiffInt.norm (hK.mul_const η) hPoint
    _ = η := by rw [integral_mul_const, hKint, one_mul]

private theorem norm_mollify_diff_le {K u : ℝ → ℝ} {x y δ η : ℝ}
    (hK : Integrable K volume) (hKpos : ∀ t, 0 ≤ K t)
    (hKint : ∫ t, K t = 1) (hKsupp : Function.support K ⊆ ball 0 δ)
    (hUx : Integrable (fun t => K t * u (x - t)))
    (hUy : Integrable (fun t => K t * u (y - t)))
    (_hη : 0 ≤ η) (hBound : ∀ t, |t| < δ → |(u x - u y) - (u (x - t) - u (y - t))| ≤ η) :
    |(u x - (K ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] u) x) -
      (u y - (K ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] u) y)| ≤ η := by
  have h1 : u x - u y = ∫ t, K t * (u x - u y) := by
    rw [integral_mul_const, hKint, one_mul]
  have hConv : (K ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] u) x -
      (K ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] u) y =
      ∫ t, K t * (u (x - t) - u (y - t)) := by
    change (∫ t, K t * u (x - t)) - (∫ t, K t * u (y - t)) = _
    rw [← integral_sub hUx hUy]
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    change K t * u (x - t) - K t * u (y - t) = K t * (u (x - t) - u (y - t))
    ring
  have hConvInt : Integrable (fun t => K t * (u (x - t) - u (y - t))) volume :=
    (hUx.sub hUy).congr
      (Eventually.of_forall fun t => show K t * u (x - t) - K t * u (y - t) = K t * (u (x - t) - u (y - t)) by ring)
  have hDiff : (u x - (K ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] u) x) -
      (u y - (K ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] u) y) =
      ∫ t, K t * ((u x - u y) - (u (x - t) - u (y - t))) := by
    rw [show (u x - (K ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] u) x) -
        (u y - (K ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] u) y) =
        (u x - u y) - ((K ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] u) x -
          (K ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] u) y) by ring]
    nth_rw 1 [h1]
    rw [hConv, ← integral_sub (hK.mul_const (u x - u y)) hConvInt]
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    change K t * (u x - u y) - K t * (u (x - t) - u (y - t)) =
      K t * ((u x - u y) - (u (x - t) - u (y - t)))
    ring
  have hDiffInt : Integrable (fun t => K t * ((u x - u y) - (u (x - t) - u (y - t)))) volume :=
    ((hK.mul_const (u x - u y)).sub hConvInt).congr
      (Eventually.of_forall fun t =>
        show K t * (u x - u y) - K t * (u (x - t) - u (y - t)) =
          K t * ((u x - u y) - (u (x - t) - u (y - t))) by ring)
  have hPoint : ∀ t : ℝ, ‖K t * ((u x - u y) - (u (x - t) - u (y - t)))‖ ≤ K t * η := by
    intro t
    by_cases hKt : K t = 0
    · simp [hKt]
    · have ht : |t| < δ := by
        have hmem : t ∈ ball (0 : ℝ) δ := hKsupp (Function.mem_support.mpr hKt)
        simpa only [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] using hmem
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (hKpos t)]
      exact mul_le_mul_of_nonneg_left (hBound t ht) (hKpos t)
  calc
    |(u x - (K ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] u) x) -
        (u y - (K ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] u) y)|
        = ‖∫ t, K t * ((u x - u y) - (u (x - t) - u (y - t)))‖ := by
          rw [hDiff, Real.norm_eq_abs]
    _ ≤ ∫ t, ‖K t * ((u x - u y) - (u (x - t) - u (y - t)))‖ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ t, K t * η := integral_mono hDiffInt.norm (hK.mul_const η) hPoint
    _ = η := by rw [integral_mul_const, hKint, one_mul]

/-- If the universal lift of a periodic profile has `LittleTop` at order `k` and
exponent `α ∈ (0, 1)`, then its `HolderProfile` lies in the little Hölder closure
`LittleHolder L k α`. -/
theorem littleHolder_of_littleTop {L : ℝ} [Fact (0 < L)] {h : AddCircle L → ℝ}
    {k : ℕ} {α B : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    (J : ClosedPatchJets (univ : Set ℝ) (liftCircle L h) k)
    (hJ : HolderBudget J α B) (hLittle : LittleTop J α) :
    holderProfileOfClosedPatchJets hα₀.le J hJ ∈ closure (smoothHolderProfiles L k α) := by
  have hL : 0 < L := Fact.out
  obtain ⟨M, H, hBound, _hSum⟩ := hJ
  have hfCont : ContDiff ℝ k (liftCircle L h) := contDiffOn_univ.mp J.contDiffOn
  have hPer : Function.Periodic (liftCircle L h) L := liftCircle_periodic h
  have hjBound : ∀ j ≤ k, ∀ z : ℝ, |iteratedDeriv j (liftCircle L h) z| ≤ M j := by
    intro j hj z
    rw [iteratedDeriv_eq_iteratedFDeriv, ← iteratedFDerivWithin_of_isOpen j J.isOpen (mem_univ z),
      ← J.agree j hj (mem_univ z)]
    refine le_trans ?_ (hBound.jet_le j hj z (by simp))
    simpa only [Real.norm_eq_abs, abs_one, Finset.prod_const_one, mul_one] using
      (J.jet j z).le_opNorm (fun _ => (1 : ℝ))
  have hkInc : ∀ x y : ℝ, x ≠ y →
      |iteratedDeriv k (liftCircle L h) x - iteratedDeriv k (liftCircle L h) y| ≤
        H * |x - y| ^ α := by
    intro x y hxy
    rw [show iteratedDeriv k (liftCircle L h) x - iteratedDeriv k (liftCircle L h) y =
        circleJet L k h x - circleJet L k h y from rfl,
      abs_circleJet_sub_eq_norm_jet_sub J x y, ← Real.dist_eq]
    exact hBound.increment_le x (by simp) y (by simp) hxy
  rw [Metric.mem_closure_iff]
  intro ε hε
  let η : ℝ := ε / 4
  have hη : 0 < η := by positivity
  obtain ⟨δ₀, hδ₀, hLittleδ⟩ := hLittle (η / 2) (by positivity)
  have hLittleAbs : ∀ x y : ℝ, |x - y| < δ₀ →
      |iteratedDeriv k (liftCircle L h) x - iteratedDeriv k (liftCircle L h) y| ≤
        (η / 2) * |x - y| ^ α := by
    intro x y hxy
    rw [show iteratedDeriv k (liftCircle L h) x - iteratedDeriv k (liftCircle L h) y =
        circleJet L k h x - circleJet L k h y from rfl,
      abs_circleJet_sub_eq_norm_jet_sub J x y, ← Real.dist_eq]
    exact hLittleδ x (by simp) y (by simp) (by simpa [Real.dist_eq] using hxy)
  let Msum : ℝ := ∑ j ∈ Finset.range k, M (j + 1)
  have hMsum_nn : 0 ≤ Msum := Finset.sum_nonneg fun j hj =>
    hBound.M_nonneg (j + 1) (Nat.succ_le_of_lt (Finset.mem_range.mp hj))
  let denom : ℝ := Msum + 1
  have hdenom : 0 < denom := by positivity
  let boundRpow : ℝ := ((ε / 8) * min 1 (δ₀ ^ α)) / (H + 1)
  have hboundRpow : 0 < boundRpow :=
    div_pos (mul_pos (by positivity) (lt_min one_pos (Real.rpow_pos_of_pos hδ₀ _)))
      (by linarith [hBound.H_nonneg])
  let δ : ℝ := min (δ₀ / 2) (min (boundRpow ^ (1 / α)) (ε / (4 * denom)))
  have hδ : 0 < δ := by
    refine lt_min (by positivity) (lt_min ?_ ?_)
    · exact Real.rpow_pos_of_pos hboundRpow _
    · positivity
  have hδ_le_lin : Msum * δ ≤ ε / 4 := by
    have h1 : δ ≤ ε / (4 * denom) := (min_le_right _ _).trans (min_le_right _ _)
    calc
      Msum * δ ≤ Msum * (ε / (4 * denom)) := mul_le_mul_of_nonneg_left h1 hMsum_nn
      _ ≤ denom * (ε / (4 * denom)) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = ε / 4 := by field_simp
  have hδ_rpow : H * δ ^ α ≤ (ε / 8) * min 1 (δ₀ ^ α) := by
    have h1 : δ ≤ boundRpow ^ (1 / α) := (min_le_right _ _).trans (min_le_left _ _)
    have h2 : δ ^ α ≤ (boundRpow ^ (1 / α)) ^ α :=
      Real.rpow_le_rpow hδ.le h1 hα₀.le
    rw [← Real.rpow_mul hboundRpow.le, one_div_mul_cancel hα₀.ne', Real.rpow_one] at h2
    calc
      H * δ ^ α ≤ H * boundRpow := mul_le_mul_of_nonneg_left h2 hBound.H_nonneg
      _ ≤ (H + 1) * boundRpow :=
          mul_le_mul_of_nonneg_right (by linarith) hboundRpow.le
      _ = (ε / 8) * min 1 (δ₀ ^ α) := by
          dsimp [boundRpow]
          have hH1 : H + 1 ≠ 0 := by linarith [hBound.H_nonneg]
          field_simp [hH1]
  have hδ_rpow_one : H * δ ^ α ≤ ε / 4 :=
    hδ_rpow.trans ((mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)).trans (by linarith))
  have hδ_rpow_delta0 : 2 * (H * δ ^ α) ≤ η * δ₀ ^ α := by
    have h1 : H * δ ^ α ≤ (ε / 8) * δ₀ ^ α :=
      hδ_rpow.trans (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity))
    dsimp [η]
    linarith
  let φ : ContDiffBump (0 : ℝ) := ⟨δ / 2, δ, by positivity, by linarith⟩
  let K : ℝ → ℝ := φ.normed volume
  have hK : Integrable K volume := φ.integrable_normed
  have hKpos : ∀ t, 0 ≤ K t := fun t => φ.nonneg_normed t
  have hKint : ∫ t, K t = 1 := φ.integral_normed
  have hKcont : Continuous K := φ.continuous_normed
  have hKsupp : Function.support K ⊆ ball (0 : ℝ) δ := by
    intro t ht
    have hmem : t ∈ Function.support φ := by
      intro h0
      exact ht (by simp [K, ContDiffBump.normed_def, h0])
    rw [φ.support_eq] at hmem
    exact hmem
  let gLift : ℝ → ℝ := K ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] (liftCircle L h)
  have hgPer : Function.Periodic gLift L := mollify_periodic hPer
  let g : AddCircle L → ℝ := Quotient.lift gLift fun a b hab => by
    obtain ⟨n, hn⟩ := QuotientAddGroup.leftRel_apply.mp hab
    have hba : b = a + n • L := by
      dsimp only at hn
      rw [zsmul_eq_mul] at hn ⊢
      linarith
    rw [hba]
    exact (hgPer.zsmul n a).symm
  have hgLift_eq : liftCircle L g = gLift := rfl
  have hgSmooth : ContDiff ℝ (⊤ : ℕ∞) (liftCircle L g) := by
    rw [hgLift_eq]
    exact φ.hasCompactSupport_normed.contDiff_convolution_left (ContinuousLinearMap.mul ℝ ℝ)
      φ.contDiff_normed hfCont.continuous.locallyIntegrable
  let G : HolderProfile L k α :=
    HolderProfile.ofContDiffSucc hL hα₀.le hα₁.le
      (hgSmooth.of_le (by exact_mod_cast (le_top : ((k + 1 : ℕ) : ℕ∞) ≤ ⊤)))
  have hIntegrable_u : ∀ j ≤ k, ∀ z : ℝ,
      Integrable (fun t => K t * iteratedDeriv j (liftCircle L h) (z - t)) volume := by
    intro j hj z
    have hUjCont : Continuous (iteratedDeriv j (liftCircle L h)) :=
      hfCont.continuous_iteratedDeriv j (by exact_mod_cast hj)
    have hUjPer : Function.Periodic (iteratedDeriv j (liftCircle L h)) L := by
      intro x
      have hEq := congrFun (iteratedDeriv_comp_add_const j (liftCircle L h) L) x
      rw [show (fun y => liftCircle L h (y + L)) = liftCircle L h from funext hPer] at hEq
      exact hEq.symm
    obtain ⟨Mj, hMj_bd⟩ :=
      (hUjPer.isBounded_of_continuous hL.ne' hUjCont).exists_norm_le
    refine (hK.norm.const_mul Mj).mono'
      (hKcont.mul (hUjCont.comp (continuous_const.sub continuous_id))).aestronglyMeasurable
      (Eventually.of_forall fun t => ?_)
    rw [norm_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (hMj_bd _ (mem_range_self _)) (norm_nonneg _)
  have hk_point : ∀ z : ℝ,
      |iteratedDeriv k (liftCircle L h) z -
          (K ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] iteratedDeriv k (liftCircle L h)) z| ≤
        H * δ ^ α := by
    intro z
    refine norm_mollify_sub_self_le hK hKpos hKint hKsupp (hIntegrable_u k le_rfl z)
      (mul_nonneg hBound.H_nonneg (Real.rpow_nonneg hδ.le _)) fun t ht => ?_
    by_cases ht0 : t = 0
    · subst ht0
      simp only [sub_zero, sub_self, abs_zero]
      exact mul_nonneg hBound.H_nonneg (Real.rpow_nonneg hδ.le _)
    · have hne : z ≠ z - t := by intro h0; apply ht0; linarith
      calc
        |iteratedDeriv k (liftCircle L h) z - iteratedDeriv k (liftCircle L h) (z - t)|
            ≤ H * |z - (z - t)| ^ α := hkInc z (z - t) hne
        _ = H * |t| ^ α := by ring_nf
        _ ≤ H * δ ^ α :=
            mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow (abs_nonneg t) ht.le hα₀.le) hBound.H_nonneg
  refine ⟨G, hgSmooth, ?_⟩
  have hJet : holderJetEDist L k h g ≤ ENNReal.ofReal (ε / 2) := by
    unfold holderJetEDist
    have hTerm : ∀ j ∈ Finset.range (k + 1),
        (⨆ z : ℝ, edist (circleJet L j h z) (circleJet L j g z)) ≤
        ENNReal.ofReal (if j < k then M (j + 1) * δ else H * δ ^ α) := by
      intro j hj
      have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      refine iSup_le fun z => ?_
      rw [edist_dist, Real.dist_eq]
      change ENNReal.ofReal |iteratedDeriv j (liftCircle L h) z -
        iteratedDeriv j (liftCircle L g) z| ≤ _
      rw [hgLift_eq, iteratedDeriv_mollify_real hL hK hKcont hfCont hPer j hjk]
      apply ENNReal.ofReal_le_ofReal
      split_ifs with hlt
      · have hj1 : j + 1 ≤ k := hlt
        have hDiff : Differentiable ℝ (iteratedDeriv j (liftCircle L h)) :=
          (contDiff_one_iteratedDeriv hfCont hj1).differentiable one_ne_zero
        refine norm_mollify_sub_self_le hK hKpos hKint hKsupp (hIntegrable_u j hjk z)
          (mul_nonneg (hBound.M_nonneg (j + 1) hj1) hδ.le) fun t ht => ?_
        have hMVT : ‖iteratedDeriv j (liftCircle L h) (z - t) -
            iteratedDeriv j (liftCircle L h) z‖ ≤ M (j + 1) * ‖(z - t) - z‖ := by
          refine convex_univ.norm_image_sub_le_of_norm_deriv_le (fun w _ => hDiff w)
            (fun w _ => ?_) (mem_univ _) (mem_univ _)
          rw [← iteratedDeriv_succ]
          exact hjBound (j + 1) hj1 w
        rw [Real.norm_eq_abs, abs_sub_comm] at hMVT
        have hSub : ‖(z - t) - z‖ ≤ δ := by
          rw [sub_sub_cancel_left, norm_neg, Real.norm_eq_abs]
          exact ht.le
        exact hMVT.trans (mul_le_mul_of_nonneg_left hSub (hBound.M_nonneg (j + 1) hj1))
      · have heq : j = k := le_antisymm hjk (not_lt.mp hlt)
        subst heq
        exact hk_point z
    refine (Finset.sum_le_sum hTerm).trans ?_
    have hNonneg : ∀ j ∈ Finset.range (k + 1),
        0 ≤ (if j < k then M (j + 1) * δ else H * δ ^ α) := by
      intro j hj
      split_ifs with hlt
      · exact mul_nonneg (hBound.M_nonneg (j + 1) hlt) hδ.le
      · exact mul_nonneg hBound.H_nonneg (Real.rpow_nonneg hδ.le _)
    rw [← ENNReal.ofReal_sum_of_nonneg hNonneg]
    apply ENNReal.ofReal_le_ofReal
    rw [Finset.sum_range_succ, ite_eq_right_iff.mpr (fun h => absurd h (lt_irrefl k))]
    have hSub : ∑ j ∈ Finset.range k, (if j < k then M (j + 1) * δ else H * δ ^ α) = Msum * δ := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [ite_eq_left_iff.mpr (fun h => absurd (Finset.mem_range.mp hj) h)]
    rw [hSub]
    linarith
  have hInc : holderIncrementEDist L k α h g ≤ ENNReal.ofReal η := by
    unfold holderIncrementEDist
    refine iSup_le fun x => iSup_le fun y => ?_
    split_ifs with hxy
    · exact zero_le
    · let n := round (L⁻¹ * (x - y))
      let y' := y + n • L
      have hd : 0 < dist (x : AddCircle L) (y : AddCircle L) := dist_pos.mpr hxy
      have hpow : 0 < dist (x : AddCircle L) (y : AddCircle L) ^ α := Real.rpow_pos_of_pos hd _
      rw [edist_dist, Real.dist_eq, ← ENNReal.ofReal_div_of_pos hpow]
      apply ENNReal.ofReal_le_ofReal
      rw [div_le_iff₀ hpow]
      have hperH : circleJet L k h y' = circleJet L k h y := (circleJet_periodic L k h).zsmul n y
      have hperG : circleJet L k g y' = circleJet L k g y := (circleJet_periodic L k g).zsmul n y
      have hEqDiff : (circleJet L k h x - circleJet L k h y) -
            (circleJet L k g x - circleJet L k g y) =
          (iteratedDeriv k (liftCircle L h) x - iteratedDeriv k (liftCircle L g) x) -
            (iteratedDeriv k (liftCircle L h) y' - iteratedDeriv k (liftCircle L g) y') := by
        rw [← hperH, ← hperG]
        change (iteratedDeriv k (liftCircle L h) x - iteratedDeriv k (liftCircle L h) y') -
            (iteratedDeriv k (liftCircle L g) x - iteratedDeriv k (liftCircle L g) y') = _
        ring
      change |(circleJet L k h x - circleJet L k h y) -
          (circleJet L k g x - circleJet L k g y)| ≤
        η * dist (x : AddCircle L) (y : AddCircle L) ^ α
      rw [hEqDiff, hgLift_eq, iteratedDeriv_mollify_real hL hK hKcont hfCont hPer k le_rfl,
        nearest_lift_dist L x y, Real.dist_eq]
      by_cases hClose : |x - y'| < δ₀
      · refine norm_mollify_diff_le hK hKpos hKint hKsupp
          (hIntegrable_u k le_rfl x) (hIntegrable_u k le_rfl y')
          (mul_nonneg hη.le (Real.rpow_nonneg (abs_nonneg _) _)) fun t _ht => ?_
        have hDiffShift : |(x - t) - (y' - t)| < δ₀ := by
          simpa only [sub_sub_sub_cancel_right] using hClose
        calc
          |(iteratedDeriv k (liftCircle L h) x - iteratedDeriv k (liftCircle L h) y') -
              (iteratedDeriv k (liftCircle L h) (x - t) -
                iteratedDeriv k (liftCircle L h) (y' - t))|
              ≤ |iteratedDeriv k (liftCircle L h) x - iteratedDeriv k (liftCircle L h) y'| +
                  |iteratedDeriv k (liftCircle L h) (x - t) -
                    iteratedDeriv k (liftCircle L h) (y' - t)| := abs_sub _ _
          _ ≤ (η / 2) * |x - y'| ^ α + (η / 2) * |(x - t) - (y' - t)| ^ α :=
              add_le_add (hLittleAbs x y' hClose) (hLittleAbs (x - t) (y' - t) hDiffShift)
          _ = η * |x - y'| ^ α := by
              rw [show (x - t) - (y' - t) = x - y' by ring]
              ring
      · have hFar : δ₀ ≤ |x - y'| := not_lt.mp hClose
        calc
          |(iteratedDeriv k (liftCircle L h) x -
              (K ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] iteratedDeriv k (liftCircle L h)) x) -
              (iteratedDeriv k (liftCircle L h) y' -
                (K ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] iteratedDeriv k (liftCircle L h)) y')|
              ≤ |iteratedDeriv k (liftCircle L h) x -
                  (K ⋆[ContinuousLinearMap.mul ℝ ℝ, volume]
                    iteratedDeriv k (liftCircle L h)) x| +
                  |iteratedDeriv k (liftCircle L h) y' -
                    (K ⋆[ContinuousLinearMap.mul ℝ ℝ, volume]
                      iteratedDeriv k (liftCircle L h)) y'| := abs_sub _ _
          _ ≤ H * δ ^ α + H * δ ^ α := add_le_add (hk_point x) (hk_point y')
          _ = 2 * (H * δ ^ α) := by ring
          _ ≤ η * δ₀ ^ α := hδ_rpow_delta0
          _ ≤ η * |x - y'| ^ α :=
              mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hδ₀.le hFar hα₀.le) hη.le
  have hEDist : holderEDist L k α h g ≤ ENNReal.ofReal (ε / 2 + η) := by
    unfold holderEDist
    rw [ENNReal.ofReal_add (by positivity) hη.le]
    exact add_le_add hJet hInc
  rw [dist_edist]
  change (holderEDist L k α h g).toReal < ε
  have h1 : (holderEDist L k α h g).toReal ≤ ε / 2 + η :=
    ENNReal.toReal_le_of_le_ofReal (by positivity) hEDist
  dsimp [η] at h1
  linarith

/-- Conversely, any element of the little Hölder closure `LittleHolder L k α`
satisfies `LittleTop` on the universal real lift. -/
theorem littleTop_of_littleHolder {L : ℝ} [Fact (0 < L)] {h : AddCircle L → ℝ}
    {k : ℕ} {α B : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    (J : ClosedPatchJets (univ : Set ℝ) (liftCircle L h) k)
    (hJ : HolderBudget J α B)
    (hLittle : holderProfileOfClosedPatchJets hα₀.le J hJ ∈
      closure (smoothHolderProfiles L k α)) :
    LittleTop J α := by
  have hL : 0 < L := Fact.out
  intro ε hε
  rw [Metric.mem_closure_iff] at hLittle
  obtain ⟨s, hsSmooth, hsDist⟩ := hLittle (ε / 3) (by positivity)
  have hsCont : ContDiff ℝ (k + 1) (liftCircle L s.val) :=
    (show ContDiff ℝ (⊤ : ℕ∞) (liftCircle L s.val) from hsSmooth).of_le
      (by exact_mod_cast (le_top : ((k + 1 : ℕ) : ℕ∞) ≤ ⊤))
  have hsPer : Function.Periodic (liftCircle L s.val) L := liftCircle_periodic s.val
  have hsD1 : ContDiff ℝ 1 (iteratedDeriv k (liftCircle L s.val)) :=
    contDiff_one_iteratedDeriv hsCont le_rfl
  have hsPerK : Function.Periodic (iteratedDeriv k (liftCircle L s.val)) L := by
    intro x
    have hEq := congrFun (iteratedDeriv_comp_add_const k (liftCircle L s.val) L) x
    rw [show (fun y => liftCircle L s.val (y + L)) = liftCircle L s.val from funext hsPer] at hEq
    exact hEq.symm
  obtain ⟨Ms, hMs₀, hMs⟩ := periodic_iteratedDeriv_bound hL hsD1 hsPerK
  have h1α : 0 < 1 - α := sub_pos.mpr hα₁
  let δ₁ : ℝ := ((ε / 3) / (Ms + 1)) ^ (1 / (1 - α))
  have hδ₁ : 0 < δ₁ := Real.rpow_pos_of_pos (by positivity) _
  let δ : ℝ := min (L / 2) δ₁
  refine ⟨δ, lt_min (by positivity) hδ₁, fun x _ y _ hdist => ?_⟩
  by_cases hxy : x = y
  · subst hxy
    simp [Real.zero_rpow hα₀.ne']
  have hAbsLt : |x - y| < δ := by simpa only [Real.dist_eq] using hdist
  have hAbsHalf : |x - y| < L / 2 := lt_of_lt_of_le hAbsLt (min_le_left _ _)
  have hAbsδ₁ : |x - y| < δ₁ := lt_of_lt_of_le hAbsLt (min_le_right _ _)
  have hAddNe : (x : AddCircle L) ≠ (y : AddCircle L) := by
    intro heq
    obtain ⟨n, hn⟩ := QuotientAddGroup.eq.mp heq
    have hnyx : (n : ℝ) * L = -x + y := by
      simpa [AddSubgroup.mem_zmultiples_iff, zsmul_eq_mul] using hn
    by_cases hn0 : n = 0
    · apply hxy
      rw [hn0, Int.cast_zero, zero_mul] at hnyx
      linarith
    · have hn1 : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn0
      have hLle : L ≤ |x - y| := by
        calc
          L ≤ |(n : ℝ)| * L := le_mul_of_one_le_left hL.le hn1
          _ = |(n : ℝ) * L| := by rw [abs_mul, abs_of_pos hL]
          _ = |-x + y| := by rw [hnyx]
          _ = |x - y| := by rw [show -x + y = -(x - y) by ring, abs_neg]
      linarith
  have hRound0 : round (L⁻¹ * (x - y)) = 0 := by
    rw [round_eq_zero_iff]
    have hHalf : |L⁻¹ * (x - y)| < 1 / 2 := by
      rw [abs_mul, abs_of_pos (inv_pos.mpr hL)]
      calc
        L⁻¹ * |x - y| < L⁻¹ * (L / 2) := mul_lt_mul_of_pos_left hAbsHalf (inv_pos.mpr hL)
        _ = 1 / 2 := by field_simp [hL.ne']
    rcases abs_lt.mp hHalf with ⟨hl, hr⟩
    exact ⟨hl.le, hr⟩
  have hAddDist : dist (x : AddCircle L) (y : AddCircle L) = |x - y| := by
    rw [nearest_lift_dist L x y, hRound0, zero_smul, add_zero, Real.dist_eq]
  have hIncDiff :
      |(circleJet L k h x - circleJet L k s.val x) -
          (circleJet L k h y - circleJet L k s.val y)| ≤
        (ε / 3) * |x - y| ^ α := by
    have hIncE :
        ENNReal.ofReal |(circleJet L k h x - circleJet L k h y) -
              (circleJet L k s.val x - circleJet L k s.val y)| /
            ENNReal.ofReal (dist (x : AddCircle L) (y : AddCircle L) ^ α) ≤
          holderEDist L k α h s.val := by
      rw [holderEDist]
      refine le_trans ?_ le_add_self
      unfold holderIncrementEDist
      refine le_trans ?_ (le_iSup _ x)
      refine le_trans ?_ (le_iSup _ y)
      simp only [hAddNe, ↓reduceIte, edist_dist, Real.dist_eq]
      exact le_rfl
    have hpow : 0 < |x - y| ^ α := Real.rpow_pos_of_pos (abs_sub_pos.mpr hxy) _
    rw [hAddDist, ← ENNReal.ofReal_div_of_pos hpow] at hIncE
    have hEd : holderEDist L k α h s.val =
        ENNReal.ofReal (dist (holderProfileOfClosedPatchJets hα₀.le J hJ) s) :=
      edist_dist (holderProfileOfClosedPatchJets hα₀.le J hJ) s
    rw [hEd] at hIncE
    have hReal :
        |(circleJet L k h x - circleJet L k h y) -
            (circleJet L k s.val x - circleJet L k s.val y)| / |x - y| ^ α ≤
          dist (holderProfileOfClosedPatchJets hα₀.le J hJ) s :=
      (ENNReal.ofReal_le_ofReal_iff dist_nonneg).mp hIncE
    rw [div_le_iff₀ hpow] at hReal
    calc
      |(circleJet L k h x - circleJet L k s.val x) -
          (circleJet L k h y - circleJet L k s.val y)|
          = |(circleJet L k h x - circleJet L k h y) -
              (circleJet L k s.val x - circleJet L k s.val y)| := by ring_nf
      _ ≤ dist (holderProfileOfClosedPatchJets hα₀.le J hJ) s * |x - y| ^ α := hReal
      _ ≤ (ε / 3) * |x - y| ^ α := mul_le_mul_of_nonneg_right hsDist.le hpow.le
  have hSmoothDiff :
      |circleJet L k s.val x - circleJet L k s.val y| ≤ (ε / 3) * |x - y| ^ α := by
    have hDiff : Differentiable ℝ (iteratedDeriv k (liftCircle L s.val)) :=
      hsD1.differentiable one_ne_zero
    have hMVT : ‖iteratedDeriv k (liftCircle L s.val) x -
        iteratedDeriv k (liftCircle L s.val) y‖ ≤ Ms * ‖x - y‖ := by
      refine convex_univ.norm_image_sub_le_of_norm_deriv_le (fun w _ => hDiff w)
        (fun w _ => hMs w) (mem_univ _) (mem_univ _)
    have h1 : |circleJet L k s.val x - circleJet L k s.val y| ≤ Ms * |x - y| := by
      change |iteratedDeriv k (liftCircle L s.val) x - iteratedDeriv k (liftCircle L s.val) y| ≤
        Ms * |x - y|
      simpa only [Real.norm_eq_abs] using hMVT
    have h2 : |x - y| = |x - y| ^ (1 - α) * |x - y| ^ α := by
      rw [← Real.rpow_add (abs_sub_pos.mpr hxy), sub_add_cancel, Real.rpow_one]
    have h3 : |x - y| ^ (1 - α) ≤ δ₁ ^ (1 - α) :=
      Real.rpow_le_rpow (abs_nonneg _) hAbsδ₁.le h1α.le
    have h4 : δ₁ ^ (1 - α) = (ε / 3) / (Ms + 1) := by
      dsimp [δ₁]
      rw [← Real.rpow_mul (by positivity), one_div_mul_cancel h1α.ne', Real.rpow_one]
    calc
      |circleJet L k s.val x - circleJet L k s.val y| ≤ Ms * |x - y| := h1
      _ = (Ms * |x - y| ^ (1 - α)) * |x - y| ^ α := by nth_rw 1 [h2]; ring
      _ ≤ (Ms * δ₁ ^ (1 - α)) * |x - y| ^ α := by
          refine mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left h3 hMs₀) (Real.rpow_nonneg (abs_nonneg _) _)
      _ = (Ms * ((ε / 3) / (Ms + 1))) * |x - y| ^ α := by rw [h4]
      _ ≤ ((Ms + 1) * ((ε / 3) / (Ms + 1))) * |x - y| ^ α := by
          refine mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
            (Real.rpow_nonneg (abs_nonneg _) _)
      _ = (ε / 3) * |x - y| ^ α := by
          have hMs1 : Ms + 1 ≠ 0 := by linarith
          field_simp [hMs1]
  rw [← abs_circleJet_sub_eq_norm_jet_sub J x y, Real.dist_eq]
  have hTri :
      |circleJet L k h x - circleJet L k h y| ≤
        |(circleJet L k h x - circleJet L k s.val x) -
            (circleJet L k h y - circleJet L k s.val y)| +
          |circleJet L k s.val x - circleJet L k s.val y| := by
    have hEq : circleJet L k h x - circleJet L k h y =
        ((circleJet L k h x - circleJet L k s.val x) -
          (circleJet L k h y - circleJet L k s.val y)) +
        (circleJet L k s.val x - circleJet L k s.val y) := by ring
    rw [hEq]
    exact abs_add_le _ _
  calc
    |circleJet L k h x - circleJet L k h y|
        ≤ (ε / 3) * |x - y| ^ α + (ε / 3) * |x - y| ^ α :=
          hTri.trans (add_le_add hIncDiff hSmoothDiff)
    _ ≤ ε * |x - y| ^ α := by
          have hpow0 : 0 ≤ |x - y| ^ α := Real.rpow_nonneg (abs_nonneg _) _
          nlinarith

/-- Equivalence between `LittleTop` on the universal lift of a periodic profile
and membership in `LittleHolder L k α`. -/
theorem littleTop_iff_mem_closure_smoothHolderProfiles {L : ℝ} [Fact (0 < L)]
    {h : AddCircle L → ℝ} {k : ℕ} {α B : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    (J : ClosedPatchJets (univ : Set ℝ) (liftCircle L h) k)
    (hJ : HolderBudget J α B) :
    LittleTop J α ↔
      holderProfileOfClosedPatchJets hα₀.le J hJ ∈ closure (smoothHolderProfiles L k α) :=
  ⟨fun ht => littleHolder_of_littleTop hα₀ hα₁ J hJ ht,
    fun hl => littleTop_of_littleHolder hα₀ hα₁ J hJ hl⟩

end

end DropFormation.Manuscript.AppA.Lemma05LittleHolderBridge
