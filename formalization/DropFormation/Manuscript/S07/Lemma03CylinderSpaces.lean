import DropFormation.Definitions.Stokes
import DropFormation.Definitions.LittleHolderComplete
import DropFormation.Definitions.LittleHolderEstimates
import DropFormation.Manuscript.AppC.Prop01CylinderHolder
import DropFormation.Manuscript.AppC.Prop01GraphChange
import DropFormation.Manuscript.AppC.Prop01GraphBoundary
import DropFormation.Manuscript.S07.Lemma02Statement
import DropFormation.Manuscript.S07.Lemma02HolderBridge
import DropFormation.Manuscript.S07.Lemma02ClassicalWeak
import DropFormation.Manuscript.S07.Lemma03HolderProduct

/-!
# Fixed-cylinder Banach spaces and graph pullback bridges for Lemma 7.3

Provides:
1. Analyticity into closed submodules (`analyticAt_codomain_of_isClosed_submodule`)
   and `(1 + u)^a` on `HolderProfile L k α` (`oneAddRpowHolder`).
2. Bilinear continuous evaluation maps `cylBilinCLM` on `AppC.Prop01CylinderHolder.CylinderHolder`.
3. Complete Banach spaces `TubeJetTuple L k ν F`, `TubeVel L k ν`, `TubePres L k ν` on the fixed
   unit cylinder `cylinderClosure`, with boundary trace `tubeLineProfile` along `z ↦ (1, 0, z)`.
4. Characterization of `O(2)`-equivariant wall fields as `HolderProfile L 1 ν × HolderProfile L 1 ν`
   (`WallProfile L ν`).
5. Bridges between `TubeJetTuple L k ν F` (`k ≤ 2`) and `HasClosedTubeHolder L h k ν` via `graphChart`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Filter MeasureTheory Set
open scoped Topology ContDiff BigOperators InnerProductSpace

noncomputable section

namespace DropFormation.Manuscript.S07.Lemma03CylinderSpaces

open AppC.Prop01CylinderHolder AppC.Prop01GraphChange AppC.Prop01GraphBoundary
open Lemma02Statement Lemma02HolderBridge Lemma02ClassicalWeak Lemma03HolderProduct

/-! ### 1. Analyticity into a closed submodule and `oneAddRpow` on `HolderProfile` -/

private theorem iteratedFDeriv_mem_of_isClosed_submodule
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (S : Submodule ℝ F) (hS : IsClosed (S : Set F))
    {x : E} {r : ℝ} (hr : 0 < r) :
    ∀ (n : ℕ) {f : E → F}, AnalyticOnNhd ℝ f (Metric.ball x r) →
      (∀ y ∈ Metric.ball x r, f y ∈ S) →
      ∀ y ∈ Metric.ball x r, ∀ v : Fin n → E, iteratedFDeriv ℝ n f y v ∈ S
  | 0, f, _hf, hRange, y, hy, _v => by
    simpa [iteratedFDeriv_zero_apply] using hRange y hy
  | n + 1, f, hf, hRange, y, hy, v => by
    have hDiff : ∀ z ∈ Metric.ball x r, DifferentiableAt ℝ (iteratedFDeriv ℝ n f) z := fun z hz ↦
      (hf z hz).contDiffAt.differentiableAt_iteratedFDeriv (WithTop.coe_lt_top (n : ℕ∞))
    have hStep1 : ∀ z ∈ Metric.ball x r, ∀ w : Fin n → E,
        iteratedFDeriv ℝ n f z w ∈ S := fun z hz w ↦
      iteratedFDeriv_mem_of_isClosed_submodule S hS hr n hf hRange z hz w
    have hAt : HasFDerivAt (fun z ↦ iteratedFDeriv ℝ n f z (Fin.tail v))
        ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin n ↦ E) F (Fin.tail v)).comp
          (fderiv ℝ (iteratedFDeriv ℝ n f) y)) (y + (0 : ℝ) • v 0) := by
      simpa only [Function.comp_def, ContinuousMultilinearMap.apply_apply, zero_smul, add_zero] using
        (ContinuousMultilinearMap.apply ℝ (fun _ : Fin n ↦ E) F (Fin.tail v)).hasFDerivAt.comp y
          (hDiff y hy).hasFDerivAt
    have hCurve : HasDerivAt (fun t : ℝ ↦ y + t • v 0) (v 0) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (v 0)).const_add y
    have hLim : Tendsto (fun t : ℝ ↦
        t⁻¹ • (iteratedFDeriv ℝ n f (y + t • v 0) (Fin.tail v) -
          iteratedFDeriv ℝ n f y (Fin.tail v)))
        (𝓝[≠] 0)
        (𝓝 (fderiv ℝ (iteratedFDeriv ℝ n f) y (v 0) (Fin.tail v))) := by
      have hSlope := hasDerivAt_iff_tendsto_slope.mp
        (hAt.comp_hasDerivAt (0 : ℝ) hCurve)
      refine hSlope.congr fun t ↦ ?_
      simp [slope_def_module]
    have hOpen : IsOpen (Metric.ball x r) := Metric.isOpen_ball
    have hEv : ∀ᶠ t : ℝ in 𝓝[≠] 0, y + t • v 0 ∈ Metric.ball x r := by
      have hCont : ContinuousAt (fun t : ℝ ↦ y + t • v 0) 0 :=
        continuousAt_const.add (continuousAt_id.smul continuousAt_const)
      have h0 : y + (0 : ℝ) • v 0 ∈ Metric.ball x r := by simpa using hy
      exact nhdsWithin_le_nhds (hCont.preimage_mem_nhds (hOpen.mem_nhds h0))
    have hEvS : ∀ᶠ t : ℝ in 𝓝[≠] 0,
        t⁻¹ • (iteratedFDeriv ℝ n f (y + t • v 0) (Fin.tail v) -
          iteratedFDeriv ℝ n f y (Fin.tail v)) ∈ S := by
      filter_upwards [hEv] with t ht
      exact S.smul_mem t⁻¹ (S.sub_mem (hStep1 _ ht _) (hStep1 y hy _))
    have hMem := hS.mem_of_tendsto hLim hEvS
    rw [iteratedFDeriv_succ_eq_comp_left]
    simpa only [Function.comp_def, continuousMultilinearCurryLeftEquiv_symm_apply] using
      SetLike.mem_coe.mp hMem

/-- An analytic map taking values in a closed submodule near `x` is analytic into that submodule. -/
theorem analyticAt_codomain_of_isClosed_submodule
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (S : Submodule ℝ F) (hS : IsClosed (S : Set F))
    {f : E → F} {x : E} (hf : AnalyticAt ℝ f x) (hRange : ∀ᶠ y in 𝓝 x, f y ∈ S)
    [DecidablePred (fun y ↦ f y ∈ S)] :
    AnalyticAt ℝ (fun y ↦ if hy : f y ∈ S then (⟨f y, hy⟩ : ↥S) else 0) x := by
  obtain ⟨p, r_eb, hBall⟩ := hf
  have hr_eb_pos : 0 < r_eb := hBall.r_pos
  let r : ℝ := if h : r_eb = ⊤ then 1 else min 1 (r_eb.toReal / 2)
  have hr0 : 0 < r := by
    dsimp [r]; split_ifs with h
    · exact zero_lt_one
    · have hpos : 0 < r_eb.toReal := ENNReal.toReal_pos hr_eb_pos.ne' h
      exact lt_min zero_lt_one (by positivity)
  have hBall_r : HasFPowerSeriesOnBall f p x (ENNReal.ofReal r) := by
    refine hBall.mono (ENNReal.ofReal_pos.mpr hr0) ?_
    dsimp [r]; split_ifs with h
    · simp [h]
    · have hle : min 1 (r_eb.toReal / 2) ≤ r_eb.toReal := (min_le_right _ _).trans (by linarith [ENNReal.toReal_nonneg (a := r_eb)])
      exact (ENNReal.ofReal_le_ofReal hle).trans (ENNReal.ofReal_toReal_le)
  obtain ⟨r₁, hr₁0, hr₁⟩ := Metric.eventually_nhds_iff.mp hRange
  let r₀ : ℝ := min r (min r₁ 1)
  have hr₀ : 0 < r₀ := lt_min hr0 (lt_min hr₁0 zero_lt_one)
  have hBall₀ : HasFPowerSeriesOnBall f p x (ENNReal.ofReal r₀) :=
    hBall_r.mono (ENNReal.ofReal_pos.mpr hr₀) (ENNReal.ofReal_le_ofReal (min_le_left _ _))
  have hAn₀ : AnalyticOnNhd ℝ f (Metric.ball x r₀) := fun y hy ↦
    hBall₀.analyticOnNhd y (by
      rw [Metric.mem_eball, edist_dist]
      exact (ENNReal.ofReal_lt_ofReal_iff hr₀).mpr hy)
  have hInS : ∀ y ∈ Metric.ball x r₀, f y ∈ S := fun y hy ↦
    hr₁ (hy.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
  have hpS_mem : ∀ (n : ℕ) (v : Fin n → E), ((Nat.factorial n : ℝ)⁻¹ • iteratedFDeriv ℝ n f x) v ∈ S :=
    fun n v ↦ S.smul_mem _ (iteratedFDeriv_mem_of_isClosed_submodule S hS hr₀ n hAn₀ hInS x
      (Metric.mem_ball_self hr₀) v)
  let pS : FormalMultilinearSeries ℝ E ↥S := fun n ↦
    { toFun := fun v ↦ ⟨((Nat.factorial n : ℝ)⁻¹ • iteratedFDeriv ℝ n f x) v, hpS_mem n v⟩
      map_update_add' := fun m i a b ↦ Subtype.ext
        (((Nat.factorial n : ℝ)⁻¹ • iteratedFDeriv ℝ n f x).map_update_add m i a b)
      map_update_smul' := fun m i c a ↦ Subtype.ext
        (((Nat.factorial n : ℝ)⁻¹ • iteratedFDeriv ℝ n f x).map_update_smul m i c a)
      cont := by
        have hSub : Topology.IsInducing (Subtype.val : ↥S → F) := Topology.IsInducing.subtypeVal
        exact hSub.continuous_iff.mpr ((Nat.factorial n : ℝ)⁻¹ • iteratedFDeriv ℝ n f x).cont }
  have hpS_norm : ∀ n : ℕ, ‖pS n‖ ≤ ‖p n‖ := fun n ↦ by
    refine ContinuousMultilinearMap.opNorm_le_bound (norm_nonneg (p n)) fun v ↦ ?_
    change ‖((Nat.factorial n : ℝ)⁻¹ • iteratedFDeriv ℝ n f x) v‖ ≤ ‖p n‖ * ∏ i, ‖v i‖
    rw [smul_apply, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)),
      hBall₀.iteratedFDeriv_eq_sum_of_completeSpace v]
    have hSum : ‖∑ σ : Equiv.Perm (Fin n), p n (fun i ↦ v (σ i))‖ ≤
        ∑ _σ : Equiv.Perm (Fin n), ‖p n‖ * ∏ i, ‖v i‖ := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun σ _ ↦ ?_)
      refine (p n).le_opNorm (fun i ↦ v (σ i)) |>.trans_eq ?_
      congr 1
      exact Equiv.prod_comp σ (fun i ↦ ‖v i‖)
    calc
      (Nat.factorial n : ℝ)⁻¹ * ‖∑ σ : Equiv.Perm (Fin n), p n (fun i ↦ v (σ i))‖
          ≤ (Nat.factorial n : ℝ)⁻¹ * ∑ _σ : Equiv.Perm (Fin n), ‖p n‖ * ∏ i, ‖v i‖ := by
            gcongr
      _ = ‖p n‖ * ∏ i, ‖v i‖ := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
              nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)),
              one_mul]
  have hpS_rad : (ENNReal.ofReal r₀) ≤ pS.radius := by
    refine hBall₀.r_le.trans ?_
    refine iSup₂_le fun r₁ C ↦ iSup_le fun hC ↦ ?_
    refine le_iSup₂_of_le r₁ C (le_iSup_of_le (fun n ↦ ?_) le_rfl)
    exact (mul_le_mul_of_nonneg_right (hpS_norm n) (pow_nonneg r₁.coe_nonneg _)).trans (hC n)
  have hSeries : HasFPowerSeriesOnBall
      (fun y ↦ if hy : f y ∈ S then (⟨f y, hy⟩ : ↥S) else 0) pS x (ENNReal.ofReal r₀) := by
    refine ⟨hpS_rad, ENNReal.ofReal_pos.mpr hr₀, fun {y} hy ↦ ?_⟩
    have hy' : y ∈ Metric.eball 0 (ENNReal.ofReal r₀) := hy
    have hx_mem : x + y ∈ Metric.ball x r₀ := by
      rw [Metric.mem_eball, edist_dist, dist_zero_right, ENNReal.ofReal_lt_ofReal_iff hr₀] at hy'
      simpa [Metric.mem_ball, dist_eq_norm] using hy'
    have hVal : (if hy : f (x + y) ∈ S then (⟨f (x + y), hy⟩ : ↥S) else 0) =
        ⟨f (x + y), hInS _ hx_mem⟩ := by
      split_ifs with h
      · rfl
      · exact absurd (hInS _ hx_mem) h
    rw [hVal]
    have hDiagEq : ∀ n : ℕ, (pS n fun _ ↦ y : F) = p n fun _ ↦ y := fun n ↦ by
      change ((Nat.factorial n : ℝ)⁻¹ • iteratedFDeriv ℝ n f x) (fun _ ↦ y) = p n fun _ ↦ y
      rw [smul_apply, ← hBall₀.factorial_smul y n, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
        inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)), one_smul]
    have hSumF := hBall₀.hasSum hy'
    have hSumS_norm : Summable (fun n : ℕ ↦ ‖pS n fun _ ↦ y‖) := by
      have hy_eb : y ∈ Metric.eball 0 p.radius := by
        rw [Metric.mem_eball] at hy' ⊢
        exact lt_of_lt_of_le hy' hBall₀.r_le
      simpa only [show ∀ n, ‖pS n fun _ ↦ y‖ = ‖p n fun _ ↦ y‖ from fun n ↦ by
        change ‖(pS n fun _ ↦ y : F)‖ = _; rw [hDiagEq n]] using p.summable_norm_apply hy_eb
    obtain ⟨s, hs⟩ := hSumS_norm.of_norm
    have hsF : HasSum (fun n : ℕ ↦ (pS n fun _ ↦ y : F)) (s : F) :=
      hs.map S.subtypeL S.subtypeL.continuous
    have hsF' : HasSum (fun n : ℕ ↦ p n fun _ ↦ y) (s : F) :=
      hsF.congr_fun fun n ↦ (hDiagEq n).symm
    have hsEq : (s : F) = f (x + y) := hsF'.unique hSumF
    have hEqS : s = ⟨f (x + y), hInS _ hx_mem⟩ := Subtype.ext hsEq
    exact hEqS ▸ hs
  exact hSeries.analyticAt

section HolderPower

variable {L : ℝ} [Fact (0 < L)] {k : ℕ} {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)

noncomputable def holderConstOne : HolderProfile L k α :=
  have hc : ContDiff ℝ (k + 1 : ℕ) (liftCircle L (fun _ ↦ (1 : ℝ))) := contDiff_const
  HolderProfile.ofContDiffSucc (Fact.out : 0 < L) hα₀ hα₁ hc

@[simp] theorem holderConstOne_apply (z : AddCircle L) :
    (holderConstOne (L := L) (k := k) hα₀ hα₁) z = 1 := by
  refine Quotient.inductionOn z fun r ↦ ?_
  rfl

noncomputable def holderMulScale (L : ℝ) [Fact (0 < L)] (k : ℕ) {α : ℝ}
    (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) : ℝ :=
  max ‖holderProfileMul (L := L) (k := k) hα₀ hα₁‖ 1

theorem one_le_holderMulScale (L : ℝ) [Fact (0 < L)] (k : ℕ) {α : ℝ}
    (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) : 1 ≤ holderMulScale L k hα₀ hα₁ :=
  le_max_right _ _

private noncomputable def holderPowPair (n : ℕ) :
    { P : ContinuousMultilinearMap ℝ (fun _ : Fin n ↦ HolderProfile L k α) (HolderProfile L k α) //
      ‖P‖ ≤ (max ‖holderConstOne (L := L) (k := k) hα₀ hα₁‖ 1) *
        (holderMulScale L k hα₀ hα₁) ^ n } :=
  match n with
  | 0 =>
    ⟨ContinuousMultilinearMap.constOfIsEmpty ℝ (fun _ : Fin 0 ↦ HolderProfile L k α)
      (holderConstOne hα₀ hα₁), by
      refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun v ↦ ?_
      change ‖holderConstOne (L := L) (k := k) hα₀ hα₁‖ ≤ _
      simp only [pow_zero, Fin.prod_univ_zero, mul_one]
      exact le_max_left _ _⟩
  | n + 1 =>
    let ih := holderPowPair n
    let M : ℝ := holderMulScale L k hα₀ hα₁
    let C₁ : ℝ := max ‖holderConstOne (L := L) (k := k) hα₀ hα₁‖ 1
    let B : ℝ := C₁ * M ^ (n + 1)
    have hM_nn : 0 ≤ M := le_trans zero_le_one (one_le_holderMulScale L k hα₀ hα₁)
    have hB_nn : 0 ≤ B := by positivity
    ⟨MultilinearMap.mkContinuous
      { toFun := fun v ↦ holderProfileMul hα₀ hα₁ (v 0) (ih.1 (Fin.tail v))
        map_update_add' := fun m i a b ↦ by
          classical
          refine Fin.cases ?_ ?_ i
          · have hT : ∀ z, Fin.tail (Function.update m 0 z) = Fin.tail m := fun z ↦ by
              ext p; simp [Fin.tail]
            simp only [Function.update_self, hT, map_add, add_apply]
          · intro j
            have h0 : ∀ z, (Function.update m j.succ z) 0 = m 0 := fun z ↦
              Function.update_of_ne (Fin.succ_ne_zero j).symm _ _
            have hT : ∀ z, Fin.tail (Function.update m j.succ z) = Function.update (Fin.tail m) j z :=
              fun z ↦ by ext p; simp [Fin.tail, Function.update_apply, Fin.succ_inj]
            simp only [h0, hT]
            rw [ih.1.map_update_add, map_add]
        map_update_smul' := fun m i c a ↦ by
          classical
          refine Fin.cases ?_ ?_ i
          · have hT : ∀ z, Fin.tail (Function.update m 0 z) = Fin.tail m := fun z ↦ by
              ext p; simp [Fin.tail]
            simp only [Function.update_self, hT, map_smul, smul_apply]
          · intro j
            have h0 : ∀ z, (Function.update m j.succ z) 0 = m 0 := fun z ↦
              Function.update_of_ne (Fin.succ_ne_zero j).symm _ _
            have hT : ∀ z, Fin.tail (Function.update m j.succ z) = Function.update (Fin.tail m) j z :=
              fun z ↦ by ext p; simp [Fin.tail, Function.update_apply, Fin.succ_inj]
            simp only [h0, hT]
            rw [ih.1.map_update_smul, map_smul] }
      B
      (fun v ↦ by
        have hOp := (holderProfileMul (L := L) (k := k) hα₀ hα₁).le_opNorm₂ (v 0) (ih.1 (Fin.tail v))
        have hM_ge : ‖holderProfileMul (L := L) (k := k) hα₀ hα₁‖ ≤ M := le_max_left _ _
        have hTail := (ih.1.le_opNorm (Fin.tail v)).trans
          (mul_le_mul_of_nonneg_right ih.2 (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _))
        calc
          ‖holderProfileMul hα₀ hα₁ (v 0) (ih.1 (Fin.tail v))‖
              ≤ ‖holderProfileMul (L := L) (k := k) hα₀ hα₁‖ * ‖v 0‖ * ‖ih.1 (Fin.tail v)‖ := hOp
          _ ≤ M * ‖v 0‖ * (C₁ * M ^ n * ∏ i, ‖Fin.tail v i‖) := by gcongr
          _ = B * (‖v 0‖ * ∏ i, ‖Fin.tail v i‖) := by dsimp [B]; rw [pow_succ]; ring
          _ = B * ∏ i, ‖v i‖ := by rw [Fin.prod_univ_succ]; rfl),
      MultilinearMap.mkContinuous_norm_le _ hB_nn _⟩

private noncomputable def holderPowMultilinear (n : ℕ) :
    ContinuousMultilinearMap ℝ (fun _ : Fin n ↦ HolderProfile L k α) (HolderProfile L k α) :=
  (holderPowPair hα₀ hα₁ n).1

private theorem holderPowMultilinear_apply (n : ℕ) (u : HolderProfile L k α) (z : AddCircle L) :
    holderPowMultilinear hα₀ hα₁ n (fun _ ↦ u) z = (u z) ^ n := by
  induction n with
  | zero => simp [holderPowMultilinear, holderPowPair]
  | succ n ih =>
    change holderProfileMul hα₀ hα₁ u (holderPowMultilinear hα₀ hα₁ n fun _ ↦ u) z = (u z) ^ (n + 1)
    rw [holderProfileMul_apply, ih, pow_succ']

private theorem norm_holderPowMultilinear_le (n : ℕ) :
    ‖holderPowMultilinear (L := L) (k := k) hα₀ hα₁ n‖ ≤
      (max ‖holderConstOne (L := L) (k := k) hα₀ hα₁‖ 1) *
        (holderMulScale L k hα₀ hα₁) ^ n :=
  (holderPowPair hα₀ hα₁ n).2

private noncomputable def oneAddRpowHolderSeries (a : ℝ) :
    FormalMultilinearSeries ℝ (HolderProfile L k α) (HolderProfile L k α) := fun n ↦
  Ring.choose a n • holderPowMultilinear hα₀ hα₁ n

private theorem radius_oneAddRpowHolderSeries (a : ℝ) :
    ENNReal.ofReal (holderMulScale L k hα₀ hα₁)⁻¹ ≤
      (oneAddRpowHolderSeries (L := L) (k := k) hα₀ hα₁ a).radius := by
  let M : ℝ := holderMulScale L k hα₀ hα₁
  let C₁ : ℝ := max ‖holderConstOne (L := L) (k := k) hα₀ hα₁‖ 1
  have hM : 1 ≤ M := one_le_holderMulScale L k hα₀ hα₁
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one hM
  refine le_of_forall_lt_imp_le_of_dense fun r hr ↦ ?_
  have hrtop : r ≠ ⊤ := ne_top_of_lt hr
  have hr₀_lt : r.toReal < M⁻¹ := (ENNReal.lt_ofReal_iff_toReal_lt hrtop).mp hr
  have hMr_lt : M * r.toReal < 1 := by
    calc
      M * r.toReal < M * M⁻¹ := mul_lt_mul_of_pos_left hr₀_lt hM_pos
      _ = 1 := mul_inv_cancel₀ hM_pos.ne'
  have hSum := summable_abs_ringChoose_mul_pow a (mul_nonneg hM_pos.le ENNReal.toReal_nonneg) hMr_lt
  obtain ⟨C, hC⟩ := hSum.tendsto_atTop_zero.bddAbove_range
  rw [← ENNReal.coe_toNNReal hrtop]
  refine FormalMultilinearSeries.le_radius_of_bound _ (r := r.toNNReal) (C₁ * C) fun n ↦ ?_
  have hNorm : ‖oneAddRpowHolderSeries (L := L) (k := k) hα₀ hα₁ a n‖ ≤
      |Ring.choose a n| * (C₁ * M ^ n) := by
    rw [oneAddRpowHolderSeries, norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (norm_holderPowMultilinear_le hα₀ hα₁ n) (abs_nonneg _)
  have hB : |Ring.choose a n| * (M * r.toReal) ^ n ≤ C := hC ⟨n, rfl⟩
  calc
    ‖oneAddRpowHolderSeries (L := L) (k := k) hα₀ hα₁ a n‖ * (r.toNNReal : ℝ) ^ n
        ≤ (|Ring.choose a n| * (C₁ * M ^ n)) * r.toReal ^ n := by
          exact mul_le_mul_of_nonneg_right hNorm (pow_nonneg ENNReal.toReal_nonneg n)
    _ = C₁ * (|Ring.choose a n| * (M * r.toReal) ^ n) := by
          rw [mul_pow]; ring
    _ ≤ C₁ * C := mul_le_mul_of_nonneg_left hB (by positivity)

/-- Binomial power `(1 + u)^a` in `HolderProfile L k α` for `‖u‖ < (holderMulScale L k hα₀ hα₁)⁻¹`. -/
noncomputable def oneAddRpowHolder (a : ℝ) (u : HolderProfile L k α) : HolderProfile L k α :=
  (oneAddRpowHolderSeries (L := L) (k := k) hα₀ hα₁ a).sum u

theorem oneAddRpowHolder_hasFPowerSeriesOnBall (a : ℝ) :
    HasFPowerSeriesOnBall (oneAddRpowHolder (L := L) (k := k) hα₀ hα₁ a)
      (oneAddRpowHolderSeries (L := L) (k := k) hα₀ hα₁ a) 0
      (ENNReal.ofReal (holderMulScale L k hα₀ hα₁)⁻¹) where
  r_le := radius_oneAddRpowHolderSeries hα₀ hα₁ a
  r_pos := ENNReal.ofReal_pos.mpr (inv_pos.mpr (lt_of_lt_of_le zero_lt_one (one_le_holderMulScale L k hα₀ hα₁)))
  hasSum {y} hy := by
    rw [zero_add]
    exact (oneAddRpowHolderSeries (L := L) (k := k) hα₀ hα₁ a).hasSum
      ((Metric.mem_eball.mp hy).trans_le (radius_oneAddRpowHolderSeries hα₀ hα₁ a))

theorem oneAddRpowHolder_analyticOnNhd (a : ℝ) :
    AnalyticOnNhd ℝ (oneAddRpowHolder (L := L) (k := k) hα₀ hα₁ a)
      (Metric.ball 0 (holderMulScale L k hα₀ hα₁)⁻¹) := fun _ hx ↦
  (oneAddRpowHolder_hasFPowerSeriesOnBall hα₀ hα₁ a).analyticAt_of_mem (by
    rw [Metric.mem_eball, edist_dist, dist_zero_right, ENNReal.ofReal_lt_ofReal_iff
      (inv_pos.mpr (lt_of_lt_of_le zero_lt_one (one_le_holderMulScale L k hα₀ hα₁)))]
    simpa [Metric.mem_ball, dist_zero_right] using hx)

theorem oneAddRpowHolder_apply (a : ℝ) {u : HolderProfile L k α}
    (hu : ‖u‖ < (holderMulScale L k hα₀ hα₁)⁻¹) (z : AddCircle L) :
    oneAddRpowHolder hα₀ hα₁ a u z = (1 + u z) ^ a := by
  let ev : HolderProfile L k α →L[ℝ] ℝ :=
    LinearMap.mkContinuous
      { toFun := fun f ↦ f z
        map_add' := fun f g ↦ rfl
        map_smul' := fun c f ↦ rfl }
      1
      (fun f ↦ by
        rw [one_mul, Real.norm_eq_abs]
        refine Quotient.inductionOn z fun r ↦ ?_
        exact abs_circleJet_le_norm f (Nat.zero_le k) r)
  have hu_eb : u ∈ Metric.eball (0 : HolderProfile L k α)
      (ENNReal.ofReal (holderMulScale L k hα₀ hα₁)⁻¹) := by
    rw [Metric.mem_eball, edist_dist, dist_zero_right, ENNReal.ofReal_lt_ofReal_iff
      (inv_pos.mpr (lt_of_lt_of_le zero_lt_one (one_le_holderMulScale L k hα₀ hα₁)))]
    exact hu
  have hSumA : HasSum (fun n : ℕ ↦ oneAddRpowHolderSeries hα₀ hα₁ a n fun _ ↦ u)
      (oneAddRpowHolder hα₀ hα₁ a u) := by
    simpa only [zero_add] using (oneAddRpowHolder_hasFPowerSeriesOnBall hα₀ hα₁ a).hasSum hu_eb
  have hSumR1 : HasSum (fun n : ℕ ↦ Ring.choose a n * (u z) ^ n)
      (oneAddRpowHolder hα₀ hα₁ a u z) := by
    have hMap := hSumA.map ev ev.continuous
    refine hMap.congr_fun fun n ↦ ?_
    dsimp only [Function.comp_def, ev, oneAddRpowHolderSeries, ContinuousLinearMap.coe_mk',
      LinearMap.mkContinuous_apply]
    change Ring.choose a n * (u z) ^ n =
      Ring.choose a n * (holderPowMultilinear hα₀ hα₁ n (fun _ ↦ u) z)
    rw [holderPowMultilinear_apply]
  have huz : |u z| < 1 := by
    have h1 : |u z| ≤ ‖u‖ := by
      refine Quotient.inductionOn z fun r ↦ abs_circleJet_le_norm u (Nat.zero_le k) r
    have hM : (holderMulScale L k hα₀ hα₁)⁻¹ ≤ 1 :=
      inv_le_one_of_one_le₀ (one_le_holderMulScale L k hα₀ hα₁)
    linarith
  have huz_eb : u z ∈ Metric.eball (0 : ℝ) 1 := by
    rw [Metric.mem_eball, edist_dist, dist_zero_right, Real.norm_eq_abs] at *
    simpa [ENNReal.ofReal_lt_one, Real.norm_eq_abs] using huz
  have hSumR2 : HasSum (fun n : ℕ ↦ Ring.choose a n * (u z) ^ n) ((1 + u z) ^ a) := by
    have h := (Real.one_add_rpow_hasFPowerSeriesOnBall_zero (a := a)).hasSum huz_eb
    rw [zero_add] at h
    refine h.congr_fun fun n ↦ ?_
    change Ring.choose a n * (u z) ^ n = (binomialSeries ℝ a n) (fun _ ↦ u z)
    rw [binomialSeries_apply]; simp
  exact hSumR1.unique hSumR2

end HolderPower

/-! ### 2. Continuous linear and bilinear maps on `CylinderHolder` -/

section CylinderOps

private theorem cyl_bilin_bound {σ : ℝ} {A B C : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedAddCommGroup C] [NormedSpace ℝ C]
    (m : A →L[ℝ] B →L[ℝ] C) (f : CylinderHolder σ A) (g : CylinderHolder σ B) :
    (∀ x : ↥cylinderClosure, ‖m (f x) (g x)‖ ≤ ‖m‖ * ‖f‖ * ‖g‖) ∧
    (∀ x y : ↥cylinderClosure, ‖m (f x) (g x) - m (f y) (g y)‖ ≤
      (‖m‖ * ‖f‖ * ‖g‖ + ‖m‖ * ‖f‖ * ‖g‖) * dist x.1 y.1 ^ σ) := by
  refine ⟨fun x ↦ ?_, fun x y ↦ ?_⟩
  · calc
      ‖m (f x) (g x)‖ ≤ ‖m‖ * ‖f x‖ * ‖g x‖ := m.le_opNorm₂ (f x) (g x)
      _ ≤ ‖m‖ * ‖f‖ * ‖g‖ := by gcongr <;> [exact f.norm_apply_le x; exact g.norm_apply_le x]
  · have hEq : m (f x) (g x) - m (f y) (g y) =
        m (f x - f y) (g x) + m (f y) (g x - g y) := by
      simp only [map_sub, sub_apply]
      abel
    rw [hEq]
    calc
      ‖m (f x - f y) (g x) + m (f y) (g x - g y)‖
          ≤ ‖m (f x - f y) (g x)‖ + ‖m (f y) (g x - g y)‖ := norm_add_le _ _
      _ ≤ ‖m‖ * ‖f x - f y‖ * ‖g x‖ + ‖m‖ * ‖f y‖ * ‖g x - g y‖ :=
            add_le_add (m.le_opNorm₂ _ _) (m.le_opNorm₂ _ _)
      _ ≤ ‖m‖ * (‖f‖ * dist x.1 y.1 ^ σ) * ‖g‖ +
            ‖m‖ * ‖f‖ * (‖g‖ * dist x.1 y.1 ^ σ) := by
            gcongr
            · exact f.norm_sub_le_holder x y
            · exact g.norm_apply_le x
            · exact f.norm_apply_le y
            · exact g.norm_sub_le_holder x y
      _ = (‖m‖ * ‖f‖ * ‖g‖ + ‖m‖ * ‖f‖ * ‖g‖) * dist x.1 y.1 ^ σ := by ring

private theorem cyl_bilin_continuous {σ : ℝ} {A B C : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedAddCommGroup C] [NormedSpace ℝ C]
    (m : A →L[ℝ] B →L[ℝ] C) (f : CylinderHolder σ A) (g : CylinderHolder σ B) :
    Continuous (fun x : ↥cylinderClosure ↦ m (f x) (g x)) :=
  (m.continuous₂).comp (f.continuous_toFun.prodMk g.continuous_toFun)

/-- Continuous bilinear pointwise evaluation of a bilinear map `m : A →L[ℝ] B →L[ℝ] C` on
`CylinderHolder`. -/
def cylBilinCLM {σ : ℝ} {A B C : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedAddCommGroup C] [NormedSpace ℝ C]
    (m : A →L[ℝ] B →L[ℝ] C) :
    CylinderHolder σ A →L[ℝ] CylinderHolder σ B →L[ℝ] CylinderHolder σ C :=
  LinearMap.mkContinuous₂
    { toFun := fun f ↦
        { toFun := fun g ↦
            CylinderHolder.ofBounds (cyl_bilin_continuous m f g)
              (‖m‖ * ‖f‖ * ‖g‖) (‖m‖ * ‖f‖ * ‖g‖ + ‖m‖ * ‖f‖ * ‖g‖)
              (by positivity) (by positivity)
              (cyl_bilin_bound m f g).1 (cyl_bilin_bound m f g).2
          map_add' := fun g₁ g₂ ↦ by ext x; exact map_add (m (f x)) (g₁ x) (g₂ x)
          map_smul' := fun r g ↦ by ext x; exact map_smul (m (f x)) r (g x) }
      map_add' := fun f₁ f₂ ↦ by
        ext g x
        change m (f₁ x + f₂ x) (g x) = m (f₁ x) (g x) + m (f₂ x) (g x)
        rw [map_add, add_apply]
      map_smul' := fun r f ↦ by
        ext g x
        change m (r • f x) (g x) = r • m (f x) (g x)
        rw [map_smul, smul_apply] }
    (3 * ‖m‖)
    (fun f g ↦ by
      have h := CylinderHolder.norm_ofBounds_le (cyl_bilin_continuous m f g)
        (‖m‖ * ‖f‖ * ‖g‖) (‖m‖ * ‖f‖ * ‖g‖ + ‖m‖ * ‖f‖ * ‖g‖)
        (by positivity) (by positivity)
        (cyl_bilin_bound m f g).1 (cyl_bilin_bound m f g).2
      exact h.trans_eq (by ring))

@[simp] theorem cylBilinCLM_apply {σ : ℝ} {A B C : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedAddCommGroup C] [NormedSpace ℝ C]
    (m : A →L[ℝ] B →L[ℝ] C) (f : CylinderHolder σ A) (g : CylinderHolder σ B)
    (x : ↥cylinderClosure) :
    cylBilinCLM m f g x = m (f x) (g x) := rfl

/-- Postcomposition by a continuous linear map `T : F →L[ℝ] G` on `CylinderHolder`. -/
def cylCompLeftCLM {σ : ℝ} {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] (T : F →L[ℝ] G) :
    CylinderHolder σ F →L[ℝ] CylinderHolder σ G :=
  LinearMap.mkContinuous
    { toFun := fun f ↦
        CylinderHolder.ofBounds (T.continuous.comp f.continuous_toFun)
          (‖T‖ * ‖f‖) (‖T‖ * ‖f‖) (by positivity) (by positivity)
          (fun x ↦ (T.le_opNorm (f x)).trans (mul_le_mul_of_nonneg_left (f.norm_apply_le x) (norm_nonneg _)))
          (fun x y ↦ by
            change ‖T (f x) - T (f y)‖ ≤ _
            have hSub : T (f x) - T (f y) = T (f x - f y) := (map_sub T (f x) (f y)).symm
            rw [hSub]
            exact (T.le_opNorm _).trans
              ((mul_le_mul_of_nonneg_left (f.norm_sub_le_holder x y) (norm_nonneg _)).trans_eq (by ring)))
      map_add' := fun f₁ f₂ ↦ by ext x; exact map_add T (f₁ x) (f₂ x)
      map_smul' := fun r f ↦ by ext x; exact map_smul T r (f x) }
    (2 * ‖T‖)
    (fun f ↦ (CylinderHolder.norm_ofBounds_le (T.continuous.comp f.continuous_toFun)
      (‖T‖ * ‖f‖) (‖T‖ * ‖f‖)
      (mul_nonneg (norm_nonneg T) (norm_nonneg f))
      (mul_nonneg (norm_nonneg T) (norm_nonneg f))
      (fun x ↦ (T.le_opNorm (f x)).trans (mul_le_mul_of_nonneg_left (f.norm_apply_le x) (norm_nonneg _)))
      (fun x y ↦ by
        change ‖T (f x) - T (f y)‖ ≤ _
        have hSub : T (f x) - T (f y) = T (f x - f y) := (map_sub T (f x) (f y)).symm
        rw [hSub]
        exact (T.le_opNorm _).trans
          ((mul_le_mul_of_nonneg_left (f.norm_sub_le_holder x y) (norm_nonneg _)).trans_eq (by ring)))).trans_eq
      (by ring))

@[simp] theorem cylCompLeftCLM_apply {σ : ℝ} {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] (T : F →L[ℝ] G) (f : CylinderHolder σ F)
    (x : ↥cylinderClosure) :
    cylCompLeftCLM T f x = T (f x) := by
  simp [cylCompLeftCLM]
  rfl

theorem norm_cylCompLeftCLM_le {σ : ℝ} {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] (T : F →L[ℝ] G) :
    ‖cylCompLeftCLM (σ := σ) T‖ ≤ 2 * ‖T‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun f ↦
    (CylinderHolder.norm_ofBounds_le (T.continuous.comp f.continuous_toFun)
      (‖T‖ * ‖f‖) (‖T‖ * ‖f‖)
      (mul_nonneg (norm_nonneg T) (norm_nonneg f))
      (mul_nonneg (norm_nonneg T) (norm_nonneg f))
      (fun x ↦ (T.le_opNorm (f x)).trans (mul_le_mul_of_nonneg_left (f.norm_apply_le x) (norm_nonneg _)))
      (fun x y ↦ by
        change ‖T (f x) - T (f y)‖ ≤ _
        have hSub : T (f x) - T (f y) = T (f x - f y) := (map_sub T (f x) (f y)).symm
        rw [hSub]
        exact (T.le_opNorm _).trans
          ((mul_le_mul_of_nonneg_left (f.norm_sub_le_holder x y) (norm_nonneg _)).trans_eq (by ring)))).trans_eq
      (by ring)

/-- Constant profile in `CylinderHolder σ F`. -/
def cylConst (σ : ℝ) {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (c : F) :
    CylinderHolder σ F :=
  CylinderHolder.ofBounds continuous_const ‖c‖ 0 (norm_nonneg _) le_rfl
    (fun _ ↦ le_rfl) (fun _ _ ↦ by simp only [sub_self, norm_zero, zero_mul, le_refl])

@[simp] theorem cylConst_apply (σ : ℝ) {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (c : F) (x : ↥cylinderClosure) : cylConst σ c x = c := rfl

end CylinderOps

/-! ### 3. Fixed-cylinder periodic `C^{k,ν}` spaces and boundary trace -/

section TubeSpaces

def axialShift (L : ℝ) : Cartesian := WithLp.toLp 2 ![0, 0, L]

theorem mem_cylinderClosure_add_axialShift_iff (L : ℝ) (x : Cartesian) :
    x + axialShift L ∈ cylinderClosure ↔ x ∈ cylinderClosure := by
  rw [mem_cylinderClosure_iff, mem_cylinderClosure_iff]
  have hEq : (WithLp.toLp 2 ![(x + axialShift L) 0, (x + axialShift L) 1] : Transverse) =
      WithLp.toLp 2 ![x 0, x 1] := by
    ext i; fin_cases i <;> simp [axialShift]
  rw [hEq]

theorem mem_cylinderTube_add_axialShift_iff (L : ℝ) (x : Cartesian) :
    x + axialShift L ∈ cylinderTube ↔ x ∈ cylinderTube := by
  change ‖WithLp.toLp 2 ![(x + axialShift L) 0, (x + axialShift L) 1]‖ < 1 ↔
    ‖WithLp.toLp 2 ![x 0, x 1]‖ < 1
  have hEq : (WithLp.toLp 2 ![(x + axialShift L) 0, (x + axialShift L) 1] : Transverse) =
      WithLp.toLp 2 ![x 0, x 1] := by
    ext i; fin_cases i <;> simp [axialShift]
  rw [hEq]

def shiftCylinderClosure (L : ℝ) (x : ↥cylinderClosure) : ↥cylinderClosure :=
  ⟨x.1 + axialShift L, (mem_cylinderClosure_add_axialShift_iff L x.1).mpr x.2⟩

def tubeJetAmbient (k : ℕ) (ν : ℝ) (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] :=
  (j : Fin (k + 1)) → CylinderHolder ν (SpatialJet Cartesian F j)

private abbrev tubeHasFDeriv (k : ℕ) (ν : ℝ) (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]
    (u : (j : Fin (k + 1)) → CylinderHolder ν (SpatialJet Cartesian F j)) : Prop :=
  ∀ (j : Fin k) (x : Cartesian), x ∈ cylinderTube →
    HasFDerivAt (u j.castSucc).toCartesian
      (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j.val + 1) ↦ Cartesian) F
        ((u j.succ).toCartesian x)) x

private abbrev tubePeriodic (L : ℝ) (k : ℕ) (ν : ℝ) (F : Type*)
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (u : (j : Fin (k + 1)) → CylinderHolder ν (SpatialJet Cartesian F j)) : Prop :=
  ∀ (j : Fin (k + 1)) (x : ↥cylinderClosure), u j (shiftCylinderClosure L x) = u j x

/-- Closed submodule of `L`-periodic `C^{k,ν}` jet tuples on `cylinderClosure`. -/
def tubeJetSubmodule (L : ℝ) (k : ℕ) (ν : ℝ) (F : Type*)
    [NormedAddCommGroup F] [NormedSpace ℝ F] :
    Submodule ℝ ((j : Fin (k + 1)) → CylinderHolder ν (SpatialJet Cartesian F j)) where
  carrier := {u | tubeHasFDeriv k ν F u ∧ tubePeriodic L k ν F u}
  zero_mem' := by
    refine ⟨fun j x _ ↦ ?_, fun j x ↦ by simp⟩
    have h0 : ((0 : (j : Fin (k + 1)) → CylinderHolder ν (SpatialJet Cartesian F j)) j.castSucc).toCartesian = 0 := by
      ext y; by_cases hy : y ∈ cylinderClosure <;> simp [CylinderHolder.toCartesian, hy]
    have h0' : ((0 : (j : Fin (k + 1)) → CylinderHolder ν (SpatialJet Cartesian F j)) j.succ).toCartesian x = 0 := by
      rw [CylinderHolder.toCartesian_apply_mem _ (subset_cylinderClosure_of_mem_tube ‹_›)]
      rfl
    rw [h0, h0', (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j.val + 1) ↦ Cartesian) F).map_zero]
    exact hasFDerivAt_const (𝕜 := ℝ) (0 : SpatialJet Cartesian F j.castSucc) x
  add_mem' := fun {u v} hu hv ↦ by
    refine ⟨fun j x hx ↦ ?_, fun j x ↦ ?_⟩
    · have hEq : ((u + v) j.castSucc).toCartesian =
          (u j.castSucc).toCartesian + (v j.castSucc).toCartesian := by
        ext y; by_cases hy : y ∈ cylinderClosure <;>
          simp [CylinderHolder.toCartesian, hy]
      rw [hEq]
      have hD : ((u + v) j.succ).toCartesian x =
          (u j.succ).toCartesian x + (v j.succ).toCartesian x := by
        simp [CylinderHolder.toCartesian_apply_mem _ (subset_cylinderClosure_of_mem_tube hx)]
      rw [hD, map_add]
      exact (hu.1 j x hx).add (hv.1 j x hx)
    · simp [hu.2 j x, hv.2 j x]
  smul_mem' := fun c {u} hu ↦ by
    refine ⟨fun j x hx ↦ ?_, fun j x ↦ ?_⟩
    · have hEq : ((c • u) j.castSucc).toCartesian = c • (u j.castSucc).toCartesian := by
        ext y; by_cases hy : y ∈ cylinderClosure <;>
          simp [CylinderHolder.toCartesian, hy]
      rw [hEq]
      have hD : ((c • u) j.succ).toCartesian x = c • (u j.succ).toCartesian x := by
        simp [CylinderHolder.toCartesian_apply_mem _ (subset_cylinderClosure_of_mem_tube hx)]
      rw [hD, map_smul]
      exact (hu.1 j x hx).const_smul c
    · simp [hu.2 j x]

theorem isClosed_tubeJetSubmodule (L : ℝ) (k : ℕ) (ν : ℝ) (F : Type*)
    [NormedAddCommGroup F] [NormedSpace ℝ F] :
    IsClosed (tubeJetSubmodule L k ν F :
      Set ((j : Fin (k + 1)) → CylinderHolder ν (SpatialJet Cartesian F j))) := by
  have h1 : IsClosed {u : (j : Fin (k + 1)) → CylinderHolder ν (SpatialJet Cartesian F j) |
      tubePeriodic L k ν F u} := by
    have hEq : {u | tubePeriodic L k ν F u} =
        ⋂ (j : Fin (k + 1)) (x : ↥cylinderClosure),
          {u | u j (shiftCylinderClosure L x) = u j x} := by
      ext u; simp [tubePeriodic]
    rw [hEq]
    exact isClosed_iInter fun j ↦ isClosed_iInter fun x ↦
      isClosed_eq ((continuous_eval ν _ (shiftCylinderClosure L x)).comp (continuous_apply j))
        ((continuous_eval ν _ x).comp (continuous_apply j))
  have h2 : IsClosed {u : (j : Fin (k + 1)) → CylinderHolder ν (SpatialJet Cartesian F j) |
      tubeHasFDeriv k ν F u} := by
    rw [← isSeqClosed_iff_isClosed]
    intro u_seq u hu_seq hLim
    change tubeHasFDeriv k ν F u
    intro j x hx
    let f : Cartesian → SpatialJet Cartesian F j.val := (u j.castSucc).toCartesian
    let Lf : Cartesian → Cartesian →L[ℝ] SpatialJet Cartesian F j.val := fun y ↦
      continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j.val + 1) ↦ Cartesian) F
        ((u j.succ).toCartesian y)
    have hLf_cont : ContinuousAt Lf x := by
      have hContOn : ContinuousOn (u j.succ).toCartesian cylinderClosure :=
        (u j.succ).continuousOn_toCartesian
      have hAt : ContinuousAt (u j.succ).toCartesian x :=
        (hContOn.continuousWithinAt (subset_cylinderClosure_of_mem_tube hx)).continuousAt
          (mem_nhds_iff.mpr ⟨cylinderTube, fun _ hy ↦ subset_cylinderClosure_of_mem_tube hy,
            isOpen_cylinderTube, hx⟩)
      exact (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j.val + 1) ↦ Cartesian) F).continuous.continuousAt.comp
        hAt
    obtain ⟨r₀, hr₀, hr₀_sub⟩ := Metric.isOpen_iff.mp isOpen_cylinderTube x hx
    rw [hasFDerivAt_iff_isLittleO_nhds_zero]
    rw [Asymptotics.isLittleO_iff]
    intro ε hε
    obtain ⟨δ₁, hδ₁, hLf_near⟩ := Metric.mem_nhds_iff.mp
      (hLf_cont.tendsto.eventually (Metric.ball_mem_nhds (Lf x) (half_pos hε)))
    let δ : ℝ := min r₀ δ₁
    have hδ : 0 < δ := lt_min hr₀ hδ₁
    filter_upwards [Metric.ball_mem_nhds (0 : Cartesian) hδ] with v hv
    have hv_norm : ‖v‖ < δ := by simpa [Metric.mem_ball, dist_zero_right] using hv
    have hSeg : ∀ t ∈ Icc (0 : ℝ) 1, x + t • v ∈ cylinderTube := fun t ht ↦ by
      refine hr₀_sub ?_
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg ht.1]
      exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans_lt (hv_norm.trans_le (min_le_left _ _))
    let u_succ : Cartesian → SpatialJet Cartesian F (j.val + 1) := (u j.succ).toCartesian
    let g_n : ℕ → Cartesian → SpatialJet Cartesian F j.val :=
      fun n ↦ (u_seq n j.castSucc).toCartesian
    let g_n' : ℕ → Cartesian → SpatialJet Cartesian F (j.val + 1) :=
      fun n ↦ (u_seq n j.succ).toCartesian
    have hMVT_n : ∀ n : ℕ,
        ‖g_n n (x + v) - g_n n x -
            (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j.val + 1) ↦ Cartesian) F
              (g_n' n x)) v‖ ≤
          (ε / 2 + 2 * ‖u_seq n j.succ - u j.succ‖) * ‖v‖ := by
      intro n
      let Fn : Cartesian → SpatialJet Cartesian F j.val := fun y ↦
        g_n n y -
          (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j.val + 1) ↦ Cartesian) F (g_n' n x))
            (y - x)
      have hFn : ∀ y ∈ Metric.ball x r₀,
          HasFDerivAt Fn
            (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j.val + 1) ↦ Cartesian) F
              (g_n' n y - g_n' n x)) y := by
        intro y hy
        have hy_tube := hr₀_sub hy
        have h1 : HasFDerivAt (g_n n)
            (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j.val + 1) ↦ Cartesian) F (g_n' n y)) y :=
          hu_seq n j y hy_tube
        have h2 : HasFDerivAt (fun y : Cartesian ↦
              (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j.val + 1) ↦ Cartesian) F (g_n' n x))
                (y - x))
            (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j.val + 1) ↦ Cartesian) F (g_n' n x)) y :=
          (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j.val + 1) ↦ Cartesian) F
            (g_n' n x)).hasFDerivAt.comp y ((hasFDerivAt_id y).sub_const x)
        exact (h1.sub h2).congr_fderiv
          (ContinuousLinearMap.ext fun dx ↦ ContinuousMultilinearMap.ext fun w ↦ by simp)
      have hBall_bd : ∀ y ∈ Metric.ball x δ,
          ‖continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j.val + 1) ↦ Cartesian) F
            (g_n' n y - g_n' n x)‖ ≤
            ε / 2 + 2 * ‖u_seq n j.succ - u j.succ‖ := by
        intro y hy
        have hy_r₀ : y ∈ Metric.ball x r₀ :=
          Metric.mem_ball.mpr ((Metric.mem_ball.mp hy).trans_le (min_le_left _ _))
        have hy_tube := hr₀_sub hy_r₀
        have hy_cl := subset_cylinderClosure_of_mem_tube hy_tube
        have hx_cl := subset_cylinderClosure_of_mem_tube hx
        have hL_diff : ‖Lf y - Lf x‖ ≤ ε / 2 := by
          rw [← dist_eq_norm (Lf y) (Lf x)]
          exact (hLf_near (Metric.mem_ball.mpr ((Metric.mem_ball.mp hy).trans_le (min_le_right _ _)))).le
        have hn_y : ‖g_n' n y - u_succ y‖ ≤ ‖u_seq n j.succ - u j.succ‖ := by
          change ‖(u_seq n j.succ).toCartesian y - (u j.succ).toCartesian y‖ ≤ _
          rw [CylinderHolder.toCartesian_apply_mem _ hy_cl,
            CylinderHolder.toCartesian_apply_mem _ hy_cl]
          simpa [CylinderHolder.coe_sub] using (u_seq n j.succ - u j.succ).norm_apply_le ⟨y, hy_cl⟩
        have hn_x : ‖g_n' n x - u_succ x‖ ≤ ‖u_seq n j.succ - u j.succ‖ := by
          change ‖(u_seq n j.succ).toCartesian x - (u j.succ).toCartesian x‖ ≤ _
          rw [CylinderHolder.toCartesian_apply_mem _ hx_cl,
            CylinderHolder.toCartesian_apply_mem _ hx_cl]
          simpa [CylinderHolder.coe_sub] using (u_seq n j.succ - u j.succ).norm_apply_le ⟨x, hx_cl⟩
        rw [LinearIsometryEquiv.norm_map]
        have hEq : g_n' n y - g_n' n x =
            (g_n' n y - u_succ y) +
              (u_succ y - u_succ x) -
              (g_n' n x - u_succ x) := by abel
        have hL_eq : ‖u_succ y - u_succ x‖ = ‖Lf y - Lf x‖ := by
          change _ = ‖continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j.val + 1) ↦ Cartesian) F
            (u_succ y - u_succ x)‖
          rw [LinearIsometryEquiv.norm_map]
        rw [hEq]
        calc
          ‖(g_n' n y - u_succ y) +
              (u_succ y - u_succ x) -
              (g_n' n x - u_succ x)‖
              ≤ ‖g_n' n y - u_succ y‖ +
                  ‖u_succ y - u_succ x‖ +
                  ‖g_n' n x - u_succ x‖ := by
                exact (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
          _ ≤ ‖u_seq n j.succ - u j.succ‖ + ε / 2 + ‖u_seq n j.succ - u j.succ‖ := by
                gcongr; rw [hL_eq]; exact hL_diff
          _ = ε / 2 + 2 * ‖u_seq n j.succ - u j.succ‖ := by ring
      have hM := (convex_ball x δ).norm_image_sub_le_of_norm_fderiv_le
        (fun y hy ↦ (hFn y (Metric.mem_ball.mpr ((Metric.mem_ball.mp hy).trans_le (min_le_left _ _)))).differentiableAt)
        (fun y hy ↦ by
          rw [(hFn y (Metric.mem_ball.mpr ((Metric.mem_ball.mp hy).trans_le (min_le_left _ _)))).fderiv]
          exact hBall_bd y hy)
        (Metric.mem_ball_self hδ)
        (Metric.mem_ball.mpr (by rw [dist_eq_norm, add_sub_cancel_left]; exact hv_norm))
      have hFn_sub : Fn (x + v) - Fn x =
          g_n n (x + v) - g_n n x -
            (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j.val + 1) ↦ Cartesian) F (g_n' n x)) v := by
        simp [Fn, sub_self, sub_zero]
        abel
      rw [← hFn_sub]
      simpa [dist_eq_norm] using hM
    have hx_cl := subset_cylinderClosure_of_mem_tube hx
    have hxv_tube : x + v ∈ cylinderTube := by simpa using hSeg 1 ⟨zero_le_one, le_rfl⟩
    have hxv_cl := subset_cylinderClosure_of_mem_tube hxv_tube
    have hT0 : Tendsto (fun n ↦ u_seq n j.castSucc) atTop (𝓝 (u j.castSucc)) :=
      (continuous_apply j.castSucc).continuousAt.tendsto.comp hLim
    have hT1 : Tendsto (fun n ↦ u_seq n j.succ) atTop (𝓝 (u j.succ)) :=
      (continuous_apply j.succ).continuousAt.tendsto.comp hLim
    have hL_lhs : Tendsto (fun n : ℕ ↦
        ‖g_n n (x + v) - g_n n x -
          (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j.val + 1) ↦ Cartesian) F
            (g_n' n x)) v‖)
        atTop
        (𝓝 ‖f (x + v) - f x - Lf x v‖) := by
      have h1 : Tendsto (fun n ↦ g_n n (x + v)) atTop (𝓝 (f (x + v))) := by
        simpa only [g_n, f, CylinderHolder.toCartesian_apply_mem _ hxv_cl, Function.comp_def] using
          ((continuous_eval ν _ ⟨x + v, hxv_cl⟩).continuousAt.tendsto.comp hT0)
      have h2 : Tendsto (fun n ↦ g_n n x) atTop (𝓝 (f x)) := by
        simpa only [g_n, f, CylinderHolder.toCartesian_apply_mem _ hx_cl, Function.comp_def] using
          ((continuous_eval ν _ ⟨x, hx_cl⟩).continuousAt.tendsto.comp hT0)
      have h3 : Tendsto (fun n ↦
          (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j.val + 1) ↦ Cartesian) F
            (g_n' n x)) v)
          atTop (𝓝 (Lf x v)) := by
        have h3a := (continuous_eval ν _ ⟨x, hx_cl⟩).continuousAt.tendsto.comp hT1
        have h3b := ((ContinuousLinearMap.apply ℝ _ v).continuous.comp
          (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j.val + 1) ↦ Cartesian) F).continuous).continuousAt.tendsto.comp
          h3a
        simpa only [g_n', Lf, CylinderHolder.toCartesian_apply_mem _ hx_cl, Function.comp_def,
          ContinuousLinearMap.apply_apply] using h3b
      exact ((h1.sub h2).sub h3).norm
    have hL_rhs : Tendsto (fun n : ℕ ↦ (ε / 2 + 2 * ‖u_seq n j.succ - u j.succ‖) * ‖v‖)
        atTop (𝓝 ((ε / 2 + 2 * 0) * ‖v‖)) := by
      have hN : Tendsto (fun n ↦ ‖u_seq n j.succ - u j.succ‖) atTop (𝓝 0) :=
        tendsto_iff_norm_sub_tendsto_zero.mp hT1
      exact ((tendsto_const_nhds.add (tendsto_const_nhds.mul hN)).mul_const ‖v‖)
    have hBound := le_of_tendsto_of_tendsto hL_lhs hL_rhs (Eventually.of_forall hMVT_n)
    calc
      ‖f (x + v) - f x - Lf x v‖ ≤ (ε / 2 + 2 * 0) * ‖v‖ := hBound
      _ ≤ ε * ‖v‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg v)
  change IsClosed {u | tubeHasFDeriv k ν F u ∧ tubePeriodic L k ν F u}
  exact h2.inter h1

/-- Banach space of `L`-periodic `C^{k,ν}` functions on `cylinderClosure`. -/
abbrev TubeJetTuple (L : ℝ) (k : ℕ) (ν : ℝ) (F : Type*)
    [NormedAddCommGroup F] [NormedSpace ℝ F] :=
  ↥(tubeJetSubmodule L k ν F)

instance {L : ℝ} {k : ℕ} {ν : ℝ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] :
    CompleteSpace (TubeJetTuple L k ν F) :=
  (isClosed_tubeJetSubmodule L k ν F).completeSpace_coe

/-- Pointwise `0`-jet evaluation of `u : TubeJetTuple L k ν F` on `cylinderClosure`. -/
def tubeVal {L : ℝ} {k : ℕ} {ν : ℝ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] (u : TubeJetTuple L k ν F) (x : ↥cylinderClosure) : F :=
  u.1 ⟨0, Nat.zero_lt_succ k⟩ x Fin.elim0

/-- Continuous linear map projecting `u : TubeJetTuple L k ν F` to its `j`-th `CylinderHolder` jet. -/
def tubeJetProjCLM (L : ℝ) (k : ℕ) (ν : ℝ) (F : Type*)
    [NormedAddCommGroup F] [NormedSpace ℝ F] (j : Fin (k + 1)) :
    TubeJetTuple L k ν F →L[ℝ] CylinderHolder ν (SpatialJet Cartesian F j) :=
  (ContinuousLinearMap.proj j).comp (tubeJetSubmodule L k ν F).subtypeL

@[simp] theorem tubeJetProjCLM_apply {L : ℝ} {k : ℕ} {ν : ℝ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] (j : Fin (k + 1)) (u : TubeJetTuple L k ν F) :
    tubeJetProjCLM L k ν F j u = u.1 j := rfl

private def isoCLM {A B : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] (e : A ≃ₗᵢ[ℝ] B) : A →L[ℝ] B :=
  e.toLinearIsometry.toContinuousLinearMap

@[simp] private theorem isoCLM_apply {A B : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] (e : A ≃ₗᵢ[ℝ] B) (x : A) :
    isoCLM e x = e x := rfl

private def mkNormCLM {A B : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B]
    (f : A →ₗ[ℝ] B) (C : ℝ) (hC : ∀ x, ‖f x‖ ≤ C * ‖x‖) : A →L[ℝ] B :=
  LinearMap.mkContinuous f C hC

private theorem snoc_cons_eq {n : ℕ} {α : Type*} (dx : α) (w : Fin n → α) (i : α) :
    Fin.snoc (α := fun _ ↦ α) (Fin.cons (α := fun _ ↦ α) dx w) i =
      Fin.cons (α := fun _ ↦ α) dx (Fin.snoc (α := fun _ ↦ α) w i) := by
  ext t
  refine Fin.cases ?_ (fun q ↦ Fin.lastCases ?_ (fun p ↦ ?_) q) t
  · conv_lhs => rw [show (0 : Fin (n + 2)) = Fin.castSucc (0 : Fin (n + 1)) from rfl, Fin.snoc_castSucc]
    simp
  · conv_lhs => rw [Fin.succ_last, Fin.snoc_last]
    conv_rhs => rw [Fin.cons_succ, Fin.snoc_last]
  · conv_lhs => rw [Fin.succ_castSucc, Fin.snoc_castSucc, Fin.cons_succ]
    conv_rhs => rw [Fin.cons_succ, Fin.snoc_castSucc]

/-- `0`-jet `CylinderHolder ν F` projection of `u : TubeJetTuple L k ν F`. -/
def tubeValueCLM (L : ℝ) (k : ℕ) (ν : ℝ) (F : Type*)
    [NormedAddCommGroup F] [NormedSpace ℝ F] :
    TubeJetTuple L k ν F →L[ℝ] CylinderHolder ν F :=
  (cylCompLeftCLM (isoCLM (continuousMultilinearCurryFin0 ℝ Cartesian F))).comp
    (tubeJetProjCLM L k ν F ⟨0, Nat.zero_lt_succ k⟩)

@[simp] theorem tubeValueCLM_apply {L : ℝ} {k : ℕ} {ν : ℝ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] (u : TubeJetTuple L k ν F) (x : ↥cylinderClosure) :
    tubeValueCLM L k ν F u x = tubeVal u x := by
  change (cylCompLeftCLM (isoCLM (continuousMultilinearCurryFin0 ℝ Cartesian F))
    (tubeJetProjCLM L k ν F ⟨0, Nat.zero_lt_succ k⟩ u)) x = tubeVal u x
  rw [cylCompLeftCLM_apply, isoCLM_apply, tubeJetProjCLM_apply, continuousMultilinearCurryFin0_apply]
  exact congrArg (u.1 ⟨0, Nat.zero_lt_succ k⟩ x) (Subsingleton.elim _ _)

/-- `1`-jet derivative `CylinderHolder ν (Cartesian →L[ℝ] F)` projection for `k ≥ 1`. -/
def tubeFDerivCLM (L : ℝ) (k : ℕ) (ν : ℝ) (F : Type*)
    [NormedAddCommGroup F] [NormedSpace ℝ F] :
    TubeJetTuple L (k + 1) ν F →L[ℝ] CylinderHolder ν (Cartesian →L[ℝ] F) :=
  (cylCompLeftCLM (isoCLM (continuousMultilinearCurryFin1 ℝ Cartesian F))).comp
    (tubeJetProjCLM L (k + 1) ν F ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ k)⟩)

@[simp] theorem tubeFDerivCLM_apply {L : ℝ} {k : ℕ} {ν : ℝ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] (u : TubeJetTuple L (k + 1) ν F)
    (x : ↥cylinderClosure) (v : Cartesian) :
    tubeFDerivCLM L k ν F u x v = u.1 ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ k)⟩ x (fun _ ↦ v) := by
  change (cylCompLeftCLM (isoCLM (continuousMultilinearCurryFin1 ℝ Cartesian F))
    (tubeJetProjCLM L (k + 1) ν F ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ k)⟩ u)) x v = _
  rw [cylCompLeftCLM_apply, isoCLM_apply, tubeJetProjCLM_apply, continuousMultilinearCurryFin1_apply]
  rfl

private abbrev NormCLM (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] := A →L[ℝ] B

private def spatialJet2Eval1 (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]
    (m : SpatialJet Cartesian F 2) : Cartesian →L[ℝ] (Cartesian →L[ℝ] F) :=
  LinearMap.mkContinuous
    ({
      toFun := fun (v : Cartesian) ↦
        LinearMap.mkContinuous
          ({
            toFun := fun (w : Cartesian) ↦ m ![v, w]
            map_add' := fun w₁ w₂ ↦ by
              have hU : ∀ z : Cartesian, ![v, z] = Function.update ![v, 0] 1 z := fun z ↦ by
                ext i; fin_cases i <;> rfl
              rw [hU (w₁ + w₂), m.map_update_add ![v, 0] 1 w₁ w₂, ← hU w₁, ← hU w₂]
            map_smul' := fun r w ↦ by
              have hU : ∀ z : Cartesian, ![v, z] = Function.update ![v, 0] 1 z := fun z ↦ by
                ext i; fin_cases i <;> rfl
              rw [hU (r • w), m.map_update_smul ![v, 0] 1 r w, ← hU w]
              rfl } :
            Cartesian →ₗ[ℝ] F)
          (‖m‖ * ‖v‖)
          (fun w ↦ by
            have hOp := m.le_opNorm ![v, w]
            simpa [Fin.prod_univ_two, mul_assoc] using hOp)
      map_add' := fun v₁ v₂ ↦ by
        ext w
        have hU : ∀ z : Cartesian, ![z, w] = Function.update ![0, w] 0 z := fun z ↦ by
          ext i; fin_cases i <;> rfl
        change m ![v₁ + v₂, w] = m ![v₁, w] + m ![v₂, w]
        rw [hU (v₁ + v₂), m.map_update_add ![0, w] 0 v₁ v₂, ← hU v₁, ← hU v₂]
      map_smul' := fun r v ↦ by
        ext w
        have hU : ∀ z : Cartesian, ![z, w] = Function.update ![0, w] 0 z := fun z ↦ by
          ext i; fin_cases i <;> rfl
        change m ![r • v, w] = r • m ![v, w]
        rw [hU (r • v), m.map_update_smul ![0, w] 0 r v, ← hU v] } :
      Cartesian →ₗ[ℝ] Cartesian →L[ℝ] F)
    ‖m‖
    (fun v ↦ ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (norm_nonneg m) (norm_nonneg v)) fun w ↦ by
      have hOp := m.le_opNorm ![v, w]
      simpa [Fin.prod_univ_two, mul_assoc] using hOp)

private def spatialJet2ToBilin (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] :
    NormCLM (SpatialJet Cartesian F 2) (Cartesian →L[ℝ] Cartesian →L[ℝ] F) :=
  mkNormCLM
    ({
      toFun := spatialJet2Eval1 F
      map_add' := fun m₁ m₂ ↦ by ext v w; rfl
      map_smul' := fun r m ↦ by ext v w; rfl } :
      SpatialJet Cartesian F 2 →ₗ[ℝ] (Cartesian →L[ℝ] Cartesian →L[ℝ] F))
    1
    (fun m ↦ by
      rw [one_mul]
      change ‖spatialJet2Eval1 F m‖ ≤ ‖m‖
      refine ContinuousLinearMap.opNorm_le_bound (spatialJet2Eval1 F m) (norm_nonneg m) fun v ↦ ?_
      exact ContinuousLinearMap.opNorm_le_bound (spatialJet2Eval1 F m v)
        (mul_nonneg (norm_nonneg m) (norm_nonneg v)) fun w ↦ by
          change ‖m ![v, w]‖ ≤ ‖m‖ * ‖v‖ * ‖w‖
          have hOp := m.le_opNorm ![v, w]
          simpa [Fin.prod_univ_two, mul_assoc] using hOp)

/-- `2`-jet bilinear form: `(u : TubeJetTuple L 2 ν F) →L[ℝ] CylinderHolder ν (Cartesian →L[ℝ] Cartesian →L[ℝ] F)`. -/
def tubeHessianCLM (L : ℝ) (ν : ℝ) (F : Type*)
    [NormedAddCommGroup F] [NormedSpace ℝ F] :
    TubeJetTuple L 2 ν F →L[ℝ] CylinderHolder ν (Cartesian →L[ℝ] Cartesian →L[ℝ] F) :=
  (cylCompLeftCLM (spatialJet2ToBilin F)).comp (tubeJetProjCLM L 2 ν F ⟨2, by decide⟩)

@[simp] theorem tubeHessianCLM_apply {L : ℝ} {ν : ℝ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] (u : TubeJetTuple L 2 ν F)
    (x : ↥cylinderClosure) (v w : Cartesian) :
    tubeHessianCLM L ν F u x v w = u.1 ⟨2, by decide⟩ x ![v, w] := by
  change (cylCompLeftCLM (spatialJet2ToBilin F) (tubeJetProjCLM L 2 ν F ⟨2, by decide⟩ u)) x v w =
    u.1 ⟨2, by decide⟩ x ![v, w]
  rw [cylCompLeftCLM_apply, tubeJetProjCLM_apply]
  rfl

/-- Spatial derivative `TubeJetTuple L (k + 1) ν F →L[ℝ] TubeJetTuple L k ν (Cartesian →L[ℝ] F)`. -/
def tubeDerivCLM (L : ℝ) (k : ℕ) (ν : ℝ) (F : Type*)
    [NormedAddCommGroup F] [NormedSpace ℝ F] :
    TubeJetTuple L (k + 1) ν F →L[ℝ] TubeJetTuple L k ν (Cartesian →L[ℝ] F) :=
  LinearMap.mkContinuous
    { toFun := fun u ↦
        ⟨fun j ↦ cylCompLeftCLM (isoCLM (continuousMultilinearCurryRightEquiv' ℝ j.val Cartesian F))
            (u.1 j.succ),
          ⟨fun j x hx ↦ by
            have hD := u.2.1 j.succ x hx
            let R₀ : SpatialJet Cartesian F j.succ →L[ℝ] SpatialJet Cartesian (Cartesian →L[ℝ] F) j.val :=
              isoCLM (continuousMultilinearCurryRightEquiv' ℝ j.val Cartesian F)
            have h1 := R₀.hasFDerivAt.comp x hD
            have hCast : ∀ (a b : Fin (k + 2)) (hab : a = b) (y : ↥cylinderClosure) (w : Fin a.val → Cartesian),
                u.1 a y w = u.1 b y (w ∘ Fin.cast (congrArg Fin.val hab.symm)) := by
              rintro a _ rfl y w; rfl
            have hEqFn : (cylCompLeftCLM R₀ (u.1 j.castSucc.succ)).toCartesian =
                R₀ ∘ (u.1 j.succ.castSucc).toCartesian := by
              ext y w i
              by_cases hy : y ∈ cylinderClosure
              · simp only [CylinderHolder.toCartesian_apply_mem _ hy, cylCompLeftCLM_apply,
                  Function.comp_apply, R₀, isoCLM_apply, continuousMultilinearCurryRightEquiv_apply']
                rw [hCast _ _ (Fin.succ_castSucc j) ⟨y, hy⟩ (Fin.snoc w i)]
                rfl
              · simp [CylinderHolder.toCartesian_apply_notMem _ hy]
            change HasFDerivAt (cylCompLeftCLM R₀ (u.1 j.castSucc.succ)).toCartesian _ x
            rw [hEqFn]
            refine h1.congr_fderiv ?_
            ext dx w i
            simp only [ContinuousLinearMap.comp_apply, continuousMultilinearCurryLeftEquiv_apply,
              R₀, isoCLM_apply, continuousMultilinearCurryRightEquiv_apply', cylCompLeftCLM_apply,
              CylinderHolder.toCartesian_apply_mem _ (subset_cylinderClosure_of_mem_tube hx)]
            congr 1
            exact (snoc_cons_eq dx w i).symm,
          fun j x ↦ by simp [u.2.2 j.succ x]⟩⟩
      map_add' := fun u₁ u₂ ↦ by ext j x w; simp
      map_smul' := fun r u ↦ by ext j x w; simp }
    (2 * (k + 1 : ℝ))
    (fun u ↦ by
      refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun j ↦ ?_
      let R₀ : SpatialJet Cartesian F j.succ →L[ℝ] SpatialJet Cartesian (Cartesian →L[ℝ] F) j.val :=
        isoCLM (continuousMultilinearCurryRightEquiv' ℝ j.val Cartesian F)
      change ‖cylCompLeftCLM (σ := ν) R₀ (u.1 j.succ)‖ ≤ _
      have h1 := (cylCompLeftCLM (σ := ν) R₀).le_opNorm (u.1 j.succ)
      have hCyl : ‖cylCompLeftCLM (σ := ν) R₀‖ ≤ 2 * ‖R₀‖ := norm_cylCompLeftCLM_le (σ := ν) R₀
      have hIso : ‖R₀‖ ≤ 1 :=
        ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z ↦ by
          rw [one_mul]; exact (continuousMultilinearCurryRightEquiv' ℝ j.val Cartesian F).norm_map z |>.le
      have h2 : ‖u.1 j.succ‖ ≤ ‖u‖ := norm_le_pi_norm u.1 j.succ
      have hk : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
      have hCoef : (2 : ℝ) * 1 ≤ 2 * ((k : ℝ) + 1) := by linarith
      calc
        _ ≤ 2 * 1 * ‖u.1 j.succ‖ := h1.trans (mul_le_mul_of_nonneg_right
          (hCyl.trans (mul_le_mul_of_nonneg_left hIso zero_le_two)) (norm_nonneg _))
        _ ≤ 2 * ((k : ℝ) + 1) * ‖u‖ :=
          mul_le_mul hCoef h2 (norm_nonneg _) (by positivity))

@[simp] theorem tubeDerivCLM_val {L : ℝ} {k : ℕ} {ν : ℝ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] (u : TubeJetTuple L (k + 1) ν F)
    (x : ↥cylinderClosure) (v : Cartesian) :
    tubeVal (tubeDerivCLM L k ν F u) x v = tubeFDerivCLM L k ν F u x v := by
  rw [tubeFDerivCLM_apply]
  let R₀ : NormCLM (SpatialJet Cartesian F 1) (SpatialJet Cartesian (Cartesian →L[ℝ] F) 0) :=
    isoCLM (continuousMultilinearCurryRightEquiv' ℝ 0 Cartesian F)
  change (cylCompLeftCLM R₀
    (u.1 ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ k)⟩) x Fin.elim0) v = _
  rw [cylCompLeftCLM_apply, isoCLM_apply, continuousMultilinearCurryRightEquiv_apply']
  congr 1

private theorem rotateTransverse_norm (θ : ℝ) (y : Transverse) :
    ‖rotateTransverse θ y‖ = ‖y‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.real_norm_sq_eq,
    EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
  change (Real.cos θ * y 0 - Real.sin θ * y 1) ^ 2 +
      (Real.sin θ * y 0 + Real.cos θ * y 1) ^ 2 = y 0 ^ 2 + y 1 ^ 2
  calc
    _ = (y 0 ^ 2 + y 1 ^ 2) * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by ring
    _ = y 0 ^ 2 + y 1 ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]

private theorem mem_cylinderClosure_rotate (x : ↥cylinderClosure) (θ : ℝ) :
    WithLp.toLp 2 ![Real.cos θ * x.1 0 - Real.sin θ * x.1 1,
      Real.sin θ * x.1 0 + Real.cos θ * x.1 1, x.1 2] ∈ cylinderClosure := by
  have hx := x.2
  rw [mem_cylinderClosure_iff] at hx ⊢
  have hRot : (WithLp.toLp 2 ![Real.cos θ * x.1 0 - Real.sin θ * x.1 1,
      Real.sin θ * x.1 0 + Real.cos θ * x.1 1] : Transverse) =
      rotateTransverse θ (WithLp.toLp 2 ![x.1 0, x.1 1]) := by
    ext i; fin_cases i <;> rfl
  have hEq : (WithLp.toLp 2 ![(WithLp.toLp 2 ![Real.cos θ * x.1 0 - Real.sin θ * x.1 1,
      Real.sin θ * x.1 0 + Real.cos θ * x.1 1, x.1 2] : Cartesian) 0,
      (WithLp.toLp 2 ![Real.cos θ * x.1 0 - Real.sin θ * x.1 1,
      Real.sin θ * x.1 0 + Real.cos θ * x.1 1, x.1 2] : Cartesian) 1] : Transverse) =
      rotateTransverse θ (WithLp.toLp 2 ![x.1 0, x.1 1]) := hRot
  rw [hEq, rotateTransverse_norm]
  exact hx

private theorem mem_cylinderClosure_reflect (x : ↥cylinderClosure) :
    WithLp.toLp 2 ![x.1 0, -x.1 1, x.1 2] ∈ cylinderClosure := by
  have hx := x.2
  rw [mem_cylinderClosure_iff] at hx ⊢
  have hN : ‖(WithLp.toLp 2 ![x.1 0, -x.1 1] : Transverse)‖ =
      ‖(WithLp.toLp 2 ![x.1 0, x.1 1] : Transverse)‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    simp [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  simpa [hN] using hx

/-- Closed submodule of `O(2)`-equivariant periodic `C^{k,ν}` vector fields on `cylinderClosure`. -/
def tubeVelSubmodule (L : ℝ) (k : ℕ) (ν : ℝ) :
    Submodule ℝ (TubeJetTuple L k ν Cartesian) where
  carrier := {u | ∀ x : ↥cylinderClosure,
    (∀ θ : ℝ, u.1 0 ⟨WithLp.toLp 2 ![Real.cos θ * x.1 0 - Real.sin θ * x.1 1,
      Real.sin θ * x.1 0 + Real.cos θ * x.1 1, x.1 2], by
        have hx := x.2
        rw [mem_cylinderClosure_iff] at hx ⊢
        have hRot : (WithLp.toLp 2 ![Real.cos θ * x.1 0 - Real.sin θ * x.1 1,
            Real.sin θ * x.1 0 + Real.cos θ * x.1 1] : Transverse) =
            rotateTransverse θ (WithLp.toLp 2 ![x.1 0, x.1 1]) := by
          ext i; fin_cases i <;> rfl
        have hEq : (WithLp.toLp 2 ![(WithLp.toLp 2 ![Real.cos θ * x.1 0 - Real.sin θ * x.1 1,
            Real.sin θ * x.1 0 + Real.cos θ * x.1 1, x.1 2] : Cartesian) 0,
            (WithLp.toLp 2 ![Real.cos θ * x.1 0 - Real.sin θ * x.1 1,
            Real.sin θ * x.1 0 + Real.cos θ * x.1 1, x.1 2] : Cartesian) 1] : Transverse) =
            rotateTransverse θ (WithLp.toLp 2 ![x.1 0, x.1 1]) := hRot
        rw [hEq, rotateTransverse_norm]
        exact hx⟩ Fin.elim0 = rotateCartesian θ (tubeVal u x)) ∧
    tubeVal u ⟨WithLp.toLp 2 ![x.1 0, -x.1 1, x.1 2], by
        have hx := x.2
        rw [mem_cylinderClosure_iff] at hx ⊢
        have hN : ‖(WithLp.toLp 2 ![x.1 0, -x.1 1] : Transverse)‖ =
            ‖(WithLp.toLp 2 ![x.1 0, x.1 1] : Transverse)‖ := by
          apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
          simp [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
        simpa [hN] using hx⟩ =
      WithLp.toLp 2 ![tubeVal u x 0, -tubeVal u x 1, tubeVal u x 2]}
  zero_mem' := fun x ↦ ⟨fun θ ↦ by
    change (0 : Cartesian) = rotateCartesian θ 0
    ext i; fin_cases i <;> simp [rotateCartesian], by
    change (0 : Cartesian) = WithLp.toLp 2 ![0, -(0 : ℝ), 0]
    ext i; fin_cases i <;> simp⟩
  add_mem' := fun {u v} hu hv x ↦ by
    refine ⟨fun θ ↦ ?_, ?_⟩
    · change (u.1 0 _ Fin.elim0) + (v.1 0 _ Fin.elim0) = rotateCartesian θ (tubeVal u x + tubeVal v x)
      rw [(hu x).1 θ, (hv x).1 θ]
      ext i; fin_cases i <;> simp [rotateCartesian] <;> ring
    · have h2 := (hu x).2
      have hv2 := (hv x).2
      change tubeVal u ⟨WithLp.toLp 2 ![x.1 0, -x.1 1, x.1 2], mem_cylinderClosure_reflect x⟩ +
          tubeVal v ⟨WithLp.toLp 2 ![x.1 0, -x.1 1, x.1 2], mem_cylinderClosure_reflect x⟩ =
        WithLp.toLp 2 ![(tubeVal u x + tubeVal v x) 0,
          -((tubeVal u x + tubeVal v x) 1), (tubeVal u x + tubeVal v x) 2]
      rw [h2, hv2]
      apply PiLp.ext; intro i
      fin_cases i
      · simp
      · simp; ring
      · simp
  smul_mem' := fun c {u} hu x ↦ by
    refine ⟨fun θ ↦ ?_, ?_⟩
    · change c • u.1 0 _ Fin.elim0 = rotateCartesian θ (c • tubeVal u x)
      rw [(hu x).1 θ]
      ext i; fin_cases i <;> simp [rotateCartesian] <;> ring
    · have hu2 := (hu x).2
      change c • tubeVal u ⟨WithLp.toLp 2 ![x.1 0, -x.1 1, x.1 2], mem_cylinderClosure_reflect x⟩ =
        WithLp.toLp 2 ![(c • tubeVal u x) 0, -((c • tubeVal u x) 1), (c • tubeVal u x) 2]
      rw [hu2]
      apply PiLp.ext; intro i; fin_cases i <;> simp

theorem isClosed_tubeVelSubmodule (L : ℝ) (k : ℕ) (ν : ℝ) :
    IsClosed (tubeVelSubmodule L k ν : Set (TubeJetTuple L k ν Cartesian)) := by
  let ev (x : ↥cylinderClosure) : TubeJetTuple L k ν Cartesian →L[ℝ] Cartesian :=
    (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 0 ↦ Cartesian) Cartesian Fin.elim0).comp
      (LinearMap.mkContinuous
        ({ toFun := fun (u : TubeJetTuple L k ν Cartesian) ↦ u.1 ⟨0, Nat.zero_lt_succ k⟩ x
           map_add' := fun _ _ ↦ rfl
           map_smul' := fun _ _ ↦ rfl } :
           TubeJetTuple L k ν Cartesian →ₗ[ℝ] SpatialJet Cartesian Cartesian 0)
        1 fun u ↦ by
            rw [one_mul]
            exact ((u.1 ⟨0, Nat.zero_lt_succ k⟩).norm_apply_le x).trans
              (norm_le_pi_norm u.1 ⟨0, Nat.zero_lt_succ k⟩))
  have hEvCont : ∀ x : ↥cylinderClosure, Continuous (ev x) := fun x ↦ (ev x).continuous
  let Rrot (θ : ℝ) : Cartesian →L[ℝ] Cartesian :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi ![Real.cos θ • EuclideanSpace.proj 0 - Real.sin θ • EuclideanSpace.proj 1,
        Real.sin θ • EuclideanSpace.proj 0 + Real.cos θ • EuclideanSpace.proj 1, EuclideanSpace.proj 2])
  have hRrot_eq : ∀ θ y, Rrot θ y = rotateCartesian θ y := fun θ y ↦ by
    ext i; fin_cases i <;> simp [Rrot, rotateCartesian]
  let Rref : Cartesian →L[ℝ] Cartesian :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi ![EuclideanSpace.proj 0, -(EuclideanSpace.proj 1), EuclideanSpace.proj 2])
  have h1 : IsClosed {u : TubeJetTuple L k ν Cartesian | ∀ (x : ↥cylinderClosure) (θ : ℝ),
      ev ⟨_, mem_cylinderClosure_rotate x θ⟩ u = rotateCartesian θ (ev x u)} := by
    have hEq : {u : TubeJetTuple L k ν Cartesian | ∀ (x : ↥cylinderClosure) (θ : ℝ),
        ev ⟨_, mem_cylinderClosure_rotate x θ⟩ u = rotateCartesian θ (ev x u)} =
        ⋂ (x : ↥cylinderClosure) (θ : ℝ),
          {u | ev ⟨_, mem_cylinderClosure_rotate x θ⟩ u = Rrot θ (ev x u)} := by
      ext u; simp [hRrot_eq]
    rw [hEq]
    exact isClosed_iInter fun x ↦ isClosed_iInter fun θ ↦
      isClosed_eq (hEvCont _) ((Rrot θ).continuous.comp (hEvCont x))
  have h2 : IsClosed {u : TubeJetTuple L k ν Cartesian | ∀ (x : ↥cylinderClosure),
      ev ⟨WithLp.toLp 2 ![x.1 0, -x.1 1, x.1 2], mem_cylinderClosure_reflect x⟩ u = Rref (ev x u)} := by
    have hEq : {u : TubeJetTuple L k ν Cartesian | ∀ (x : ↥cylinderClosure),
        ev ⟨WithLp.toLp 2 ![x.1 0, -x.1 1, x.1 2], mem_cylinderClosure_reflect x⟩ u = Rref (ev x u)} =
        ⋂ (x : ↥cylinderClosure),
          {u | ev ⟨WithLp.toLp 2 ![x.1 0, -x.1 1, x.1 2], mem_cylinderClosure_reflect x⟩ u = Rref (ev x u)} := by
      ext u; simp
    rw [hEq]
    exact isClosed_iInter fun x ↦ isClosed_eq (hEvCont _) (Rref.continuous.comp (hEvCont x))
  have hEq : (tubeVelSubmodule L k ν : Set (TubeJetTuple L k ν Cartesian)) =
      {u | ∀ (x : ↥cylinderClosure) (θ : ℝ),
        ev ⟨WithLp.toLp 2 ![Real.cos θ * x.1 0 - Real.sin θ * x.1 1,
          Real.sin θ * x.1 0 + Real.cos θ * x.1 1, x.1 2], mem_cylinderClosure_rotate x θ⟩ u =
          rotateCartesian θ (ev x u)} ∩
      {u | ∀ (x : ↥cylinderClosure),
        ev ⟨WithLp.toLp 2 ![x.1 0, -x.1 1, x.1 2], mem_cylinderClosure_reflect x⟩ u = Rref (ev x u)} := by
    ext u
    simp only [SetLike.mem_coe, tubeVelSubmodule, Submodule.mem_mk, AddSubmonoid.mem_mk,
      AddSubsemigroup.mem_mk, mem_ofPred_eq, mem_inter_iff]
    constructor
    · intro h; refine ⟨fun x θ ↦ (h x).1 θ, fun x ↦ ?_⟩
      have hx2 := (h x).2
      change ev ⟨WithLp.toLp 2 ![x.1 0, -x.1 1, x.1 2], mem_cylinderClosure_reflect x⟩ u = _ at hx2
      rw [hx2]
      ext i; fin_cases i <;> simp [ev, Rref, tubeVal]
    · rintro ⟨ha, hb⟩ x; refine ⟨fun θ ↦ ha x θ, ?_⟩
      have hbx := hb x
      change tubeVal u ⟨WithLp.toLp 2 ![x.1 0, -x.1 1, x.1 2], _⟩ = Rref (ev x u) at hbx
      rw [hbx]
      ext i; fin_cases i <;> simp [ev, Rref, tubeVal]
  rw [hEq]
  exact h1.inter h2

/-- Banach space of `O(2)`-equivariant periodic `C^{k,ν}` velocities on `cylinderClosure`. -/
abbrev TubeVel (L : ℝ) (k : ℕ) (ν : ℝ) := ↥(tubeVelSubmodule L k ν)

instance {L : ℝ} {k : ℕ} {ν : ℝ} : CompleteSpace (TubeVel L k ν) :=
  (isClosed_tubeVelSubmodule L k ν).completeSpace_coe

/-- Closed submodule of `O(2)`-invariant periodic `C^{k,ν}` scalar fields on `cylinderClosure`. -/
def tubePresSubmodule (L : ℝ) (k : ℕ) (ν : ℝ) :
    Submodule ℝ (TubeJetTuple L k ν ℝ) where
  carrier := {q | ∀ x : ↥cylinderClosure,
    (∀ θ : ℝ, q.1 0 ⟨WithLp.toLp 2 ![Real.cos θ * x.1 0 - Real.sin θ * x.1 1,
      Real.sin θ * x.1 0 + Real.cos θ * x.1 1, x.1 2], by
        have hx := x.2
        rw [mem_cylinderClosure_iff] at hx ⊢
        have hRot : (WithLp.toLp 2 ![Real.cos θ * x.1 0 - Real.sin θ * x.1 1,
            Real.sin θ * x.1 0 + Real.cos θ * x.1 1] : Transverse) =
            rotateTransverse θ (WithLp.toLp 2 ![x.1 0, x.1 1]) := by
          ext i; fin_cases i <;> rfl
        have hEq : (WithLp.toLp 2 ![(WithLp.toLp 2 ![Real.cos θ * x.1 0 - Real.sin θ * x.1 1,
            Real.sin θ * x.1 0 + Real.cos θ * x.1 1, x.1 2] : Cartesian) 0,
            (WithLp.toLp 2 ![Real.cos θ * x.1 0 - Real.sin θ * x.1 1,
            Real.sin θ * x.1 0 + Real.cos θ * x.1 1, x.1 2] : Cartesian) 1] : Transverse) =
            rotateTransverse θ (WithLp.toLp 2 ![x.1 0, x.1 1]) := hRot
        rw [hEq, rotateTransverse_norm]; exact hx⟩ Fin.elim0 = tubeVal q x) ∧
    tubeVal q ⟨WithLp.toLp 2 ![x.1 0, -x.1 1, x.1 2], by
        have hx := x.2
        rw [mem_cylinderClosure_iff] at hx ⊢
        have hN : ‖(WithLp.toLp 2 ![x.1 0, -x.1 1] : Transverse)‖ =
            ‖(WithLp.toLp 2 ![x.1 0, x.1 1] : Transverse)‖ := by
          apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
          simp [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
        simpa [hN] using hx⟩ = tubeVal q x}
  zero_mem' := fun _ ↦ ⟨fun _ ↦ rfl, rfl⟩
  add_mem' := fun {p q} hp hq x ↦
    ⟨fun θ ↦ congrArg₂ (· + ·) ((hp x).1 θ) ((hq x).1 θ), congrArg₂ (· + ·) (hp x).2 (hq x).2⟩
  smul_mem' := fun c {p} hp x ↦
    ⟨fun θ ↦ congrArg (c * ·) ((hp x).1 θ), congrArg (c * ·) (hp x).2⟩

theorem isClosed_tubePresSubmodule (L : ℝ) (k : ℕ) (ν : ℝ) :
    IsClosed (tubePresSubmodule L k ν : Set (TubeJetTuple L k ν ℝ)) := by
  let ev (x : ↥cylinderClosure) : TubeJetTuple L k ν ℝ →L[ℝ] ℝ :=
    (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 0 ↦ Cartesian) ℝ Fin.elim0).comp
      (LinearMap.mkContinuous
        ({ toFun := fun (q : TubeJetTuple L k ν ℝ) ↦ q.1 ⟨0, Nat.zero_lt_succ k⟩ x
           map_add' := fun _ _ ↦ rfl
           map_smul' := fun _ _ ↦ rfl } : TubeJetTuple L k ν ℝ →ₗ[ℝ] SpatialJet Cartesian ℝ 0)
        1 fun q ↦ by
            rw [one_mul]
            exact ((q.1 ⟨0, Nat.zero_lt_succ k⟩).norm_apply_le x).trans
              (norm_le_pi_norm q.1 ⟨0, Nat.zero_lt_succ k⟩))
  have h1 : IsClosed {q : TubeJetTuple L k ν ℝ | ∀ (x : ↥cylinderClosure) (θ : ℝ),
      ev ⟨_, mem_cylinderClosure_rotate x θ⟩ q = ev x q} := by
    have hEq : {q : TubeJetTuple L k ν ℝ | ∀ (x : ↥cylinderClosure) (θ : ℝ),
        ev ⟨_, mem_cylinderClosure_rotate x θ⟩ q = ev x q} =
        ⋂ (x : ↥cylinderClosure) (θ : ℝ),
          {q | ev ⟨_, mem_cylinderClosure_rotate x θ⟩ q = ev x q} := by
      ext q; simp
    rw [hEq]
    exact isClosed_iInter fun x ↦ isClosed_iInter fun θ ↦ isClosed_eq (ev _).continuous (ev x).continuous
  have h2 : IsClosed {q : TubeJetTuple L k ν ℝ | ∀ (x : ↥cylinderClosure),
      ev ⟨WithLp.toLp 2 ![x.1 0, -x.1 1, x.1 2], mem_cylinderClosure_reflect x⟩ q = ev x q} := by
    have hEq : {q : TubeJetTuple L k ν ℝ | ∀ (x : ↥cylinderClosure),
        ev ⟨WithLp.toLp 2 ![x.1 0, -x.1 1, x.1 2], mem_cylinderClosure_reflect x⟩ q = ev x q} =
        ⋂ (x : ↥cylinderClosure),
          {q | ev ⟨WithLp.toLp 2 ![x.1 0, -x.1 1, x.1 2], mem_cylinderClosure_reflect x⟩ q = ev x q} := by
      ext q; simp
    rw [hEq]
    exact isClosed_iInter fun x ↦ isClosed_eq (ev _).continuous (ev x).continuous
  have hEq : (tubePresSubmodule L k ν : Set (TubeJetTuple L k ν ℝ)) =
      {q | ∀ (x : ↥cylinderClosure) (θ : ℝ),
        ev ⟨WithLp.toLp 2 ![Real.cos θ * x.1 0 - Real.sin θ * x.1 1,
          Real.sin θ * x.1 0 + Real.cos θ * x.1 1, x.1 2], mem_cylinderClosure_rotate x θ⟩ q = ev x q} ∩
      {q | ∀ (x : ↥cylinderClosure),
        ev ⟨WithLp.toLp 2 ![x.1 0, -x.1 1, x.1 2], mem_cylinderClosure_reflect x⟩ q = ev x q} := by
    ext q
    simp only [SetLike.mem_coe, tubePresSubmodule, Submodule.mem_mk, AddSubmonoid.mem_mk,
      AddSubsemigroup.mem_mk, mem_ofPred_eq, mem_inter_iff]
    constructor
    · intro h; refine ⟨fun x θ ↦ (h x).1 θ, fun x ↦ (h x).2⟩
    · rintro ⟨ha, hb⟩ x; exact ⟨fun θ ↦ ha x θ, hb x⟩
  rw [hEq]
  exact h1.inter h2

/-- Banach space of `O(2)`-invariant periodic `C^{k,ν}` scalar fields on `cylinderClosure`. -/
abbrev TubePres (L : ℝ) (k : ℕ) (ν : ℝ) := ↥(tubePresSubmodule L k ν)

instance {L : ℝ} {k : ℕ} {ν : ℝ} : CompleteSpace (TubePres L k ν) :=
  (isClosed_tubePresSubmodule L k ν).completeSpace_coe

/-- Axial boundary line `(1, 0, z)` on `cylinderClosure`. -/
def cylWallPt (r z : ℝ) : Cartesian := WithLp.toLp 2 ![r, 0, z]

theorem cylWallPt_mem_cylinderTube {r z : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    cylWallPt r z ∈ cylinderTube := by
  change ‖(WithLp.toLp 2 ![r, 0] : Transverse)‖ < 1
  have hN : ‖(WithLp.toLp 2 ![r, 0] : Transverse)‖ = r := by
    rw [← sq_eq_sq₀ (norm_nonneg _) hr0, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    simp
  rw [hN]; exact hr1

theorem cylWallPt_mem_cylinderClosure {r z : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    cylWallPt r z ∈ cylinderClosure := by
  rw [mem_cylinderClosure_iff]
  have hN : ‖(WithLp.toLp 2 ![r, 0] : Transverse)‖ = r := by
    rw [← sq_eq_sq₀ (norm_nonneg _) hr0, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    simp
  have hEq : (WithLp.toLp 2 ![(cylWallPt r z) 0, (cylWallPt r z) 1] : Transverse) =
      WithLp.toLp 2 ![r, 0] := rfl
  rw [hEq, hN]; exact hr1

private theorem continuous_cylWallPt : Continuous (fun p : ℝ × ℝ ↦ cylWallPt p.1 p.2) := by
  refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 ↦ ℝ)).comp (continuous_pi fun i ↦ ?_)
  fin_cases i
  · exact continuous_fst
  · exact continuous_const
  · exact continuous_snd

private theorem cylWallPt_hasDerivAt_axial (r z : ℝ) :
    HasDerivAt (cylWallPt r) (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) z := by
  have hd : HasDerivAt (fun t : ℝ ↦ (![r, 0, t] : Fin 3 → ℝ)) (![0, 0, 1] : Fin 3 → ℝ) z := by
    refine hasDerivAt_pi.mpr fun i ↦ ?_
    fin_cases i <;> [exact hasDerivAt_const z r; exact hasDerivAt_const z 0; exact hasDerivAt_id z]
  have hE : (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).symm (![0, 0, 1] : Fin 3 → ℝ) =
      EuclideanSpace.single (2 : Fin 3) (1 : ℝ) := by
    ext i; fin_cases i <;> simp
  rw [← hE]
  exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt
    z hd

private theorem cylWallTrace_hasDerivAt {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] {u : Cartesian → F} {A : Cartesian → Cartesian →L[ℝ] F}
    (hUCont : ContinuousOn u cylinderClosure) (hACont : ContinuousOn A cylinderClosure)
    (hDiff : ∀ x ∈ cylinderTube, HasFDerivAt u (A x) x) (z : ℝ) :
    HasDerivAt (fun t : ℝ ↦ u (cylWallPt 1 t))
      (A (cylWallPt 1 z) (EuclideanSpace.single (2 : Fin 3) (1 : ℝ))) z := by
  let e₂ : Cartesian := EuclideanSpace.single (2 : Fin 3) (1 : ℝ)
  let g : ℝ → F := fun t ↦ A (cylWallPt 1 t) e₂
  have hgCont : Continuous g := by
    have hMap : Continuous (fun t : ℝ ↦ cylWallPt 1 t) :=
      continuous_cylWallPt.comp (continuous_const.prodMk continuous_id)
    have hAC : Continuous (fun t : ℝ ↦ A (cylWallPt 1 t)) :=
      hACont.comp_continuous hMap fun t ↦ cylWallPt_mem_cylinderClosure zero_le_one le_rfl
    exact (ContinuousLinearMap.apply ℝ F e₂).continuous.comp hAC
  have hFund (z₁ : ℝ) : u (cylWallPt 1 z₁) - u (cylWallPt 1 0) = ∫ t in (0 : ℝ)..z₁, g t := by
    have hSub (r : ℝ) (hr0 : 0 < r) (hr1 : r < 1) :
        u (cylWallPt r z₁) - u (cylWallPt r 0) =
          ∫ t in (0 : ℝ)..z₁, A (cylWallPt r t) e₂ := by
      have hDer : ∀ t ∈ uIcc (0 : ℝ) z₁,
          HasDerivAt (fun s : ℝ ↦ u (cylWallPt r s))
            (A (cylWallPt r t) e₂) t := fun t _ ↦ by
        have hMem := cylWallPt_mem_cylinderTube (z := t) hr0.le hr1
        simpa [Function.comp_def, e₂] using (hDiff _ hMem).comp_hasDerivAt t (cylWallPt_hasDerivAt_axial r t)
      have hInt : IntervalIntegrable (fun t ↦ A (cylWallPt r t) e₂)
          volume 0 z₁ := by
        have hMap : Continuous (fun t : ℝ ↦ cylWallPt r t) :=
          continuous_cylWallPt.comp (continuous_const.prodMk continuous_id)
        have hAC : Continuous (fun t : ℝ ↦ A (cylWallPt r t)) :=
          hACont.comp_continuous hMap fun t ↦ cylWallPt_mem_cylinderClosure hr0.le hr1.le
        exact ((ContinuousLinearMap.apply ℝ F e₂).continuous.comp
          hAC).intervalIntegrable 0 z₁
      exact (intervalIntegral.integral_eq_sub_of_hasDerivAt hDer hInt).symm
    have hK : IsCompact (Icc (0 : ℝ) 1 ×ˢ uIcc (0 : ℝ) z₁) := isCompact_Icc.prod isCompact_uIcc
    have hAC2 : ContinuousOn (fun p : ℝ × ℝ ↦ A (cylWallPt p.1 p.2) e₂)
        (Icc (0 : ℝ) 1 ×ˢ uIcc (0 : ℝ) z₁) := by
      have hC0 : ContinuousOn (fun p : ℝ × ℝ ↦ A (cylWallPt p.1 p.2))
          (Icc (0 : ℝ) 1 ×ˢ uIcc (0 : ℝ) z₁) :=
        hACont.comp continuous_cylWallPt.continuousOn fun p hp ↦
          cylWallPt_mem_cylinderClosure hp.1.1 hp.1.2
      exact (ContinuousLinearMap.apply ℝ F e₂).continuous.comp_continuousOn hC0
    obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn hAC2
    have hLimL : Tendsto (fun r : ℝ ↦ u (cylWallPt r z₁) - u (cylWallPt r 0))
        (𝓝[<] 1) (𝓝 (u (cylWallPt 1 z₁) - u (cylWallPt 1 0))) := by
      have hU_cont (z0 : ℝ) : ContinuousWithinAt (fun r : ℝ ↦ u (cylWallPt r z0)) (Icc 0 1) 1 := by
        have h1 : ContinuousWithinAt u cylinderClosure ((fun r : ℝ ↦ cylWallPt r z0) 1) :=
          hUCont.continuousWithinAt (cylWallPt_mem_cylinderClosure zero_le_one le_rfl)
        have h2 : ContinuousWithinAt (fun r : ℝ ↦ cylWallPt r z0) (Icc 0 1) 1 :=
          (continuous_cylWallPt.comp (continuous_id.prodMk continuous_const)).continuousWithinAt
        exact ContinuousWithinAt.comp h1 h2 fun (r : ℝ) (hr : r ∈ Icc 0 1) ↦
          cylWallPt_mem_cylinderClosure hr.1 hr.2
      have hNhds : Icc (0 : ℝ) 1 ∈ 𝓝[<] (1 : ℝ) :=
        Filter.mem_of_superset (Ioo_mem_nhdsLT zero_lt_one) Ioo_subset_Icc_self
      exact ((hU_cont z₁).mono_left (nhdsWithin_le_iff.mpr hNhds)).sub
        ((hU_cont 0).mono_left (nhdsWithin_le_iff.mpr hNhds))
    have hLimR : Tendsto (fun r : ℝ ↦ ∫ t in (0 : ℝ)..z₁, A (cylWallPt r t) e₂)
        (𝓝[<] 1) (𝓝 (∫ t in (0 : ℝ)..z₁, g t)) := by
      refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
        (F := fun r t ↦ A (cylWallPt r t) e₂)
        (f := g) (a := 0) (b := z₁) (l := 𝓝[<] 1) (bound := fun _ ↦ B) ?_ ?_ ?_ ?_
      · filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
        have hMap : Continuous (fun t : ℝ ↦ cylWallPt r t) :=
          continuous_cylWallPt.comp (continuous_const.prodMk continuous_id)
        have hAC : Continuous (fun t : ℝ ↦ A (cylWallPt r t)) :=
          hACont.comp_continuous hMap fun t ↦ cylWallPt_mem_cylinderClosure hr.1.le hr.2.le
        exact ((ContinuousLinearMap.apply ℝ F e₂).continuous.comp
          hAC).aestronglyMeasurable
      · filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
        refine ae_of_all _ fun t ht ↦ ?_
        have hMem : (r, t) ∈ Icc (0 : ℝ) 1 ×ˢ uIcc (0 : ℝ) z₁ :=
          ⟨⟨hr.1.le, hr.2.le⟩, uIoc_subset_uIcc ht⟩
        exact hB (r, t) hMem
      · exact intervalIntegrable_const
      · refine ae_of_all _ fun t _ ↦ ?_
        have hA_cont : ContinuousWithinAt (fun r : ℝ ↦ A (cylWallPt r t) e₂)
            (Icc 0 1) 1 := by
          have h1 : ContinuousWithinAt A cylinderClosure ((fun r : ℝ ↦ cylWallPt r t) 1) :=
            hACont.continuousWithinAt (cylWallPt_mem_cylinderClosure zero_le_one le_rfl)
          have h2 : ContinuousWithinAt (fun r : ℝ ↦ cylWallPt r t) (Icc 0 1) 1 :=
            (continuous_cylWallPt.comp (continuous_id.prodMk continuous_const)).continuousWithinAt
          exact (ContinuousLinearMap.apply ℝ F e₂).continuous.continuousAt.comp_continuousWithinAt
            (ContinuousWithinAt.comp h1 h2 fun (r : ℝ) (hr : r ∈ Icc 0 1) ↦
              cylWallPt_mem_cylinderClosure hr.1 hr.2)
        have hNhds : Icc (0 : ℝ) 1 ∈ 𝓝[<] (1 : ℝ) :=
          Filter.mem_of_superset (Ioo_mem_nhdsLT zero_lt_one) Ioo_subset_Icc_self
        exact hA_cont.mono_left (nhdsWithin_le_iff.mpr hNhds)
    have hEq_ev : ∀ᶠ r in 𝓝[<] (1 : ℝ),
        u (cylWallPt r z₁) - u (cylWallPt r 0) =
          ∫ t in (0 : ℝ)..z₁, A (cylWallPt r t) e₂ := by
      filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
      exact hSub r hr.1 hr.2
    exact tendsto_nhds_unique (hLimL.congr' hEq_ev) hLimR
  have hDeriv := (intervalIntegral.integral_hasDerivAt_right
    (hgCont.intervalIntegrable 0 z) (hgCont.stronglyMeasurableAtFilter _ _) hgCont.continuousAt).add_const
    (u (cylWallPt 1 0))
  refine hDeriv.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ ?_)
  change u (cylWallPt 1 t) = (∫ s in (0 : ℝ)..t, g s) + u (cylWallPt 1 0)
  rw [← hFund t]
  abel

private def circleValOfTube {L : ℝ} [Fact (0 < L)] {k : ℕ} {ν : ℝ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] (u : TubeJetTuple L k ν F) (q : AddCircle L) : F :=
  Quotient.liftOn q (fun z ↦ (u.1 ⟨0, Nat.zero_lt_succ k⟩).toCartesian (cylWallPt 1 z) Fin.elim0) fun z₁ z₂ h ↦ by
    obtain ⟨n, hn⟩ := QuotientAddGroup.leftRel_apply.mp h
    have hShift : ∀ (m : ℤ) (z : ℝ), (u.1 ⟨0, Nat.zero_lt_succ k⟩).toCartesian (cylWallPt 1 (z + m • L)) =
        (u.1 ⟨0, Nat.zero_lt_succ k⟩).toCartesian (cylWallPt 1 z) := by
      intro m
      induction m using Int.induction_on with
      | zero => intro z; simp
      | succ m ih =>
        intro z
        have hS : cylWallPt 1 (z + ((m : ℤ) + 1) • L) = cylWallPt 1 (z + (m : ℤ) • L) + axialShift L := by
          ext i; fin_cases i <;> simp [cylWallPt, axialShift, zsmul_eq_mul]; ring
        rw [hS]
        have hMem := cylWallPt_mem_cylinderClosure (z := z + (m : ℤ) • L) zero_le_one le_rfl
        have hMem' := (mem_cylinderClosure_add_axialShift_iff L _).mpr hMem
        have hPer := u.2.2 ⟨0, Nat.zero_lt_succ k⟩ ⟨_, hMem⟩
        change u.1 ⟨0, Nat.zero_lt_succ k⟩ ⟨_, hMem'⟩ = u.1 ⟨0, Nat.zero_lt_succ k⟩ ⟨_, hMem⟩ at hPer
        rw [CylinderHolder.toCartesian_apply_mem _ hMem', hPer,
          ← CylinderHolder.toCartesian_apply_mem _ hMem]
        exact ih z
      | pred m ih =>
        intro z
        have hS : cylWallPt 1 (z + (-((m : ℤ) + 1)) • L) + axialShift L =
            cylWallPt 1 (z + (-(m : ℤ)) • L) := by
          ext i; fin_cases i <;> simp [cylWallPt, axialShift, zsmul_eq_mul]; ring
        have hMem := cylWallPt_mem_cylinderClosure (z := z + (-((m : ℤ) + 1)) • L) zero_le_one le_rfl
        have hMem' := (mem_cylinderClosure_add_axialShift_iff L _).mpr hMem
        have hPer := u.2.2 ⟨0, Nat.zero_lt_succ k⟩ ⟨_, hMem⟩
        change u.1 ⟨0, Nat.zero_lt_succ k⟩ ⟨_, hMem'⟩ = u.1 ⟨0, Nat.zero_lt_succ k⟩ ⟨_, hMem⟩ at hPer
        rw [← CylinderHolder.toCartesian_apply_mem _ hMem',
          ← CylinderHolder.toCartesian_apply_mem _ hMem] at hPer
        have hSub : -(m : ℤ) - 1 = -((m : ℤ) + 1) := by ring
        rw [hSub, ← hPer, hS]
        exact ih z
    have hEq : z₂ = z₁ + n • L := by
      have : -z₁ + z₂ = (n : ℝ) * L := by
        simpa [zsmul_eq_mul] using hn.symm
      rw [zsmul_eq_mul]
      linarith
    rw [hEq, hShift n z₁]

private theorem liftCircle_circleValOfTube {L : ℝ} [Fact (0 < L)] {k : ℕ} {ν : ℝ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] (u : TubeJetTuple L k ν F) (z : ℝ) :
    liftCircle L (circleValOfTube u) z =
      (u.1 ⟨0, Nat.zero_lt_succ k⟩).toCartesian (cylWallPt 1 z) Fin.elim0 := rfl

private theorem holderEDist_zero_le_of_real_bounds {L : ℝ} [Fact (0 < L)] {k : ℕ} {α : ℝ}
    (_hα₀ : 0 ≤ α) {f : AddCircle L → ℝ} {M : ℕ → ℝ} {H : ℝ}
    (hM : ∀ j ≤ k, 0 ≤ M j) (hH : 0 ≤ H)
    (hjet : ∀ j ≤ k, ∀ z : ℝ, |circleJet L j f z| ≤ M j)
    (hinc : ∀ z₁ z₂ : ℝ, |circleJet L k f z₁ - circleJet L k f z₂| ≤ H * |z₁ - z₂| ^ α) :
    holderEDist L k α f 0 ≤ ENNReal.ofReal ((∑ j ∈ Finset.range (k + 1), M j) + H) := by
  refine holderEDist_zero_le_of_bounds hM hH hjet fun x y ↦ ?_
  let n : ℤ := round (L⁻¹ * (x - y))
  let y' : ℝ := y + (n : ℝ) * L
  have hDist : dist (x : AddCircle L) (y : AddCircle L) = |x - y'| := by
    rw [dist_eq_norm, ← QuotientAddGroup.mk_sub, AddCircle.norm_eq]
    rw [show x - y - ↑(round (L⁻¹ * (x - y))) * L = x - y' by dsimp only [n, y']; ring]
  have hPer : circleJet L k f y' = circleJet L k f y := by
    have hEq : (fun t : ℝ ↦ liftCircle L f (t + (n : ℝ) * L)) = liftCircle L f := by
      ext t
      change f ((t + (n : ℝ) * L : ℝ) : AddCircle L) = f (t : AddCircle L)
      congr 1
      exact QuotientAddGroup.eq.mpr (AddSubgroup.mem_zmultiples_iff.mpr ⟨-n, by simp⟩)
    change iteratedDeriv k (liftCircle L f) (y + (n : ℝ) * L) = iteratedDeriv k (liftCircle L f) y
    have hC : iteratedDeriv k (fun t : ℝ ↦ liftCircle L f (t + (n : ℝ) * L)) y =
        iteratedDeriv k (liftCircle L f) (y + (n : ℝ) * L) :=
      congrFun (iteratedDeriv_comp_add_const k (liftCircle L f) ((n : ℝ) * L)) y
    rw [← hC, hEq]
  rw [← hPer, hDist]
  exact hinc x y'

private theorem tubeLine_hasDerivAt {L : ℝ} [Fact (0 < L)] {ν : ℝ}
    (u : TubeJetTuple L 1 ν ℝ) (z : ℝ) :
    HasDerivAt (liftCircle L (circleValOfTube u))
      (tubeFDerivCLM L 0 ν ℝ u ⟨cylWallPt 1 z, cylWallPt_mem_cylinderClosure zero_le_one le_rfl⟩
        (EuclideanSpace.single (2 : Fin 3) (1 : ℝ))) z := by
  let e₂ : Cartesian := EuclideanSpace.single (2 : Fin 3) (1 : ℝ)
  have hTrace := cylWallTrace_hasDerivAt
    (u := continuousMultilinearCurryFin0 ℝ Cartesian ℝ ∘ (u.1 ⟨0, Nat.zero_lt_succ 1⟩).toCartesian)
    (A := continuousMultilinearCurryFin1 ℝ Cartesian ℝ ∘ (u.1 ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 0)⟩).toCartesian)
    ((continuousMultilinearCurryFin0 ℝ Cartesian ℝ).continuous.comp_continuousOn
      (u.1 ⟨0, Nat.zero_lt_succ 1⟩).continuousOn_toCartesian)
    ((continuousMultilinearCurryFin1 ℝ Cartesian ℝ).continuous.comp_continuousOn
      (u.1 ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 0)⟩).continuousOn_toCartesian)
    (fun y hy ↦ by
      have hD := u.2.1 ⟨0, Nat.zero_lt_succ 0⟩ y hy
      have hAt := (continuousMultilinearCurryFin0 ℝ Cartesian ℝ).toLinearIsometry.toContinuousLinearMap.hasFDerivAt.comp y hD
      refine hAt.congr_fderiv ?_
      ext v
      simp [continuousMultilinearCurryFin1_apply, continuousMultilinearCurryLeftEquiv_apply])
    z
  have hEq2 : (continuousMultilinearCurryFin1 ℝ Cartesian ℝ
      ((u.1 ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 0)⟩).toCartesian (cylWallPt 1 z))) e₂ =
      tubeFDerivCLM L 0 ν ℝ u ⟨cylWallPt 1 z, cylWallPt_mem_cylinderClosure zero_le_one le_rfl⟩ e₂ := by
    rw [CylinderHolder.toCartesian_apply_mem _ (cylWallPt_mem_cylinderClosure zero_le_one le_rfl),
      tubeFDerivCLM_apply, continuousMultilinearCurryFin1_apply]
    rfl
  exact (hTrace.congr_deriv hEq2).congr_of_eventuallyEq
    (Eventually.of_forall fun t ↦ by
      simp only [Function.comp_apply, liftCircle_circleValOfTube, continuousMultilinearCurryFin0_apply]
      congr 1
      exact Subsingleton.elim _ _)

private theorem tubeLine_holderEDist {L : ℝ} [Fact (0 < L)] {ν : ℝ}
    (hν₀ : 0 ≤ ν) (u : TubeJetTuple L 1 ν ℝ) :
    holderEDist L 1 ν (circleValOfTube u) 0 ≤ ENNReal.ofReal ((∑ _j ∈ Finset.range 2, ‖u‖) + ‖u‖) := by
  let e₂ : Cartesian := EuclideanSpace.single (2 : Fin 3) (1 : ℝ)
  let f : ℝ → ℝ := liftCircle L (circleValOfTube u)
  let f' : ℝ → ℝ := fun z ↦
    tubeFDerivCLM L 0 ν ℝ u ⟨cylWallPt 1 z, cylWallPt_mem_cylinderClosure zero_le_one le_rfl⟩ e₂
  have hf_deriv : ∀ z : ℝ, HasDerivAt f (f' z) z := tubeLine_hasDerivAt u
  refine holderEDist_zero_le_of_real_bounds (L := L) (k := 1) hν₀
    (f := circleValOfTube u) (M := fun _ ↦ ‖u‖) (H := ‖u‖)
    (fun _ _ ↦ norm_nonneg u) (norm_nonneg u)
    (fun j hj z ↦ by
      cases j with
      | zero =>
        change |liftCircle L (circleValOfTube u) z| ≤ ‖u‖
        rw [liftCircle_circleValOfTube,
          CylinderHolder.toCartesian_apply_mem _ (cylWallPt_mem_cylinderClosure zero_le_one le_rfl)]
        have hNorm0 : ‖u.1 ⟨0, Nat.zero_lt_succ 1⟩
              ⟨cylWallPt 1 z, cylWallPt_mem_cylinderClosure zero_le_one le_rfl⟩ Fin.elim0‖ ≤
            ‖u.1 ⟨0, Nat.zero_lt_succ 1⟩
              ⟨cylWallPt 1 z, cylWallPt_mem_cylinderClosure zero_le_one le_rfl⟩‖ := by
          have hLe := (u.1 ⟨0, Nat.zero_lt_succ 1⟩
            ⟨cylWallPt 1 z, cylWallPt_mem_cylinderClosure zero_le_one le_rfl⟩).le_opNorm Fin.elim0
          rw [Fin.prod_univ_zero, mul_one] at hLe
          exact hLe
        exact hNorm0.trans (((u.1 ⟨0, Nat.zero_lt_succ 1⟩).norm_apply_le _).trans
          (norm_le_pi_norm u.1 ⟨0, Nat.zero_lt_succ 1⟩))
      | succ j =>
        have hj0 : j = 0 := by omega
        subst hj0
        rw [circleJet, iteratedDeriv_one]
        change |deriv f z| ≤ ‖u‖
        rw [(hf_deriv z).deriv, ← Real.norm_eq_abs]
        let xz : ↥cylinderClosure := ⟨cylWallPt 1 z, cylWallPt_mem_cylinderClosure zero_le_one le_rfl⟩
        have hOp := (tubeFDerivCLM L 0 ν ℝ u xz).le_opNorm e₂
        have hSing : ‖e₂‖ = 1 := by simp [e₂]
        rw [hSing, mul_one] at hOp
        have hN : ‖tubeFDerivCLM L 0 ν ℝ u xz‖ =
            ‖u.1 ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 0)⟩ xz‖ := by
          change ‖isoCLM (continuousMultilinearCurryFin1 ℝ Cartesian ℝ)
            (u.1 ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 0)⟩ xz)‖ = _
          rw [isoCLM_apply, (continuousMultilinearCurryFin1 ℝ Cartesian ℝ).norm_map]
        exact (hOp.trans_eq hN).trans
          (((u.1 ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 0)⟩).norm_apply_le xz).trans
            (norm_le_pi_norm u.1 ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 0)⟩)))
    (fun z₁ z₂ ↦ by
      rw [circleJet, iteratedDeriv_one]
      change |deriv f z₁ - deriv f z₂| ≤ ‖u‖ * |z₁ - z₂| ^ ν
      rw [(hf_deriv z₁).deriv, (hf_deriv z₂).deriv, ← Real.norm_eq_abs]
      let x₁ : ↥cylinderClosure := ⟨cylWallPt 1 z₁, cylWallPt_mem_cylinderClosure zero_le_one le_rfl⟩
      let x₂ : ↥cylinderClosure := ⟨cylWallPt 1 z₂, cylWallPt_mem_cylinderClosure zero_le_one le_rfl⟩
      have hDiffVal : f' z₁ - f' z₂ =
          (tubeFDerivCLM L 0 ν ℝ u x₁ - tubeFDerivCLM L 0 ν ℝ u x₂) e₂ := rfl
      change ‖f' z₁ - f' z₂‖ ≤ ‖u‖ * |z₁ - z₂| ^ ν
      rw [hDiffVal]
      have h1 := (tubeFDerivCLM L 0 ν ℝ u x₁ - tubeFDerivCLM L 0 ν ℝ u x₂).le_opNorm e₂
      have hSing : ‖e₂‖ = 1 := by simp [e₂]
      rw [hSing, mul_one] at h1
      have h2 : ‖tubeFDerivCLM L 0 ν ℝ u x₁ - tubeFDerivCLM L 0 ν ℝ u x₂‖ =
          ‖u.1 ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 0)⟩ x₁ -
           u.1 ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 0)⟩ x₂‖ := by
        change ‖isoCLM (continuousMultilinearCurryFin1 ℝ Cartesian ℝ)
            (u.1 ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 0)⟩ x₁) -
          isoCLM (continuousMultilinearCurryFin1 ℝ Cartesian ℝ)
            (u.1 ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 0)⟩ x₂)‖ = _
        rw [isoCLM_apply, isoCLM_apply, ← map_sub, (continuousMultilinearCurryFin1 ℝ Cartesian ℝ).norm_map]
      have hDist : dist x₁.1 x₂.1 = |z₁ - z₂| := by
        change dist (cylWallPt 1 z₁) (cylWallPt 1 z₂) = |z₁ - z₂|
        rw [dist_eq_norm, ← sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _),
          EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
        simp [cylWallPt, sq_abs]
      have hSub := (u.1 ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 0)⟩).norm_sub_le_holder x₁ x₂
      rw [hDist] at hSub
      have hPi : ‖u.1 ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 0)⟩‖ ≤ ‖u‖ :=
        norm_le_pi_norm u.1 ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 0)⟩
      exact (h1.trans_eq h2).trans (hSub.trans
        (mul_le_mul_of_nonneg_right hPi (Real.rpow_nonneg (abs_nonneg _) _))))

/-- Boundary trace along `z ↦ (1, 0, z)` for `TubeJetTuple L 1 ν ℝ →L[ℝ] HolderProfile L 1 ν`. -/
def tubeLineProfile1CLM (L : ℝ) [Fact (0 < L)] {ν : ℝ} (hν₀ : 0 ≤ ν) (_hν₁ : ν ≤ 1) :
    TubeJetTuple L 1 ν ℝ →L[ℝ] HolderProfile L 1 ν :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ by
        let e₂ : Cartesian := EuclideanSpace.single (2 : Fin 3) (1 : ℝ)
        let f : ℝ → ℝ := liftCircle L (circleValOfTube u)
        let f' : ℝ → ℝ := fun z ↦ tubeFDerivCLM L 0 ν ℝ u ⟨cylWallPt 1 z, cylWallPt_mem_cylinderClosure zero_le_one le_rfl⟩
          e₂
        have hf_deriv : ∀ z : ℝ, HasDerivAt f (f' z) z := tubeLine_hasDerivAt u
        have hCont_f' : Continuous f' := by
          have hMap : Continuous (fun z : ℝ ↦
              (⟨cylWallPt 1 z, cylWallPt_mem_cylinderClosure zero_le_one le_rfl⟩ : ↥cylinderClosure)) :=
            Continuous.subtype_mk (continuous_cylWallPt.comp (continuous_const.prodMk continuous_id)) _
          exact (ContinuousLinearMap.apply ℝ ℝ e₂).continuous.comp
            ((tubeFDerivCLM L 0 ν ℝ u).continuous_toFun.comp hMap)
        have hCD : ContDiff ℝ 1 f := by
          rw [show (1 : ℕ∞ω) = ((0 : ℕ) + 1 : ℕ∞ω) by norm_num, contDiff_succ_iff_deriv]
          refine ⟨fun z ↦ (hf_deriv z).differentiableAt, fun h ↦ absurd h (by simp), ?_⟩
          rw [show deriv f = f' from funext fun z ↦ (hf_deriv z).deriv]
          exact contDiff_zero.mpr hCont_f'
        exact ⟨circleValOfTube u, hCD, ne_top_of_le_ne_top ENNReal.ofReal_ne_top (tubeLine_holderEDist hν₀ u)⟩
      map_add' := fun u₁ u₂ ↦ by
        apply Subtype.ext; funext q
        refine Quotient.inductionOn q fun z ↦ ?_
        change liftCircle L (circleValOfTube (u₁ + u₂)) z =
          liftCircle L (circleValOfTube u₁) z + liftCircle L (circleValOfTube u₂) z
        rw [liftCircle_circleValOfTube, liftCircle_circleValOfTube, liftCircle_circleValOfTube,
          CylinderHolder.toCartesian_apply_mem _ (cylWallPt_mem_cylinderClosure zero_le_one le_rfl),
          CylinderHolder.toCartesian_apply_mem _ (cylWallPt_mem_cylinderClosure zero_le_one le_rfl),
          CylinderHolder.toCartesian_apply_mem _ (cylWallPt_mem_cylinderClosure zero_le_one le_rfl)]
        rfl
      map_smul' := fun r u ↦ by
        apply Subtype.ext; funext q
        refine Quotient.inductionOn q fun z ↦ ?_
        change liftCircle L (circleValOfTube (r • u)) z =
          r * liftCircle L (circleValOfTube u) z
        rw [liftCircle_circleValOfTube, liftCircle_circleValOfTube,
          CylinderHolder.toCartesian_apply_mem _ (cylWallPt_mem_cylinderClosure zero_le_one le_rfl),
          CylinderHolder.toCartesian_apply_mem _ (cylWallPt_mem_cylinderClosure zero_le_one le_rfl)]
        rfl }
    3
    (fun u ↦ by
      have hEd := tubeLine_holderEDist hν₀ u
      change (holderEDist L 1 ν (circleValOfTube u) 0).toReal ≤ 3 * ‖u‖
      have hTo := ENNReal.toReal_mono ENNReal.ofReal_ne_top hEd
      refine hTo.trans ?_
      rw [ENNReal.toReal_ofReal (by positivity)]
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
      have hU0 : 0 ≤ ‖u‖ := norm_nonneg _
      have hAlg : ‖u‖ + ‖u‖ + ‖u‖ = 3 * ‖u‖ := by ring
      linarith)

@[simp] theorem tubeLineProfile1CLM_apply {L : ℝ} [Fact (0 < L)] {ν : ℝ}
    (hν₀ : 0 ≤ ν) (hν₁ : ν ≤ 1) (u : TubeJetTuple L 1 ν ℝ) (z : ℝ) :
    liftCircle L (tubeLineProfile1CLM L hν₀ hν₁ u) z =
      tubeVal u ⟨cylWallPt 1 z, cylWallPt_mem_cylinderClosure zero_le_one le_rfl⟩ := by
  change liftCircle L (circleValOfTube u) z = _
  rw [liftCircle_circleValOfTube, CylinderHolder.toCartesian_apply_mem _ (cylWallPt_mem_cylinderClosure zero_le_one le_rfl)]
  rfl

private theorem hasDerivAt_tubeLineProfile1CLM {L : ℝ} [Fact (0 < L)] {ν : ℝ}
    (hν₀ : 0 ≤ ν) (hν₁ : ν ≤ 1) (u : TubeJetTuple L 1 ν ℝ) (z : ℝ) :
    HasDerivAt (liftCircle L (tubeLineProfile1CLM L hν₀ hν₁ u))
      (tubeFDerivCLM L 0 ν ℝ u ⟨cylWallPt 1 z, cylWallPt_mem_cylinderClosure zero_le_one le_rfl⟩
        (EuclideanSpace.single (2 : Fin 3) (1 : ℝ))) z :=
  (tubeLine_hasDerivAt u z).congr_of_eventuallyEq
    (Eventually.of_forall fun _ ↦ rfl)

/-- Componentwise boundary trace along `z ↦ (1, 0, z)` for `TubeJetTuple L 1 ν F`. -/
def tubeLineComponent1CLM (L : ℝ) [Fact (0 < L)] {ν : ℝ} (hν₀ : 0 ≤ ν) (hν₁ : ν ≤ 1)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (φ : F →L[ℝ] ℝ) :
    TubeJetTuple L 1 ν F →L[ℝ] HolderProfile L 1 ν :=
  let Cφ (j : ℕ) : SpatialJet Cartesian F j →L[ℝ] SpatialJet Cartesian ℝ j :=
    LinearMap.mkContinuous
      { toFun := fun m ↦ φ.compContinuousMultilinearMap m
        map_add' := fun _ _ ↦ by ext v; exact map_add φ _ _
        map_smul' := fun _ _ ↦ by ext v; exact map_smul φ _ _ }
      ‖φ‖ fun m ↦ by
        refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun v ↦ ?_
        exact (φ.le_opNorm (m v)).trans ((mul_le_mul_of_nonneg_left (m.le_opNorm v) (norm_nonneg φ)).trans_eq (mul_assoc _ _ _).symm)
  let mapT : TubeJetTuple L 1 ν F →L[ℝ] TubeJetTuple L 1 ν ℝ :=
    LinearMap.mkContinuous
      { toFun := fun u ↦
          ⟨fun j ↦ cylCompLeftCLM (Cφ j.val) (u.1 j),
            ⟨fun j x hx ↦ by
              have hD := u.2.1 j x hx
              have hEqFn : (cylCompLeftCLM (Cφ j.castSucc.val) (u.1 j.castSucc)).toCartesian =
                  Cφ j.val ∘ (u.1 j.castSucc).toCartesian := by
                ext y; by_cases hy : y ∈ cylinderClosure <;>
                  simp [CylinderHolder.toCartesian, hy, Cφ]
              rw [hEqFn]
              refine ((Cφ j.val).hasFDerivAt.comp x hD).congr_fderiv ?_
              ext dx w
              simp [Cφ, CylinderHolder.toCartesian_apply_mem _ (subset_cylinderClosure_of_mem_tube hx)],
            fun j x ↦ by simp [u.2.2 j x]⟩⟩
        map_add' := fun _ _ ↦ by ext j x w; simp
        map_smul' := fun _ _ ↦ by ext j x w; simp }
      (2 * ‖φ‖ + 1)
      (fun u ↦ by
        refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun j ↦ ?_
        change ‖cylCompLeftCLM (Cφ j.val) (u.1 j)‖ ≤ _
        have h1 := (cylCompLeftCLM (σ := ν) (Cφ j.val)).le_opNorm (u.1 j)
        have hCyl : ‖cylCompLeftCLM (σ := ν) (Cφ j.val)‖ ≤ 2 * ‖Cφ j.val‖ :=
          norm_cylCompLeftCLM_le (σ := ν) (Cφ j.val)
        have hOp : ‖Cφ j.val‖ ≤ ‖φ‖ :=
          ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg φ) fun m ↦
            ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun v ↦
              (φ.le_opNorm (m v)).trans
                ((mul_le_mul_of_nonneg_left (m.le_opNorm v) (norm_nonneg φ)).trans_eq (mul_assoc _ _ _).symm)
        have h2 : ‖u.1 j‖ ≤ ‖u‖ := norm_le_pi_norm u.1 j
        calc
          _ ≤ 2 * ‖φ‖ * ‖u.1 j‖ := h1.trans (mul_le_mul_of_nonneg_right
            (hCyl.trans (mul_le_mul_of_nonneg_left hOp zero_le_two)) (norm_nonneg _))
          _ ≤ (2 * ‖φ‖ + 1) * ‖u‖ := by
            have hn : 0 ≤ ‖u‖ := norm_nonneg _
            nlinarith [norm_nonneg (u.1 j), norm_nonneg φ])
  (tubeLineProfile1CLM L hν₀ hν₁).comp mapT

@[simp] theorem tubeLineComponent1CLM_apply {L : ℝ} [Fact (0 < L)] {ν : ℝ}
    (hν₀ : 0 ≤ ν) (hν₁ : ν ≤ 1) {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (φ : F →L[ℝ] ℝ) (u : TubeJetTuple L 1 ν F) (z : ℝ) :
    liftCircle L (tubeLineComponent1CLM L hν₀ hν₁ φ u) z =
      φ (tubeVal u ⟨cylWallPt 1 z, cylWallPt_mem_cylinderClosure zero_le_one le_rfl⟩) := by
  dsimp only [tubeLineComponent1CLM, ContinuousLinearMap.comp_apply]
  rw [tubeLineProfile1CLM_apply]
  rfl

private def tubeDrop21CLM (L : ℝ) (ν : ℝ) :
    TubeJetTuple L 2 ν ℝ →L[ℝ] TubeJetTuple L 1 ν ℝ :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ ⟨fun j ↦ u.1 j.castSucc,
        ⟨fun j x hx ↦ u.2.1 j.castSucc x hx, fun j x ↦ u.2.2 j.castSucc x⟩⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    1
    (fun u ↦ by
      rw [one_mul]
      exact (pi_norm_le_iff_of_nonneg (norm_nonneg u)).mpr fun j ↦ norm_le_pi_norm u.1 j.castSucc)

private theorem norm_tubeDrop21CLM_le (L ν : ℝ) : ‖tubeDrop21CLM L ν‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u ↦ by
    rw [one_mul]
    exact (pi_norm_le_iff_of_nonneg (norm_nonneg u)).mpr fun j ↦ norm_le_pi_norm u.1 j.castSucc

/-- Axial boundary trace `z ↦ u(1, 0, z)` for `TubeJetTuple L 2 ν ℝ →L[ℝ] HolderProfile L 2 ν`. -/
def tubeLineProfile2CLM (L : ℝ) [Fact (0 < L)] {ν : ℝ} (hν₀ : 0 ≤ ν) (hν₁ : ν ≤ 1) :
    TubeJetTuple L 2 ν ℝ →L[ℝ] HolderProfile L 2 ν :=
  let derivAxis : TubeJetTuple L 2 ν ℝ →L[ℝ] HolderProfile L 1 ν :=
    (tubeLineComponent1CLM L hν₀ hν₁
      (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)))).comp
      (tubeDerivCLM L 1 ν ℝ)
  let mkLineDeriv : ∀ u : TubeJetTuple L 2 ν ℝ, ∀ z : ℝ,
      HasDerivAt (liftCircle L (tubeLineProfile1CLM L hν₀ hν₁ (tubeDrop21CLM L ν u)))
        (liftCircle L (derivAxis u) z) z := fun u z ↦ by
    have hD := hasDerivAt_tubeLineProfile1CLM hν₀ hν₁ (tubeDrop21CLM L ν u) z
    refine hD.congr_deriv ?_
    simp only [derivAxis, ContinuousLinearMap.comp_apply, tubeLineComponent1CLM_apply,
      ContinuousLinearMap.apply_apply, tubeDerivCLM_val]
    rfl
  LinearMap.mkContinuous
    { toFun := fun u ↦ by
        let p₀ := tubeLineProfile1CLM L hν₀ hν₁ (tubeDrop21CLM L ν u)
        let p₁ := derivAxis u
        have hp₀_deriv := mkLineDeriv u
        have hDerivEq : deriv (liftCircle L p₀) = liftCircle L p₁ := funext fun z ↦ (hp₀_deriv z).deriv
        have hCD2 : ContDiff ℝ 2 (liftCircle L p₀) := by
          rw [show (2 : ℕ∞ω) = ((1 : ℕ) + 1 : ℕ∞ω) by norm_num, contDiff_succ_iff_deriv]
          refine ⟨fun z ↦ (hp₀_deriv z).differentiableAt, fun h ↦ absurd h (by simp), ?_⟩
          rw [hDerivEq]
          exact p₁.property.1
        have hM₀ : ∀ z : ℝ, |liftCircle L p₀ z| ≤ ‖p₀‖ := fun z ↦ abs_circleJet_le_norm p₀ (Nat.zero_le 1) z
        have hM₁ : ∀ z : ℝ, |deriv (liftCircle L p₀) z| ≤ ‖p₁‖ := fun z ↦ by
          rw [hDerivEq]; exact abs_circleJet_le_norm p₁ (Nat.zero_le 1) z
        have hM₂ : ∀ z : ℝ, |iteratedDeriv 2 (liftCircle L p₀) z| ≤ ‖p₁‖ := fun z ↦ by
          rw [iteratedDeriv_succ', iteratedDeriv_one, hDerivEq]
          simpa [circleJet, iteratedDeriv_one] using abs_circleJet_le_norm p₁ le_rfl z
        have hInc : ∀ z₁ z₂ : ℝ, |iteratedDeriv 2 (liftCircle L p₀) z₁ -
            iteratedDeriv 2 (liftCircle L p₀) z₂| ≤ ‖p₁‖ * |z₁ - z₂| ^ ν := fun z₁ z₂ ↦ by
          rw [iteratedDeriv_succ', iteratedDeriv_one, hDerivEq]
          have hSub := abs_circleJet_sub_le_norm p₁ z₁ z₂
          simp only [circleJet, iteratedDeriv_one] at hSub
          have hDist : dist (z₁ : AddCircle L) (z₂ : AddCircle L) ≤ |z₁ - z₂| := by
            rw [dist_eq_norm, ← QuotientAddGroup.mk_sub]
            exact (QuotientAddGroup.norm_mk_le_norm (S := AddSubgroup.zmultiples L)
              (m := z₁ - z₂)).trans_eq (Real.norm_eq_abs _)
          exact hSub.trans (mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow dist_nonneg hDist hν₀) (norm_nonneg p₁))
        refine ⟨p₀.val, hCD2, ne_top_of_le_ne_top ENNReal.ofReal_ne_top
          (holderEDist_zero_le_of_real_bounds (L := L) (k := 2) hν₀
            (f := p₀.val) (M := fun j ↦ if j = 0 then ‖p₀‖ else ‖p₁‖) (H := ‖p₁‖)
            (fun j _ ↦ by split_ifs <;> positivity) (norm_nonneg p₁)
            (fun j hj z ↦ by
              cases j with
              | zero => simpa [circleJet, iteratedDeriv_zero] using hM₀ z
              | succ j =>
                cases j with
                | zero => simpa [circleJet, iteratedDeriv_one] using hM₁ z
                | succ j =>
                  have hj0 : j = 0 := by omega
                  subst hj0; simpa [circleJet] using hM₂ z)
            (fun z₁ z₂ ↦ by simpa [circleJet] using hInc z₁ z₂))⟩
      map_add' := fun u₁ u₂ ↦ by
        apply Subtype.ext; funext q
        refine Quotient.inductionOn q fun z ↦ ?_
        change liftCircle L (tubeLineProfile1CLM L hν₀ hν₁ (tubeDrop21CLM L ν (u₁ + u₂))) z =
          liftCircle L (tubeLineProfile1CLM L hν₀ hν₁ (tubeDrop21CLM L ν u₁)) z +
          liftCircle L (tubeLineProfile1CLM L hν₀ hν₁ (tubeDrop21CLM L ν u₂)) z
        rw [map_add, map_add]; rfl
      map_smul' := fun r u ↦ by
        apply Subtype.ext; funext q
        refine Quotient.inductionOn q fun z ↦ ?_
        change liftCircle L (tubeLineProfile1CLM L hν₀ hν₁ (tubeDrop21CLM L ν (r • u))) z =
          r * liftCircle L (tubeLineProfile1CLM L hν₀ hν₁ (tubeDrop21CLM L ν u)) z
        rw [map_smul, map_smul]; rfl }
    (‖tubeLineProfile1CLM L hν₀ hν₁‖ + 3 * ‖derivAxis‖)
    (fun u ↦ by
      let p₀ := tubeLineProfile1CLM L hν₀ hν₁ (tubeDrop21CLM L ν u)
      let p₁ := derivAxis u
      have hp₀_deriv := mkLineDeriv u
      have hDerivEq : deriv (liftCircle L p₀) = liftCircle L p₁ := funext fun z ↦ (hp₀_deriv z).deriv
      have hEd := holderEDist_zero_le_of_real_bounds (L := L) (k := 2) hν₀
        (f := p₀.val) (M := fun j ↦ if j = 0 then ‖p₀‖ else ‖p₁‖) (H := ‖p₁‖)
        (fun j _ ↦ by split_ifs <;> positivity) (norm_nonneg p₁)
        (fun j hj z ↦ by
          cases j with
          | zero => simpa [circleJet, iteratedDeriv_zero] using abs_circleJet_le_norm p₀ (Nat.zero_le 1) z
          | succ j =>
            cases j with
            | zero =>
              rw [circleJet, iteratedDeriv_one, hDerivEq]
              exact abs_circleJet_le_norm p₁ (Nat.zero_le 1) z
            | succ j =>
              have hj0 : j = 0 := by omega
              subst hj0
              rw [circleJet, iteratedDeriv_succ', iteratedDeriv_one, hDerivEq]
              simpa [circleJet, iteratedDeriv_one] using abs_circleJet_le_norm p₁ le_rfl z)
        (fun z₁ z₂ ↦ by
          rw [circleJet, iteratedDeriv_succ', iteratedDeriv_one, hDerivEq]
          have hSub := abs_circleJet_sub_le_norm p₁ z₁ z₂
          simp only [circleJet, iteratedDeriv_one] at hSub
          have hDist : dist (z₁ : AddCircle L) (z₂ : AddCircle L) ≤ |z₁ - z₂| := by
            rw [dist_eq_norm, ← QuotientAddGroup.mk_sub]
            exact (QuotientAddGroup.norm_mk_le_norm (S := AddSubgroup.zmultiples L)
              (m := z₁ - z₂)).trans_eq (Real.norm_eq_abs _)
          exact hSub.trans (mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow dist_nonneg hDist hν₀) (norm_nonneg p₁)))
      have hTo := ENNReal.toReal_mono ENNReal.ofReal_ne_top hEd
      change (holderEDist L 2 ν p₀.val 0).toReal ≤ _
      refine hTo.trans ?_
      rw [ENNReal.toReal_ofReal (by positivity)]
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
        ↓reduceIte, Nat.reduceEqDiff]
      have hp₀_bd : ‖p₀‖ ≤ ‖tubeLineProfile1CLM L hν₀ hν₁‖ * ‖u‖ :=
        ((tubeLineProfile1CLM L hν₀ hν₁).le_opNorm (tubeDrop21CLM L ν u)).trans
          (mul_le_mul_of_nonneg_left (((tubeDrop21CLM L ν).le_opNorm u).trans (by
            have hdn := norm_tubeDrop21CLM_le L ν
            nlinarith [norm_nonneg u])) (norm_nonneg _))
      have hp₁_bd : ‖p₁‖ ≤ ‖derivAxis‖ * ‖u‖ := derivAxis.le_opNorm u
      calc
        ‖p₀‖ + ‖p₁‖ + ‖p₁‖ + ‖p₁‖ = ‖p₀‖ + 3 * ‖p₁‖ := by ring
        _ ≤ ‖tubeLineProfile1CLM L hν₀ hν₁‖ * ‖u‖ + 3 * (‖derivAxis‖ * ‖u‖) :=
              add_le_add hp₀_bd (mul_le_mul_of_nonneg_left hp₁_bd (by norm_num))
        _ = (‖tubeLineProfile1CLM L hν₀ hν₁‖ + 3 * ‖derivAxis‖) * ‖u‖ := by ring)

@[simp] theorem tubeLineProfile2CLM_apply {L : ℝ} [Fact (0 < L)] {ν : ℝ}
    (hν₀ : 0 ≤ ν) (hν₁ : ν ≤ 1) (u : TubeJetTuple L 2 ν ℝ) (z : ℝ) :
    liftCircle L (tubeLineProfile2CLM L hν₀ hν₁ u) z =
      tubeVal u ⟨cylWallPt 1 z, cylWallPt_mem_cylinderClosure zero_le_one le_rfl⟩ := by
  change liftCircle L (tubeLineProfile1CLM L hν₀ hν₁ (tubeDrop21CLM L ν u)) z = _
  rw [tubeLineProfile1CLM_apply]
  rfl

end TubeSpaces

/-! ### 4. `O(2)`-equivariant wall fields as `HolderProfile L 1 ν × HolderProfile L 1 ν` -/

section WallSpace

abbrev WallProfile (L : ℝ) (ν : ℝ) := HolderProfile L 1 ν × HolderProfile L 1 ν

def wallFieldOfProfile (L : ℝ) {ν : ℝ} (w : WallProfile L ν) (q : PeriodicSpace L) : Cartesian :=
  let r : ℝ := ‖q.1‖
  if r = 0 then WithLp.toLp 2 ![0, 0, w.2 q.2]
  else WithLp.toLp 2 ![w.1 q.2 * (q.1 0 / r), w.1 q.2 * (q.1 1 / r), w.2 q.2]

theorem wallFieldOfProfile_wallPullback (L : ℝ) (h : AddCircle L → ℝ) (hp : ∀ z, 0 < h z)
    {ν : ℝ} (w : WallProfile L ν) (θ z : ℝ) :
    wallPullback L h (wallFieldOfProfile L w) (θ, z) =
      WithLp.toLp 2 ![liftCircle L w.1 z * Real.cos θ,
        liftCircle L w.1 z * Real.sin θ, liftCircle L w.2 z] := by
  have hh_pos : 0 < liftCircle L h z := hp z
  have hNorm : ‖(WithLp.toLp 2 ![liftCircle L h z * Real.cos θ,
      liftCircle L h z * Real.sin θ] : Transverse)‖ = liftCircle L h z := by
    rw [← sq_eq_sq₀ (norm_nonneg _) hh_pos.le, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    calc
      (liftCircle L h z * Real.cos θ) ^ 2 + (liftCircle L h z * Real.sin θ) ^ 2
          = liftCircle L h z ^ 2 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by ring
      _ = liftCircle L h z ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
  change wallFieldOfProfile L w (WithLp.toLp 2 ![liftCircle L h z * Real.cos θ,
      liftCircle L h z * Real.sin θ], (z : AddCircle L)) = _
  unfold wallFieldOfProfile
  simp only [hNorm, hh_pos.ne', ↓reduceIte]
  ext i; fin_cases i
  · change liftCircle L w.1 z * (liftCircle L h z * Real.cos θ / liftCircle L h z) =
      liftCircle L w.1 z * Real.cos θ
    rw [mul_div_cancel_left₀ _ hh_pos.ne']
  · change liftCircle L w.1 z * (liftCircle L h z * Real.sin θ / liftCircle L h z) =
      liftCircle L w.1 z * Real.sin θ
    rw [mul_div_cancel_left₀ _ hh_pos.ne']
  · rfl

theorem velocityO2EquivariantOn_wallFieldOfProfile (L : ℝ) (h : AddCircle L → ℝ) {ν : ℝ}
    (w : WallProfile L ν) : VelocityO2EquivariantOn (surface h) (wallFieldOfProfile L w) := by
  intro q _
  let r : ℝ := ‖q.1‖
  refine ⟨fun θ ↦ ?_, ?_⟩
  · have hrRot : ‖rotateTransverse θ q.1‖ = r := rotateTransverse_norm θ q.1
    by_cases hr0 : r = 0
    · have hq0 : q.1 = 0 := norm_eq_zero.mp hr0
      have hRot0 : rotateTransverse θ q.1 = 0 := norm_eq_zero.mp (hrRot.trans hr0)
      change (if ‖rotateTransverse θ q.1‖ = 0 then WithLp.toLp 2 ![0, 0, w.2 q.2] else _) =
        rotateCartesian θ (if ‖q.1‖ = 0 then WithLp.toLp 2 ![0, 0, w.2 q.2] else _)
      rw [hRot0, hq0]
      simp only [norm_zero, ↓reduceIte]
      ext i; fin_cases i <;> simp [rotateCartesian]
    · have hRot_ne : ‖rotateTransverse θ q.1‖ ≠ 0 := by rw [hrRot]; exact hr0
      change (if ‖rotateTransverse θ q.1‖ = 0 then _ else
          WithLp.toLp 2 ![w.1 q.2 * ((rotateTransverse θ q.1) 0 / ‖rotateTransverse θ q.1‖),
            w.1 q.2 * ((rotateTransverse θ q.1) 1 / ‖rotateTransverse θ q.1‖), w.2 q.2]) =
        rotateCartesian θ (if ‖q.1‖ = 0 then _ else
          WithLp.toLp 2 ![w.1 q.2 * (q.1 0 / ‖q.1‖), w.1 q.2 * (q.1 1 / ‖q.1‖), w.2 q.2])
      dsimp only [r] at hr0 hrRot
      rw [hrRot]
      split_ifs
      ext i; fin_cases i
      · change w.1 q.2 * ((Real.cos θ * q.1 0 - Real.sin θ * q.1 1) / ‖q.1‖) =
          Real.cos θ * (w.1 q.2 * (q.1 0 / ‖q.1‖)) - Real.sin θ * (w.1 q.2 * (q.1 1 / ‖q.1‖))
        ring
      · change w.1 q.2 * ((Real.sin θ * q.1 0 + Real.cos θ * q.1 1) / ‖q.1‖) =
          Real.sin θ * (w.1 q.2 * (q.1 0 / ‖q.1‖)) + Real.cos θ * (w.1 q.2 * (q.1 1 / ‖q.1‖))
        ring
      · rfl
  · have hrRef : ‖(WithLp.toLp 2 ![q.1 0, -q.1 1] : Transverse)‖ = r := by
      apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      simp only [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
      simp
    by_cases hr0 : r = 0
    · have hq0 : q.1 = 0 := norm_eq_zero.mp hr0
      have hRef0 : (WithLp.toLp 2 ![q.1 0, -q.1 1] : Transverse) = 0 := norm_eq_zero.mp (hrRef.trans hr0)
      change (if ‖(WithLp.toLp 2 ![q.1 0, -q.1 1] : Transverse)‖ = 0 then
          WithLp.toLp 2 ![0, 0, w.2 q.2] else _) =
        WithLp.toLp 2 ![(if ‖q.1‖ = 0 then WithLp.toLp 2 ![0, 0, w.2 q.2] else _) 0,
          -((if ‖q.1‖ = 0 then WithLp.toLp 2 ![0, 0, w.2 q.2] else _) 1),
          (if ‖q.1‖ = 0 then WithLp.toLp 2 ![0, 0, w.2 q.2] else _) 2]
      have hRef_eq : (WithLp.toLp 2 ![q.1 0, -q.1 1] : Transverse) = 0 := hRef0
      rw [hRef_eq, hq0]
      simp only [norm_zero, ↓reduceIte]
      ext i; fin_cases i <;> simp
    · have hRef_ne : ‖(WithLp.toLp 2 ![q.1 0, -q.1 1] : Transverse)‖ ≠ 0 := by
        rw [hrRef]; exact hr0
      change (if ‖(WithLp.toLp 2 ![q.1 0, -q.1 1] : Transverse)‖ = 0 then _ else
          WithLp.toLp 2 ![w.1 q.2 * ((WithLp.toLp 2 ![q.1 0, -q.1 1] : Transverse) 0 / _),
            w.1 q.2 * ((WithLp.toLp 2 ![q.1 0, -q.1 1] : Transverse) 1 / _), w.2 q.2]) =
        WithLp.toLp 2 ![(if ‖q.1‖ = 0 then _ else
            WithLp.toLp 2 ![w.1 q.2 * (q.1 0 / ‖q.1‖), w.1 q.2 * (q.1 1 / ‖q.1‖), w.2 q.2]) 0,
          -((if ‖q.1‖ = 0 then _ else
            WithLp.toLp 2 ![w.1 q.2 * (q.1 0 / ‖q.1‖), w.1 q.2 * (q.1 1 / ‖q.1‖), w.2 q.2]) 1),
          (if ‖q.1‖ = 0 then _ else
            WithLp.toLp 2 ![w.1 q.2 * (q.1 0 / ‖q.1‖), w.1 q.2 * (q.1 1 / ‖q.1‖), w.2 q.2]) 2]
      dsimp only [r] at hr0 hrRef
      rw [hrRef]
      split_ifs
      ext i; fin_cases i <;> simp [mul_neg, neg_div]

theorem hasWallHolder_wallFieldOfProfile {L : ℝ} [Fact (0 < L)] {h : AddCircle L → ℝ}
    (hp : ∀ z, 0 < h z) {ν : ℝ} (hν₀ : 0 ≤ ν) (hν₁ : ν ≤ 1) (w : WallProfile L ν) :
    HasWallHolder L h 1 ν (wallFieldOfProfile L w) := by
  let f : ℝ × ℝ → Cartesian := fun p ↦
    WithLp.toLp 2 ![liftCircle L w.1 p.2 * Real.cos p.1,
      liftCircle L w.1 p.2 * Real.sin p.1, liftCircle L w.2 p.2]
  have hfEq : wallPullback L h (wallFieldOfProfile L w) = f :=
    funext fun p ↦ wallFieldOfProfile_wallPullback L h hp w p.1 p.2
  rw [HasWallHolder, hfEq]
  let toCart : (Fin 3 → ℝ) →L[ℝ] Cartesian :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).symm.toContinuousLinearMap
  have h1CD : ContDiff ℝ 1 (liftCircle L w.1) := w.1.property.1
  have h2CD : ContDiff ℝ 1 (liftCircle L w.2) := w.2.property.1
  let df : ℝ × ℝ → (ℝ × ℝ) →L[ℝ] Cartesian := fun p ↦
    let a := liftCircle L w.1 p.2
    let a' := deriv (liftCircle L w.1) p.2
    let b' := deriv (liftCircle L w.2) p.2
    let c := Real.cos p.1
    let s := Real.sin p.1
    toCart.comp (ContinuousLinearMap.pi
      ![(-(a * s)) • ContinuousLinearMap.fst ℝ ℝ ℝ + (a' * c) • ContinuousLinearMap.snd ℝ ℝ ℝ,
        (a * c) • ContinuousLinearMap.fst ℝ ℝ ℝ + (a' * s) • ContinuousLinearMap.snd ℝ ℝ ℝ,
        b' • ContinuousLinearMap.snd ℝ ℝ ℝ])
  have hf_diff : ∀ p : ℝ × ℝ, HasFDerivAt f (df p) p := fun p ↦ by
    have hF1 : HasFDerivAt (fun q : ℝ × ℝ ↦ liftCircle L w.1 q.2)
        (deriv (liftCircle L w.1) p.2 • ContinuousLinearMap.snd ℝ ℝ ℝ) p :=
      (h1CD.differentiable one_ne_zero p.2).hasDerivAt.comp_hasFDerivAt p
        (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt
    have hF2 : HasFDerivAt (fun q : ℝ × ℝ ↦ liftCircle L w.2 q.2)
        (deriv (liftCircle L w.2) p.2 • ContinuousLinearMap.snd ℝ ℝ ℝ) p :=
      (h2CD.differentiable one_ne_zero p.2).hasDerivAt.comp_hasFDerivAt p
        (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt
    have hCos : HasFDerivAt (fun q : ℝ × ℝ ↦ Real.cos q.1)
        ((-Real.sin p.1) • ContinuousLinearMap.fst ℝ ℝ ℝ) p :=
      (Real.hasDerivAt_cos p.1).comp_hasFDerivAt p (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt
    have hSin : HasFDerivAt (fun q : ℝ × ℝ ↦ Real.sin q.1)
        ((Real.cos p.1) • ContinuousLinearMap.fst ℝ ℝ ℝ) p :=
      (Real.hasDerivAt_sin p.1).comp_hasFDerivAt p (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt
    have hRaw : HasFDerivAt (fun q : ℝ × ℝ ↦ ![liftCircle L w.1 q.2 * Real.cos q.1,
        liftCircle L w.1 q.2 * Real.sin q.1, liftCircle L w.2 q.2])
        (ContinuousLinearMap.pi
          ![(-(liftCircle L w.1 p.2 * Real.sin p.1)) • ContinuousLinearMap.fst ℝ ℝ ℝ +
              (deriv (liftCircle L w.1) p.2 * Real.cos p.1) • ContinuousLinearMap.snd ℝ ℝ ℝ,
            (liftCircle L w.1 p.2 * Real.cos p.1) • ContinuousLinearMap.fst ℝ ℝ ℝ +
              (deriv (liftCircle L w.1) p.2 * Real.sin p.1) • ContinuousLinearMap.snd ℝ ℝ ℝ,
            deriv (liftCircle L w.2) p.2 • ContinuousLinearMap.snd ℝ ℝ ℝ]) p := by
      refine hasFDerivAt_pi.mpr fun i ↦ ?_
      fin_cases i
      · refine (hF1.mul hCos).congr_fderiv (ContinuousLinearMap.ext fun ⟨dθ, dz⟩ ↦ ?_)
        simp; ring
      · refine (hF1.mul hSin).congr_fderiv (ContinuousLinearMap.ext fun ⟨dθ, dz⟩ ↦ ?_)
        simp; ring
      · exact hF2
    exact toCart.hasFDerivAt.comp p hRaw
  have hdf_cont : Continuous df := by
    have ha : Continuous (fun p : ℝ × ℝ ↦ liftCircle L w.1 p.2) := h1CD.continuous.comp continuous_snd
    have ha' : Continuous (fun p : ℝ × ℝ ↦ deriv (liftCircle L w.1) p.2) :=
      h1CD.continuous_deriv_one.comp continuous_snd
    have hb' : Continuous (fun p : ℝ × ℝ ↦ deriv (liftCircle L w.2) p.2) :=
      h2CD.continuous_deriv_one.comp continuous_snd
    have hc : Continuous (fun p : ℝ × ℝ ↦ Real.cos p.1) := Real.continuous_cos.comp continuous_fst
    have hs : Continuous (fun p : ℝ × ℝ ↦ Real.sin p.1) := Real.continuous_sin.comp continuous_fst
    let mkFst : Cartesian →L[ℝ] ((ℝ × ℝ) →L[ℝ] Cartesian) :=
      LinearMap.mkContinuous
        ({ toFun := fun (v : Cartesian) ↦ (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight v
           map_add' := fun (v₁ v₂ : Cartesian) ↦ by
             apply ContinuousLinearMap.ext; intro ⟨dθ, dz⟩; exact smul_add dθ v₁ v₂
           map_smul' := fun (r : ℝ) (v : Cartesian) ↦ by
             apply ContinuousLinearMap.ext; intro ⟨dθ, dz⟩
             change dθ • (r • v) = r • (dθ • v)
             exact smul_comm dθ r v } :
           Cartesian →ₗ[ℝ] ((ℝ × ℝ) →L[ℝ] Cartesian))
        1 fun v ↦ by
          rw [one_mul]
          refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg v) fun x ↦ ?_
          change ‖x.1 • v‖ ≤ ‖v‖ * ‖x‖
          rw [norm_smul, Real.norm_eq_abs]
          exact (mul_le_mul_of_nonneg_right (norm_fst_le x |>.trans_eq' (Real.norm_eq_abs _).symm)
            (norm_nonneg v)).trans_eq (mul_comm _ _)
    let mkSnd : Cartesian →L[ℝ] ((ℝ × ℝ) →L[ℝ] Cartesian) :=
      LinearMap.mkContinuous
        ({ toFun := fun (v : Cartesian) ↦ (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight v
           map_add' := fun (v₁ v₂ : Cartesian) ↦ by
             apply ContinuousLinearMap.ext; intro ⟨dθ, dz⟩; exact smul_add dz v₁ v₂
           map_smul' := fun (r : ℝ) (v : Cartesian) ↦ by
             apply ContinuousLinearMap.ext; intro ⟨dθ, dz⟩
             change dz • (r • v) = r • (dz • v)
             exact smul_comm dz r v } :
           Cartesian →ₗ[ℝ] ((ℝ × ℝ) →L[ℝ] Cartesian))
        1 fun v ↦ by
          rw [one_mul]
          refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg v) fun x ↦ ?_
          change ‖x.2 • v‖ ≤ ‖v‖ * ‖x‖
          rw [norm_smul, Real.norm_eq_abs]
          exact (mul_le_mul_of_nonneg_right (norm_snd_le x |>.trans_eq' (Real.norm_eq_abs _).symm)
            (norm_nonneg v)).trans_eq (mul_comm _ _)
    have hEqDf : df = fun p ↦
        mkFst (WithLp.toLp 2 ![-(liftCircle L w.1 p.2 * Real.sin p.1),
          liftCircle L w.1 p.2 * Real.cos p.1, 0]) +
        mkSnd (WithLp.toLp 2 ![deriv (liftCircle L w.1) p.2 * Real.cos p.1,
          deriv (liftCircle L w.1) p.2 * Real.sin p.1, deriv (liftCircle L w.2) p.2]) := by
      funext p
      apply ContinuousLinearMap.ext; intro ⟨dθ, dz⟩
      apply PiLp.ext; intro i
      fin_cases i <;> simp [df, toCart, mkFst, mkSnd] <;> ring
    rw [hEqDf]
    refine (mkFst.continuous.comp ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_))).add
      (mkSnd.continuous.comp ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)))
    · fin_cases i <;> [exact (ha.mul hs).neg; exact ha.mul hc; exact continuous_const]
    · fin_cases i <;> [exact ha'.mul hc; exact ha'.mul hs; exact hb']
  have hf_cd : ContDiff ℝ 1 f := by
    rw [contDiff_one_iff_fderiv]
    refine ⟨fun p ↦ (hf_diff p).differentiableAt, ?_⟩
    simpa only [show fderiv ℝ f = df from funext fun p ↦ (hf_diff p).fderiv] using hdf_cont
  let J : ClosedPatchJets (univ : Set (ℝ × ℝ)) f 1 :=
    { isOpen := isOpen_univ
      contDiffOn := hf_cd.contDiffOn
      jet := fun j p ↦
        if hj0 : j = 0 then hj0 ▸ (continuousMultilinearCurryFin0 ℝ (ℝ × ℝ) Cartesian).symm (f p)
        else if hj1 : j = 1 then hj1 ▸ (continuousMultilinearCurryFin1 ℝ (ℝ × ℝ) Cartesian).symm (df p)
        else 0
      agree := fun j hj p _ ↦ by
        cases j with
        | zero =>
          ext v; simp [iteratedFDerivWithin_zero_apply]
        | succ j =>
          have hj0 : j = 0 := by omega
          subst hj0
          apply ContinuousMultilinearMap.ext; intro v
          rw [iteratedFDerivWithin_one_apply uniqueDiffWithinAt_univ, fderivWithin_univ, (hf_diff p).fderiv]
          simp [continuousMultilinearCurryFin1]
      continuous := fun j hj ↦ by
        cases j with
        | zero =>
          have hJ0 : (fun p : ℝ × ℝ ↦
              if hj0 : (0 : ℕ) = 0 then hj0 ▸ (continuousMultilinearCurryFin0 ℝ (ℝ × ℝ) Cartesian).symm (f p)
              else if hj1 : (0 : ℕ) = 1 then hj1 ▸ (continuousMultilinearCurryFin1 ℝ (ℝ × ℝ) Cartesian).symm (df p)
              else 0) = fun p ↦ (continuousMultilinearCurryFin0 ℝ (ℝ × ℝ) Cartesian).symm (f p) :=
            funext fun p ↦ rfl
          rw [closure_univ]
          change ContinuousOn (fun p ↦ _) univ
          rw [hJ0]
          exact ((continuousMultilinearCurryFin0 ℝ (ℝ × ℝ) Cartesian).symm.continuous.comp
            hf_cd.continuous).continuousOn
        | succ j =>
          have hj0 : j = 0 := by omega
          subst hj0
          have hJ1 : (fun p : ℝ × ℝ ↦
              if hj0 : (1 : ℕ) = 0 then hj0 ▸ (continuousMultilinearCurryFin0 ℝ (ℝ × ℝ) Cartesian).symm (f p)
              else if hj1 : (1 : ℕ) = 1 then hj1 ▸ (continuousMultilinearCurryFin1 ℝ (ℝ × ℝ) Cartesian).symm (df p)
              else 0) = fun p ↦ (continuousMultilinearCurryFin1 ℝ (ℝ × ℝ) Cartesian).symm (df p) :=
            funext fun p ↦ rfl
          rw [closure_univ]
          change ContinuousOn (fun p ↦ _) univ
          rw [hJ1]
          exact ((continuousMultilinearCurryFin1 ℝ (ℝ × ℝ) Cartesian).symm.continuous.comp
            hdf_cont).continuousOn }
  let M0 : ℝ := 2 * ‖w.1‖ + ‖w.2‖
  have hJet0 : ∀ p : ℝ × ℝ, ‖J.jet 0 p‖ ≤ M0 := fun p ↦ by
    change ‖(continuousMultilinearCurryFin0 ℝ (ℝ × ℝ) Cartesian).symm (f p)‖ ≤ M0
    rw [LinearIsometryEquiv.norm_map]
    have h1 : |liftCircle L w.1 p.2| ≤ ‖w.1‖ := abs_circleJet_le_norm w.1 (Nat.zero_le 1) p.2
    have h2 : |liftCircle L w.2 p.2| ≤ ‖w.2‖ := abs_circleJet_le_norm w.2 (Nat.zero_le 1) p.2
    have h1s : liftCircle L w.1 p.2 ^ 2 ≤ ‖w.1‖ ^ 2 := by
      have h1a := abs_le.mp h1
      have hw1 := norm_nonneg w.1
      nlinarith
    have h2s : liftCircle L w.2 p.2 ^ 2 ≤ ‖w.2‖ ^ 2 := by
      have h2a := abs_le.mp h2
      have hw2 := norm_nonneg w.2
      nlinarith
    have hSq : ‖f p‖ ^ 2 ≤ (‖w.1‖ + ‖w.2‖) ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
      change (liftCircle L w.1 p.2 * Real.cos p.1) ^ 2 +
        (liftCircle L w.1 p.2 * Real.sin p.1) ^ 2 + (liftCircle L w.2 p.2) ^ 2 ≤ _
      calc
        _ = (liftCircle L w.1 p.2) ^ 2 * (Real.cos p.1 ^ 2 + Real.sin p.1 ^ 2) +
              (liftCircle L w.2 p.2) ^ 2 := by ring
        _ = (liftCircle L w.1 p.2) ^ 2 + (liftCircle L w.2 p.2) ^ 2 := by
              rw [Real.cos_sq_add_sin_sq, mul_one]
        _ ≤ ‖w.1‖ ^ 2 + ‖w.2‖ ^ 2 := add_le_add h1s h2s
        _ ≤ (‖w.1‖ + ‖w.2‖) ^ 2 := by nlinarith [norm_nonneg w.1, norm_nonneg w.2]
    have hN : ‖f p‖ ≤ ‖w.1‖ + ‖w.2‖ :=
      (abs_le.mp ((sq_le_sq.mp hSq))).2.trans_eq (abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _)))
    linarith [norm_nonneg w.1]
  -- Bound df p and df p - df q using uniform + Hölder bounds on w.1, w.2, cos, sin!
  have hdf_bd : ∀ p : ℝ × ℝ, ‖df p‖ ≤ 2 * (‖w.1‖ + ‖w.2‖) := fun p ↦ by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
    have ha : |liftCircle L w.1 p.2| ≤ ‖w.1‖ := abs_circleJet_le_norm w.1 (Nat.zero_le 1) p.2
    have ha' : |deriv (liftCircle L w.1) p.2| ≤ ‖w.1‖ := by
      simpa [circleJet, iteratedDeriv_one] using abs_circleJet_le_norm w.1 le_rfl p.2
    have hb' : |deriv (liftCircle L w.2) p.2| ≤ ‖w.2‖ := by
      simpa [circleJet, iteratedDeriv_one] using abs_circleJet_le_norm w.2 le_rfl p.2
    have hv1 : |v.1| ≤ ‖v‖ := (Real.norm_eq_abs v.1).symm.trans_le (norm_fst_le v)
    have hv2 : |v.2| ≤ ‖v‖ := (Real.norm_eq_abs v.2).symm.trans_le (norm_snd_le v)
    let a := liftCircle L w.1 p.2
    let a' := deriv (liftCircle L w.1) p.2
    let b' := deriv (liftCircle L w.2) p.2
    have hSq : ‖df p v‖ ^ 2 = (a * v.1) ^ 2 + (a' * v.2) ^ 2 + (b' * v.2) ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
      change (-(a * Real.sin p.1) * v.1 + a' * Real.cos p.1 * v.2) ^ 2 +
        (a * Real.cos p.1 * v.1 + a' * Real.sin p.1 * v.2) ^ 2 + (b' * v.2) ^ 2 = _
      calc
        _ = (a * v.1) ^ 2 * (Real.sin p.1 ^ 2 + Real.cos p.1 ^ 2) +
              (a' * v.2) ^ 2 * (Real.cos p.1 ^ 2 + Real.sin p.1 ^ 2) + (b' * v.2) ^ 2 := by ring
        _ = (a * v.1) ^ 2 + (a' * v.2) ^ 2 + (b' * v.2) ^ 2 := by
              rw [Real.sin_sq_add_cos_sq, Real.cos_sq_add_sin_sq]; ring
    have hSq_le : ‖df p v‖ ^ 2 ≤ (2 * (‖w.1‖ + ‖w.2‖) * ‖v‖) ^ 2 := by
      rw [hSq]
      have h1 : (a * v.1) ^ 2 ≤ (‖w.1‖ * ‖v‖) ^ 2 := by
        rw [mul_pow, mul_pow]
        exact mul_le_mul (sq_le_sq' (abs_le.mp ha).1 (abs_le.mp ha).2)
          (sq_le_sq' (abs_le.mp hv1).1 (abs_le.mp hv1).2) (sq_nonneg _) (sq_nonneg _)
      have h2 : (a' * v.2) ^ 2 ≤ (‖w.1‖ * ‖v‖) ^ 2 := by
        rw [mul_pow, mul_pow]
        exact mul_le_mul (sq_le_sq' (abs_le.mp ha').1 (abs_le.mp ha').2)
          (sq_le_sq' (abs_le.mp hv2).1 (abs_le.mp hv2).2) (sq_nonneg _) (sq_nonneg _)
      have h3 : (b' * v.2) ^ 2 ≤ (‖w.2‖ * ‖v‖) ^ 2 := by
        rw [mul_pow, mul_pow]
        exact mul_le_mul (sq_le_sq' (abs_le.mp hb').1 (abs_le.mp hb').2)
          (sq_le_sq' (abs_le.mp hv2).1 (abs_le.mp hv2).2) (sq_nonneg _) (sq_nonneg _)
      have hw1 : 0 ≤ ‖w.1‖ * ‖v‖ := by positivity
      have hw2 : 0 ≤ ‖w.2‖ * ‖v‖ := by positivity
      linarith [show (‖w.1‖ * ‖v‖) ^ 2 + (‖w.1‖ * ‖v‖) ^ 2 + (‖w.2‖ * ‖v‖) ^ 2 ≤
        (2 * (‖w.1‖ + ‖w.2‖) * ‖v‖) ^ 2 by nlinarith]
    exact (abs_le_of_sq_le_sq' hSq_le (by positivity)).2
  have hMin_rpow : ∀ d : ℝ, 0 ≤ d → min 1 d ≤ d ^ ν := fun d hd ↦ by
    rcases le_total d 1 with hd1 | hd1
    · rw [min_eq_right hd1]
      rcases eq_or_lt_of_le hd with rfl | hd_pos
      · simpa using Real.rpow_nonneg (le_refl (0 : ℝ)) ν
      · simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hd_pos hd1 hν₁
    · rw [min_eq_left hd1]
      exact Real.one_le_rpow hd1 hν₀
  have hCos_hol : ∀ θ₁ θ₂ : ℝ, |Real.cos θ₁ - Real.cos θ₂| ≤ 2 * |θ₁ - θ₂| ^ ν := fun θ₁ θ₂ ↦ by
    have h1 : |Real.cos θ₁ - Real.cos θ₂| ≤ 2 * min 1 |θ₁ - θ₂| := by
      rw [mul_min_of_nonneg _ _ zero_le_two, mul_one]
      refine le_min ?_ ?_
      · calc
          |Real.cos θ₁ - Real.cos θ₂| ≤ |Real.cos θ₁| + |Real.cos θ₂| := abs_sub _ _
          _ ≤ 1 + 1 := add_le_add (Real.abs_cos_le_one _) (Real.abs_cos_le_one _)
          _ = 2 := by ring
      · calc
          |Real.cos θ₁ - Real.cos θ₂| ≤ |θ₁ - θ₂| := by simpa [Real.dist_eq] using Real.lipschitzWith_cos.dist_le_mul θ₁ θ₂
          _ ≤ 2 * |θ₁ - θ₂| := by linarith [abs_nonneg (θ₁ - θ₂)]
    exact h1.trans (mul_le_mul_of_nonneg_left (hMin_rpow _ (abs_nonneg _)) zero_le_two)
  have hSin_hol : ∀ θ₁ θ₂ : ℝ, |Real.sin θ₁ - Real.sin θ₂| ≤ 2 * |θ₁ - θ₂| ^ ν := fun θ₁ θ₂ ↦ by
    have h1 : |Real.sin θ₁ - Real.sin θ₂| ≤ 2 * min 1 |θ₁ - θ₂| := by
      rw [mul_min_of_nonneg _ _ zero_le_two, mul_one]
      refine le_min ?_ ?_
      · calc
          |Real.sin θ₁ - Real.sin θ₂| ≤ |Real.sin θ₁| + |Real.sin θ₂| := abs_sub _ _
          _ ≤ 1 + 1 := add_le_add (Real.abs_sin_le_one _) (Real.abs_sin_le_one _)
          _ = 2 := by ring
      · calc
          |Real.sin θ₁ - Real.sin θ₂| ≤ |θ₁ - θ₂| := by simpa [Real.dist_eq] using Real.lipschitzWith_sin.dist_le_mul θ₁ θ₂
          _ ≤ 2 * |θ₁ - θ₂| := by linarith [abs_nonneg (θ₁ - θ₂)]
    exact h1.trans (mul_le_mul_of_nonneg_left (hMin_rpow _ (abs_nonneg _)) zero_le_two)
  have hW1_hol : ∀ z₁ z₂ : ℝ, |liftCircle L w.1 z₁ - liftCircle L w.1 z₂| ≤
      2 * ‖w.1‖ * |z₁ - z₂| ^ ν := fun z₁ z₂ ↦ by
    have hM := (Convex.norm_image_sub_le_of_norm_fderiv_le
      (fun t _ ↦ h1CD.differentiable one_ne_zero t)
      (fun t _ ↦ by
        have hDt : HasFDerivAt (liftCircle L w.1)
            (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (deriv (liftCircle L w.1) t)) t :=
          (h1CD.differentiable one_ne_zero t).hasDerivAt.hasFDerivAt
        rw [hDt.fderiv]
        have hOp : ‖ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (deriv (liftCircle L w.1) t)‖ ≤
            ‖w.1‖ := by
          refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg w.1) fun dx ↦ ?_
          simp only [ContinuousLinearMap.smulRight_apply, one_apply_eq_self, norm_smul,
            Real.norm_eq_abs]
          have hDerivBd : |deriv (liftCircle L w.1) t| ≤ ‖w.1‖ := by
            simpa [circleJet, iteratedDeriv_one] using abs_circleJet_le_norm w.1 le_rfl t
          exact (mul_le_mul_of_nonneg_left hDerivBd (abs_nonneg dx)).trans_eq (mul_comm _ _)
        exact hOp)
      convex_univ (mem_univ z₂) (mem_univ z₁))
    have hLip : |liftCircle L w.1 z₁ - liftCircle L w.1 z₂| ≤ ‖w.1‖ * |z₁ - z₂| := by
      simpa [Real.dist_eq] using hM
    have hSup : |liftCircle L w.1 z₁ - liftCircle L w.1 z₂| ≤ 2 * ‖w.1‖ := by
      calc
        _ ≤ |liftCircle L w.1 z₁| + |liftCircle L w.1 z₂| := abs_sub _ _
        _ ≤ ‖w.1‖ + ‖w.1‖ := add_le_add (abs_circleJet_le_norm w.1 (Nat.zero_le 1) z₁)
            (abs_circleJet_le_norm w.1 (Nat.zero_le 1) z₂)
        _ = 2 * ‖w.1‖ := by ring
    have hMin : |liftCircle L w.1 z₁ - liftCircle L w.1 z₂| ≤ 2 * ‖w.1‖ * min 1 |z₁ - z₂| := by
      rw [mul_min_of_nonneg _ _ (by positivity)]
      refine le_min ?_ ?_
      · simpa [mul_one] using hSup
      · calc
          _ ≤ ‖w.1‖ * |z₁ - z₂| := hLip
          _ ≤ 2 * ‖w.1‖ * |z₁ - z₂| := by nlinarith [norm_nonneg w.1, abs_nonneg (z₁ - z₂)]
    exact hMin.trans (mul_le_mul_of_nonneg_left (hMin_rpow _ (abs_nonneg _)) (by positivity))
  let Hdf : ℝ := 20 * (‖w.1‖ + ‖w.2‖)
  have hHdf_nn : 0 ≤ Hdf := by positivity
  have hdf_hol : ∀ p q : ℝ × ℝ, ‖df p - df q‖ ≤ Hdf * dist p q ^ ν := fun p q ↦ by
    have hθ : |p.1 - q.1| ≤ dist p q :=
      (Real.norm_eq_abs (p.1 - q.1)).symm.trans_le (norm_fst_le (p - q)) |>.trans_eq (dist_eq_norm p q).symm
    have hz : |p.2 - q.2| ≤ dist p q :=
      (Real.norm_eq_abs (p.2 - q.2)).symm.trans_le (norm_snd_le (p - q)) |>.trans_eq (dist_eq_norm p q).symm
    have hθr : |p.1 - q.1| ^ ν ≤ dist p q ^ ν := Real.rpow_le_rpow (abs_nonneg _) hθ hν₀
    have hzr : |p.2 - q.2| ^ ν ≤ dist p q ^ ν := Real.rpow_le_rpow (abs_nonneg _) hz hν₀
    have hProdHol (f g : ℝ → ℝ) (Mf Hf Mg Hg : ℝ) (hMf : ∀ t, |f t| ≤ Mf) (hMg : ∀ t, |g t| ≤ Mg)
        (hHf : ∀ t₁ t₂, |f t₁ - f t₂| ≤ Hf * dist p q ^ ν)
        (hHg : ∀ t₁ t₂, |g t₁ - g t₂| ≤ Hg * dist p q ^ ν) (hMf0 : 0 ≤ Mf) (hMg0 : 0 ≤ Mg)
        (t₁ t₂ : ℝ) :
        |f t₁ * g t₁ - f t₂ * g t₂| ≤ (Mf * Hg + Mg * Hf) * dist p q ^ ν := by
      have hEq : f t₁ * g t₁ - f t₂ * g t₂ = f t₁ * (g t₁ - g t₂) + g t₂ * (f t₁ - f t₂) := by ring
      rw [hEq]
      calc
        |f t₁ * (g t₁ - g t₂) + g t₂ * (f t₁ - f t₂)|
            ≤ |f t₁| * |g t₁ - g t₂| + |g t₂| * |f t₁ - f t₂| := (abs_add_le _ _).trans (by rw [abs_mul, abs_mul])
        _ ≤ Mf * (Hg * dist p q ^ ν) + Mg * (Hf * dist p q ^ ν) := by
              gcongr <;> [exact hMf t₁; exact hHg t₁ t₂; exact hMg t₂; exact hHf t₁ t₂]
        _ = (Mf * Hg + Mg * Hf) * dist p q ^ ν := by ring
    have ha'h : |deriv (liftCircle L w.1) p.2 - deriv (liftCircle L w.1) q.2| ≤ ‖w.1‖ * dist p q ^ ν := by
      have h := abs_circleJet_sub_le_norm w.1 p.2 q.2
      simp only [circleJet, iteratedDeriv_one] at h
      have hDist : dist (p.2 : AddCircle L) (q.2 : AddCircle L) ≤ dist p q := by
        rw [dist_eq_norm, ← QuotientAddGroup.mk_sub]
        have h1 : ‖((p.2 - q.2 : ℝ) : AddCircle L)‖ ≤ |p.2 - q.2| :=
          (QuotientAddGroup.norm_mk_le_norm (S := AddSubgroup.zmultiples L)
            (m := p.2 - q.2)).trans_eq (Real.norm_eq_abs _)
        exact h1.trans hz
      exact h.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow dist_nonneg hDist hν₀) (norm_nonneg _))
    have hb'h : |deriv (liftCircle L w.2) p.2 - deriv (liftCircle L w.2) q.2| ≤ ‖w.2‖ * dist p q ^ ν := by
      have h := abs_circleJet_sub_le_norm w.2 p.2 q.2
      simp only [circleJet, iteratedDeriv_one] at h
      have hDist : dist (p.2 : AddCircle L) (q.2 : AddCircle L) ≤ dist p q := by
        rw [dist_eq_norm, ← QuotientAddGroup.mk_sub]
        have h1 : ‖((p.2 - q.2 : ℝ) : AddCircle L)‖ ≤ |p.2 - q.2| :=
          (QuotientAddGroup.norm_mk_le_norm (S := AddSubgroup.zmultiples L)
            (m := p.2 - q.2)).trans_eq (Real.norm_eq_abs _)
        exact h1.trans hz
      exact h.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow dist_nonneg hDist hν₀) (norm_nonneg _))
    have hAS_bd : |liftCircle L w.1 p.2 * Real.sin p.1 - liftCircle L w.1 q.2 * Real.sin q.1| ≤
        (4 * ‖w.1‖) * dist p q ^ ν := by
      have hEq : liftCircle L w.1 p.2 * Real.sin p.1 - liftCircle L w.1 q.2 * Real.sin q.1 =
          liftCircle L w.1 p.2 * (Real.sin p.1 - Real.sin q.1) +
            Real.sin q.1 * (liftCircle L w.1 p.2 - liftCircle L w.1 q.2) := by ring
      rw [hEq]
      calc
        |liftCircle L w.1 p.2 * (Real.sin p.1 - Real.sin q.1) +
            Real.sin q.1 * (liftCircle L w.1 p.2 - liftCircle L w.1 q.2)|
            ≤ |liftCircle L w.1 p.2| * |Real.sin p.1 - Real.sin q.1| +
                |Real.sin q.1| * |liftCircle L w.1 p.2 - liftCircle L w.1 q.2| := by
              exact (abs_add_le _ _).trans (by rw [abs_mul, abs_mul])
        _ ≤ ‖w.1‖ * (2 * dist p q ^ ν) + 1 * (2 * ‖w.1‖ * dist p q ^ ν) := by
              gcongr
              · exact abs_circleJet_le_norm w.1 (Nat.zero_le 1) p.2
              · exact (hSin_hol p.1 q.1).trans (mul_le_mul_of_nonneg_left hθr zero_le_two)
              · exact Real.abs_sin_le_one _
              · exact (hW1_hol p.2 q.2).trans (mul_le_mul_of_nonneg_left hzr (by positivity))
        _ = (4 * ‖w.1‖) * dist p q ^ ν := by ring
    have hAC_bd : |liftCircle L w.1 p.2 * Real.cos p.1 - liftCircle L w.1 q.2 * Real.cos q.1| ≤
        (4 * ‖w.1‖) * dist p q ^ ν := by
      have hEq : liftCircle L w.1 p.2 * Real.cos p.1 - liftCircle L w.1 q.2 * Real.cos q.1 =
          liftCircle L w.1 p.2 * (Real.cos p.1 - Real.cos q.1) +
            Real.cos q.1 * (liftCircle L w.1 p.2 - liftCircle L w.1 q.2) := by ring
      rw [hEq]
      calc
        _ ≤ |liftCircle L w.1 p.2| * |Real.cos p.1 - Real.cos q.1| +
              |Real.cos q.1| * |liftCircle L w.1 p.2 - liftCircle L w.1 q.2| :=
            (abs_add_le _ _).trans (by rw [abs_mul, abs_mul])
        _ ≤ ‖w.1‖ * (2 * dist p q ^ ν) + 1 * (2 * ‖w.1‖ * dist p q ^ ν) := by
              gcongr
              · exact abs_circleJet_le_norm w.1 (Nat.zero_le 1) p.2
              · exact (hCos_hol p.1 q.1).trans (mul_le_mul_of_nonneg_left hθr zero_le_two)
              · exact Real.abs_cos_le_one _
              · exact (hW1_hol p.2 q.2).trans (mul_le_mul_of_nonneg_left hzr (by positivity))
        _ = (4 * ‖w.1‖) * dist p q ^ ν := by ring
    have hA'C_bd : |deriv (liftCircle L w.1) p.2 * Real.cos p.1 -
        deriv (liftCircle L w.1) q.2 * Real.cos q.1| ≤ (3 * ‖w.1‖) * dist p q ^ ν := by
      have hEq : deriv (liftCircle L w.1) p.2 * Real.cos p.1 -
            deriv (liftCircle L w.1) q.2 * Real.cos q.1 =
          deriv (liftCircle L w.1) p.2 * (Real.cos p.1 - Real.cos q.1) +
            Real.cos q.1 * (deriv (liftCircle L w.1) p.2 - deriv (liftCircle L w.1) q.2) := by ring
      rw [hEq]
      calc
        _ ≤ |deriv (liftCircle L w.1) p.2| * |Real.cos p.1 - Real.cos q.1| +
              |Real.cos q.1| * |deriv (liftCircle L w.1) p.2 - deriv (liftCircle L w.1) q.2| :=
            (abs_add_le _ _).trans (by rw [abs_mul, abs_mul])
        _ ≤ ‖w.1‖ * (2 * dist p q ^ ν) + 1 * (‖w.1‖ * dist p q ^ ν) := by
              gcongr
              · simpa [circleJet, iteratedDeriv_one] using abs_circleJet_le_norm w.1 le_rfl p.2
              · exact (hCos_hol p.1 q.1).trans (mul_le_mul_of_nonneg_left hθr zero_le_two)
              · exact Real.abs_cos_le_one _
        _ = (3 * ‖w.1‖) * dist p q ^ ν := by ring
    have hA'S_bd : |deriv (liftCircle L w.1) p.2 * Real.sin p.1 -
        deriv (liftCircle L w.1) q.2 * Real.sin q.1| ≤ (3 * ‖w.1‖) * dist p q ^ ν := by
      have hEq : deriv (liftCircle L w.1) p.2 * Real.sin p.1 -
            deriv (liftCircle L w.1) q.2 * Real.sin q.1 =
          deriv (liftCircle L w.1) p.2 * (Real.sin p.1 - Real.sin q.1) +
            Real.sin q.1 * (deriv (liftCircle L w.1) p.2 - deriv (liftCircle L w.1) q.2) := by ring
      rw [hEq]
      calc
        _ ≤ |deriv (liftCircle L w.1) p.2| * |Real.sin p.1 - Real.sin q.1| +
              |Real.sin q.1| * |deriv (liftCircle L w.1) p.2 - deriv (liftCircle L w.1) q.2| :=
            (abs_add_le _ _).trans (by rw [abs_mul, abs_mul])
        _ ≤ ‖w.1‖ * (2 * dist p q ^ ν) + 1 * (‖w.1‖ * dist p q ^ ν) := by
              gcongr
              · simpa [circleJet, iteratedDeriv_one] using abs_circleJet_le_norm w.1 le_rfl p.2
              · exact (hSin_hol p.1 q.1).trans (mul_le_mul_of_nonneg_left hθr zero_le_two)
              · exact Real.abs_sin_le_one _
        _ = (3 * ‖w.1‖) * dist p q ^ ν := by ring
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
    have hv1 : |v.1| ≤ ‖v‖ := (Real.norm_eq_abs v.1).symm.trans_le (norm_fst_le v)
    have hv2 : |v.2| ≤ ‖v‖ := (Real.norm_eq_abs v.2).symm.trans_le (norm_snd_le v)
    have hComp : ∀ c : Fin 3 → ℝ, ‖toCart c‖ ≤ |c 0| + |c 1| + |c 2| := fun c ↦ by
      have h1 : ‖toCart c‖ ≤ ∑ i : Fin 3, ‖toCart (Pi.single i (c i))‖ := by
        have hEq : c = ∑ i : Fin 3, Pi.single i (c i) := (Finset.univ_sum_single c).symm
        conv_lhs => rw [hEq]
        rw [map_sum]
        exact norm_sum_le Finset.univ (fun i ↦ toCart (Pi.single i (c i)))
      have h2 : ∀ i : Fin 3, ‖toCart (Pi.single i (c i))‖ = |c i| := fun i ↦ by
        rw [← sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _), EuclideanSpace.real_norm_sq_eq]
        fin_cases i <;> simp [toCart, sq_abs]
      simp only [Fin.sum_univ_three, h2] at h1
      exact h1
    let c₀ : ℝ := -(liftCircle L w.1 p.2 * Real.sin p.1 - liftCircle L w.1 q.2 * Real.sin q.1) * v.1 +
      (deriv (liftCircle L w.1) p.2 * Real.cos p.1 - deriv (liftCircle L w.1) q.2 * Real.cos q.1) * v.2
    let c₁ : ℝ := (liftCircle L w.1 p.2 * Real.cos p.1 - liftCircle L w.1 q.2 * Real.cos q.1) * v.1 +
      (deriv (liftCircle L w.1) p.2 * Real.sin p.1 - deriv (liftCircle L w.1) q.2 * Real.sin q.1) * v.2
    let c₂ : ℝ := (deriv (liftCircle L w.2) p.2 - deriv (liftCircle L w.2) q.2) * v.2
    have hVecEq : df p v - df q v = toCart ![c₀, c₁, c₂] := by
      ext i; fin_cases i <;> simp [df, toCart, c₀, c₁, c₂] <;> ring
    change ‖df p v - df q v‖ ≤ Hdf * dist p q ^ ν * ‖v‖
    rw [hVecEq]
    refine (hComp ![c₀, c₁, c₂]).trans ?_
    have hc0 : |c₀| ≤ (7 * ‖w.1‖) * dist p q ^ ν * ‖v‖ := by
      dsimp only [c₀]
      calc
        _ ≤ |-(liftCircle L w.1 p.2 * Real.sin p.1 - liftCircle L w.1 q.2 * Real.sin q.1) * v.1| +
              |(deriv (liftCircle L w.1) p.2 * Real.cos p.1 - deriv (liftCircle L w.1) q.2 * Real.cos q.1) * v.2| :=
            abs_add_le _ _
        _ = |liftCircle L w.1 p.2 * Real.sin p.1 - liftCircle L w.1 q.2 * Real.sin q.1| * |v.1| +
              |deriv (liftCircle L w.1) p.2 * Real.cos p.1 - deriv (liftCircle L w.1) q.2 * Real.cos q.1| * |v.2| := by
            rw [abs_mul, abs_neg, abs_mul]
        _ ≤ (4 * ‖w.1‖ * dist p q ^ ν) * ‖v‖ + (3 * ‖w.1‖ * dist p q ^ ν) * ‖v‖ := by
            gcongr
        _ = (7 * ‖w.1‖) * dist p q ^ ν * ‖v‖ := by ring
    have hc1 : |c₁| ≤ (7 * ‖w.1‖) * dist p q ^ ν * ‖v‖ := by
      dsimp only [c₁]
      calc
        _ ≤ |liftCircle L w.1 p.2 * Real.cos p.1 - liftCircle L w.1 q.2 * Real.cos q.1| * |v.1| +
              |deriv (liftCircle L w.1) p.2 * Real.sin p.1 - deriv (liftCircle L w.1) q.2 * Real.sin q.1| * |v.2| :=
            (abs_add_le _ _).trans (by rw [abs_mul, abs_mul])
        _ ≤ (4 * ‖w.1‖ * dist p q ^ ν) * ‖v‖ + (3 * ‖w.1‖ * dist p q ^ ν) * ‖v‖ := by
            gcongr
        _ = (7 * ‖w.1‖) * dist p q ^ ν * ‖v‖ := by ring
    have hc2 : |c₂| ≤ ‖w.2‖ * dist p q ^ ν * ‖v‖ := by
      dsimp only [c₂]
      rw [abs_mul]
      exact mul_le_mul hb'h hv2 (abs_nonneg _) (by positivity)
    calc
      |![c₀, c₁, c₂] 0| + |![c₀, c₁, c₂] 1| + |![c₀, c₁, c₂] 2|
          = |c₀| + |c₁| + |c₂| := rfl
      _ ≤ (7 * ‖w.1‖) * dist p q ^ ν * ‖v‖ + (7 * ‖w.1‖) * dist p q ^ ν * ‖v‖ +
            ‖w.2‖ * dist p q ^ ν * ‖v‖ := add_le_add (add_le_add hc0 hc1) hc2
      _ = (14 * ‖w.1‖ + ‖w.2‖) * dist p q ^ ν * ‖v‖ := by ring
      _ ≤ Hdf * dist p q ^ ν * ‖v‖ := by
            have hd : 0 ≤ dist p q ^ ν := Real.rpow_nonneg dist_nonneg _
            have hC : 14 * ‖w.1‖ + ‖w.2‖ ≤ Hdf := by
              dsimp only [Hdf]
              linarith [norm_nonneg w.1, norm_nonneg w.2]
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC hd) (norm_nonneg v)
  refine ⟨J, fun j ↦ if j = 0 then M0 else 2 * (‖w.1‖ + ‖w.2‖), Hdf, ?_⟩
  refine ⟨fun j hj ↦ ?_, hHdf_nn, fun j hj p _ ↦ ?_, fun p _ q _ _ ↦ ?_⟩
  · split_ifs <;> positivity
  · cases j with
    | zero => exact hJet0 p
    | succ j =>
      have hj0 : j = 0 := by omega
      subst hj0
      change ‖(continuousMultilinearCurryFin1 ℝ (ℝ × ℝ) Cartesian).symm (df p)‖ ≤ _
      rw [LinearIsometryEquiv.norm_map]
      exact hdf_bd p
  · change ‖(continuousMultilinearCurryFin1 ℝ (ℝ × ℝ) Cartesian).symm (df p) -
        (continuousMultilinearCurryFin1 ℝ (ℝ × ℝ) Cartesian).symm (df q)‖ ≤ _
    rw [← LinearIsometryEquiv.map_sub, LinearIsometryEquiv.norm_map]
    exact hdf_hol p q

/-- Continuous inverse: extract `(b_r, b_z) : WallProfile L ν` from any `b` with `HasWallHolder L h 1 ν b`. -/
theorem profileOfWallField {L : ℝ} [Fact (0 < L)] {h : AddCircle L → ℝ}
    (hc : Continuous h) (hp : ∀ z, 0 < h z) {ν : ℝ} (hν₀ : 0 ≤ ν)
    (b : PeriodicSpace L → Cartesian) (hb : HasWallHolder L h 1 ν b) :
    ∃ w : WallProfile L ν,
      (∀ z : ℝ, liftCircle L w.1 z = wallPullback L h b (0, z) 0 ∧
        liftCircle L w.2 z = wallPullback L h b (0, z) 2) ∧
      (VelocityO2EquivariantOn (surface h) b → EqOn b (wallFieldOfProfile L w) (surface h)) := by
  obtain ⟨J, M, H, hB⟩ := hb
  let hL : 0 < L := Fact.out
  let g₁ : AddCircle L → ℝ := fun q ↦ b (WithLp.toLp 2 ![h q, 0], q) 0
  let g₂ : AddCircle L → ℝ := fun q ↦ b (WithLp.toLp 2 ![h q, 0], q) 2
  have hLift₁ : ∀ z : ℝ, liftCircle L g₁ z = wallPullback L h b (0, z) 0 := fun z ↦
    congrArg (fun q ↦ b q 0)
      (Prod.ext
        (by ext i; fin_cases i <;> simp [wallParam, periodicProjection, Real.cos_zero, Real.sin_zero]; rfl)
        (by simp [wallParam, periodicProjection]))
  have hLift₂ : ∀ z : ℝ, liftCircle L g₂ z = wallPullback L h b (0, z) 2 := fun z ↦
    congrArg (fun q ↦ b q 2)
      (Prod.ext
        (by ext i; fin_cases i <;> simp [wallParam, periodicProjection, Real.cos_zero, Real.sin_zero]; rfl)
        (by simp [wallParam, periodicProjection]))
  let hProfile : ∀ (k₀ : Fin 3) (gk : AddCircle L → ℝ),
      (∀ z : ℝ, liftCircle L gk z = wallPullback L h b (0, z) k₀) → HolderProfile L 1 ν := by
    intro k₀ gk hgk
    let ι : ℝ → ℝ × ℝ := fun z ↦ (0, z)
    have hι_cd : ContDiff ℝ 1 ι := contDiff_const.prodMk contDiff_id
    have hF : liftCircle L gk = fun z ↦ (EuclideanSpace.proj (𝕜 := ℝ) k₀) (wallPullback L h b (ι z)) :=
      funext hgk
    have hCD : ContDiff ℝ 1 (liftCircle L gk) := by
      rw [hF]
      exact (EuclideanSpace.proj (𝕜 := ℝ) k₀).contDiff.comp
        ((contDiffOn_univ.mp J.contDiffOn).comp hι_cd)
    let df_z : ℝ → ℝ := fun z ↦
      ((continuousMultilinearCurryFin1 ℝ (ℝ × ℝ) Cartesian (J.jet 1 (0, z))) (0, 1)) k₀
    have hDeriv : ∀ z : ℝ, HasDerivAt (liftCircle L gk) (df_z z) z := fun z ↦ by
      have h1 := ((contDiffOn_univ.mp J.contDiffOn).differentiable one_ne_zero (0, z)).hasFDerivAt
      have hι_d : HasDerivAt ι (0, 1) z := (hasDerivAt_const z (0 : ℝ)).prodMk (hasDerivAt_id z)
      have hC := ((EuclideanSpace.proj (𝕜 := ℝ) k₀).hasFDerivAt.comp (0, z) h1).comp_hasDerivAt z hι_d
      have hJ1 : fderiv ℝ (wallPullback L h b) (0, z) =
          continuousMultilinearCurryFin1 ℝ (ℝ × ℝ) Cartesian (J.jet 1 (0, z)) := by
        apply ContinuousLinearMap.ext; intro v
        have hEq := iteratedFDerivWithin_one_apply (𝕜 := ℝ) uniqueDiffWithinAt_univ
          (f := wallPullback L h b) (x := (0, z)) (fun _ ↦ v)
        rw [fderivWithin_univ] at hEq
        rw [← hEq, ← J.agree 1 le_rfl (mem_univ _), continuousMultilinearCurryFin1_apply]
        rfl
      exact (hC.congr_deriv (by rw [hJ1]; rfl)).congr_of_eventuallyEq
        (Eventually.of_forall fun t ↦ by simp [hF, ι])
    have hEd := holderEDist_zero_le_of_real_bounds (L := L) (k := 1) hν₀
      (f := gk) (M := fun j ↦ if j = 0 then M 0 else M 1) (H := H)
      (fun j hj ↦ by split_ifs <;> exact hB.M_nonneg _ (by omega)) hB.H_nonneg
      (fun j hj z ↦ by
        cases j with
        | zero =>
          rw [circleJet, iteratedDeriv_zero, hgk z]
          simp only [↓reduceIte]
          rw [← J.value_eq (mem_univ (0, z))]
          have h1 : |J.value (0, z) k₀| ≤ ‖J.value (0, z)‖ :=
            (Real.norm_eq_abs _).symm.trans_le (PiLp.norm_apply_le _ k₀)
          have h2 : ‖J.value (0, z)‖ ≤ ‖J.jet 0 (0, z)‖ := by
            have hLe := (J.jet 0 (0, z)).le_opNorm Fin.elim0
            rw [Fin.prod_univ_zero, mul_one] at hLe
            exact hLe
          exact h1.trans (h2.trans (hB.jet_le 0 (Nat.zero_le 1) (0, z) (subset_closure (mem_univ _))))
        | succ j =>
          have hj0 : j = 0 := by omega
          subst hj0
          rw [circleJet, iteratedDeriv_one]
          change |deriv (liftCircle L gk) z| ≤ M 1
          rw [(hDeriv z).deriv]
          have h1 : |df_z z| ≤ ‖continuousMultilinearCurryFin1 ℝ (ℝ × ℝ) Cartesian (J.jet 1 (0, z)) (0, 1)‖ := by
            change ‖(continuousMultilinearCurryFin1 ℝ (ℝ × ℝ) Cartesian (J.jet 1 (0, z)) (0, 1)) k₀‖ ≤ _
            exact PiLp.norm_apply_le _ k₀
          have h2 : ‖continuousMultilinearCurryFin1 ℝ (ℝ × ℝ) Cartesian (J.jet 1 (0, z)) (0, 1)‖ ≤
              ‖J.jet 1 (0, z)‖ := by
            have hOp := (continuousMultilinearCurryFin1 ℝ (ℝ × ℝ) Cartesian (J.jet 1 (0, z))).le_opNorm (0, 1)
            have hN01 : ‖((0 : ℝ), (1 : ℝ))‖ = 1 := by simp [Prod.norm_def]
            rw [hN01, mul_one, LinearIsometryEquiv.norm_map] at hOp
            exact hOp
          exact h1.trans (h2.trans (hB.jet_le 1 le_rfl (0, z) (subset_closure (mem_univ _)))))
      (fun z₁ z₂ ↦ by
        rw [circleJet, iteratedDeriv_one]
        change |deriv (liftCircle L gk) z₁ - deriv (liftCircle L gk) z₂| ≤ H * |z₁ - z₂| ^ ν
        rw [(hDeriv z₁).deriv, (hDeriv z₂).deriv]
        have h1 : |df_z z₁ - df_z z₂| ≤
            ‖(continuousMultilinearCurryFin1 ℝ (ℝ × ℝ) Cartesian (J.jet 1 (0, z₁) - J.jet 1 (0, z₂))) (0, 1)‖ := by
          change ‖((continuousMultilinearCurryFin1 ℝ (ℝ × ℝ) Cartesian (J.jet 1 (0, z₁) -
            J.jet 1 (0, z₂))) (0, 1)) k₀‖ ≤ _
          exact PiLp.norm_apply_le _ k₀
        have h2 : ‖(continuousMultilinearCurryFin1 ℝ (ℝ × ℝ) Cartesian (J.jet 1 (0, z₁) -
            J.jet 1 (0, z₂))) (0, 1)‖ ≤ ‖J.jet 1 (0, z₁) - J.jet 1 (0, z₂)‖ := by
          have hOp := (continuousMultilinearCurryFin1 ℝ (ℝ × ℝ) Cartesian
            (J.jet 1 (0, z₁) - J.jet 1 (0, z₂))).le_opNorm (0, 1)
          have hN01 : ‖((0 : ℝ), (1 : ℝ))‖ = 1 := by simp [Prod.norm_def]
          rw [hN01, mul_one, LinearIsometryEquiv.norm_map] at hOp
          exact hOp
        have hDist : dist ((0 : ℝ), z₁) (0, z₂) = |z₁ - z₂| := by
          simp [Prod.dist_eq, Real.dist_eq]
        by_cases hz : z₁ = z₂
        · subst hz; rw [sub_self, abs_zero]
          exact mul_nonneg hB.H_nonneg (Real.rpow_nonneg (abs_nonneg _) _)
        · have hne : ((0 : ℝ), z₁) ≠ (0, z₂) := fun h ↦ hz (Prod.ext_iff.mp h).2
          exact h1.trans (h2.trans ((hB.increment_le (0, z₁) (subset_closure (mem_univ _)) (0, z₂)
            (subset_closure (mem_univ _)) hne).trans_eq (by rw [hDist]))) )
    exact ⟨gk, ⟨hCD, ne_top_of_le_ne_top ENNReal.ofReal_ne_top hEd⟩⟩
  refine ⟨(hProfile 0 g₁ hLift₁, hProfile 2 g₂ hLift₂),
    fun z ↦ ⟨hLift₁ z, hLift₂ z⟩, fun hbEq q hq ↦ ?_⟩
  rcases q with ⟨q₁, q₂⟩
  obtain ⟨z, rfl⟩ := Quotient.exists_rep q₂
  have hSurf : ‖q₁‖ = liftCircle L h z := by
    rw [surface_eq_radiusGraph hc hp] at hq
    exact hq
  have hq_pos : 0 < liftCircle L h z := hp z
  have hUnit : (q₁ 0 / liftCircle L h z) ^ 2 + (q₁ 1 / liftCircle L h z) ^ 2 = 1 := by
    have hSq : q₁ 0 ^ 2 + q₁ 1 ^ 2 = liftCircle L h z ^ 2 := by
      rw [← hSurf, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    field_simp [hq_pos.ne']
    linarith [hSq]
  -- Pick θ with cos θ = q₁ 0 / h(z), sin θ = q₁ 1 / h(z)
  have hCosSin : ∃ θ : ℝ, Real.cos θ = q₁ 0 / liftCircle L h z ∧
      Real.sin θ = q₁ 1 / liftCircle L h z := by
    have ha1 : |q₁ 0 / liftCircle L h z| ≤ 1 :=
      abs_le.mpr ⟨by nlinarith [sq_nonneg (q₁ 1 / liftCircle L h z)],
        by nlinarith [sq_nonneg (q₁ 1 / liftCircle L h z)]⟩
    by_cases hb0 : 0 ≤ q₁ 1 / liftCircle L h z
    · refine ⟨Real.arccos (q₁ 0 / liftCircle L h z), Real.cos_arccos (abs_le.mp ha1).1 (abs_le.mp ha1).2, ?_⟩
      rw [Real.sin_arccos, show 1 - (q₁ 0 / liftCircle L h z) ^ 2 = (q₁ 1 / liftCircle L h z) ^ 2 by linarith,
        Real.sqrt_sq hb0]
    · refine ⟨-Real.arccos (q₁ 0 / liftCircle L h z), ?_, ?_⟩
      · rw [Real.cos_neg, Real.cos_arccos (abs_le.mp ha1).1 (abs_le.mp ha1).2]
      · rw [Real.sin_neg, Real.sin_arccos,
          show 1 - (q₁ 0 / liftCircle L h z) ^ 2 = (q₁ 1 / liftCircle L h z) ^ 2 by linarith,
          Real.sqrt_sq_eq_abs, abs_of_neg (lt_of_not_ge hb0), neg_neg]
  obtain ⟨θ, hCos, hSin⟩ := hCosSin
  let q₀ : PeriodicSpace L := (WithLp.toLp 2 ![liftCircle L h z, 0], (z : AddCircle L))
  have hq₀_surf : q₀ ∈ surface h := by
    rw [surface_eq_radiusGraph hc hp]
    change ‖(WithLp.toLp 2 ![liftCircle L h z, 0] : Transverse)‖ = liftCircle L h z
    rw [← sq_eq_sq₀ (norm_nonneg _) hq_pos.le, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    simp
  have hb1_zero : b q₀ 1 = 0 := by
    have hRef := (hbEq q₀ hq₀_surf).2
    have hId : (WithLp.toLp 2 ![q₀.1 0, -q₀.1 1], q₀.2) = q₀ := by
      ext <;> simp [q₀]
    rw [hId] at hRef
    have hComp := congrArg (fun v : Cartesian ↦ v 1) hRef
    change b q₀ 1 = -b q₀ 1 at hComp
    linarith
  have hRot_pt : (rotateTransverse θ q₀.1, q₀.2) = (q₁, (z : AddCircle L)) := by
    apply Prod.ext
    · ext i; fin_cases i
      · change Real.cos θ * liftCircle L h z - Real.sin θ * 0 = q₁ 0
        rw [mul_zero, sub_zero, hCos]; field_simp [hq_pos.ne']
      · change Real.sin θ * liftCircle L h z + Real.cos θ * 0 = q₁ 1
        rw [mul_zero, add_zero, hSin]; field_simp [hq_pos.ne']
    · rfl
  have hEqRot := (hbEq q₀ hq₀_surf).1 θ
  rw [hRot_pt] at hEqRot
  rw [hEqRot]
  have hq_norm : ‖q₁‖ = liftCircle L h z := hSurf
  simp only [wallFieldOfProfile, hq_norm, hq_pos.ne', ↓reduceIte]
  ext i; fin_cases i
  · change Real.cos θ * b q₀ 0 - Real.sin θ * b q₀ 1 = liftCircle L g₁ z * (q₁ 0 / liftCircle L h z)
    rw [hb1_zero, mul_zero, sub_zero, hCos]
    change (q₁ 0 / liftCircle L h z) * b q₀ 0 = b q₀ 0 * (q₁ 0 / liftCircle L h z)
    ring
  · change Real.sin θ * b q₀ 0 + Real.cos θ * b q₀ 1 = liftCircle L g₁ z * (q₁ 1 / liftCircle L h z)
    rw [hb1_zero, mul_zero, add_zero, hSin]
    change (q₁ 1 / liftCircle L h z) * b q₀ 0 = b q₀ 0 * (q₁ 1 / liftCircle L h z)
    ring
  · change b q₀ 2 = liftCircle L g₂ z
    rfl

end WallSpace

/-! ### 5. Graph-chart bridges between `TubeJetTuple` (`k ≤ 2`) and `HasClosedTubeHolder` -/

section GraphBridge

private def strip (R : ℝ) : Set Cartesian :=
  {x | ‖(WithLp.toLp 2 ![x 0, x 1] : Transverse)‖ ≤ R}

private def transverseProjCLM : Cartesian →L[ℝ] Transverse :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi ![EuclideanSpace.proj 0, EuclideanSpace.proj 1])

private theorem transverseProjCLM_apply (x : Cartesian) :
    transverseProjCLM x = WithLp.toLp 2 ![x 0, x 1] := by
  ext i; fin_cases i <;> rfl

private theorem convex_strip (R : ℝ) : Convex ℝ (strip R) := by
  have hEq : strip R = transverseProjCLM ⁻¹' Metric.closedBall 0 R := by
    ext x; simp [strip, transverseProjCLM_apply, Metric.mem_closedBall, dist_zero_right]
  rw [hEq]
  exact (convex_closedBall 0 R).linear_preimage transverseProjCLM.toLinearMap

private theorem isClosed_strip (R : ℝ) : IsClosed (strip R) := by
  have hEq : strip R = transverseProjCLM ⁻¹' Metric.closedBall 0 R := by
    ext x; simp [strip, transverseProjCLM_apply, Metric.mem_closedBall, dist_zero_right]
  rw [hEq]
  exact Metric.isClosed_closedBall.preimage transverseProjCLM.continuous

private theorem cylinderClosure_eq_strip_one : cylinderClosure = strip 1 := by
  ext x; exact mem_cylinderClosure_iff x

private theorem isCompact_stripSlice {L : ℝ} (hL : 0 < L) (R : ℝ) :
    IsCompact {x : Cartesian | x ∈ strip R ∧ x 2 ∈ Icc 0 L} := by
  let S : Set Cartesian := {x : Cartesian | x ∈ strip R ∧ x 2 ∈ Icc 0 L}
  have hClosed : IsClosed S :=
    (isClosed_strip R).inter (isClosed_Icc.preimage (EuclideanSpace.proj (2 : Fin 3)).continuous)
  have hSub : S ⊆ Metric.closedBall 0 (Real.sqrt (max R 0 ^ 2 + L ^ 2)) := by
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right]
    have h01 : x 0 ^ 2 + x 1 ^ 2 ≤ max R 0 ^ 2 := by
      have hN : ‖(WithLp.toLp 2 ![x 0, x 1] : Transverse)‖ ≤ max R 0 :=
        hx.1.trans (le_max_left _ _)
      have hSq := pow_le_pow_left₀ (norm_nonneg _) hN 2
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two] at hSq
      exact hSq
    have h2 : x 2 ^ 2 ≤ L ^ 2 := by
      have hx2 := hx.2
      nlinarith [hx2.1, hx2.2]
    rw [← Real.sqrt_sq (norm_nonneg x)]
    apply Real.sqrt_le_sqrt
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
    linarith
  exact (isCompact_closedBall (0 : Cartesian) _).of_isClosed_subset hClosed hSub

private theorem periodic_zsmul {L : ℝ} {a : ℝ → ℝ} (ha : ∀ z, a (z + L) = a z)
    (m : ℤ) (z : ℝ) : a (z + (m : ℝ) * L) = a z := by
  have haSub : ∀ t, a (t - L) = a t := fun t ↦ by
    have h := ha (t - L); rw [sub_add_cancel] at h; exact h.symm
  have haNat : ∀ n : ℕ, ∀ t : ℝ, a (t + (n : ℝ) * L) = a t := fun n ↦ by
    induction n with
    | zero => intro t; simp
    | succ n ih =>
      intro t
      rw [show t + ((n + 1 : ℕ) : ℝ) * L = (t + (n : ℝ) * L) + L by push_cast; ring, ha, ih]
  have haNeg : ∀ n : ℕ, ∀ t : ℝ, a (t - ((n + 1 : ℕ) : ℝ) * L) = a t := fun n ↦ by
    induction n with
    | zero => intro t; simpa using haSub t
    | succ n ih =>
      intro t
      rw [show t - ((n + 2 : ℕ) : ℝ) * L = (t - ((n + 1 : ℕ) : ℝ) * L) - L by push_cast; ring,
        haSub, ih]
  cases m with
  | ofNat n => simpa using haNat n z
  | negSucc n =>
    rw [Int.cast_negSucc, neg_mul, ← sub_eq_add_neg]
    exact haNeg n z

private theorem radialMap_add_zsmul {L : ℝ} {a : ℝ → ℝ} (ha : ∀ z, a (z + L) = a z)
    (m : ℤ) (x : Cartesian) :
    radialMap a (x + (m : ℝ) • axialShift L) = radialMap a x + (m : ℝ) • axialShift L := by
  have hx2 : (x + (m : ℝ) • axialShift L) 2 = x 2 + (m : ℝ) * L := by
    simp [axialShift, smul_eq_mul]
  ext i
  fin_cases i
  · change a ((x + (m : ℝ) • axialShift L) 2) * (x + (m : ℝ) • axialShift L) 0 =
      a (x 2) * x 0 + (m : ℝ) * axialShift L 0
    rw [hx2, periodic_zsmul ha m]
    simp [axialShift]
  · change a ((x + (m : ℝ) • axialShift L) 2) * (x + (m : ℝ) • axialShift L) 1 =
      a (x 2) * x 1 + (m : ℝ) * axialShift L 1
    rw [hx2, periodic_zsmul ha m]
    simp [axialShift]
  · change (x + (m : ℝ) • axialShift L) 2 = x 2 + (m : ℝ) * axialShift L 2
    simp [axialShift]

private theorem iteratedFDeriv_comp_add_right {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {n : ℕ} (f : E → F) (c : E) :
    ∀ k ≤ n, ContDiff ℝ n f → ∀ x : E,
      iteratedFDeriv ℝ k (fun y ↦ f (y + c)) x = iteratedFDeriv ℝ k f (x + c)
  | 0, _, _, x => by ext m; simp [iteratedFDeriv_zero_apply]
  | k + 1, hk, hf, x => by
    have ih : (fun y ↦ iteratedFDeriv ℝ k (fun z ↦ f (z + c)) y) =
        fun y ↦ iteratedFDeriv ℝ k f (y + c) :=
      funext (iteratedFDeriv_comp_add_right f c k (Nat.le_of_succ_le hk) hf)
    have hDiff : DifferentiableAt ℝ (iteratedFDeriv ℝ k f) (x + c) :=
      hf.differentiable_iteratedFDeriv (by exact_mod_cast Nat.lt_of_lt_of_le (Nat.lt_succ_self k) hk) (x + c)
    rw [iteratedFDeriv_succ_eq_comp_left, iteratedFDeriv_succ_eq_comp_left]
    dsimp only [Function.comp_apply]
    congr 1
    rw [show (iteratedFDeriv ℝ k fun y ↦ f (y + c)) = fun y ↦ iteratedFDeriv ℝ k f (y + c) from ih]
    exact (hDiff.hasFDerivAt.comp x ((hasFDerivAt_id x).add_const c)).fderiv

private theorem iteratedFDeriv_add_const {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {n : ℕ} (f : E → F) (c : F) :
    ∀ k, 1 ≤ k → k ≤ n → ContDiff ℝ n f → ∀ x : E,
      iteratedFDeriv ℝ k (fun y ↦ f y + c) x = iteratedFDeriv ℝ k f x
  | 0, hk, _, _, _ => absurd hk (by omega)
  | 1, _, hk, hf, x => by
    rw [iteratedFDeriv_succ_eq_comp_left, iteratedFDeriv_succ_eq_comp_left]
    dsimp only [Function.comp_apply]
    have hn0 : (n : ℕ∞ω) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    have hD : DifferentiableAt ℝ f x := hf.differentiable hn0 x
    let e0 : F →L[ℝ] (E [×0]→L[ℝ] F) :=
      (continuousMultilinearCurryFin0 ℝ E F).symm.toLinearIsometry.toContinuousLinearMap
    have hF : fderiv ℝ (iteratedFDeriv ℝ 0 (fun z ↦ f z + c)) x = fderiv ℝ (fun y ↦ e0 (f y + c)) x :=
      congrArg (fun φ ↦ fderiv ℝ φ x) (by ext y m; rfl)
    have hG : fderiv ℝ (iteratedFDeriv ℝ 0 f) x = fderiv ℝ (fun y ↦ e0 (f y)) x :=
      congrArg (fun φ ↦ fderiv ℝ φ x) (by ext y m; rfl)
    have hDF : fderiv ℝ (fun y ↦ e0 (f y + c)) x = fderiv ℝ (fun y ↦ e0 (f y)) x :=
      ((e0.hasFDerivAt.comp x (hD.hasFDerivAt.add_const c)).fderiv).trans
        ((e0.hasFDerivAt.comp x hD.hasFDerivAt).fderiv).symm
    exact congrArg (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin 1 ↦ E) F).symm
      (hF.trans (hDF.trans hG.symm))
  | k + 2, _, hk, hf, x => by
    have ih : (fun y ↦ iteratedFDeriv ℝ (k + 1) (fun z ↦ f z + c) y) =
        fun y ↦ iteratedFDeriv ℝ (k + 1) f y :=
      funext (iteratedFDeriv_add_const f c (k + 1) (by omega) (Nat.le_of_succ_le hk) hf)
    rw [iteratedFDeriv_succ_eq_comp_left, iteratedFDeriv_succ_eq_comp_left]
    dsimp only [Function.comp_apply]
    exact congrArg (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k + 2) ↦ E) F).symm
      (congrArg (fun φ ↦ fderiv ℝ φ x) ih)

private theorem iteratedFDeriv_radialMap_add_zsmul {L : ℝ} {a : ℝ → ℝ}
    (haPer : ∀ z, a (z + L) = a z) (ha3 : ContDiff ℝ 3 a)
    (m : ℤ) {k : ℕ} (hk1 : 1 ≤ k) (hk3 : k ≤ 3) (x : Cartesian) :
    iteratedFDeriv ℝ k (radialMap a) (x + (m : ℝ) • axialShift L) =
      iteratedFDeriv ℝ k (radialMap a) x := by
  have hPhi : ContDiff ℝ 3 (radialMap a) := contDiff_radialMap ha3
  rw [← iteratedFDeriv_comp_add_right (radialMap a) ((m : ℝ) • axialShift L) k hk3 hPhi x]
  have hEq : (fun y ↦ radialMap a (y + (m : ℝ) • axialShift L)) =
      fun y ↦ radialMap a y + (m : ℝ) • axialShift L :=
    funext (radialMap_add_zsmul haPer m)
  rw [hEq]
  exact iteratedFDeriv_add_const (radialMap a) ((m : ℝ) • axialShift L) k hk1 hk3 hPhi x

private theorem radialMap_strip_bounds {L : ℝ} (hL : 0 < L) {a : ℝ → ℝ}
    (haPer : ∀ z, a (z + L) = a z) (ha3 : ContDiff ℝ 3 a) (R : ℝ) :
    ∃ C₁ C₂ C₃ : ℝ, 0 ≤ C₁ ∧ 0 ≤ C₂ ∧ 0 ≤ C₃ ∧
      (∀ x ∈ strip R, ‖fderiv ℝ (radialMap a) x‖ ≤ C₁) ∧
      (∀ x ∈ strip R, ‖fderiv ℝ (fderiv ℝ (radialMap a)) x‖ ≤ C₂) ∧
      (∀ x ∈ strip R, ∀ y ∈ strip R, ‖radialMap a x - radialMap a y‖ ≤ C₁ * ‖x - y‖) ∧
      (∀ x ∈ strip R, ∀ y ∈ strip R,
        ‖fderiv ℝ (radialMap a) x - fderiv ℝ (radialMap a) y‖ ≤ C₂ * ‖x - y‖) ∧
      (∀ x ∈ strip R, ∀ y ∈ strip R,
        ‖fderiv ℝ (fderiv ℝ (radialMap a)) x - fderiv ℝ (fderiv ℝ (radialMap a)) y‖ ≤ C₃ * ‖x - y‖) := by
  have hPhi : ContDiff ℝ 3 (radialMap a) := contDiff_radialMap ha3
  let K : Set Cartesian := {x : Cartesian | x ∈ strip R ∧ x 2 ∈ Icc 0 L}
  have hK : IsCompact K := isCompact_stripSlice hL R
  have hBd : ∀ k : ℕ, 1 ≤ k → k ≤ 3 →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ strip R, ‖iteratedFDeriv ℝ k (radialMap a) x‖ ≤ C := by
    intro k hk1 hk3
    have hCont : Continuous (fun x ↦ ‖iteratedFDeriv ℝ k (radialMap a) x‖) :=
      (hPhi.continuous_iteratedFDeriv (by exact_mod_cast hk3)).norm
    obtain ⟨C, hC⟩ : ∃ C : ℝ, ∀ y ∈ K, ‖iteratedFDeriv ℝ k (radialMap a) y‖ ≤ C := by
      by_cases hNE : K.Nonempty
      · obtain ⟨y₀, _, hy₀⟩ := hK.exists_isMaxOn hNE hCont.continuousOn
        exact ⟨‖iteratedFDeriv ℝ k (radialMap a) y₀‖, fun y hy ↦ hy₀ hy⟩
      · exact ⟨0, fun y hy ↦ absurd ⟨y, hy⟩ hNE⟩
    refine ⟨max C 0, le_max_right _ _, fun x hx ↦ ?_⟩
    let m : ℤ := Int.floor (x 2 / L)
    let y : Cartesian := x + (-m : ℤ) • axialShift L
    have hy_strip : y ∈ strip R := by
      change ‖(WithLp.toLp 2 ![y 0, y 1] : Transverse)‖ ≤ R
      have hEq : (WithLp.toLp 2 ![y 0, y 1] : Transverse) = WithLp.toLp 2 ![x 0, x 1] := by
        ext i; fin_cases i <;> simp [y, axialShift]
      rw [hEq]; exact hx
    have hy_z : y 2 ∈ Icc 0 L := by
      have hy2 : y 2 = x 2 - (m : ℝ) * L := by
        simp [y, axialShift, sub_eq_add_neg]
      rw [hy2]
      have hFl := Int.floor_le (x 2 / L)
      have hLt := Int.lt_floor_add_one (x 2 / L)
      refine ⟨?_, ?_⟩
      · have h1 := mul_le_mul_of_nonneg_right hFl hL.le
        rw [div_mul_cancel₀ _ hL.ne'] at h1
        linarith
      · have h2 := mul_lt_mul_of_pos_right hLt hL
        rw [div_mul_cancel₀ _ hL.ne'] at h2
        linarith
    have hPer := iteratedFDeriv_radialMap_add_zsmul haPer ha3 (-m) hk1 hk3 x
    have hEqX : x = y + (m : ℝ) • axialShift L := by
      ext i; simp [y, zsmul_eq_mul, smul_eq_mul]
    have hY : y = x + ((-m : ℤ) : ℝ) • axialShift L := by
      ext i; simp [y, zsmul_eq_mul, smul_eq_mul]
    calc
      ‖iteratedFDeriv ℝ k (radialMap a) x‖ = ‖iteratedFDeriv ℝ k (radialMap a) y‖ := by
        rw [hY, hPer]
      _ ≤ C := hC y ⟨hy_strip, hy_z⟩
      _ ≤ max C 0 := le_max_left _ _
  obtain ⟨C₁, hC₁, hB₁⟩ := hBd 1 (by decide) (by decide)
  obtain ⟨C₂, hC₂, hB₂⟩ := hBd 2 (by decide) (by decide)
  obtain ⟨C₃, hC₃, hB₃⟩ := hBd 3 (by decide) (by decide)
  have hN1 : ∀ x ∈ strip R, ‖fderiv ℝ (radialMap a) x‖ ≤ C₁ := fun x hx ↦ by
    have h := hB₁ x hx
    have hEq : ‖fderiv ℝ (radialMap a) x‖ = ‖iteratedFDeriv ℝ 1 (radialMap a) x‖ := by
      have h1 : iteratedFDeriv ℝ 1 (radialMap a) x =
          (continuousMultilinearCurryFin1 ℝ Cartesian Cartesian).symm (fderiv ℝ (radialMap a) x) := by
        ext v; simp [iteratedFDeriv_one_apply]
      rw [h1, LinearIsometryEquiv.norm_map]
    rw [hEq]; exact h
  have hN2 : ∀ x ∈ strip R, ‖fderiv ℝ (fderiv ℝ (radialMap a)) x‖ ≤ C₂ := fun x hx ↦ by
    have h := hB₂ x hx
    have hEq1 : iteratedFDeriv ℝ 1 (radialMap a) =
        fun y ↦ (continuousMultilinearCurryFin1 ℝ Cartesian Cartesian).symm (fderiv ℝ (radialMap a) y) := by
      ext y v; simp [iteratedFDeriv_one_apply]
    have hEq2 : ‖fderiv ℝ (fderiv ℝ (radialMap a)) x‖ = ‖iteratedFDeriv ℝ 2 (radialMap a) x‖ := by
      have hI2 : iteratedFDeriv ℝ 2 (radialMap a) x =
          (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin 2 ↦ Cartesian) Cartesian).symm
            (fderiv ℝ (iteratedFDeriv ℝ 1 (radialMap a)) x) :=
        congrFun (iteratedFDeriv_succ_eq_comp_left (𝕜 := ℝ) (f := radialMap a) (n := 1)) x
      rw [hI2, LinearIsometryEquiv.norm_map]
      have hD : fderiv ℝ (iteratedFDeriv ℝ 1 (radialMap a)) x =
          (continuousMultilinearCurryFin1 ℝ Cartesian Cartesian).symm.toLinearIsometry.toContinuousLinearMap.comp
            (fderiv ℝ (fderiv ℝ (radialMap a)) x) := by
        have hDiff : DifferentiableAt ℝ (fderiv ℝ (radialMap a)) x :=
          (hPhi.fderiv_right (m := 1) (by decide)).differentiable (by decide) x
        rw [hEq1]
        exact ((continuousMultilinearCurryFin1 ℝ Cartesian Cartesian).symm.toLinearIsometry.toContinuousLinearMap.hasFDerivAt.comp
          x hDiff.hasFDerivAt).fderiv
      rw [hD]
      apply le_antisymm
      · exact ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v ↦ by
          have hLe := ((continuousMultilinearCurryFin1 ℝ Cartesian Cartesian).symm.toLinearIsometry.toContinuousLinearMap.comp
            (fderiv ℝ (fderiv ℝ (radialMap a)) x)).le_opNorm v
          simpa using hLe
      · exact (ContinuousLinearMap.opNorm_comp_le _ _).trans (by simp)
    rw [hEq2]; exact h
  have hN3 : ∀ x ∈ strip R, ‖fderiv ℝ (iteratedFDeriv ℝ 2 (radialMap a)) x‖ ≤ C₃ := fun x hx ↦ by
    have h := hB₃ x hx
    have hI3 : iteratedFDeriv ℝ 3 (radialMap a) x =
        (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin 3 ↦ Cartesian) Cartesian).symm
          (fderiv ℝ (iteratedFDeriv ℝ 2 (radialMap a)) x) :=
      congrFun (iteratedFDeriv_succ_eq_comp_left (𝕜 := ℝ) (f := radialMap a) (n := 2)) x
    have hEq : ‖fderiv ℝ (iteratedFDeriv ℝ 2 (radialMap a)) x‖ =
        ‖iteratedFDeriv ℝ 3 (radialMap a) x‖ := by
      rw [hI3, LinearIsometryEquiv.norm_map]
    rw [hEq]; exact h
  have hL0 : ∀ x ∈ strip R, ∀ y ∈ strip R, ‖radialMap a x - radialMap a y‖ ≤ C₁ * ‖x - y‖ := by
    intro x hx y hy
    simpa only [dist_eq_norm] using (convex_strip R).norm_image_sub_le_of_norm_fderiv_le
      (fun z _ ↦ hPhi.differentiable (by decide) z)
      (fun z hz ↦ hN1 z hz) hy hx
  have hL1 : ∀ x ∈ strip R, ∀ y ∈ strip R,
      ‖fderiv ℝ (radialMap a) x - fderiv ℝ (radialMap a) y‖ ≤ C₂ * ‖x - y‖ := by
    intro x hx y hy
    have hDiff : ∀ z, DifferentiableAt ℝ (fderiv ℝ (radialMap a)) z := fun z ↦
      (hPhi.fderiv_right (m := 1) (by decide)).differentiable (by decide) z
    simpa only [dist_eq_norm] using (convex_strip R).norm_image_sub_le_of_norm_fderiv_le
      (fun z _ ↦ hDiff z) (fun z hz ↦ hN2 z hz) hy hx
  have hL2 : ∀ x ∈ strip R, ∀ y ∈ strip R,
      ‖fderiv ℝ (fderiv ℝ (radialMap a)) x - fderiv ℝ (fderiv ℝ (radialMap a)) y‖ ≤ C₃ * ‖x - y‖ := by
    intro x hx y hy
    have hDiff : ∀ z, DifferentiableAt ℝ (iteratedFDeriv ℝ 2 (radialMap a)) z := fun z ↦
      hPhi.differentiable_iteratedFDeriv (by norm_num) z
    have hM := (convex_strip R).norm_image_sub_le_of_norm_fderiv_le
      (fun z _ ↦ hDiff z) (fun z hz ↦ hN3 z hz) hy hx
    refine (ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hC₃ (norm_nonneg _)) fun v ↦ ?_)
    refine ContinuousLinearMap.opNorm_le_bound _
      (mul_nonneg (mul_nonneg hC₃ (norm_nonneg _)) (norm_nonneg _)) fun w ↦ ?_
    have hEqVW : (fderiv ℝ (fderiv ℝ (radialMap a)) x - fderiv ℝ (fderiv ℝ (radialMap a)) y) v w =
        (iteratedFDeriv ℝ 2 (radialMap a) x - iteratedFDeriv ℝ 2 (radialMap a) y) ![v, w] := by
      simp [iteratedFDeriv_two_apply]
    rw [hEqVW]
    have hOp := (iteratedFDeriv ℝ 2 (radialMap a) x - iteratedFDeriv ℝ 2 (radialMap a) y).le_opNorm ![v, w]
    have hProd : (∏ i : Fin 2, ‖![v, w] i‖) = ‖v‖ * ‖w‖ := by simp [Fin.prod_univ_two]
    rw [hProd] at hOp
    exact hOp.trans ((mul_le_mul_of_nonneg_right hM (mul_nonneg (norm_nonneg v) (norm_nonneg w))).trans_eq
      (by ring))
  exact ⟨C₁, C₂, C₃, hC₁, hC₂, hC₃, hN1, hN2, hL0, hL1, hL2⟩

private theorem rpow_bound_of_lipschitz_and_sup {ν B K d u_norm : ℝ}
    (hν₀ : 0 ≤ ν) (hν₁ : ν ≤ 1) (hB : 0 ≤ B) (hK : 0 ≤ K) (hd : 0 ≤ d)
    (hSup : u_norm ≤ B) (hLip : u_norm ≤ K * d) :
    u_norm ≤ max K B * d ^ ν := by
  by_cases hd1 : d ≤ 1
  · have hdPow : d ≤ d ^ ν := by
      rcases eq_or_lt_of_le hd with rfl | hdPos
      · positivity
      · simpa using Real.rpow_le_rpow_of_exponent_ge hdPos hd1 hν₁
    exact hLip.trans ((mul_le_mul_of_nonneg_left hdPow hK).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hd _)))
  · have hd1' : 1 ≤ d := (not_le.mp hd1).le
    have h1Pow : 1 ≤ d ^ ν := Real.one_le_rpow hd1' hν₀
    exact hSup.trans ((le_mul_of_one_le_right hB h1Pow).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hd _)))

private theorem convex_cylinderTube : Convex ℝ cylinderTube := by
  have hEq : cylinderTube = transverseProjCLM ⁻¹' Metric.ball 0 1 := by
    ext x
    simp only [cylinderTube, graphTube, Set.mem_ofPred_eq, mem_preimage, Metric.mem_ball,
      dist_zero_right, transverseProjCLM_apply]
    have hEqT : ∀ u v : Transverse, (∀ i : Fin 2, u i = v i) → (‖u‖ < 1 ↔ ‖v‖ < 1) := by
      intro u v huv; rw [show u = v from PiLp.ext huv]
    exact hEqT _ _ (fun i ↦ by fin_cases i <;> rfl)
  rw [hEq]
  exact (convex_ball (0 : Transverse) 1).linear_preimage transverseProjCLM.toLinearMap

private theorem cylHolder_of_fderiv_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Cartesian → E} {ν B K : ℝ} (hν₀ : 0 ≤ ν) (hν₁ : ν ≤ 1) (hB : 0 ≤ B) (hK : 0 ≤ K)
    (hfCont : ContinuousOn f cylinderClosure)
    (hfDiff : ∀ x ∈ cylinderTube, DifferentiableAt ℝ f x)
    (hfSup : ∀ x ∈ cylinderClosure, ‖f x‖ ≤ B)
    (hfDeriv : ∀ x ∈ cylinderTube, ‖fderiv ℝ f x‖ ≤ K)
    {x y : Cartesian} (hx : x ∈ cylinderClosure) (hy : y ∈ cylinderClosure) :
    ‖f x - f y‖ ≤ max K (2 * B) * dist x y ^ ν := by
  have hTubeLip : ∀ a ∈ cylinderTube, ∀ b ∈ cylinderTube, ‖f a - f b‖ ≤ K * ‖a - b‖ := by
    intro a ha b hb
    simpa only [dist_eq_norm] using convex_cylinderTube.norm_image_sub_le_of_norm_fderiv_le
      (fun z hz ↦ hfDiff z hz) (fun z hz ↦ hfDeriv z hz) hb ha
  have hApprox : ∀ z ∈ cylinderClosure, ∃ seq : ℕ → Cartesian,
      (∀ n, seq n ∈ cylinderTube) ∧ Tendsto seq atTop (𝓝 z) := by
    intro z hz
    rw [mem_cylinderClosure_iff] at hz
    let t : ℕ → ℝ := fun n ↦ 1 - 1 / ((n : ℝ) + 2)
    let seq : ℕ → Cartesian := fun n ↦ WithLp.toLp 2 ![t n * z 0, t n * z 1, z 2]
    refine ⟨seq, fun n ↦ ?_, ?_⟩
    · have ht0 : 0 ≤ t n := by
        dsimp only [t]
        have h1 : (1 : ℝ) / ((n : ℝ) + 2) ≤ 1 := by
          rw [div_le_one (by positivity)]; linarith
        linarith
      have ht1 : t n < 1 := by
        dsimp only [t]
        have : 0 < (1 : ℝ) / ((n : ℝ) + 2) := by positivity
        linarith
      change ‖(WithLp.toLp 2 ![(seq n) 0, (seq n) 1] : Transverse)‖ < 1
      have hEq : (WithLp.toLp 2 ![(seq n) 0, (seq n) 1] : Transverse) =
          t n • (WithLp.toLp 2 ![z 0, z 1] : Transverse) := by
        ext i; fin_cases i <;> simp [seq]
      rw [hEq, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht0]
      exact (mul_le_of_le_one_right ht0 hz).trans_lt ht1
    · have htLim : Tendsto t atTop (𝓝 (1 : ℝ)) := by
        simpa [t, add_assoc, one_add_one_eq_two] using (tendsto_const_nhds (x := (1 : ℝ))).sub
          (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1))
      have hPi : Tendsto (fun n ↦ ![t n * z 0, t n * z 1, z 2]) atTop (𝓝 ![z 0, z 1, z 2]) := by
        rw [tendsto_pi_nhds]
        intro i; fin_cases i
        · simpa using htLim.mul_const (z 0)
        · simpa using htLim.mul_const (z 1)
        · exact tendsto_const_nhds
      have hToLp : (WithLp.toLp 2 ![z 0, z 1, z 2] : Cartesian) = z := by
        ext i; fin_cases i <;> rfl
      rw [← hToLp]
      exact (PiLp.continuous_toLp 2 (fun _ : Fin 3 ↦ ℝ)).continuousAt.tendsto.comp hPi
  obtain ⟨sx, hsx_mem, hsx_lim⟩ := hApprox x hx
  obtain ⟨sy, hsy_mem, hsy_lim⟩ := hApprox y hy
  have hFx : Tendsto (fun n ↦ f (sx n)) atTop (𝓝 (f x)) :=
    (hfCont.continuousWithinAt hx).tendsto.comp
      (tendsto_nhdsWithin_iff.mpr ⟨hsx_lim, Eventually.of_forall fun n ↦ subset_closure (hsx_mem n)⟩)
  have hFy : Tendsto (fun n ↦ f (sy n)) atTop (𝓝 (f y)) :=
    (hfCont.continuousWithinAt hy).tendsto.comp
      (tendsto_nhdsWithin_iff.mpr ⟨hsy_lim, Eventually.of_forall fun n ↦ subset_closure (hsy_mem n)⟩)
  have hLipCl : ‖f x - f y‖ ≤ K * ‖x - y‖ := by
    refine le_of_tendsto_of_tendsto (hFx.sub hFy).norm
      (tendsto_const_nhds.mul (hsx_lim.sub hsy_lim).norm)
      (Eventually.of_forall fun n ↦ hTubeLip (sx n) (hsx_mem n) (sy n) (hsy_mem n))
  have hSupDiff : ‖f x - f y‖ ≤ 2 * B :=
    (norm_sub_le _ _).trans (by linarith [hfSup x hx, hfSup y hy])
  rw [dist_eq_norm]
  exact rpow_bound_of_lipschitz_and_sup hν₀ hν₁ (by positivity) hK (norm_nonneg _) hSupDiff hLipCl

private def jet2OfComp {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (J1 : SpatialJet Cartesian F 1) (J2 : SpatialJet Cartesian F 2)
    (A : Cartesian →L[ℝ] Cartesian) (B : Cartesian →L[ℝ] Cartesian →L[ℝ] Cartesian) :
    SpatialJet Cartesian F 2 :=
  MultilinearMap.mkContinuous
    { toFun := fun v ↦ J2 (fun i ↦ A (v i)) + J1 (fun _ ↦ B (v 0) (v 1))
      map_update_add' := fun v i x y ↦ by
        fin_cases i
        · change (J2 (fun j ↦ A (Function.update v 0 (x + y) j)) +
              J1 (fun _ ↦ B (Function.update v 0 (x + y) 0) (Function.update v 0 (x + y) 1))) =
            (J2 (fun j ↦ A (Function.update v 0 x j)) +
              J1 (fun _ ↦ B (Function.update v 0 x 0) (Function.update v 0 x 1))) +
            (J2 (fun j ↦ A (Function.update v 0 y j)) +
              J1 (fun _ ↦ B (Function.update v 0 y 0) (Function.update v 0 y 1)))
          have hJ2 : J2 (fun j ↦ A (Function.update v 0 (x + y) j)) =
              J2 (fun j ↦ A (Function.update v 0 x j)) + J2 (fun j ↦ A (Function.update v 0 y j)) := by
            have hL := J2.map_update_add (fun j ↦ A (v j)) 0 (A x) (A y)
            have h0 : Function.update (fun j ↦ A (v j)) 0 (A x + A y) =
                fun j ↦ A (Function.update v 0 (x + y) j) := by
              ext j; fin_cases j <;> simp
            have h1 : Function.update (fun j ↦ A (v j)) 0 (A x) =
                fun j ↦ A (Function.update v 0 x j) := by
              ext j; fin_cases j <;> simp
            have h2 : Function.update (fun j ↦ A (v j)) 0 (A y) =
                fun j ↦ A (Function.update v 0 y j) := by
              ext j; fin_cases j <;> simp
            rwa [h0, h1, h2] at hL
          have hJ1 : J1 (fun _ ↦ B (Function.update v 0 (x + y) 0) (Function.update v 0 (x + y) 1)) =
              J1 (fun _ ↦ B (Function.update v 0 x 0) (Function.update v 0 x 1)) +
              J1 (fun _ ↦ B (Function.update v 0 y 0) (Function.update v 0 y 1)) := by
            simp only [Function.update_self, Function.update_of_ne (by simp : (1 : Fin 2) ≠ 0),
              map_add, add_apply]
            have hFn : ∀ w : Cartesian,
                (fun _ : Fin 1 ↦ w) = Function.update (fun _ : Fin 1 ↦ (0 : Cartesian)) 0 w :=
              fun w ↦ funext fun k ↦ by fin_cases k; simp
            rw [hFn (B x (v 1) + B y (v 1)), hFn (B x (v 1)), hFn (B y (v 1))]
            exact J1.map_update_add _ 0 _ _
          rw [hJ2, hJ1]; abel
        · change (J2 (fun j ↦ A (Function.update v 1 (x + y) j)) +
              J1 (fun _ ↦ B (Function.update v 1 (x + y) 0) (Function.update v 1 (x + y) 1))) =
            (J2 (fun j ↦ A (Function.update v 1 x j)) +
              J1 (fun _ ↦ B (Function.update v 1 x 0) (Function.update v 1 x 1))) +
            (J2 (fun j ↦ A (Function.update v 1 y j)) +
              J1 (fun _ ↦ B (Function.update v 1 y 0) (Function.update v 1 y 1)))
          have hJ2 : J2 (fun j ↦ A (Function.update v 1 (x + y) j)) =
              J2 (fun j ↦ A (Function.update v 1 x j)) + J2 (fun j ↦ A (Function.update v 1 y j)) := by
            have hL := J2.map_update_add (fun j ↦ A (v j)) 1 (A x) (A y)
            have h0 : Function.update (fun j ↦ A (v j)) 1 (A x + A y) =
                fun j ↦ A (Function.update v 1 (x + y) j) := by
              ext j; fin_cases j <;> simp
            have h1 : Function.update (fun j ↦ A (v j)) 1 (A x) =
                fun j ↦ A (Function.update v 1 x j) := by
              ext j; fin_cases j <;> simp
            have h2 : Function.update (fun j ↦ A (v j)) 1 (A y) =
                fun j ↦ A (Function.update v 1 y j) := by
              ext j; fin_cases j <;> simp
            rwa [h0, h1, h2] at hL
          have hJ1 : J1 (fun _ ↦ B (Function.update v 1 (x + y) 0) (Function.update v 1 (x + y) 1)) =
              J1 (fun _ ↦ B (Function.update v 1 x 0) (Function.update v 1 x 1)) +
              J1 (fun _ ↦ B (Function.update v 1 y 0) (Function.update v 1 y 1)) := by
            simp only [Function.update_self, Function.update_of_ne (by simp : (0 : Fin 2) ≠ 1), map_add]
            have hFn : ∀ w : Cartesian,
                (fun _ : Fin 1 ↦ w) = Function.update (fun _ : Fin 1 ↦ (0 : Cartesian)) 0 w :=
              fun w ↦ funext fun k ↦ by fin_cases k; simp
            rw [hFn (B (v 0) x + B (v 0) y), hFn (B (v 0) x), hFn (B (v 0) y)]
            exact J1.map_update_add _ 0 _ _
          rw [hJ2, hJ1]; abel
      map_update_smul' := fun v i c x ↦ by
        fin_cases i
        · change (J2 (fun j ↦ A (Function.update v 0 (c • x) j)) +
              J1 (fun _ ↦ B (Function.update v 0 (c • x) 0) (Function.update v 0 (c • x) 1))) =
            c • (J2 (fun j ↦ A (Function.update v 0 x j)) +
              J1 (fun _ ↦ B (Function.update v 0 x 0) (Function.update v 0 x 1)))
          have hJ2 : J2 (fun j ↦ A (Function.update v 0 (c • x) j)) =
              c • J2 (fun j ↦ A (Function.update v 0 x j)) := by
            have hL := J2.map_update_smul (fun j ↦ A (v j)) 0 c (A x)
            have h0 : Function.update (fun j ↦ A (v j)) 0 (c • A x) =
                fun j ↦ A (Function.update v 0 (c • x) j) := by
              ext j; fin_cases j <;> simp
            have h1 : Function.update (fun j ↦ A (v j)) 0 (A x) =
                fun j ↦ A (Function.update v 0 x j) := by
              ext j; fin_cases j <;> simp
            rwa [h0, h1] at hL
          have hJ1 : J1 (fun _ ↦ B (Function.update v 0 (c • x) 0) (Function.update v 0 (c • x) 1)) =
              c • J1 (fun _ ↦ B (Function.update v 0 x 0) (Function.update v 0 x 1)) := by
            simp only [Function.update_self, Function.update_of_ne (by simp : (1 : Fin 2) ≠ 0),
              map_smul, smul_apply]
            have hFn : ∀ w : Cartesian,
                (fun _ : Fin 1 ↦ w) = Function.update (fun _ : Fin 1 ↦ (0 : Cartesian)) 0 w :=
              fun w ↦ funext fun k ↦ by fin_cases k; simp
            rw [hFn (c • B x (v 1)), hFn (B x (v 1))]
            exact J1.map_update_smul _ 0 _ _
          rw [hJ2, hJ1, smul_add]
        · change (J2 (fun j ↦ A (Function.update v 1 (c • x) j)) +
              J1 (fun _ ↦ B (Function.update v 1 (c • x) 0) (Function.update v 1 (c • x) 1))) =
            c • (J2 (fun j ↦ A (Function.update v 1 x j)) +
              J1 (fun _ ↦ B (Function.update v 1 x 0) (Function.update v 1 x 1)))
          have hJ2 : J2 (fun j ↦ A (Function.update v 1 (c • x) j)) =
              c • J2 (fun j ↦ A (Function.update v 1 x j)) := by
            have hL := J2.map_update_smul (fun j ↦ A (v j)) 1 c (A x)
            have h0 : Function.update (fun j ↦ A (v j)) 1 (c • A x) =
                fun j ↦ A (Function.update v 1 (c • x) j) := by
              ext j; fin_cases j <;> simp
            have h1 : Function.update (fun j ↦ A (v j)) 1 (A x) =
                fun j ↦ A (Function.update v 1 x j) := by
              ext j; fin_cases j <;> simp
            rwa [h0, h1] at hL
          have hJ1 : J1 (fun _ ↦ B (Function.update v 1 (c • x) 0) (Function.update v 1 (c • x) 1)) =
              c • J1 (fun _ ↦ B (Function.update v 1 x 0) (Function.update v 1 x 1)) := by
            simp only [Function.update_self, Function.update_of_ne (by simp : (0 : Fin 2) ≠ 1), map_smul]
            have hFn : ∀ w : Cartesian,
                (fun _ : Fin 1 ↦ w) = Function.update (fun _ : Fin 1 ↦ (0 : Cartesian)) 0 w :=
              fun w ↦ funext fun k ↦ by fin_cases k; simp
            rw [hFn (c • B (v 0) x), hFn (B (v 0) x)]
            exact J1.map_update_smul _ 0 _ _
          rw [hJ2, hJ1, smul_add] }
    (‖J2‖ * ‖A‖ ^ 2 + ‖J1‖ * ‖B‖) fun v ↦ by
      have h1 : ‖J2 (fun i ↦ A (v i))‖ ≤ ‖J2‖ * ‖A‖ ^ 2 * ∏ i, ‖v i‖ := by
        calc
          ‖J2 (fun i ↦ A (v i))‖ ≤ ‖J2‖ * ∏ i, ‖A (v i)‖ := J2.le_opNorm _
          _ ≤ ‖J2‖ * ∏ i, (‖A‖ * ‖v i‖) :=
            mul_le_mul_of_nonneg_left (Finset.prod_le_prod (fun _ _ ↦ norm_nonneg _)
              (fun i _ ↦ A.le_opNorm (v i))) (norm_nonneg _)
          _ = ‖J2‖ * ‖A‖ ^ 2 * ∏ i, ‖v i‖ := by simp [Fin.prod_univ_two]; ring
      have h2 : ‖J1 (fun _ ↦ B (v 0) (v 1))‖ ≤ ‖J1‖ * ‖B‖ * ∏ i, ‖v i‖ := by
        calc
          ‖J1 (fun _ ↦ B (v 0) (v 1))‖ ≤ ‖J1‖ * ∏ _i : Fin 1, ‖B (v 0) (v 1)‖ := J1.le_opNorm _
          _ = ‖J1‖ * ‖B (v 0) (v 1)‖ := by simp
          _ ≤ ‖J1‖ * (‖B‖ * ‖v 0‖ * ‖v 1‖) := by
            refine mul_le_mul_of_nonneg_left ((B.le_opNorm₂ (v 0) (v 1)).trans_eq ?_) (norm_nonneg _)
            ring
          _ = ‖J1‖ * ‖B‖ * ∏ i, ‖v i‖ := by simp [Fin.prod_univ_two]; ring
      calc
        ‖J2 (fun i ↦ A (v i)) + J1 (fun _ ↦ B (v 0) (v 1))‖
            ≤ ‖J2 (fun i ↦ A (v i))‖ + ‖J1 (fun _ ↦ B (v 0) (v 1))‖ := norm_add_le _ _
        _ ≤ ‖J2‖ * ‖A‖ ^ 2 * ∏ i, ‖v i‖ + ‖J1‖ * ‖B‖ * ∏ i, ‖v i‖ := add_le_add h1 h2
        _ = (‖J2‖ * ‖A‖ ^ 2 + ‖J1‖ * ‖B‖) * ∏ i, ‖v i‖ := by ring

private theorem jet2OfComp_apply {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (J1 : SpatialJet Cartesian F 1) (J2 : SpatialJet Cartesian F 2)
    (A : Cartesian →L[ℝ] Cartesian) (B : Cartesian →L[ℝ] Cartesian →L[ℝ] Cartesian)
    (v : Fin 2 → Cartesian) :
    jet2OfComp J1 J2 A B v = J2 (fun i ↦ A (v i)) + J1 (fun _ ↦ B (v 0) (v 1)) := by
  simp [jet2OfComp]

private theorem norm_jet2OfComp_le {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (J1 : SpatialJet Cartesian F 1) (J2 : SpatialJet Cartesian F 2)
    (A : Cartesian →L[ℝ] Cartesian) (B : Cartesian →L[ℝ] Cartesian →L[ℝ] Cartesian) :
    ‖jet2OfComp J1 J2 A B‖ ≤ ‖J2‖ * ‖A‖ ^ 2 + ‖J1‖ * ‖B‖ :=
  MultilinearMap.mkContinuous_norm_le _ (by positivity) _

private theorem jet2OfComp_sub_le {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (J1x J1y : SpatialJet Cartesian F 1) (J2x J2y : SpatialJet Cartesian F 2)
    (Ax Ay : Cartesian →L[ℝ] Cartesian) (Bx By : Cartesian →L[ℝ] Cartesian →L[ℝ] Cartesian) :
    ‖jet2OfComp J1x J2x Ax Bx - jet2OfComp J1y J2y Ay By‖ ≤
      ‖J2x - J2y‖ * ‖Ax‖ ^ 2 + ‖J2y‖ * (‖Ax‖ + ‖Ay‖) * ‖Ax - Ay‖ +
        ‖J1x - J1y‖ * ‖Bx‖ + ‖J1y‖ * ‖Bx - By‖ := by
  refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun v ↦ ?_
  have hDiff : (jet2OfComp J1x J2x Ax Bx - jet2OfComp J1y J2y Ay By) v =
      (J2x - J2y) (fun i ↦ Ax (v i)) +
        J2y ![Ax (v 0) - Ay (v 0), Ax (v 1)] +
        J2y ![Ay (v 0), Ax (v 1) - Ay (v 1)] +
        (J1x - J1y) (fun _ ↦ Bx (v 0) (v 1)) +
        J1y (fun _ ↦ (Bx - By) (v 0) (v 1)) := by
    rw [sub_apply, jet2OfComp_apply, jet2OfComp_apply]
    have hVxy : (fun i ↦ Ax (v i)) = ![Ax (v 0), Ax (v 1)] := by ext i; fin_cases i <;> rfl
    have hVyy : (fun i ↦ Ay (v i)) = ![Ay (v 0), Ay (v 1)] := by ext i; fin_cases i <;> rfl
    have hS1 : J2y ![Ax (v 0), Ax (v 1)] - J2y ![Ay (v 0), Ax (v 1)] =
        J2y ![Ax (v 0) - Ay (v 0), Ax (v 1)] := by
      have hU : ∀ z : Cartesian, ![z, Ax (v 1)] = Function.update ![0, Ax (v 1)] 0 z := fun z ↦ by
        ext i; fin_cases i <;> rfl
      rw [hU (Ax (v 0)), hU (Ay (v 0)), hU (Ax (v 0) - Ay (v 0)), ← J2y.map_update_sub]
    have hS2 : J2y ![Ay (v 0), Ax (v 1)] - J2y ![Ay (v 0), Ay (v 1)] =
        J2y ![Ay (v 0), Ax (v 1) - Ay (v 1)] := by
      have hU : ∀ z : Cartesian, ![Ay (v 0), z] = Function.update ![Ay (v 0), 0] 1 z := fun z ↦ by
        ext i; fin_cases i <;> rfl
      rw [hU (Ax (v 1)), hU (Ay (v 1)), hU (Ax (v 1) - Ay (v 1)), ← J2y.map_update_sub]
    have hSubJ : (J2x - J2y) (fun i ↦ Ax (v i)) =
        J2x ![Ax (v 0), Ax (v 1)] - J2y ![Ax (v 0), Ax (v 1)] := by
      rw [hVxy]; rfl
    have hSub1 : (J1x - J1y) (fun _ ↦ Bx (v 0) (v 1)) =
        J1x (fun _ ↦ Bx (v 0) (v 1)) - J1y (fun _ ↦ Bx (v 0) (v 1)) := rfl
    have hSubB : J1y (fun _ ↦ (Bx - By) (v 0) (v 1)) =
        J1y (fun _ ↦ Bx (v 0) (v 1) - By (v 0) (v 1)) := rfl
    have hJ1Diff : J1y (fun _ ↦ Bx (v 0) (v 1)) - J1y (fun _ ↦ By (v 0) (v 1)) =
        J1y (fun _ ↦ Bx (v 0) (v 1) - By (v 0) (v 1)) := by
      have hU : ∀ z : Cartesian, (fun _ : Fin 1 ↦ z) = Function.update (fun _ ↦ 0) 0 z := fun z ↦ by
        ext i; fin_cases i; rfl
      rw [hU (Bx (v 0) (v 1)), hU (By (v 0) (v 1)), hU (Bx (v 0) (v 1) - By (v 0) (v 1)),
        ← J1y.map_update_sub]
    rw [hSubJ, hSub1, hSubB, ← hJ1Diff, ← hS1, ← hS2, hVxy, hVyy]
    abel
  rw [hDiff]
  have hP : (∏ i : Fin 2, ‖v i‖) = ‖v 0‖ * ‖v 1‖ := by simp [Fin.prod_univ_two]
  have hn1 : ‖(J2x - J2y) (fun i ↦ Ax (v i))‖ ≤ ‖J2x - J2y‖ * ‖Ax‖ ^ 2 * (‖v 0‖ * ‖v 1‖) := by
    refine ((J2x - J2y).le_opNorm _).trans ?_
    have hPr : (∏ i : Fin 2, ‖Ax (v i)‖) ≤ ‖Ax‖ ^ 2 * (‖v 0‖ * ‖v 1‖) := by
      rw [Fin.prod_univ_two]
      have ha0 := Ax.le_opNorm (v 0)
      have ha1 := Ax.le_opNorm (v 1)
      exact (mul_le_mul ha0 ha1 (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).trans_eq
        (by ring)
    exact (mul_le_mul_of_nonneg_left hPr (norm_nonneg _)).trans_eq (by ring)
  have hn2 : ‖J2y ![Ax (v 0) - Ay (v 0), Ax (v 1)]‖ ≤
      ‖J2y‖ * ‖Ax‖ * ‖Ax - Ay‖ * (‖v 0‖ * ‖v 1‖) := by
    refine (J2y.le_opNorm _).trans ?_
    have hPr : (∏ i : Fin 2, ‖![Ax (v 0) - Ay (v 0), Ax (v 1)] i‖) ≤
        ‖Ax‖ * ‖Ax - Ay‖ * (‖v 0‖ * ‖v 1‖) := by
      rw [Fin.prod_univ_two]
      have h0 : ‖Ax (v 0) - Ay (v 0)‖ ≤ ‖Ax - Ay‖ * ‖v 0‖ := (Ax - Ay).le_opNorm (v 0)
      have h1 : ‖Ax (v 1)‖ ≤ ‖Ax‖ * ‖v 1‖ := Ax.le_opNorm (v 1)
      exact (mul_le_mul h0 h1 (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).trans_eq
        (by ring)
    exact (mul_le_mul_of_nonneg_left hPr (norm_nonneg _)).trans_eq (by ring)
  have hn3 : ‖J2y ![Ay (v 0), Ax (v 1) - Ay (v 1)]‖ ≤
      ‖J2y‖ * ‖Ay‖ * ‖Ax - Ay‖ * (‖v 0‖ * ‖v 1‖) := by
    refine (J2y.le_opNorm _).trans ?_
    have hPr : (∏ i : Fin 2, ‖![Ay (v 0), Ax (v 1) - Ay (v 1)] i‖) ≤
        ‖Ay‖ * ‖Ax - Ay‖ * (‖v 0‖ * ‖v 1‖) := by
      rw [Fin.prod_univ_two]
      have h0 : ‖Ay (v 0)‖ ≤ ‖Ay‖ * ‖v 0‖ := Ay.le_opNorm (v 0)
      have h1 : ‖Ax (v 1) - Ay (v 1)‖ ≤ ‖Ax - Ay‖ * ‖v 1‖ := (Ax - Ay).le_opNorm (v 1)
      exact (mul_le_mul h0 h1 (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).trans_eq
        (by ring)
    exact (mul_le_mul_of_nonneg_left hPr (norm_nonneg _)).trans_eq (by ring)
  have hn4 : ‖(J1x - J1y) (fun _ ↦ Bx (v 0) (v 1))‖ ≤
      ‖J1x - J1y‖ * ‖Bx‖ * (‖v 0‖ * ‖v 1‖) := by
    refine ((J1x - J1y).le_opNorm _).trans ?_
    have hPr : (∏ _i : Fin 1, ‖Bx (v 0) (v 1)‖) ≤ ‖Bx‖ * (‖v 0‖ * ‖v 1‖) := by
      rw [Fin.prod_univ_one]
      exact (Bx.le_opNorm₂ (v 0) (v 1)).trans_eq (by ring)
    exact (mul_le_mul_of_nonneg_left hPr (norm_nonneg _)).trans_eq (by ring)
  have hn5 : ‖J1y (fun _ ↦ (Bx - By) (v 0) (v 1))‖ ≤
      ‖J1y‖ * ‖Bx - By‖ * (‖v 0‖ * ‖v 1‖) := by
    refine (J1y.le_opNorm _).trans ?_
    have hPr : (∏ _i : Fin 1, ‖(Bx - By) (v 0) (v 1)‖) ≤ ‖Bx - By‖ * (‖v 0‖ * ‖v 1‖) := by
      rw [Fin.prod_univ_one]
      exact ((Bx - By).le_opNorm₂ (v 0) (v 1)).trans_eq (by ring)
    exact (mul_le_mul_of_nonneg_left hPr (norm_nonneg _)).trans_eq (by ring)
  have hTri : ‖(J2x - J2y) (fun i ↦ Ax (v i)) +
      J2y ![Ax (v 0) - Ay (v 0), Ax (v 1)] +
      J2y ![Ay (v 0), Ax (v 1) - Ay (v 1)] +
      (J1x - J1y) (fun _ ↦ Bx (v 0) (v 1)) +
      J1y (fun _ ↦ (Bx - By) (v 0) (v 1))‖ ≤
      ‖(J2x - J2y) (fun i ↦ Ax (v i))‖ +
      ‖J2y ![Ax (v 0) - Ay (v 0), Ax (v 1)]‖ +
      ‖J2y ![Ay (v 0), Ax (v 1) - Ay (v 1)]‖ +
      ‖(J1x - J1y) (fun _ ↦ Bx (v 0) (v 1))‖ +
      ‖J1y (fun _ ↦ (Bx - By) (v 0) (v 1))‖ := by
    have t1 := norm_add_le ((J2x - J2y) (fun i ↦ Ax (v i)) +
      J2y ![Ax (v 0) - Ay (v 0), Ax (v 1)] +
      J2y ![Ay (v 0), Ax (v 1) - Ay (v 1)] +
      (J1x - J1y) (fun _ ↦ Bx (v 0) (v 1))) (J1y (fun _ ↦ (Bx - By) (v 0) (v 1)))
    have t2 := norm_add_le ((J2x - J2y) (fun i ↦ Ax (v i)) +
      J2y ![Ax (v 0) - Ay (v 0), Ax (v 1)] +
      J2y ![Ay (v 0), Ax (v 1) - Ay (v 1)])
      ((J1x - J1y) (fun _ ↦ Bx (v 0) (v 1)))
    have t3 := norm_add_le ((J2x - J2y) (fun i ↦ Ax (v i)) +
      J2y ![Ax (v 0) - Ay (v 0), Ax (v 1)])
      (J2y ![Ay (v 0), Ax (v 1) - Ay (v 1)])
    have t4 := norm_add_le ((J2x - J2y) (fun i ↦ Ax (v i)))
      (J2y ![Ax (v 0) - Ay (v 0), Ax (v 1)])
    linarith
  rw [hP]
  calc
    _ ≤ _ := hTri
    _ ≤ _ := by
      have hSum := add_le_add (add_le_add (add_le_add (add_le_add hn1 hn2) hn3) hn4) hn5
      refine hSum.trans_eq ?_
      ring

set_option maxHeartbeats 800000 in
private theorem radialMap_closedPatchJets_comp {L : ℝ} (hL : 0 < L) {a : ℝ → ℝ}
    (haPer : ∀ z, a (z + L) = a z) (ha3 : ContDiff ℝ 3 a)
    {U V : Set Cartesian} (hU : IsOpen U) (hV : IsOpen V)
    {R : ℝ} (hU_strip : closure U ⊆ strip R)
    (hMaps : ∀ x ∈ U, radialMap a x ∈ V)
    (hMaps_cl : ∀ x ∈ closure U, radialMap a x ∈ closure V)
    {k : ℕ} (hk : k ≤ 2) {ν : ℝ} (hν₀ : 0 ≤ ν) (hν₁ : ν ≤ 1)
    (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {g : Cartesian → F} (J : ClosedPatchJets V g k), EqOn J.value g (closure V) →
        ∀ {M : ℕ → ℝ} {H L₁ : ℝ}, J.HolderBound ν M H → 0 ≤ L₁ →
          (k = 2 → ∀ x ∈ closure U, ∀ y ∈ closure U,
            ‖J.jet 1 (radialMap a x) - J.jet 1 (radialMap a y)‖ ≤ L₁ * dist x y ^ ν) →
          ∃ (J' : ClosedPatchJets U (g ∘ radialMap a) k) (M' : ℕ → ℝ) (H' : ℝ),
            EqOn J'.value (g ∘ radialMap a) (closure U) ∧
            J'.HolderBound ν M' H' ∧
            (∀ j ≤ k, M' j ≤ C * (∑ i ∈ Finset.range (k + 1), M i)) ∧
            H' ≤ C * ((∑ i ∈ Finset.range (k + 1), M i) + H + L₁) := by
  let φ := radialMap a
  have hPhi : ContDiff ℝ 3 φ := contDiff_radialMap ha3
  obtain ⟨C₁, C₂, C₃, hC₁, hC₂, hC₃, hN1, hN2, hLip0, hLip1, hLip2⟩ :=
    radialMap_strip_bounds hL haPer ha3 R
  let C_sup : ℝ := max (max 1 C₁) (max (C₁ ^ 2) C₂)
  have hCsup_nn : 0 ≤ C_sup := le_trans zero_le_one (le_trans (le_max_left _ _) (le_max_left _ _))
  let K1 := max C₂ (2 * C₁)
  let K2 := max C₃ (2 * C₂)
  have hK1 : 0 ≤ K1 := le_max_of_le_left hC₂
  have hK2 : 0 ≤ K2 := le_max_of_le_left hC₃
  let C_all : ℝ := max (2 * C_sup)
    (max (C₁ ^ ν) (max (max (C₁ ^ ν * C₁) K1)
      (max (C₁ ^ ν * C₁ ^ 2) (max ((C₁ + C₁) * K1) (max C₂ K2)))))
  have hCall_nn : 0 ≤ C_all := by
    have : 0 ≤ 2 * C_sup := by linarith
    exact this.trans (le_max_left _ _)
  refine ⟨C_all, hCall_nn, fun {g} J hVal {M H L₁} hB hL₁ hJ1_hol ↦ ?_⟩
  let J' : ClosedPatchJets U (g ∘ φ) k :=
    { isOpen := hU
      contDiffOn := J.contDiffOn.comp (hPhi.of_le (by exact_mod_cast (by omega : k ≤ 3))).contDiffOn hMaps
      jet := fun j x ↦
        if hj0 : j = 0 then hj0 ▸ J.jet 0 (φ x)
        else if hj1 : j = 1 then hj1 ▸ (continuousMultilinearCurryFin1 ℝ Cartesian F).symm
            ((continuousMultilinearCurryFin1 ℝ Cartesian F (J.jet 1 (φ x))).comp (fderiv ℝ φ x))
        else if hj2 : j = 2 then hj2 ▸ jet2OfComp (J.jet 1 (φ x)) (J.jet 2 (φ x))
            (fderiv ℝ φ x) (fderiv ℝ (fderiv ℝ φ) x)
        else 0
      agree := fun j hj x hx ↦ by
        have hφ_in : φ x ∈ V := hMaps x hx
        have hDiffPhi : DifferentiableAt ℝ φ x := hPhi.differentiable (by decide) x
        have hDiffG : ∀ y ∈ V, 1 ≤ k → HasFDerivAt g
            (continuousMultilinearCurryFin1 ℝ Cartesian F (J.jet 1 y)) y := by
          intro y hy hk1
          have hk0 : (k : ℕ∞ω) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
          have hD := (J.contDiffOn.differentiableOn hk0 y hy).hasFDerivWithinAt
          have hF : HasFDerivAt g (fderiv ℝ g y) y := by
            rw [← fderivWithin_of_isOpen hV hy]
            exact hD.hasFDerivAt (hV.mem_nhds hy)
          have hAg := J.agree 1 hk1 hy
          rw [iteratedFDerivWithin_of_isOpen _ hV hy] at hAg
          have hC1 : fderiv ℝ g y = continuousMultilinearCurryFin1 ℝ Cartesian F (J.jet 1 y) := by
            ext v
            have h1 := congrArg (fun M : SpatialJet Cartesian F 1 ↦ M ![v]) hAg.symm
            rw [iteratedFDeriv_one_apply] at h1
            simpa using h1
          rwa [hC1] at hF
        cases j with
        | zero =>
          simp only [↓reduceDIte]
          ext m
          rw [iteratedFDerivWithin_zero_apply]
          have h0 := J.agree 0 (Nat.zero_le k) hφ_in
          have hVal' : J.jet 0 (φ x) Fin.elim0 = g (φ x) := by
            have := congrArg (fun M : SpatialJet Cartesian F 0 ↦ M Fin.elim0) h0
            rwa [iteratedFDerivWithin_zero_apply] at this
          simpa [Subsingleton.elim m Fin.elim0] using hVal'
        | succ j =>
          cases j with
          | zero =>
            simp only [Nat.reduceEqDiff, ↓reduceDIte]
            have hk1 : 1 ≤ k := hj
            have hComp := (hDiffG (φ x) hφ_in hk1).comp x hDiffPhi.hasFDerivAt
            rw [iteratedFDerivWithin_of_isOpen _ hU hx]
            ext v
            rw [iteratedFDeriv_one_apply, hComp.fderiv]
            rfl
          | succ j =>
            have hk2 : k = 2 := by omega
            have hj0 : j = 0 := by omega
            subst hj0 hk2
            simp only [Nat.reduceEqDiff, ↓reduceDIte]
            have hContG2 : ContDiffAt ℝ 2 g (φ x) :=
              J.contDiffOn.contDiffAt (hV.mem_nhds hφ_in)
            have hFderivG : ∀ y ∈ V,
                fderiv ℝ g y = continuousMultilinearCurryFin1 ℝ Cartesian F (J.jet 1 y) := by
              intro y hy; exact (hDiffG y hy (by decide)).fderiv
            have hAtG2 : HasFDerivAt (fderiv ℝ g) (fderiv ℝ (fderiv ℝ g) (φ x)) (φ x) :=
              ((hContG2.fderiv_right (m := 1) (by decide)).differentiableAt (by decide)).hasFDerivAt
            have hJet2_eq : ∀ v w : Cartesian,
                fderiv ℝ (fderiv ℝ g) (φ x) v w = J.jet 2 (φ x) ![v, w] := fun v w ↦ by
              have h2 := J.agree 2 le_rfl hφ_in
              rw [iteratedFDerivWithin_of_isOpen _ hV hφ_in] at h2
              have hIt := iteratedFDeriv_two_apply (𝕜 := ℝ) (f := g) (z := φ x) ![v, w]
              simpa [← h2] using hIt.symm
            have hCompEq : ∀ᶠ y in 𝓝 x,
                fderiv ℝ (g ∘ φ) y = (fderiv ℝ g (φ y)).comp (fderiv ℝ φ y) := by
              filter_upwards [hU.mem_nhds hx] with y hy
              have h1 := hDiffG (φ y) (hMaps y hy) (by decide)
              have h2 := (hPhi.differentiable (by decide) y).hasFDerivAt
              exact ((h1.comp y h2).fderiv).trans (by rw [hFderivG (φ y) (hMaps y hy)])
            have hDF_g : HasFDerivAt (fun y ↦ fderiv ℝ g (φ y))
                ((fderiv ℝ (fderiv ℝ g) (φ x)).comp (fderiv ℝ φ x)) x :=
              hAtG2.comp x hDiffPhi.hasFDerivAt
            have hDF_phi : HasFDerivAt (fderiv ℝ φ) (fderiv ℝ (fderiv ℝ φ) x) x :=
              (hPhi.fderiv_right (m := 1) (by decide)).differentiable (by decide) x |>.hasFDerivAt
            have hDF_comp := (hDF_g.clm_comp hDF_phi).congr_of_eventuallyEq hCompEq
            rw [iteratedFDerivWithin_of_isOpen _ hU hx]
            ext v
            rw [show v = ![v 0, v 1] from by ext i; fin_cases i <;> rfl]
            rw [iteratedFDeriv_two_apply, hDF_comp.fderiv]
            simp only [jet2OfComp_apply, add_apply,
              ContinuousLinearMap.comp_apply, ContinuousLinearMap.compL_apply,
              ContinuousLinearMap.flip_apply, hJet2_eq, hFderivG (φ x) hφ_in,
              continuousMultilinearCurryFin1_apply]
            have hC0 : (fun i : Fin 2 ↦ fderiv ℝ φ x (![v 0, v 1] i)) = ![fderiv ℝ φ x (v 0), fderiv ℝ φ x (v 1)] := by
              ext i; fin_cases i <;> rfl
            rw [hC0]
            simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
            rw [add_comm]
            exact congrArg (· + _) (congrArg (J.jet 1 (φ x)) (by ext i; fin_cases i; rfl))
      continuous := fun j hj x hx ↦ by
        have hPhiCont : Continuous φ := hPhi.continuous
        have hF1 : Continuous (fderiv ℝ φ) := (hPhi.fderiv_right (m := 1) (by decide)).continuous
        have hF2 : Continuous (fderiv ℝ (fderiv ℝ φ)) :=
          ((hPhi.fderiv_right (m := 2) (by decide)).fderiv_right (m := 1) (by decide)).continuous
        have hJ_cont : ∀ i (hi : i ≤ k), ContinuousOn (fun y ↦ J.jet i (φ y)) (closure U) := fun i hi ↦
          (J.continuous i hi).comp hPhiCont.continuousOn hMaps_cl
        cases j with
        | zero =>
          simpa only [↓reduceDIte] using hJ_cont 0 (Nat.zero_le k) x hx
        | succ j =>
          cases j with
          | zero =>
            simp only [Nat.reduceEqDiff, ↓reduceDIte]
            have h1 := ((continuousMultilinearCurryFin1 ℝ Cartesian F).continuous.comp_continuousOn
              (hJ_cont 1 hj))
            exact ((continuousMultilinearCurryFin1 ℝ Cartesian F).symm.continuous.comp_continuousOn
              (h1.clm_comp hF1.continuousOn)) x hx
          | succ j =>
            have hj0 : j = 0 := by omega
            subst hj0
            simp only [Nat.reduceEqDiff, ↓reduceDIte]
            have h2J := hJ_cont 2 hj
            have h1J := hJ_cont 1 (by omega)
            rw [Metric.continuousWithinAt_iff]
            intro ε hε
            have hM1 : 0 ≤ M 1 := hB.M_nonneg 1 (by omega)
            have hM2 : 0 ≤ M 2 := hB.M_nonneg 2 hj
            have hK : 0 ≤ C₁ ^ 2 + M 2 * (C₁ + C₁) + C₂ + M 1 + 1 := by positivity
            have hA : ∃ δ₁ > 0, ∀ y ∈ closure U, dist y x < δ₁ →
                ‖J.jet 2 (φ y) - J.jet 2 (φ x)‖ < ε / (4 * (C₁ ^ 2 + 1)) := by
              have hC := Metric.continuousWithinAt_iff.mp (h2J x hx)
                (ε / (4 * (C₁ ^ 2 + 1))) (div_pos hε (by positivity))
              simpa only [dist_eq_norm] using hC
            have hB' : ∃ δ₂ > 0, ∀ y ∈ closure U, dist y x < δ₂ →
                ‖J.jet 1 (φ y) - J.jet 1 (φ x)‖ < ε / (4 * (C₂ + 1)) := by
              have hC := Metric.continuousWithinAt_iff.mp (h1J x hx)
                (ε / (4 * (C₂ + 1))) (div_pos hε (by positivity))
              simpa only [dist_eq_norm] using hC
            obtain ⟨δ₁, hδ₁, hd₁⟩ := hA
            obtain ⟨δ₂, hδ₂, hd₂⟩ := hB'
            refine ⟨min (min δ₁ δ₂) (min (ε / (4 * (M 2 * (C₁ + C₁) * C₂ + 1)))
              (ε / (4 * (M 1 * C₃ + 1)))),
              lt_min (lt_min hδ₁ hδ₂) (lt_min (div_pos hε (by positivity)) (div_pos hε (by positivity))),
              fun y hy hDist ↦ ?_⟩
            rw [dist_eq_norm]
            have hx_s : x ∈ strip R := hU_strip hx
            have hy_s : y ∈ strip R := hU_strip hy
            have hy_cl : φ y ∈ closure V := hMaps_cl y hy
            have hx_cl : φ x ∈ closure V := hMaps_cl x hx
            have hJ2y : ‖J.jet 2 (φ y)‖ ≤ M 2 := hB.jet_le 2 hj (φ y) hy_cl
            have hJ1x : ‖J.jet 1 (φ x)‖ ≤ M 1 := hB.jet_le 1 (by omega) (φ x) hx_cl
            have hAx : ‖fderiv ℝ φ x‖ ≤ C₁ := hN1 x hx_s
            have hAy : ‖fderiv ℝ φ y‖ ≤ C₁ := hN1 y hy_s
            have hBy : ‖fderiv ℝ (fderiv ℝ φ) y‖ ≤ C₂ := hN2 y hy_s
            have hBd := jet2OfComp_sub_le (J.jet 1 (φ y)) (J.jet 1 (φ x))
              (J.jet 2 (φ y)) (J.jet 2 (φ x))
              (fderiv ℝ φ y) (fderiv ℝ φ x) (fderiv ℝ (fderiv ℝ φ) y) (fderiv ℝ (fderiv ℝ φ) x)
            have ht1 : ‖J.jet 2 (φ y) - J.jet 2 (φ x)‖ * ‖fderiv ℝ φ y‖ ^ 2 < ε / 4 := by
              have h1 := hd₁ y hy (hDist.trans_le ((min_le_left _ _).trans (min_le_left _ _)))
              have hSq : ‖fderiv ℝ φ y‖ ^ 2 ≤ C₁ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hAy 2
              calc
                _ ≤ ‖J.jet 2 (φ y) - J.jet 2 (φ x)‖ * C₁ ^ 2 :=
                  mul_le_mul_of_nonneg_left hSq (norm_nonneg _)
                _ ≤ ‖J.jet 2 (φ y) - J.jet 2 (φ x)‖ * (C₁ ^ 2 + 1) :=
                  mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _)
                _ < (ε / (4 * (C₁ ^ 2 + 1))) * (C₁ ^ 2 + 1) :=
                  mul_lt_mul_of_pos_right h1 (by positivity)
                _ = ε / 4 := by field_simp
            have ht2 : ‖J.jet 2 (φ x)‖ * (‖fderiv ℝ φ y‖ + ‖fderiv ℝ φ x‖) *
                ‖fderiv ℝ φ y - fderiv ℝ φ x‖ < ε / 4 := by
              have hJ2x : ‖J.jet 2 (φ x)‖ ≤ M 2 := hB.jet_le 2 hj (φ x) hx_cl
              have hProd : ‖J.jet 2 (φ x)‖ * (‖fderiv ℝ φ y‖ + ‖fderiv ℝ φ x‖) ≤ M 2 * (C₁ + C₁) :=
                mul_le_mul hJ2x (add_le_add hAy hAx) (by positivity) hM2
              have hDist_lt : ‖y - x‖ < ε / (4 * (M 2 * (C₁ + C₁) * C₂ + 1)) := by
                rw [← dist_eq_norm]
                exact hDist.trans_le ((min_le_right _ _).trans (min_le_left _ _))
              by_cases hC₂_pos : 0 < M 2 * (C₁ + C₁) * C₂
              · have hProd2 := hProd
                have hLip2 : ‖fderiv ℝ φ y - fderiv ℝ φ x‖ < C₂ * (ε / (4 * (M 2 * (C₁ + C₁) * C₂ + 1))) := by
                  have hC₂_p : 0 < C₂ := by
                    by_contra hc2
                    have hc20 : C₂ = 0 := le_antisymm (not_lt.mp hc2) hC₂
                    rw [hc20, mul_zero] at hC₂_pos
                    exact lt_irrefl _ hC₂_pos
                  exact (hLip1 y hy_s x hx_s).trans_lt (mul_lt_mul_of_pos_left hDist_lt hC₂_p)
                calc
                  _ ≤ (M 2 * (C₁ + C₁)) * ‖fderiv ℝ φ y - fderiv ℝ φ x‖ :=
                    mul_le_mul_of_nonneg_right hProd2 (norm_nonneg _)
                  _ ≤ (M 2 * (C₁ + C₁)) * (C₂ * (ε / (4 * (M 2 * (C₁ + C₁) * C₂ + 1)))) := by
                    gcongr
                  _ < (M 2 * (C₁ + C₁) * C₂ + 1) * (ε / (4 * (M 2 * (C₁ + C₁) * C₂ + 1))) := by
                    have hPos : 0 < ε / (4 * (M 2 * (C₁ + C₁) * C₂ + 1)) := by positivity
                    nlinarith
                  _ = ε / 4 := by field_simp
              · have hZ : M 2 * (C₁ + C₁) * C₂ = 0 :=
                  le_antisymm (not_lt.mp hC₂_pos) (by positivity)
                have hL0 : ‖J.jet 2 (φ x)‖ * (‖fderiv ℝ φ y‖ + ‖fderiv ℝ φ x‖) *
                    ‖fderiv ℝ φ y - fderiv ℝ φ x‖ = 0 := by
                  have h1 : ‖J.jet 2 (φ x)‖ * (‖fderiv ℝ φ y‖ + ‖fderiv ℝ φ x‖) *
                      ‖fderiv ℝ φ y - fderiv ℝ φ x‖ ≤ (M 2 * (C₁ + C₁) * C₂) * ‖y - x‖ := by
                    calc
                      _ ≤ (M 2 * (C₁ + C₁)) * (C₂ * ‖y - x‖) :=
                        mul_le_mul hProd (hLip1 y hy_s x hx_s) (norm_nonneg _) (by positivity)
                      _ = (M 2 * (C₁ + C₁) * C₂) * ‖y - x‖ := by ring
                  rw [hZ, zero_mul] at h1
                  exact le_antisymm h1 (by positivity)
                rw [hL0]; positivity
            have ht3 : ‖J.jet 1 (φ y) - J.jet 1 (φ x)‖ * ‖fderiv ℝ (fderiv ℝ φ) y‖ < ε / 4 := by
              have h1 := hd₂ y hy (hDist.trans_le ((min_le_left _ _).trans (min_le_right _ _)))
              calc
                _ ≤ ‖J.jet 1 (φ y) - J.jet 1 (φ x)‖ * C₂ :=
                  mul_le_mul_of_nonneg_left hBy (norm_nonneg _)
                _ ≤ ‖J.jet 1 (φ y) - J.jet 1 (φ x)‖ * (C₂ + 1) :=
                  mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _)
                _ < (ε / (4 * (C₂ + 1))) * (C₂ + 1) :=
                  mul_lt_mul_of_pos_right h1 (by positivity)
                _ = ε / 4 := by field_simp
            have ht4 : ‖J.jet 1 (φ x)‖ * ‖fderiv ℝ (fderiv ℝ φ) y - fderiv ℝ (fderiv ℝ φ) x‖ < ε / 4 := by
              have hDist_lt : ‖y - x‖ < ε / (4 * (M 1 * C₃ + 1)) := by
                rw [← dist_eq_norm]
                exact hDist.trans_le ((min_le_right _ _).trans (min_le_right _ _))
              have h1 : ‖J.jet 1 (φ x)‖ * ‖fderiv ℝ (fderiv ℝ φ) y - fderiv ℝ (fderiv ℝ φ) x‖ ≤
                  M 1 * C₃ * ‖y - x‖ := by
                calc
                  _ ≤ M 1 * (C₃ * ‖y - x‖) :=
                    mul_le_mul hJ1x (hLip2 y hy_s x hx_s) (norm_nonneg (fderiv ℝ (fderiv ℝ φ) y - fderiv ℝ (fderiv ℝ φ) x)) hM1
                  _ = M 1 * C₃ * ‖y - x‖ := by ring
              calc
                _ ≤ M 1 * C₃ * ‖y - x‖ := h1
                _ ≤ (M 1 * C₃ + 1) * ‖y - x‖ :=
                  mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
                _ < (M 1 * C₃ + 1) * (ε / (4 * (M 1 * C₃ + 1))) :=
                  mul_lt_mul_of_pos_left hDist_lt (by positivity)
                _ = ε / 4 := by field_simp
            change ‖jet2OfComp (J.jet 1 (φ y)) (J.jet 2 (φ y)) (fderiv ℝ φ y) (fderiv ℝ (fderiv ℝ φ) y) -
                jet2OfComp (J.jet 1 (φ x)) (J.jet 2 (φ x)) (fderiv ℝ φ x) (fderiv ℝ (fderiv ℝ φ) x)‖ < ε
            linarith [hBd, ht1, ht2, ht3, ht4] }
  have hVal' : EqOn J'.value (g ∘ φ) (closure U) := fun x hx ↦ by
    change J.jet 0 (φ x) Fin.elim0 = g (φ x)
    exact hVal (hMaps_cl x hx)
  let M' : ℕ → ℝ := fun j ↦ match j with
    | 0 => M 0
    | 1 => M 1 * C₁
    | _ + 2 => M 2 * C₁ ^ 2 + M 1 * C₂
  have hM'_bd : ∀ j ≤ k, M' j ≤ 2 * C_sup * (∑ i ∈ Finset.range (k + 1), M i) := by
    intro j hj
    have hM_le : ∀ i ≤ k, M i ≤ ∑ l ∈ Finset.range (k + 1), M l := fun i hi ↦
      Finset.single_le_sum (fun l hl ↦ hB.M_nonneg l (Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)))
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))
    cases j with
    | zero =>
      calc
        M 0 = 1 * M 0 := (one_mul _).symm
        _ ≤ C_sup * M 0 := mul_le_mul_of_nonneg_right
          ((le_max_left 1 C₁).trans (le_max_left _ _)) (hB.M_nonneg 0 (Nat.zero_le k))
        _ ≤ 2 * C_sup * M 0 := by nlinarith [hB.M_nonneg 0 (Nat.zero_le k), hCsup_nn]
        _ ≤ 2 * C_sup * ∑ i ∈ Finset.range (k + 1), M i :=
          mul_le_mul_of_nonneg_left (hM_le 0 hj) (by positivity)
    | succ j =>
      cases j with
      | zero =>
        calc
          M 1 * C₁ = C₁ * M 1 := mul_comm _ _
          _ ≤ C_sup * M 1 := mul_le_mul_of_nonneg_right
            ((le_max_right 1 C₁).trans (le_max_left _ _)) (hB.M_nonneg 1 hj)
          _ ≤ 2 * C_sup * M 1 := by nlinarith [hB.M_nonneg 1 hj, hCsup_nn]
          _ ≤ 2 * C_sup * ∑ i ∈ Finset.range (k + 1), M i :=
            mul_le_mul_of_nonneg_left (hM_le 1 hj) (by positivity)
      | succ j =>
        have hj0 : j = 0 := by omega
        subst hj0
        have hk2 : k = 2 := by omega
        have hS2 : M 2 ≤ ∑ i ∈ Finset.range (k + 1), M i := hM_le 2 hj
        have hS1 : M 1 ≤ ∑ i ∈ Finset.range (k + 1), M i := hM_le 1 (by omega)
        have h1 : M 2 * C₁ ^ 2 ≤ C_sup * M 2 := mul_le_mul_of_nonneg_left
          ((le_max_left (C₁ ^ 2) C₂).trans (le_max_right _ _)) (hB.M_nonneg 2 hj) |>.trans_eq (mul_comm _ _)
        have h2 : M 1 * C₂ ≤ C_sup * M 1 := mul_le_mul_of_nonneg_left
          ((le_max_right (C₁ ^ 2) C₂).trans (le_max_right _ _)) (hB.M_nonneg 1 (by omega)) |>.trans_eq (mul_comm _ _)
        calc
          M 2 * C₁ ^ 2 + M 1 * C₂ ≤ C_sup * M 2 + C_sup * M 1 := add_le_add h1 h2
          _ ≤ 2 * C_sup * (∑ i ∈ Finset.range (k + 1), M i) := by
            nlinarith [hS2, hS1, hCsup_nn]
  -- Unify `C_sup` with factor `2` so `H'` and `M'` share one constant `C`.
  have hM0 : ∀ x ∈ closure U, ‖J'.jet 0 x‖ ≤ M' 0 := fun x hx ↦ hB.jet_le 0 (Nat.zero_le k) (φ x) (hMaps_cl x hx)
  have hM1 : 1 ≤ k → ∀ x ∈ closure U, ‖J'.jet 1 x‖ ≤ M' 1 := fun hk1 x hx ↦ by
    change ‖(continuousMultilinearCurryFin1 ℝ Cartesian F).symm
      ((continuousMultilinearCurryFin1 ℝ Cartesian F (J.jet 1 (φ x))).comp (fderiv ℝ φ x))‖ ≤ M 1 * C₁
    rw [LinearIsometryEquiv.norm_map]
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    rw [LinearIsometryEquiv.norm_map]
    exact mul_le_mul (hB.jet_le 1 hk1 (φ x) (hMaps_cl x hx)) (hN1 x (hU_strip hx)) (norm_nonneg _) (hB.M_nonneg 1 hk1)
  have hM2 : k = 2 → ∀ x ∈ closure U, ‖J'.jet 2 x‖ ≤ M' 2 := fun hk2 x hx ↦ by
    subst hk2
    change ‖jet2OfComp (J.jet 1 (φ x)) (J.jet 2 (φ x)) (fderiv ℝ φ x) (fderiv ℝ (fderiv ℝ φ) x)‖ ≤
      M 2 * C₁ ^ 2 + M 1 * C₂
    refine (norm_jet2OfComp_le _ _ _ _).trans ?_
    refine add_le_add (mul_le_mul (hB.jet_le 2 le_rfl (φ x) (hMaps_cl x hx))
      (pow_le_pow_left₀ (norm_nonneg _) (hN1 x (hU_strip hx)) 2) (by positivity) (hB.M_nonneg 2 le_rfl))
      (mul_le_mul (hB.jet_le 1 (by decide) (φ x) (hMaps_cl x hx))
        (hN2 x (hU_strip hx)) (norm_nonneg (fderiv ℝ (fderiv ℝ φ) x)) (hB.M_nonneg 1 (by decide)))
  have hJet_le : ∀ j ≤ k, ∀ x ∈ closure U, ‖J'.jet j x‖ ≤ M' j := fun j hj x hx ↦ by
    cases j with
    | zero => exact hM0 x hx
    | succ j =>
      cases j with
      | zero => exact hM1 hj x hx
      | succ j =>
        have hj0 : j = 0 := by omega
        subst hj0
        exact hM2 (by omega) x hx
  have hM'_nn : ∀ j ≤ k, 0 ≤ M' j := by
    intro j hj
    rcases j with _ | _ | j
    · exact hB.M_nonneg 0 (Nat.zero_le k)
    · exact mul_nonneg (hB.M_nonneg 1 hj) hC₁
    · exact add_nonneg (mul_nonneg (hB.M_nonneg 2 (by omega)) (sq_nonneg C₁))
        (mul_nonneg (hB.M_nonneg 1 (by omega)) hC₂)
  have hPhi_inc : ∀ x ∈ closure U, ∀ y ∈ closure U, dist (φ x) (φ y) ^ ν ≤ C₁ ^ ν * dist x y ^ ν := by
    intro x hx y hy
    rw [dist_eq_norm, dist_eq_norm]
    have hL := hLip0 x (hU_strip hx) y (hU_strip hy)
    calc
      ‖φ x - φ y‖ ^ ν ≤ (C₁ * ‖x - y‖) ^ ν :=
        Real.rpow_le_rpow (norm_nonneg _) hL hν₀
      _ = C₁ ^ ν * ‖x - y‖ ^ ν := Real.mul_rpow hC₁ (norm_nonneg _)
  have hF1_hol : ∀ x ∈ closure U, ∀ y ∈ closure U,
      ‖fderiv ℝ φ x - fderiv ℝ φ y‖ ≤ max C₂ (2 * C₁) * dist x y ^ ν := fun x hx y hy ↦ by
    have hSup : ‖fderiv ℝ φ x - fderiv ℝ φ y‖ ≤ 2 * C₁ :=
      (norm_sub_le _ _).trans (by linarith [hN1 x (hU_strip hx), hN1 y (hU_strip hy)])
    rw [dist_eq_norm]
    exact rpow_bound_of_lipschitz_and_sup hν₀ hν₁ (by positivity) hC₂ (norm_nonneg _) hSup
      (hLip1 x (hU_strip hx) y (hU_strip hy))
  have hF2_hol : ∀ x ∈ closure U, ∀ y ∈ closure U,
      ‖fderiv ℝ (fderiv ℝ φ) x - fderiv ℝ (fderiv ℝ φ) y‖ ≤ max C₃ (2 * C₂) * dist x y ^ ν :=
    fun x hx y hy ↦ by
      have hSup : ‖fderiv ℝ (fderiv ℝ φ) x - fderiv ℝ (fderiv ℝ φ) y‖ ≤ 2 * C₂ :=
        (norm_sub_le (fderiv ℝ (fderiv ℝ φ) x) (fderiv ℝ (fderiv ℝ φ) y)).trans
          (by linarith [hN2 x (hU_strip hx), hN2 y (hU_strip hy)])
      rw [dist_eq_norm]
      exact rpow_bound_of_lipschitz_and_sup hν₀ hν₁ (by positivity) hC₃ (norm_nonneg _) hSup
        (hLip2 x (hU_strip hx) y (hU_strip hy))
  have hJk_hol : ∀ x ∈ closure U, ∀ y ∈ closure U, x ≠ y →
      ‖J.jet k (φ x) - J.jet k (φ y)‖ ≤ H * C₁ ^ ν * dist x y ^ ν := fun x hx y hy hxy ↦ by
    by_cases hφ : φ x = φ y
    · rw [hφ, sub_self, norm_zero]
      exact mul_nonneg (mul_nonneg hB.H_nonneg (Real.rpow_nonneg hC₁ _)) (Real.rpow_nonneg dist_nonneg _)
    · exact (hB.increment_le (φ x) (hMaps_cl x hx) (φ y) (hMaps_cl y hy) hφ).trans
        ((mul_le_mul_of_nonneg_left (hPhi_inc x hx y hy) hB.H_nonneg).trans_eq (by ring))
  let H' : ℝ := match k with
    | 0 => H * C₁ ^ ν
    | 1 => H * C₁ ^ ν * C₁ + M 1 * K1
    | _ + 2 => H * C₁ ^ ν * C₁ ^ 2 + M 2 * (C₁ + C₁) * K1 + L₁ * C₂ + M 1 * K2
  have hH'_nn : 0 ≤ H' := by
    rcases k with _ | _ | k
    · exact mul_nonneg hB.H_nonneg (Real.rpow_nonneg hC₁ _)
    · exact add_nonneg (mul_nonneg (mul_nonneg hB.H_nonneg (Real.rpow_nonneg hC₁ _)) hC₁)
        (mul_nonneg (hB.M_nonneg 1 le_rfl) hK1)
    · have hM1n := hB.M_nonneg 1 (by omega)
      have hM2n := hB.M_nonneg 2 (by omega)
      have hHn := hB.H_nonneg
      have hC1n := Real.rpow_nonneg hC₁ ν
      positivity
  have hInc : ∀ x ∈ closure U, ∀ y ∈ closure U, x ≠ y →
      ‖J'.jet k x - J'.jet k y‖ ≤ H' * dist x y ^ ν := by
    intro x hx y hy hxy
    cases k with
    | zero =>
      exact hJk_hol x hx y hy hxy
    | succ k =>
      cases k with
      | zero =>
        change ‖(continuousMultilinearCurryFin1 ℝ Cartesian F).symm
            ((continuousMultilinearCurryFin1 ℝ Cartesian F (J.jet 1 (φ x))).comp (fderiv ℝ φ x)) -
          (continuousMultilinearCurryFin1 ℝ Cartesian F).symm
            ((continuousMultilinearCurryFin1 ℝ Cartesian F (J.jet 1 (φ y))).comp (fderiv ℝ φ y))‖ ≤ _
        rw [← LinearIsometryEquiv.map_sub, LinearIsometryEquiv.norm_map]
        let Ax := continuousMultilinearCurryFin1 ℝ Cartesian F (J.jet 1 (φ x))
        let Ay := continuousMultilinearCurryFin1 ℝ Cartesian F (J.jet 1 (φ y))
        let Bx := fderiv ℝ φ x
        let By := fderiv ℝ φ y
        have hSplit : Ax.comp Bx - Ay.comp By = (Ax - Ay).comp Bx + Ay.comp (Bx - By) := by
          ext v; simp [sub_apply]
        rw [hSplit]
        have h1 : ‖(Ax - Ay).comp Bx‖ ≤ ‖J.jet 1 (φ x) - J.jet 1 (φ y)‖ * C₁ := by
          refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
          have hAxAy : ‖Ax - Ay‖ = ‖J.jet 1 (φ x) - J.jet 1 (φ y)‖ := by
            dsimp only [Ax, Ay]
            rw [← LinearIsometryEquiv.map_sub, LinearIsometryEquiv.norm_map]
          rw [hAxAy]
          exact mul_le_mul_of_nonneg_left (hN1 x (hU_strip hx)) (norm_nonneg _)
        have h2 : ‖Ay.comp (Bx - By)‖ ≤ M 1 * ‖Bx - By‖ := by
          refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
          have hAyN : ‖Ay‖ ≤ M 1 := by
            dsimp only [Ay]; rw [LinearIsometryEquiv.norm_map]
            exact hB.jet_le 1 le_rfl (φ y) (hMaps_cl y hy)
          exact mul_le_mul_of_nonneg_right hAyN (norm_nonneg _)
        calc
          ‖(Ax - Ay).comp Bx + Ay.comp (Bx - By)‖ ≤ ‖(Ax - Ay).comp Bx‖ + ‖Ay.comp (Bx - By)‖ :=
            norm_add_le _ _
          _ ≤ ‖J.jet 1 (φ x) - J.jet 1 (φ y)‖ * C₁ + M 1 * ‖Bx - By‖ := add_le_add h1 h2
          _ ≤ (H * C₁ ^ ν * dist x y ^ ν) * C₁ + M 1 * (K1 * dist x y ^ ν) :=
            add_le_add (mul_le_mul_of_nonneg_right (hJk_hol x hx y hy hxy) hC₁)
              (mul_le_mul_of_nonneg_left (hF1_hol x hx y hy) (hB.M_nonneg 1 le_rfl))
          _ = H' * dist x y ^ ν := by dsimp only [H']; ring
      | succ k =>
        have hk0 : k = 0 := by omega
        subst hk0
        change ‖jet2OfComp (J.jet 1 (φ x)) (J.jet 2 (φ x)) (fderiv ℝ φ x) (fderiv ℝ (fderiv ℝ φ) x) -
          jet2OfComp (J.jet 1 (φ y)) (J.jet 2 (φ y)) (fderiv ℝ φ y) (fderiv ℝ (fderiv ℝ φ) y)‖ ≤
          H' * dist x y ^ ν
        have hA1 : ‖J.jet 2 (φ x) - J.jet 2 (φ y)‖ * ‖fderiv ℝ φ x‖ ^ 2 ≤
            H * C₁ ^ ν * C₁ ^ 2 * dist x y ^ ν := by
          have hStep := mul_le_mul (hJk_hol x hx y hy hxy)
            (pow_le_pow_left₀ (norm_nonneg _) (hN1 x (hU_strip hx)) 2)
            (sq_nonneg _)
            (mul_nonneg (mul_nonneg hB.H_nonneg (Real.rpow_nonneg hC₁ ν)) (Real.rpow_nonneg dist_nonneg ν))
          exact hStep.trans_eq (by ring)
        have hA2 : ‖J.jet 2 (φ y)‖ * (‖fderiv ℝ φ x‖ + ‖fderiv ℝ φ y‖) *
            ‖fderiv ℝ φ x - fderiv ℝ φ y‖ ≤ M 2 * (C₁ + C₁) * K1 * dist x y ^ ν := by
          have hP := mul_le_mul (hB.jet_le 2 le_rfl (φ y) (hMaps_cl y hy))
            (add_le_add (hN1 x (hU_strip hx)) (hN1 y (hU_strip hy)))
            (add_nonneg (norm_nonneg _) (norm_nonneg _)) (hB.M_nonneg 2 le_rfl)
          have hStep := mul_le_mul hP (hF1_hol x hx y hy) (norm_nonneg _)
            (mul_nonneg (hB.M_nonneg 2 le_rfl) (add_nonneg hC₁ hC₁))
          exact hStep.trans_eq (by ring)
        have hA3 : ‖J.jet 1 (φ x) - J.jet 1 (φ y)‖ * ‖fderiv ℝ (fderiv ℝ φ) x‖ ≤
            L₁ * C₂ * dist x y ^ ν := by
          have hStep := mul_le_mul (hJ1_hol rfl x hx y hy) (hN2 x (hU_strip hx))
            (norm_nonneg (fderiv ℝ (fderiv ℝ φ) x)) (mul_nonneg hL₁ (Real.rpow_nonneg dist_nonneg ν))
          exact hStep.trans_eq (by ring)
        have hA4 : ‖J.jet 1 (φ y)‖ * ‖fderiv ℝ (fderiv ℝ φ) x - fderiv ℝ (fderiv ℝ φ) y‖ ≤
            M 1 * K2 * dist x y ^ ν := by
          have hStep := mul_le_mul (hB.jet_le 1 (by decide) (φ y) (hMaps_cl y hy)) (hF2_hol x hx y hy)
            (norm_nonneg (fderiv ℝ (fderiv ℝ φ) x - fderiv ℝ (fderiv ℝ φ) y)) (hB.M_nonneg 1 (by decide))
          exact hStep.trans_eq (by ring)
        exact (jet2OfComp_sub_le _ _ _ _ _ _ _ _).trans
          ((add_le_add (add_le_add (add_le_add hA1 hA2) hA3) hA4).trans_eq (by dsimp only [H']; ring))
  have hM'_all : ∀ j ≤ k, M' j ≤ C_all * (∑ i ∈ Finset.range (k + 1), M i) := fun j hj ↦
    (hM'_bd j hj).trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (Finset.sum_nonneg fun i hi ↦ hB.M_nonneg i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))))
  have hH'_all : H' ≤ C_all * ((∑ i ∈ Finset.range (k + 1), M i) + H + L₁) := by
    have hMsum_nn : 0 ≤ ∑ i ∈ Finset.range (k + 1), M i :=
      Finset.sum_nonneg fun i hi ↦ hB.M_nonneg i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
    have hM_le : ∀ i ≤ k, M i ≤ (∑ l ∈ Finset.range (k + 1), M l) + H + L₁ := fun i hi ↦ by
      have h0 := Finset.single_le_sum (fun l hl ↦ hB.M_nonneg l (Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)))
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))
      linarith [hB.H_nonneg]
    have hH_le : H ≤ (∑ l ∈ Finset.range (k + 1), M l) + H + L₁ := by linarith
    have hL1_le : L₁ ≤ (∑ l ∈ Finset.range (k + 1), M l) + H + L₁ := by linarith [hB.H_nonneg]
    cases k with
    | zero =>
      have hc : C₁ ^ ν ≤ C_all := (le_max_left _ _).trans (le_max_right _ _)
      dsimp only [H']
      calc
        H * C₁ ^ ν ≤ C_all * H := (mul_comm _ _).trans_le (mul_le_mul_of_nonneg_right hc hB.H_nonneg)
        _ ≤ _ := mul_le_mul_of_nonneg_left hH_le hCall_nn
    | succ k =>
      cases k with
      | zero =>
        have hc1 : C₁ ^ ν * C₁ ≤ C_all := ((le_max_left _ _).trans (le_max_left _ _)).trans
          ((le_max_right _ _).trans (le_max_right _ _))
        have hc2 : K1 ≤ C_all := ((le_max_right _ _).trans (le_max_left _ _)).trans
          ((le_max_right _ _).trans (le_max_right _ _))
        dsimp only [H']
        have hS1 := hM_le 1 le_rfl
        have hT1 : H * C₁ ^ ν * C₁ ≤ C_all * H := by
          calc
            H * C₁ ^ ν * C₁ = (C₁ ^ ν * C₁) * H := by ring
            _ ≤ C_all * H := mul_le_mul_of_nonneg_right hc1 hB.H_nonneg
        have hT2 : M 1 * K1 ≤ C_all * M 1 := by
          calc
            M 1 * K1 = K1 * M 1 := by ring
            _ ≤ C_all * M 1 := mul_le_mul_of_nonneg_right hc2 (hB.M_nonneg 1 le_rfl)
        calc
          H * C₁ ^ ν * C₁ + M 1 * K1 ≤ C_all * H + C_all * M 1 := add_le_add hT1 hT2
          _ = C_all * (M 1 + H) := by ring
          _ ≤ C_all * (∑ i ∈ Finset.range (0 + 1 + 1), M i + H + L₁) := by
            apply mul_le_mul_of_nonneg_left _ hCall_nn
            have hM12 : M 1 ≤ ∑ i ∈ Finset.range (0 + 1 + 1), M i := by
              have hS2 : ∑ i ∈ Finset.range 2, M i = M 0 + M 1 := by simp [Finset.sum_range_succ]
              linarith [hB.M_nonneg 0 (Nat.zero_le 1)]
            linarith [hL₁]
      | succ k =>
        have hk0 : k = 0 := by omega
        subst hk0
        have hc1 : C₁ ^ ν * C₁ ^ 2 ≤ C_all := (le_max_left _ _).trans
          ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
        have hc2 : (C₁ + C₁) * K1 ≤ C_all := ((le_max_left _ _).trans (le_max_right _ _)).trans
          ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
        have hc3 : C₂ ≤ C_all := ((le_max_left _ _).trans (le_max_right _ _)).trans
          ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))))
        have hc4 : K2 ≤ C_all := ((le_max_right _ _).trans (le_max_right _ _)).trans
          ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))))
        dsimp only [H']
        have hS1 := hM_le 1 (by decide)
        have hS2 := hM_le 2 le_rfl
        have hM1n := hB.M_nonneg 1 (by decide)
        have hM2n := hB.M_nonneg 2 le_rfl
        have hT1 : H * C₁ ^ ν * C₁ ^ 2 ≤ C_all * H := by
          calc
            H * C₁ ^ ν * C₁ ^ 2 = (C₁ ^ ν * C₁ ^ 2) * H := by ring
            _ ≤ C_all * H := mul_le_mul_of_nonneg_right hc1 hB.H_nonneg
        have hT2 : M 2 * (C₁ + C₁) * K1 ≤ C_all * M 2 := by
          calc
            M 2 * (C₁ + C₁) * K1 = ((C₁ + C₁) * K1) * M 2 := by ring
            _ ≤ C_all * M 2 := mul_le_mul_of_nonneg_right hc2 hM2n
        have hT3 : L₁ * C₂ ≤ C_all * L₁ := by
          calc
            L₁ * C₂ = C₂ * L₁ := by ring
            _ ≤ C_all * L₁ := mul_le_mul_of_nonneg_right hc3 hL₁
        have hT4 : M 1 * K2 ≤ C_all * M 1 := by
          calc
            M 1 * K2 = K2 * M 1 := by ring
            _ ≤ C_all * M 1 := mul_le_mul_of_nonneg_right hc4 hM1n
        have h12 : M 1 + M 2 ≤ ∑ i ∈ Finset.range 3, M i := by
          have hSum3 : ∑ i ∈ Finset.range 3, M i = M 0 + M 1 + M 2 := by
            rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
          linarith [hB.M_nonneg 0 (Nat.zero_le 2)]
        calc
          H * C₁ ^ ν * C₁ ^ 2 + M 2 * (C₁ + C₁) * K1 + L₁ * C₂ + M 1 * K2
              ≤ C_all * H + C_all * M 2 + C_all * L₁ + C_all * M 1 :=
                add_le_add (add_le_add (add_le_add hT1 hT2) hT3) hT4
          _ = C_all * ((M 1 + M 2) + H + L₁) := by ring
          _ ≤ C_all * (∑ i ∈ Finset.range 3, M i + H + L₁) :=
            mul_le_mul_of_nonneg_left (add_le_add (add_le_add h12 le_rfl) le_rfl) hCall_nn
  exact ⟨J', M', H', hVal', ⟨hM'_nn, hH'_nn, hJet_le, hInc⟩, hM'_all, hH'_all⟩

/-- The graph chart `Φ_h : cylinderClosure → liftedClosedTube h` mapping the unit cylinder to `Ω_h`. -/
def graphMap {L : ℝ} (h : AddCircle L → ℝ) (hc : Continuous (liftCircle L h))
    (hp : ∀ z, 0 < h z) : Cartesian ≃ₜ Cartesian :=
  graphChart (R := 1) one_pos hc (fun z ↦ hp (z : AddCircle L))

theorem graphMap_image_cylinderTube {L : ℝ} {h : AddCircle L → ℝ}
    (hc : Continuous (liftCircle L h)) (hp : ∀ z, 0 < h z) :
    graphMap h hc hp '' cylinderTube = liftedTube h := by
  have h1 := graphChart_image_cylinder (R := 1) one_pos hc (fun z ↦ hp (z : AddCircle L))
  have hG : graphTube (fun z ↦ liftCircle L h z) = liftedTube h := by
    ext x; change ‖(WithLp.toLp 2 ![x 0, x 1] : Transverse)‖ < liftCircle L h (x 2) ↔ _; rfl
  simpa [graphMap, cylinderTube, hG] using h1

theorem graphMap_image_cylinderClosure {L : ℝ} {h : AddCircle L → ℝ}
    (hc : Continuous (liftCircle L h)) (hp : ∀ z, 0 < h z) :
    graphMap h hc hp '' cylinderClosure = liftedClosedTube h := by
  have hc0 : Continuous h := continuous_coinduced_dom.mpr hc
  rw [cylinderClosure, (graphMap h hc hp).isHomeomorph.image_closure,
    graphMap_image_cylinderTube hc hp, ← liftedClosedTube_eq_closure hc0 hp]

theorem graphMap_symm_image_liftedClosedTube {L : ℝ} {h : AddCircle L → ℝ}
    (hc : Continuous (liftCircle L h)) (hp : ∀ z, 0 < h z) :
    (graphMap h hc hp).symm '' liftedClosedTube h = cylinderClosure := by
  rw [← graphMap_image_cylinderClosure hc hp]
  ext x; simp

theorem graphMap_mem_liftedTube_iff {L : ℝ} {h : AddCircle L → ℝ}
    (hc : Continuous (liftCircle L h)) (hp : ∀ z, 0 < h z) (x : Cartesian) :
    graphMap h hc hp x ∈ liftedTube h ↔ x ∈ cylinderTube := by
  rw [← graphMap_image_cylinderTube hc hp, (graphMap h hc hp).injective.mem_set_image]

theorem graphMap_mem_liftedClosedTube_iff {L : ℝ} {h : AddCircle L → ℝ}
    (hc : Continuous (liftCircle L h)) (hp : ∀ z, 0 < h z) (x : Cartesian) :
    graphMap h hc hp x ∈ liftedClosedTube h ↔ x ∈ cylinderClosure := by
  rw [← graphMap_image_cylinderClosure hc hp, (graphMap h hc hp).injective.mem_set_image]

theorem graphMap_symm_mem_cylinderClosure_iff {L : ℝ} {h : AddCircle L → ℝ}
    (hc : Continuous (liftCircle L h)) (hp : ∀ z, 0 < h z) (y : Cartesian) :
    (graphMap h hc hp).symm y ∈ cylinderClosure ↔ y ∈ liftedClosedTube h := by
  rw [← graphMap_mem_liftedClosedTube_iff hc hp, (graphMap h hc hp).apply_symm_apply]

theorem graphMap_add_zsmul {L : ℝ} {h : AddCircle L → ℝ}
    (hc : Continuous (liftCircle L h)) (hp : ∀ z, 0 < h z) (m : ℤ) (x : Cartesian) :
    graphMap h hc hp (x + (m : ℝ) • axialShift L) = graphMap h hc hp x + (m : ℝ) • axialShift L :=
  radialMap_add_zsmul (L := L) (a := fun z ↦ liftCircle L h z / 1) (fun z ↦ by
    have hEq : ((z + L : ℝ) : AddCircle L) = (z : AddCircle L) :=
      QuotientAddGroup.eq.mpr (AddSubgroup.mem_zmultiples_iff.mpr ⟨-1, by simp⟩)
    simp [liftCircle, hEq]) m x

theorem graphMap_symm_add_zsmul {L : ℝ} {h : AddCircle L → ℝ}
    (hc : Continuous (liftCircle L h)) (hp : ∀ z, 0 < h z) (m : ℤ) (y : Cartesian) :
    (graphMap h hc hp).symm (y + (m : ℝ) • axialShift L) =
      (graphMap h hc hp).symm y + (m : ℝ) • axialShift L := by
  have h1 := graphMap_add_zsmul hc hp m ((graphMap h hc hp).symm y)
  rw [(graphMap h hc hp).apply_symm_apply] at h1
  exact ((graphMap h hc hp).symm_apply_eq).mpr h1.symm

private theorem liftCircle_inv_periodic {L : ℝ} (h : AddCircle L → ℝ) (z : ℝ) :
    (liftCircle L h (z + L) / 1)⁻¹ = (liftCircle L h z / 1)⁻¹ := by
  have hEq : ((z + L : ℝ) : AddCircle L) = (z : AddCircle L) :=
    QuotientAddGroup.eq.mpr (AddSubgroup.mem_zmultiples_iff.mpr ⟨-1, by simp⟩)
  simp [liftCircle, hEq]

private theorem liftedClosedTube_subset_strip {L : ℝ} [Fact (0 < L)] {h : AddCircle L → ℝ}
    (hc : Continuous (liftCircle L h)) (hp : ∀ z, 0 < h z) :
    ∃ R : ℝ, 0 < R ∧ liftedClosedTube h ⊆ strip R := by
  have hc0 : Continuous h := continuous_coinduced_dom.mpr hc
  have hNE : (univ : Set (AddCircle L)).Nonempty := ⟨0, mem_univ 0⟩
  obtain ⟨z₀, _, hz₀⟩ := isCompact_univ.exists_isMaxOn hNE hc0.continuousOn
  refine ⟨h z₀, hp z₀, fun y hy ↦ ?_⟩
  rw [mem_liftedClosedTube_iff_definingFunction_le hc0 hp] at hy
  change ‖(WithLp.toLp 2 ![y 0, y 1] : Transverse)‖ ≤ h z₀
  have hy' : ‖(WithLp.toLp 2 ![y 0, y 1] : Transverse)‖ ≤ liftCircle L h (y 2) := by
    rw [← sq_le_sq₀ (norm_nonneg _) (by
      have hEq : liftCircle L h (y 2) = h (y 2 : AddCircle L) := rfl
      rw [hEq]; exact (hp _).le), EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    simpa [tubeDefiningFunction] using hy
  exact hy'.trans (hz₀ (mem_univ _))

open Classical in
/-- Push a `TubeJetTuple` on `cylinderClosure` forward via `(graphMap h).symm` to a periodic field
on `PeriodicSpace L` (vanishing outside `closure (tube h)`). -/
def pushPeriodicField (L : ℝ) {k : ℕ} {ν : ℝ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] (h : AddCircle L → ℝ)
    (hh : ContDiff ℝ 3 (liftCircle L h)) (hp : ∀ z, 0 < h z)
    (u : TubeJetTuple L k ν F) : PeriodicSpace L → F := fun q ↦
  let xrep : Cartesian := WithLp.toLp 2 ![q.1 0, q.1 1, Quotient.out q.2]
  if hx : (graphMap h hh.continuous hp).symm xrep ∈ cylinderClosure then
    tubeVal u ⟨(graphMap h hh.continuous hp).symm xrep, hx⟩
  else 0

theorem liftField_pushPeriodicField {L : ℝ} {k : ℕ} {ν : ℝ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {h : AddCircle L → ℝ}
    (hh : ContDiff ℝ 3 (liftCircle L h)) (hp : ∀ z, 0 < h z)
    (u : TubeJetTuple L k ν F) {x : Cartesian} (hx : x ∈ liftedClosedTube h) :
    liftField L (pushPeriodicField L h hh hp u) x =
      tubeVal u ⟨(graphMap h hh.continuous hp).symm x,
        (graphMap_symm_mem_cylinderClosure_iff hh.continuous hp x).mpr hx⟩ := by
  let Φ := graphMap h hh.continuous hp
  let xrep : Cartesian := WithLp.toLp 2 ![(periodicProjection L x).1 0, (periodicProjection L x).1 1,
    Quotient.out (periodicProjection L x).2]
  have hq2 : ((x 2 : ℝ) : AddCircle L) = ((Quotient.out ((x 2 : ℝ) : AddCircle L) : ℝ) : AddCircle L) :=
    (Quotient.out_eq' _).symm
  obtain ⟨m, hm⟩ := AddSubgroup.mem_zmultiples_iff.mp (QuotientAddGroup.eq.mp hq2)
  have hm' : Quotient.out ((x 2 : ℝ) : AddCircle L) = x 2 + (m : ℝ) * L := by
    have hSub : -((x 2 : ℝ)) + Quotient.out ((x 2 : ℝ) : AddCircle L) = (m : ℝ) * L := by
      simpa [zsmul_eq_mul] using hm.symm
    linarith
  have hXrep : xrep = x + (m : ℝ) • axialShift L := by
    ext i; fin_cases i <;> simp [xrep, periodicProjection, axialShift, hm']
  have hSymm : Φ.symm xrep = Φ.symm x + (m : ℝ) • axialShift L := by
    rw [hXrep]
    exact graphMap_symm_add_zsmul hh.continuous hp m x
  have hMemX : Φ.symm x ∈ cylinderClosure :=
    (graphMap_symm_mem_cylinderClosure_iff hh.continuous hp x).mpr hx
  have hMemRep : Φ.symm xrep ∈ cylinderClosure := by
    rw [hSymm]
    have hRec : ∀ (n : ℤ) (z : Cartesian), z ∈ cylinderClosure → z + (n : ℝ) • axialShift L ∈ cylinderClosure := by
      intro n z hz
      rw [mem_cylinderClosure_iff] at hz ⊢
      have hEq : (WithLp.toLp 2 ![(z + (n : ℝ) • axialShift L) 0, (z + (n : ℝ) • axialShift L) 1] : Transverse) =
          WithLp.toLp 2 ![z 0, z 1] := by ext i; fin_cases i <;> simp [axialShift]
      rwa [hEq]
    exact hRec m (Φ.symm x) hMemX
  classical
  change (if hx' : Φ.symm xrep ∈ cylinderClosure then tubeVal u ⟨Φ.symm xrep, hx'⟩ else 0) =
    tubeVal u ⟨Φ.symm x, hMemX⟩
  simp only [hMemRep, ↓reduceDIte]
  have hPer : ∀ (n : ℤ) (z : ↥cylinderClosure),
      tubeVal u ⟨z.1 + (n : ℝ) • axialShift L, by
        rw [mem_cylinderClosure_iff]
        have hEq : (WithLp.toLp 2 ![(z.1 + (n : ℝ) • axialShift L) 0, (z.1 + (n : ℝ) • axialShift L) 1] : Transverse) =
            WithLp.toLp 2 ![z.1 0, z.1 1] := by ext i; fin_cases i <;> simp [axialShift]
        rw [hEq]; exact (mem_cylinderClosure_iff z.1).mp z.2⟩ = tubeVal u z := by
    intro n
    refine Int.induction_on n (fun z ↦ by
      congr 1; exact Subtype.ext (by simp)) (fun n hn z ↦ ?_) (fun n hn z ↦ ?_)
    · have hShift : z.1 + ((n + 1 : ℤ) : ℝ) • axialShift L = (z.1 + (n : ℝ) • axialShift L) + axialShift L := by
        push_cast; rw [add_smul, one_smul, add_assoc]
      have hz1 := u.2.2 ⟨0, Nat.zero_lt_succ k⟩
        ⟨z.1 + (n : ℝ) • axialShift L, by
          rw [mem_cylinderClosure_iff]
          have hEq : (WithLp.toLp 2 ![(z.1 + (n : ℝ) • axialShift L) 0, (z.1 + (n : ℝ) • axialShift L) 1] : Transverse) =
              WithLp.toLp 2 ![z.1 0, z.1 1] := by ext i; fin_cases i <;> simp [axialShift]
          rw [hEq]; exact (mem_cylinderClosure_iff z.1).mp z.2⟩
      have hzVal := congrArg (fun M : SpatialJet Cartesian F 0 ↦ M Fin.elim0) hz1
      change tubeVal u ⟨z.1 + (n : ℝ) • axialShift L + axialShift L, _⟩ =
          tubeVal u ⟨z.1 + (n : ℝ) • axialShift L, _⟩ at hzVal
      have hLHS : tubeVal u ⟨z.1 + ((↑n + 1 : ℤ) : ℝ) • axialShift L, by
            rw [mem_cylinderClosure_iff]
            have hEq : (WithLp.toLp 2 ![(z.1 + ((↑n + 1 : ℤ) : ℝ) • axialShift L) 0,
                (z.1 + ((↑n + 1 : ℤ) : ℝ) • axialShift L) 1] : Transverse) =
                WithLp.toLp 2 ![z.1 0, z.1 1] := by ext i; fin_cases i <;> simp [axialShift]
            rw [hEq]; exact (mem_cylinderClosure_iff z.1).mp z.2⟩ =
          tubeVal u ⟨z.1 + (n : ℝ) • axialShift L + axialShift L, by
            rw [mem_cylinderClosure_iff]
            have hEq : (WithLp.toLp 2 ![(z.1 + (n : ℝ) • axialShift L + axialShift L) 0,
                (z.1 + (n : ℝ) • axialShift L + axialShift L) 1] : Transverse) =
                WithLp.toLp 2 ![z.1 0, z.1 1] := by ext i; fin_cases i <;> simp [axialShift]
            rw [hEq]; exact (mem_cylinderClosure_iff z.1).mp z.2⟩ := by
        congr 1; exact Subtype.ext hShift
      have hRHS : tubeVal u ⟨z.1 + (n : ℝ) • axialShift L, by
            rw [mem_cylinderClosure_iff]
            have hEq : (WithLp.toLp 2 ![(z.1 + (n : ℝ) • axialShift L) 0,
                (z.1 + (n : ℝ) • axialShift L) 1] : Transverse) =
                WithLp.toLp 2 ![z.1 0, z.1 1] := by ext i; fin_cases i <;> simp [axialShift]
            rw [hEq]; exact (mem_cylinderClosure_iff z.1).mp z.2⟩ =
          tubeVal u ⟨z.1 + ((↑n : ℤ) : ℝ) • axialShift L, by
            rw [mem_cylinderClosure_iff]
            have hEq : (WithLp.toLp 2 ![(z.1 + ((↑n : ℤ) : ℝ) • axialShift L) 0,
                (z.1 + ((↑n : ℤ) : ℝ) • axialShift L) 1] : Transverse) =
                WithLp.toLp 2 ![z.1 0, z.1 1] := by ext i; fin_cases i <;> simp [axialShift]
            rw [hEq]; exact (mem_cylinderClosure_iff z.1).mp z.2⟩ := by
        congr 1
      exact hLHS.trans (hzVal.trans (hRHS.trans (hn z)))
    · have hMem : ∀ r : ℝ, z.1 + r • axialShift L ∈ cylinderClosure := fun r ↦ by
        rw [mem_cylinderClosure_iff]
        have hEq : (WithLp.toLp 2 ![(z.1 + r • axialShift L) 0,
            (z.1 + r • axialShift L) 1] : Transverse) =
            WithLp.toLp 2 ![z.1 0, z.1 1] := by ext i; fin_cases i <;> simp [axialShift]
        rw [hEq]; exact (mem_cylinderClosure_iff z.1).mp z.2
      let z' : ↥cylinderClosure := ⟨z.1 + ((Int.negSucc n : ℤ) : ℝ) • axialShift L, hMem _⟩
      have hz1 := congrArg (fun M : SpatialJet Cartesian F 0 ↦ M Fin.elim0) (u.2.2 ⟨0, Nat.zero_lt_succ k⟩ z')
      change tubeVal u ⟨z'.1 + axialShift L, (shiftCylinderClosure L z').2⟩ = tubeVal u z' at hz1
      have hEq1 : (⟨z'.1 + axialShift L, (shiftCylinderClosure L z').2⟩ : ↥cylinderClosure) =
          ⟨z.1 + ((-(n : ℤ) : ℤ) : ℝ) • axialShift L, hMem _⟩ := by
        apply Subtype.ext
        have hCoeff : ((-(n : ℤ) : ℤ) : ℝ) = ((Int.negSucc n : ℤ) : ℝ) + 1 := by
          push_cast [Int.negSucc_eq]; ring
        dsimp only [z']
        rw [hCoeff, add_smul, one_smul, add_assoc]
      rw [hEq1] at hz1
      have hz' : z' = ⟨z.1 + ((-(n : ℤ) - 1 : ℤ) : ℝ) • axialShift L, hMem _⟩ :=
        Subtype.ext (by dsimp only [z']; rw [Int.negSucc_eq]; congr 2; push_cast; ring)
      exact (congrArg (tubeVal u) hz'.symm).trans (hz1.symm.trans (hn z))
  convert hPer m ⟨Φ.symm x, hMemX⟩ using 2
  exact Subtype.ext hSymm

theorem pushPeriodicField_add {L : ℝ} {k : ℕ} {ν : ℝ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {h : AddCircle L → ℝ}
    (hh : ContDiff ℝ 3 (liftCircle L h)) (hp : ∀ z, 0 < h z) (u v : TubeJetTuple L k ν F) :
    pushPeriodicField L h hh hp (u + v) =
      pushPeriodicField L h hh hp u + pushPeriodicField L h hh hp v := by
  ext q
  dsimp only [pushPeriodicField, Pi.add_apply]
  split_ifs
  · rfl
  · simp

theorem pushPeriodicField_smul {L : ℝ} {k : ℕ} {ν : ℝ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {h : AddCircle L → ℝ}
    (hh : ContDiff ℝ 3 (liftCircle L h)) (hp : ∀ z, 0 < h z) (c : ℝ) (u : TubeJetTuple L k ν F) :
    pushPeriodicField L h hh hp (c • u) = c • pushPeriodicField L h hh hp u := by
  ext q
  dsimp only [pushPeriodicField, Pi.smul_apply]
  split_ifs
  · rfl
  · simp

private theorem mem_closure_tube_iff {L : ℝ} {h : AddCircle L → ℝ}
    (hc : Continuous h) (hp : ∀ z, 0 < h z) (q : PeriodicSpace L) :
    q ∈ closure (tube h) ↔ ‖q.1‖ ≤ h q.2 := by
  constructor
  · intro hq
    have hClosed : IsClosed {p : PeriodicSpace L | ‖p.1‖ ≤ h p.2} :=
      isClosed_le continuous_fst.norm (hc.comp continuous_snd)
    exact (closure_minimal (fun (p : PeriodicSpace L) (hp' : ‖p.1‖ < h p.2) ↦ le_of_lt hp') hClosed) hq
  · intro hq
    rw [Metric.mem_closure_iff]
    intro ε hε
    let t : ℝ := max (1 - ε / (2 * (‖q.1‖ + 1))) 0
    have ht0 : 0 ≤ t := le_max_right _ _
    have ht1 : t < 1 := max_lt (sub_lt_self 1 (by positivity)) one_pos
    have h1mt : 1 - t ≤ ε / (2 * (‖q.1‖ + 1)) := by
      have : 1 - ε / (2 * (‖q.1‖ + 1)) ≤ t := le_max_left _ _
      linarith
    refine ⟨(t • q.1, q.2), ?_, ?_⟩
    · change ‖t • q.1‖ < h q.2
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht0]
      by_cases hq0 : ‖q.1‖ = 0
      · rw [hq0, mul_zero]; exact hp q.2
      · exact (mul_lt_mul_of_pos_right ht1 (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hq0))).trans_le
          (by simpa using hq)
    · rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, dist_eq_norm]
      have hSub : q.1 - t • q.1 = (1 - t) • q.1 := by rw [sub_smul, one_smul]
      rw [hSub, norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr ht1.le)]
      calc
        (1 - t) * ‖q.1‖ ≤ (ε / (2 * (‖q.1‖ + 1))) * ‖q.1‖ :=
          mul_le_mul_of_nonneg_right h1mt (norm_nonneg _)
        _ < ε := by
          have hP : 0 < ‖q.1‖ + 1 := by positivity
          have hLt : ‖q.1‖ / (2 * (‖q.1‖ + 1)) < 1 := by
            rw [div_lt_one (by positivity)]; linarith [norm_nonneg q.1]
          calc
            ε / (2 * (‖q.1‖ + 1)) * ‖q.1‖ = ε * (‖q.1‖ / (2 * (‖q.1‖ + 1))) := by ring
            _ < ε * 1 := mul_lt_mul_of_pos_left hLt hε
            _ = ε := mul_one ε

private theorem radialMap_rotateCartesian (a : ℝ → ℝ) (θ : ℝ) (x : Cartesian) :
    radialMap a (rotateCartesian θ x) = rotateCartesian θ (radialMap a x) := by
  have hz : (rotateCartesian θ x) 2 = x 2 := rfl
  ext i; fin_cases i
  · change a ((rotateCartesian θ x) 2) * (Real.cos θ * x 0 - Real.sin θ * x 1) =
      Real.cos θ * (a (x 2) * x 0) - Real.sin θ * (a (x 2) * x 1)
    rw [hz]; ring
  · change a ((rotateCartesian θ x) 2) * (Real.sin θ * x 0 + Real.cos θ * x 1) =
      Real.sin θ * (a (x 2) * x 0) + Real.cos θ * (a (x 2) * x 1)
    rw [hz]; ring
  · rfl

private theorem radialMap_reflect (a : ℝ → ℝ) (x : Cartesian) :
    radialMap a (WithLp.toLp 2 ![x 0, -x 1, x 2]) =
      WithLp.toLp 2 ![(radialMap a x) 0, -(radialMap a x) 1, (radialMap a x) 2] := by
  ext i; fin_cases i <;> simp [radialMap, mul_neg]

private theorem graphMap_symm_rotateCartesian {L : ℝ} {h : AddCircle L → ℝ}
    (hc : Continuous (liftCircle L h)) (hp : ∀ z, 0 < h z) (θ : ℝ) (y : Cartesian) :
    (graphMap h hc hp).symm (rotateCartesian θ y) =
      rotateCartesian θ ((graphMap h hc hp).symm y) :=
  radialMap_rotateCartesian (fun z ↦ (liftCircle L h z / 1)⁻¹) θ y

private theorem graphMap_symm_reflect {L : ℝ} {h : AddCircle L → ℝ}
    (hc : Continuous (liftCircle L h)) (hp : ∀ z, 0 < h z) (y : Cartesian) :
    (graphMap h hc hp).symm (WithLp.toLp 2 ![y 0, -y 1, y 2]) =
      WithLp.toLp 2 ![((graphMap h hc hp).symm y) 0, -((graphMap h hc hp).symm y) 1,
        ((graphMap h hc hp).symm y) 2] :=
  radialMap_reflect (fun z ↦ (liftCircle L h z / 1)⁻¹) y

theorem velocityO2EquivariantOn_pushPeriodicField {L : ℝ} {k : ℕ} {ν : ℝ}
    {h : AddCircle L → ℝ} (hh : ContDiff ℝ 3 (liftCircle L h)) (hp : ∀ z, 0 < h z)
    (u : TubeVel L k ν) :
    VelocityO2EquivariantOn (closure (tube h)) (pushPeriodicField L h hh hp u.1) := by
  have hc0 : Continuous h := continuous_coinduced_dom.mpr hh.continuous
  intro q hq
  have hq_norm : ‖q.1‖ ≤ h q.2 := (mem_closure_tube_iff hc0 hp q).mp hq
  let x : Cartesian := WithLp.toLp 2 ![q.1 0, q.1 1, Quotient.out q.2]
  have hx_tube : x ∈ liftedClosedTube h := by
    rw [mem_liftedClosedTube_iff_definingFunction_le hc0 hp, tubeDefiningFunction]
    have hq' : x 0 ^ 2 + x 1 ^ 2 = q.1 0 ^ 2 + q.1 1 ^ 2 := by simp [x]
    have hSq := (sq_le_sq₀ (norm_nonneg _) (hp q.2).le).2 hq_norm
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two] at hSq
    rw [hq', show liftCircle L h (x 2) = h q.2 from by simp only [liftCircle]; congr 1; exact Quotient.out_eq' q.2]
    exact sub_nonpos.mpr hSq
  have hx_prj : periodicProjection L x = q := by
    apply Prod.ext
    · ext i; fin_cases i <;> rfl
    · exact Quotient.out_eq' q.2
  refine ⟨fun θ ↦ ?_, ?_⟩
  · let xr : Cartesian := rotateCartesian θ x
    have hxr_prj : periodicProjection L xr = (rotateTransverse θ q.1, q.2) := by
      apply Prod.ext
      · ext i; fin_cases i <;> rfl
      · exact Quotient.out_eq' q.2
    have hxr_tube : xr ∈ liftedClosedTube h := by
      rw [mem_liftedClosedTube_iff_definingFunction_le hc0 hp, tubeDefiningFunction]
      have hTr : (WithLp.toLp 2 ![xr 0, xr 1] : Transverse) = rotateTransverse θ q.1 := by
        ext i; fin_cases i <;> rfl
      have hSq := (sq_le_sq₀ (norm_nonneg _) (hp q.2).le).2 hq_norm
      have hEq : xr 0 ^ 2 + xr 1 ^ 2 = q.1 0 ^ 2 + q.1 1 ^ 2 := by
        have hN := congrArg (fun z : Transverse ↦ ‖z‖ ^ 2) hTr
        rw [rotateTransverse_norm] at hN
        simpa [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two] using hN
      rw [hEq, show liftCircle L h (xr 2) = h q.2 from by simp only [liftCircle]; congr 1; exact Quotient.out_eq' q.2]
      exact sub_nonpos.mpr (by simpa [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two] using hSq)
    rw [← hxr_prj, ← hx_prj]
    change liftField L (pushPeriodicField L h hh hp u.1) xr =
      rotateCartesian θ (liftField L (pushPeriodicField L h hh hp u.1) x)
    rw [liftField_pushPeriodicField hh hp u.1 hxr_tube, liftField_pushPeriodicField hh hp u.1 hx_tube]
    have hSymm : (graphMap h hh.continuous hp).symm xr =
        rotateCartesian θ ((graphMap h hh.continuous hp).symm x) :=
      graphMap_symm_rotateCartesian hh.continuous hp θ x
    have hCl : (graphMap h hh.continuous hp).symm x ∈ cylinderClosure :=
      (graphMap_symm_mem_cylinderClosure_iff hh.continuous hp x).mpr hx_tube
    have hRot := (u.2 ⟨(graphMap h hh.continuous hp).symm x, hCl⟩).1 θ
    change tubeVal u.1 ⟨WithLp.toLp 2 ![Real.cos θ * ((graphMap h hh.continuous hp).symm x) 0 -
          Real.sin θ * ((graphMap h hh.continuous hp).symm x) 1,
        Real.sin θ * ((graphMap h hh.continuous hp).symm x) 0 +
          Real.cos θ * ((graphMap h hh.continuous hp).symm x) 1,
        ((graphMap h hh.continuous hp).symm x) 2], _⟩ =
      rotateCartesian θ (tubeVal u.1 ⟨(graphMap h hh.continuous hp).symm x, hCl⟩) at hRot
    rw [← hRot]
    congr 1; exact Subtype.ext hSymm
  · let xref : Cartesian := WithLp.toLp 2 ![x 0, -x 1, x 2]
    have hxref_prj : periodicProjection L xref = (WithLp.toLp 2 ![q.1 0, -q.1 1], q.2) := by
      apply Prod.ext
      · ext i; fin_cases i <;> rfl
      · exact Quotient.out_eq' q.2
    have hxref_tube : xref ∈ liftedClosedTube h := by
      rw [mem_liftedClosedTube_iff_definingFunction_le hc0 hp, tubeDefiningFunction]
      have hSq := (sq_le_sq₀ (norm_nonneg _) (hp q.2).le).2 hq_norm
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two] at hSq
      have hN' : xref 0 ^ 2 + xref 1 ^ 2 = q.1 0 ^ 2 + q.1 1 ^ 2 := by simp [xref, x]
      rw [hN', show liftCircle L h (xref 2) = h q.2 from by simp only [liftCircle]; congr 1; exact Quotient.out_eq' q.2]
      exact sub_nonpos.mpr hSq
    rw [← hxref_prj, ← hx_prj]
    change liftField L (pushPeriodicField L h hh hp u.1) xref =
      WithLp.toLp 2 ![(liftField L (pushPeriodicField L h hh hp u.1) x) 0,
        -((liftField L (pushPeriodicField L h hh hp u.1) x) 1),
        (liftField L (pushPeriodicField L h hh hp u.1) x) 2]
    rw [liftField_pushPeriodicField hh hp u.1 hxref_tube, liftField_pushPeriodicField hh hp u.1 hx_tube]
    have hSymm : (graphMap h hh.continuous hp).symm xref =
        WithLp.toLp 2 ![((graphMap h hh.continuous hp).symm x) 0,
          -((graphMap h hh.continuous hp).symm x) 1,
          ((graphMap h hh.continuous hp).symm x) 2] :=
      graphMap_symm_reflect hh.continuous hp x
    have hCl : (graphMap h hh.continuous hp).symm x ∈ cylinderClosure :=
      (graphMap_symm_mem_cylinderClosure_iff hh.continuous hp x).mpr hx_tube
    have hRef := (u.2 ⟨(graphMap h hh.continuous hp).symm x, hCl⟩).2
    rw [← hRef]
    congr 1; exact Subtype.ext hSymm

theorem scalarO2InvariantOn_pushPeriodicField {L : ℝ} {k : ℕ} {ν : ℝ}
    {h : AddCircle L → ℝ} (hh : ContDiff ℝ 3 (liftCircle L h)) (hp : ∀ z, 0 < h z)
    (p : TubePres L k ν) :
    ScalarO2InvariantOn (closure (tube h)) (pushPeriodicField L h hh hp p.1) := by
  have hc0 : Continuous h := continuous_coinduced_dom.mpr hh.continuous
  intro q hq
  have hq_norm : ‖q.1‖ ≤ h q.2 := (mem_closure_tube_iff hc0 hp q).mp hq
  let x : Cartesian := WithLp.toLp 2 ![q.1 0, q.1 1, Quotient.out q.2]
  have hx_tube : x ∈ liftedClosedTube h := by
    rw [mem_liftedClosedTube_iff_definingFunction_le hc0 hp, tubeDefiningFunction]
    have hSq := (sq_le_sq₀ (norm_nonneg _) (hp q.2).le).2 hq_norm
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two] at hSq
    have hq' : x 0 ^ 2 + x 1 ^ 2 = q.1 0 ^ 2 + q.1 1 ^ 2 := by simp [x]
    rw [hq', show liftCircle L h (x 2) = h q.2 from by simp only [liftCircle]; congr 1; exact Quotient.out_eq' q.2]
    exact sub_nonpos.mpr hSq
  have hx_prj : periodicProjection L x = q := by
    apply Prod.ext
    · ext i; fin_cases i <;> rfl
    · exact Quotient.out_eq' q.2
  have hCl : (graphMap h hh.continuous hp).symm x ∈ cylinderClosure :=
    (graphMap_symm_mem_cylinderClosure_iff hh.continuous hp x).mpr hx_tube
  refine ⟨fun θ ↦ ?_, ?_⟩
  · let xr : Cartesian := rotateCartesian θ x
    have hxr_prj : periodicProjection L xr = (rotateTransverse θ q.1, q.2) := by
      apply Prod.ext
      · ext i; fin_cases i <;> rfl
      · exact Quotient.out_eq' q.2
    have hxr_tube : xr ∈ liftedClosedTube h := by
      rw [mem_liftedClosedTube_iff_definingFunction_le hc0 hp, tubeDefiningFunction]
      have hTr : (WithLp.toLp 2 ![xr 0, xr 1] : Transverse) = rotateTransverse θ q.1 := by
        ext i; fin_cases i <;> rfl
      have hSq := (sq_le_sq₀ (norm_nonneg _) (hp q.2).le).2 hq_norm
      have hEq : xr 0 ^ 2 + xr 1 ^ 2 = q.1 0 ^ 2 + q.1 1 ^ 2 := by
        have hN := congrArg (fun z : Transverse ↦ ‖z‖ ^ 2) hTr
        rw [rotateTransverse_norm] at hN
        simpa [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two] using hN
      rw [hEq, show liftCircle L h (xr 2) = h q.2 from by simp only [liftCircle]; congr 1; exact Quotient.out_eq' q.2]
      exact sub_nonpos.mpr (by simpa [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two] using hSq)
    rw [← hxr_prj, ← hx_prj]
    change liftField L (pushPeriodicField L h hh hp p.1) xr =
      liftField L (pushPeriodicField L h hh hp p.1) x
    rw [liftField_pushPeriodicField hh hp p.1 hxr_tube, liftField_pushPeriodicField hh hp p.1 hx_tube]
    have hSymm : (graphMap h hh.continuous hp).symm xr =
        rotateCartesian θ ((graphMap h hh.continuous hp).symm x) :=
      graphMap_symm_rotateCartesian hh.continuous hp θ x
    have hRot := (p.2 ⟨(graphMap h hh.continuous hp).symm x, hCl⟩).1 θ
    rw [← hRot]
    congr 1; exact Subtype.ext hSymm
  · let xref : Cartesian := WithLp.toLp 2 ![x 0, -x 1, x 2]
    have hxref_prj : periodicProjection L xref = (WithLp.toLp 2 ![q.1 0, -q.1 1], q.2) := by
      apply Prod.ext
      · ext i; fin_cases i <;> rfl
      · exact Quotient.out_eq' q.2
    have hxref_tube : xref ∈ liftedClosedTube h := by
      rw [mem_liftedClosedTube_iff_definingFunction_le hc0 hp, tubeDefiningFunction]
      have hSq := (sq_le_sq₀ (norm_nonneg _) (hp q.2).le).2 hq_norm
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two] at hSq
      have hN' : xref 0 ^ 2 + xref 1 ^ 2 = q.1 0 ^ 2 + q.1 1 ^ 2 := by simp [xref, x]
      rw [hN', show liftCircle L h (xref 2) = h q.2 from by simp only [liftCircle]; congr 1; exact Quotient.out_eq' q.2]
      exact sub_nonpos.mpr hSq
    rw [← hxref_prj, ← hx_prj]
    change liftField L (pushPeriodicField L h hh hp p.1) xref =
      liftField L (pushPeriodicField L h hh hp p.1) x
    rw [liftField_pushPeriodicField hh hp p.1 hxref_tube, liftField_pushPeriodicField hh hp p.1 hx_tube]
    have hSymm : (graphMap h hh.continuous hp).symm xref =
        WithLp.toLp 2 ![((graphMap h hh.continuous hp).symm x) 0,
          -((graphMap h hh.continuous hp).symm x) 1,
          ((graphMap h hh.continuous hp).symm x) 2] :=
      graphMap_symm_reflect hh.continuous hp x
    have hRef := (p.2 ⟨(graphMap h hh.continuous hp).symm x, hCl⟩).2
    rw [← hRef]
    congr 1; exact Subtype.ext hSymm

private theorem iteratedFDeriv_tubeJetTuple {L : ℝ} {k : ℕ} {ν : ℝ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] (u : TubeJetTuple L k ν F) :
    ∀ (j : ℕ) (hj : j ≤ k) {x : Cartesian}, x ∈ cylinderTube →
      iteratedFDeriv ℝ j (fun y ↦ continuousMultilinearCurryFin0 ℝ Cartesian F
        ((u.1 ⟨0, Nat.zero_lt_succ k⟩).toCartesian y)) x =
        (u.1 ⟨j, Nat.lt_succ_of_le hj⟩).toCartesian x
  | 0, _, x, _ => by
    ext m
    rw [iteratedFDeriv_zero_apply, Subsingleton.elim m Fin.elim0]
    simp only [continuousMultilinearCurryFin0_apply]
    congr 1
    exact Subsingleton.elim _ _
  | j + 1, hj, x, hx => by
    have hj' : j ≤ k := Nat.le_of_succ_le hj
    have ih : ∀ y ∈ cylinderTube,
        iteratedFDeriv ℝ j (fun z ↦ continuousMultilinearCurryFin0 ℝ Cartesian F
          ((u.1 ⟨0, Nat.zero_lt_succ k⟩).toCartesian z)) y =
          (u.1 ⟨j, Nat.lt_succ_of_le hj'⟩).toCartesian y := fun y hy ↦
      iteratedFDeriv_tubeJetTuple u j hj' hy
    have hEqNhds : (iteratedFDeriv ℝ j (fun z ↦ continuousMultilinearCurryFin0 ℝ Cartesian F
        ((u.1 ⟨0, Nat.zero_lt_succ k⟩).toCartesian z))) =ᶠ[𝓝 x]
        (u.1 ⟨j, Nat.lt_succ_of_le hj'⟩).toCartesian :=
      Filter.eventuallyEq_iff_exists_mem.mpr ⟨cylinderTube, isOpen_cylinderTube.mem_nhds hx, ih⟩
    have hD : fderiv ℝ (iteratedFDeriv ℝ j (fun z ↦ continuousMultilinearCurryFin0 ℝ Cartesian F
        ((u.1 ⟨0, Nat.zero_lt_succ k⟩).toCartesian z))) x =
        fderiv ℝ (u.1 ⟨j, Nat.lt_succ_of_le hj'⟩).toCartesian x :=
      hEqNhds.fderiv_eq
    have hU : HasFDerivAt (u.1 ⟨j, Nat.lt_succ_of_le hj'⟩).toCartesian
        ((continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j + 1) ↦ Cartesian) F)
          ((u.1 ⟨j + 1, Nat.lt_succ_of_le hj⟩).toCartesian x)) x :=
      u.2.1 ⟨j, Nat.lt_of_lt_of_le (Nat.lt_succ_self j) hj⟩ x hx
    rw [iteratedFDeriv_succ_eq_comp_left]
    change (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j + 1) ↦ Cartesian) F).symm
        (fderiv ℝ (iteratedFDeriv ℝ j (fun z ↦ continuousMultilinearCurryFin0 ℝ Cartesian F
          ((u.1 ⟨0, Nat.zero_lt_succ k⟩).toCartesian z))) x) =
      (u.1 ⟨j + 1, Nat.lt_succ_of_le hj⟩).toCartesian x
    rw [hD, hU.fderiv]
    exact (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j + 1) ↦ Cartesian) F).symm_apply_apply _

private theorem contDiffOn_tubeJetTuple_toCartesian {L : ℝ} {k : ℕ} {ν : ℝ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] (u : TubeJetTuple L k ν F) :
    ContDiffOn ℝ k (fun y ↦ continuousMultilinearCurryFin0 ℝ Cartesian F
      ((u.1 ⟨0, Nat.zero_lt_succ k⟩).toCartesian y)) cylinderTube := by
  refine contDiffOn_of_continuousOn_differentiableOn ?_ ?_
  · intro m hm
    have hm_le : m ≤ k := by exact_mod_cast hm
    have hEq : EqOn (fun x ↦ iteratedFDerivWithin ℝ m
        (fun y ↦ continuousMultilinearCurryFin0 ℝ Cartesian F ((u.1 ⟨0, Nat.zero_lt_succ k⟩).toCartesian y))
        cylinderTube x)
        (u.1 ⟨m, Nat.lt_succ_of_le hm_le⟩).toCartesian cylinderTube := fun x hx ↦ by
      dsimp only
      rw [iteratedFDerivWithin_of_isOpen _ isOpen_cylinderTube hx]
      exact iteratedFDeriv_tubeJetTuple u m hm_le hx
    exact ((u.1 ⟨m, Nat.lt_succ_of_le hm_le⟩).continuousOn_toCartesian.mono
      (fun _ hx ↦ subset_cylinderClosure_of_mem_tube hx)).congr hEq
  · intro m hm
    have hm_lt : m < k := by exact_mod_cast hm
    intro x hx
    have hEq : EqOn (fun y ↦ iteratedFDerivWithin ℝ m
        (fun z ↦ continuousMultilinearCurryFin0 ℝ Cartesian F ((u.1 ⟨0, Nat.zero_lt_succ k⟩).toCartesian z))
        cylinderTube y)
        (u.1 ⟨m, Nat.lt_succ_of_le hm_lt.le⟩).toCartesian cylinderTube := fun y hy ↦ by
      dsimp only
      rw [iteratedFDerivWithin_of_isOpen _ isOpen_cylinderTube hy]
      exact iteratedFDeriv_tubeJetTuple u m hm_lt.le hy
    have hDiffAt : DifferentiableAt ℝ (u.1 ⟨m, Nat.lt_succ_of_le hm_lt.le⟩).toCartesian x :=
      (u.2.1 ⟨m, hm_lt⟩ x hx).differentiableAt
    exact (hDiffAt.differentiableWithinAt).congr_of_eventuallyEq
      (Filter.eventuallyEq_iff_exists_mem.mpr ⟨cylinderTube,
        mem_nhdsWithin_of_mem_nhds (isOpen_cylinderTube.mem_nhds hx), fun y hy ↦ hEq hy⟩)
      (hEq hx)

private def transferClosedPatchJets {F : Type*} {U : Set Cartesian} {f g : Cartesian → F} {k : ℕ}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (hU : IsOpen U) (hEqCl : EqOn f g (closure U)) (J : ClosedPatchJets U f k) :
    ClosedPatchJets U g k where
  isOpen := J.isOpen
  contDiffOn := J.contDiffOn.congr (fun x hx ↦ (hEqCl (subset_closure hx)).symm)
  jet := J.jet
  agree := fun j hj x hx ↦ by
    have hIterEq : ∀ m : ℕ, iteratedFDeriv ℝ m f x = iteratedFDeriv ℝ m g x := fun m ↦ by
      have hE : ∀ m : ℕ, ∀ y ∈ U, iteratedFDeriv ℝ m f y = iteratedFDeriv ℝ m g y := by
        intro m
        induction m with
        | zero => intro y hy; ext w; simp [iteratedFDeriv_zero_apply, hEqCl (subset_closure hy)]
        | succ m ih =>
          intro y hy
          have hN : iteratedFDeriv ℝ m f =ᶠ[𝓝 y] iteratedFDeriv ℝ m g :=
            Filter.eventuallyEq_iff_exists_mem.mpr ⟨U, hU.mem_nhds hy, ih⟩
          rw [iteratedFDeriv_succ_eq_comp_left, iteratedFDeriv_succ_eq_comp_left]
          dsimp only [Function.comp_apply]
          congr 1
          exact hN.fderiv_eq
      exact hE m x hx
    rw [iteratedFDerivWithin_of_isOpen _ hU hx, J.agree j hj hx,
      iteratedFDerivWithin_of_isOpen _ hU hx, hIterEq j]
  continuous := J.continuous

theorem hasClosedTubeHolder_pushPeriodicField {L : ℝ} [Fact (0 < L)] {h : AddCircle L → ℝ}
    (hh : ContDiff ℝ 3 (liftCircle L h)) (hp : ∀ z, 0 < h z)
    {k : ℕ} (hk : k ≤ 2) {ν : ℝ} (hν₀ : 0 ≤ ν) (hν₁ : ν ≤ 1)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : TubeJetTuple L k ν F,
      HasClosedTubeHolder L h k ν (pushPeriodicField L h hh hp u) ∧
      closedTubeHolderNorm L h k ν (pushPeriodicField L h hh hp u) ≤ C * ‖u‖ := by
  have hL : 0 < L := Fact.out
  have hc0 : Continuous h := continuous_coinduced_dom.mpr hh.continuous
  let aInv : ℝ → ℝ := fun z ↦ (liftCircle L h z / 1)⁻¹
  have haPer : ∀ z, aInv (z + L) = aInv z := liftCircle_inv_periodic h
  have ha3 : ContDiff ℝ 3 aInv := (hh.div_const 1).inv fun z ↦ by
    have hEq : liftCircle L h z = h (z : AddCircle L) := rfl
    rw [hEq, div_one]
    exact (hp (z : AddCircle L)).ne'
  obtain ⟨R, hR, hTube_strip⟩ := liftedClosedTube_subset_strip hh.continuous hp
  have hStripCl : closure (liftedTube h) ⊆ strip R := by
    rw [← liftedClosedTube_eq_closure hc0 hp]; exact hTube_strip
  obtain ⟨C₁, _, _, hC₁, _, _, _, _, hLip0, _, _⟩ := radialMap_strip_bounds hL haPer ha3 R
  let Φ := graphMap h hh.continuous hp
  have hMaps : ∀ y ∈ liftedTube h, radialMap aInv y ∈ cylinderTube := fun y hy ↦ by
    change Φ.symm y ∈ cylinderTube
    rw [← graphMap_mem_liftedTube_iff hh.continuous hp, Φ.apply_symm_apply]; exact hy
  have hMaps_cl : ∀ y ∈ closure (liftedTube h), radialMap aInv y ∈ cylinderClosure := fun y hy ↦ by
    change Φ.symm y ∈ cylinderClosure
    rw [← graphMap_mem_liftedClosedTube_iff hh.continuous hp, Φ.apply_symm_apply]
    rwa [← liftedClosedTube_eq_closure hc0 hp] at hy
  obtain ⟨C_comp, hCcomp_nn, hEx⟩ := radialMap_closedPatchJets_comp hL haPer ha3
    (isOpen_liftedTube hc0) isOpen_cylinderTube hStripCl hMaps hMaps_cl hk hν₀ hν₁ F
  let gCyl : TubeJetTuple L k ν F → Cartesian → F := fun u y ↦
    continuousMultilinearCurryFin0 ℝ Cartesian F ((u.1 ⟨0, Nat.zero_lt_succ k⟩).toCartesian y)
  let mkJCyl : ∀ u : TubeJetTuple L k ν F,
      ClosedPatchJets cylinderTube (gCyl u) k := fun u ↦
    { isOpen := isOpen_cylinderTube
      contDiffOn := contDiffOn_tubeJetTuple_toCartesian u
      jet := fun j x ↦ if hj : j ≤ k then (u.1 ⟨j, Nat.lt_succ_of_le hj⟩).toCartesian x else 0
      agree := fun j hj x hx ↦ by
        simp only [hj, ↓reduceDIte]
        rw [iteratedFDerivWithin_of_isOpen _ isOpen_cylinderTube hx]
        exact (iteratedFDeriv_tubeJetTuple u j hj hx).symm
      continuous := fun j hj ↦ by
        simp only [hj, ↓reduceDIte]
        rw [show closure cylinderTube = cylinderClosure from rfl]
        exact (u.1 ⟨j, Nat.lt_succ_of_le hj⟩).continuousOn_toCartesian }
  let C_tot : ℝ := ((k : ℝ) + 1) * C_comp * ((k : ℝ) + 1) + C_comp * ((k : ℝ) + 2 + C₁ ^ ν)
  refine ⟨C_tot, by positivity, fun u ↦ ?_⟩
  obtain ⟨J', M', H', hVal', hB', hM'_bd, hH'_bd⟩ := hEx (mkJCyl u)
    (fun x hx ↦ by
      dsimp only [ClosedPatchJets.value, mkJCyl, gCyl]
      simp only [Nat.zero_le k, ↓reduceDIte, continuousMultilinearCurryFin0_apply]
      exact congrArg ((u.1 ⟨0, Nat.zero_lt_succ k⟩).toCartesian x) (Subsingleton.elim _ _))
    (M := fun _ ↦ ‖u‖) (H := ‖u‖) (L₁ := ‖u‖ * C₁ ^ ν)
    ⟨fun _ _ ↦ norm_nonneg u, norm_nonneg u,
      fun j hj x hx ↦ by
        have hx' : x ∈ cylinderClosure := hx
        simp only [mkJCyl, hj, ↓reduceDIte, CylinderHolder.toCartesian_apply_mem _ hx']
        exact ((u.1 ⟨j, Nat.lt_succ_of_le hj⟩).norm_apply_le ⟨x, hx'⟩).trans
          (norm_le_pi_norm u.1 ⟨j, Nat.lt_succ_of_le hj⟩),
      fun x hx y hy hxy ↦ by
        have hx' : x ∈ cylinderClosure := hx
        have hy' : y ∈ cylinderClosure := hy
        simp only [mkJCyl, le_rfl, ↓reduceDIte,
          CylinderHolder.toCartesian_apply_mem _ hx', CylinderHolder.toCartesian_apply_mem _ hy']
        exact ((u.1 ⟨k, Nat.lt_succ_of_le le_rfl⟩).norm_sub_le_holder ⟨x, hx'⟩ ⟨y, hy'⟩).trans
          (mul_le_mul_of_nonneg_right (norm_le_pi_norm u.1 _) (Real.rpow_nonneg dist_nonneg _))⟩
    (by positivity)
    (fun hk2 x hx y hy ↦ by
      have hx' : x ∈ closure (liftedTube h) := hx
      have hy' : y ∈ closure (liftedTube h) := hy
      have hx_c : Φ.symm x ∈ cylinderClosure := hMaps_cl x hx'
      have hy_c : Φ.symm y ∈ cylinderClosure := hMaps_cl y hy'
      have hEq_k : 1 ≤ k := by omega
      simp only [mkJCyl, hEq_k, ↓reduceDIte]
      have hPhiSymmX : radialMap aInv x = Φ.symm x := rfl
      have hPhiSymmY : radialMap aInv y = Φ.symm y := rfl
      rw [hPhiSymmX, hPhiSymmY,
        CylinderHolder.toCartesian_apply_mem _ hx_c, CylinderHolder.toCartesian_apply_mem _ hy_c]
      have hH1 := (u.1 ⟨1, Nat.lt_succ_of_le hEq_k⟩).norm_sub_le_holder ⟨Φ.symm x, hx_c⟩ ⟨Φ.symm y, hy_c⟩
      have hD : dist (Φ.symm x) (Φ.symm y) ^ ν ≤ C₁ ^ ν * dist x y ^ ν := by
        rw [dist_eq_norm, dist_eq_norm]
        calc
          ‖Φ.symm x - Φ.symm y‖ ^ ν ≤ (C₁ * ‖x - y‖) ^ ν :=
            Real.rpow_le_rpow (norm_nonneg _) (hLip0 x (hStripCl hx') y (hStripCl hy')) hν₀
          _ = C₁ ^ ν * ‖x - y‖ ^ ν := Real.mul_rpow hC₁ (norm_nonneg _)
      calc
        _ ≤ ‖u.1 ⟨1, Nat.lt_succ_of_le hEq_k⟩‖ * dist (Φ.symm x) (Φ.symm y) ^ ν := hH1
        _ ≤ ‖u‖ * (C₁ ^ ν * dist x y ^ ν) :=
          mul_le_mul (norm_le_pi_norm u.1 _) hD (Real.rpow_nonneg dist_nonneg _) (norm_nonneg u)
        _ = ‖u‖ * C₁ ^ ν * dist x y ^ ν := by ring)
  have hEqCl : EqOn (gCyl u ∘ radialMap aInv)
      (liftField L (pushPeriodicField L h hh hp u)) (closure (liftedTube h)) := fun y hy ↦ by
    have hy' : y ∈ liftedClosedTube h := (liftedClosedTube_eq_closure hc0 hp).symm ▸ hy
    rw [liftField_pushPeriodicField hh hp u hy']
    dsimp only [Function.comp_apply, gCyl]
    have hPhiSymmY : radialMap aInv y = Φ.symm y := rfl
    rw [hPhiSymmY, continuousMultilinearCurryFin0_apply,
      CylinderHolder.toCartesian_apply_mem _ ((graphMap_symm_mem_cylinderClosure_iff hh.continuous hp y).mpr hy')]
    congr 1
    exact Subsingleton.elim _ _
  let J_push : ClosedPatchJets (liftedTube h) (liftField L (pushPeriodicField L h hh hp u)) k :=
    transferClosedPatchJets (isOpen_liftedTube hc0) hEqCl J'
  have hValPush : EqOn J_push.value (liftField L (pushPeriodicField L h hh hp u)) (liftedClosedTube h) := by
    intro y hy
    have hy' : y ∈ closure (liftedTube h) := (liftedClosedTube_eq_closure hc0 hp) ▸ hy
    change J'.jet 0 y Fin.elim0 = liftField L (pushPeriodicField L h hh hp u) y
    exact (hVal' hy').trans (hEqCl hy')
  have hB_push : J_push.HolderBound ν M' H' :=
    ⟨hB'.M_nonneg, hB'.H_nonneg, hB'.jet_le, hB'.increment_le⟩
  have hHas : HasClosedTubeHolder L h k ν (pushPeriodicField L h hh hp u) :=
    ⟨J_push, hValPush, M', H', hB_push⟩
  refine ⟨hHas, ?_⟩
  have hSumM : (∑ j ∈ Finset.range (k + 1), M' j) + H' ≤ C_tot * ‖u‖ := by
    have hS : (∑ i ∈ Finset.range (k + 1), (‖u‖ : ℝ)) = ((k : ℝ) + 1) * ‖u‖ := by
      simp [Finset.sum_const, nsmul_eq_mul]
    have h1 : ∑ j ∈ Finset.range (k + 1), M' j ≤
        ∑ _j ∈ Finset.range (k + 1), (C_comp * (((k : ℝ) + 1) * ‖u‖)) := by
      refine Finset.sum_le_sum fun j hj ↦ ?_
      have hj' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      exact (hM'_bd j hj').trans_eq (by rw [hS])
    have h1' : ∑ j ∈ Finset.range (k + 1), M' j ≤ ((k : ℝ) + 1) * (C_comp * (((k : ℝ) + 1) * ‖u‖)) := by
      simpa [Finset.sum_const, nsmul_eq_mul] using h1
    have h2 : H' ≤ C_comp * (((k : ℝ) + 1) * ‖u‖ + ‖u‖ + ‖u‖ * C₁ ^ ν) := by
      simpa only [hS] using hH'_bd
    calc
      (∑ j ∈ Finset.range (k + 1), M' j) + H'
          ≤ ((k : ℝ) + 1) * (C_comp * (((k : ℝ) + 1) * ‖u‖)) +
              C_comp * (((k : ℝ) + 1) * ‖u‖ + ‖u‖ + ‖u‖ * C₁ ^ ν) := add_le_add h1' h2
      _ = C_tot * ‖u‖ := by dsimp only [C_tot]; ring
  exact closedTubeHolderNorm_le_of_holderData J_push hValPush ⟨M', H', hB_push, hSumM⟩

theorem fderivWithin_liftField_pushPeriodicField {L : ℝ} {k : ℕ} {ν : ℝ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {h : AddCircle L → ℝ}
    (hh : ContDiff ℝ 3 (liftCircle L h)) (hp : ∀ z, 0 < h z)
    (u : TubeJetTuple L (k + 1) ν F) {x : Cartesian} (hx : x ∈ cylinderTube) :
    fderivWithin ℝ (liftField L (pushPeriodicField L h hh hp u)) (liftedTube h)
        (graphMap h hh.continuous hp x) =
      (tubeFDerivCLM L k ν F u ⟨x, subset_cylinderClosure_of_mem_tube hx⟩).comp
        (inverseDifferential 1 (liftCircle L h) x) := by
  let Φ := graphMap h hh.continuous hp
  have hc0 : Continuous h := continuous_coinduced_dom.mpr hh.continuous
  have hPhiX : Φ x ∈ liftedTube h := (graphMap_mem_liftedTube_iff hh.continuous hp x).mpr hx
  rw [fderivWithin_of_isOpen (isOpen_liftedTube hc0) hPhiX]
  have hEq : liftField L (pushPeriodicField L h hh hp u) =ᶠ[𝓝 (Φ x)]
      (fun y ↦ continuousMultilinearCurryFin0 ℝ Cartesian F
        ((u.1 ⟨0, Nat.zero_lt_succ (k + 1)⟩).toCartesian (Φ.symm y))) := by
    filter_upwards [(isOpen_liftedTube hc0).mem_nhds hPhiX] with y hy
    rw [liftField_pushPeriodicField hh hp u (subset_closure hy)]
    rw [continuousMultilinearCurryFin0_apply,
      CylinderHolder.toCartesian_apply_mem _ ((graphMap_symm_mem_cylinderClosure_iff hh.continuous hp y).mpr (subset_closure hy))]
    dsimp only [tubeVal]
    congr 1
    exact Subsingleton.elim _ _
  rw [hEq.fderiv_eq]
  have hDu : HasFDerivAt (fun y ↦ continuousMultilinearCurryFin0 ℝ Cartesian F
      ((u.1 ⟨0, Nat.zero_lt_succ (k + 1)⟩).toCartesian y))
      (tubeFDerivCLM L k ν F u ⟨x, subset_cylinderClosure_of_mem_tube hx⟩) x := by
    have hD := u.2.1 ⟨0, Nat.zero_lt_succ k⟩ x hx
    have hD' := (continuousMultilinearCurryFin0 ℝ Cartesian F).toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.comp x hD
    refine hD'.congr_fderiv ?_
    ext v
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      LinearIsometryEquiv.coe_toContinuousLinearEquiv, continuousMultilinearCurryFin0_apply,
      continuousMultilinearCurryLeftEquiv_apply]
    rw [CylinderHolder.toCartesian_apply_mem _ (subset_cylinderClosure_of_mem_tube hx),
      tubeFDerivCLM_apply]
    congr 1
    ext i
    fin_cases i
    rfl
  have hSymmD : HasFDerivAt Φ.symm (inverseDifferential 1 (liftCircle L h) x) (Φ x) := by
    have hDiff : DifferentiableAt ℝ Φ.symm (Φ x) :=
      (graphChart_symm_contDiff (R := 1) one_pos (hh.of_le (by norm_num))
        (fun z ↦ hp (z : AddCircle L))).differentiable one_ne_zero (Φ x)
    rw [← fderiv_graphChart_symm_image (R := 1) one_pos (hh.of_le (by norm_num))
      (fun z ↦ hp (z : AddCircle L)) x]
    exact hDiff.hasFDerivAt
  have hDu' : HasFDerivAt (fun y ↦ continuousMultilinearCurryFin0 ℝ Cartesian F
      ((u.1 ⟨0, Nat.zero_lt_succ (k + 1)⟩).toCartesian y))
      (tubeFDerivCLM L k ν F u ⟨x, subset_cylinderClosure_of_mem_tube hx⟩) (Φ.symm (Φ x)) := by
    rwa [Φ.symm_apply_apply]
  exact (hDu'.comp (Φ x) hSymmD).fderiv

theorem hasFDerivWithinAt_liftField_pushPeriodicField_closure {L : ℝ} [Fact (0 < L)]
    {k : ℕ} (hk : k ≤ 1) {ν : ℝ} (hν₀ : 0 ≤ ν) (hν₁ : ν ≤ 1)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {h : AddCircle L → ℝ}
    (hh : ContDiff ℝ 3 (liftCircle L h)) (hp : ∀ z, 0 < h z)
    (u : TubeJetTuple L (k + 1) ν F) {x : Cartesian} (hx : x ∈ cylinderClosure) :
    fderivWithin ℝ (liftField L (pushPeriodicField L h hh hp u)) (liftedClosedTube h)
        (graphMap h hh.continuous hp x) =
      (tubeFDerivCLM L k ν F u ⟨x, hx⟩).comp (inverseDifferential 1 (liftCircle L h) x) := by
  let Φ := graphMap h hh.continuous hp
  have hc0 : Continuous h := continuous_coinduced_dom.mpr hh.continuous
  obtain ⟨_, _, hHas⟩ := hasClosedTubeHolder_pushPeriodicField (L := L) hh hp (k := k + 1) (by omega)
    hν₀ hν₁ (F := F)
  obtain ⟨hHas, _⟩ := hHas u
  obtain ⟨J, hVal, _, _, _⟩ := hHas
  have hC1 : ContDiffOn ℝ 1 (liftField L (pushPeriodicField L h hh hp u)) (liftedClosedTube h) :=
    contDiffOn_one_of_closedPatchJets hc0 (hh.of_le (by norm_num)) hp (by omega) J hVal
  have hUnique : UniqueDiffOn ℝ (liftedClosedTube h) :=
    uniqueDiffOn_liftedClosedTube hc0 hp (hh.differentiable (by decide))
  have hContF : ContinuousOn (fderivWithin ℝ (liftField L (pushPeriodicField L h hh hp u)) (liftedClosedTube h))
      (liftedClosedTube h) := hC1.continuousOn_fderivWithin hUnique le_rfl
  have hApprox : ∃ seq : ℕ → Cartesian, (∀ n, seq n ∈ cylinderTube) ∧ Tendsto seq atTop (𝓝 x) := by
    rw [mem_cylinderClosure_iff] at hx
    let t : ℕ → ℝ := fun n ↦ 1 - 1 / ((n : ℝ) + 2)
    let seq : ℕ → Cartesian := fun n ↦ WithLp.toLp 2 ![t n * x 0, t n * x 1, x 2]
    refine ⟨seq, fun n ↦ ?_, ?_⟩
    · have ht0 : 0 ≤ t n := by
        dsimp only [t]; have : (1 : ℝ) / ((n : ℝ) + 2) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
        linarith
      have ht1 : t n < 1 := by
        dsimp only [t]; exact sub_lt_self 1 (by positivity)
      change ‖(WithLp.toLp 2 ![(seq n) 0, (seq n) 1] : Transverse)‖ < 1
      have hEq : (WithLp.toLp 2 ![(seq n) 0, (seq n) 1] : Transverse) =
          t n • (WithLp.toLp 2 ![x 0, x 1] : Transverse) := by ext i; fin_cases i <;> simp [seq]
      rw [hEq, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht0]
      exact (mul_le_of_le_one_right ht0 hx).trans_lt ht1
    · have htLim : Tendsto t atTop (𝓝 (1 : ℝ)) := by
        simpa [t, add_assoc, one_add_one_eq_two] using (tendsto_const_nhds (x := (1 : ℝ))).sub
          (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1))
      have hPi : Tendsto (fun n ↦ ![t n * x 0, t n * x 1, x 2]) atTop (𝓝 ![x 0, x 1, x 2]) := by
        rw [tendsto_pi_nhds]; intro i; fin_cases i
        · simpa using htLim.mul_const (x 0)
        · simpa using htLim.mul_const (x 1)
        · exact tendsto_const_nhds
      have hToLp : (WithLp.toLp 2 ![x 0, x 1, x 2] : Cartesian) = x := by ext i; fin_cases i <;> rfl
      rw [← hToLp]
      exact (PiLp.continuous_toLp 2 (fun _ : Fin 3 ↦ ℝ)).continuousAt.tendsto.comp hPi
  obtain ⟨seq, hseq_tube, hseq_lim⟩ := hApprox
  have hPhiX : Φ x ∈ liftedClosedTube h := (graphMap_mem_liftedClosedTube_iff hh.continuous hp x).mpr hx
  have hLHS : Tendsto (fun n ↦ fderivWithin ℝ (liftField L (pushPeriodicField L h hh hp u))
      (liftedClosedTube h) (Φ (seq n))) atTop
      (𝓝 (fderivWithin ℝ (liftField L (pushPeriodicField L h hh hp u)) (liftedClosedTube h) (Φ x))) :=
    (hContF.continuousWithinAt hPhiX).tendsto.comp
      (tendsto_nhdsWithin_iff.mpr ⟨Φ.continuous.continuousAt.tendsto.comp hseq_lim,
        Eventually.of_forall fun n ↦ (graphMap_mem_liftedClosedTube_iff hh.continuous hp _).mpr
          (subset_cylinderClosure_of_mem_tube (hseq_tube n))⟩)
  have hRHS : Tendsto (fun n ↦
      (tubeFDerivCLM L k ν F u ⟨seq n, subset_cylinderClosure_of_mem_tube (hseq_tube n)⟩).comp
        (inverseDifferential 1 (liftCircle L h) (seq n))) atTop
      (𝓝 ((tubeFDerivCLM L k ν F u ⟨x, hx⟩).comp (inverseDifferential 1 (liftCircle L h) x))) := by
    have hF1 : Tendsto (fun n ↦
        tubeFDerivCLM L k ν F u ⟨seq n, subset_cylinderClosure_of_mem_tube (hseq_tube n)⟩) atTop
        (𝓝 (tubeFDerivCLM L k ν F u ⟨x, hx⟩)) := by
      have hSub : Tendsto (fun n ↦ (⟨seq n, subset_cylinderClosure_of_mem_tube (hseq_tube n)⟩ : ↥cylinderClosure))
          atTop (𝓝 ⟨x, hx⟩) :=
        tendsto_subtype_rng.mpr hseq_lim
      exact (tubeFDerivCLM L k ν F u).continuous_toFun.continuousAt.tendsto.comp hSub
    have hInv : Tendsto (fun n ↦ inverseDifferential 1 (liftCircle L h) (seq n)) atTop
        (𝓝 (inverseDifferential 1 (liftCircle L h) x)) := by
      have hContInv : Continuous (fun y : Cartesian ↦ inverseDifferential 1 (liftCircle L h) y) := by
        have hEqInv : (fun y ↦ inverseDifferential 1 (liftCircle L h) y) = fun y ↦ fderiv ℝ Φ.symm (Φ y) :=
          funext fun y ↦ (fderiv_graphChart_symm_image (R := 1) one_pos (hh.of_le (by norm_num))
            (fun z ↦ hp (z : AddCircle L)) y).symm
        rw [hEqInv]
        have hCSym : ContDiff ℝ 1 Φ.symm :=
          graphChart_symm_contDiff (R := 1) one_pos (hh.of_le (by norm_num)) (fun z ↦ hp (z : AddCircle L))
        exact (hCSym.continuous_fderiv one_ne_zero).comp Φ.continuous
      exact hContInv.continuousAt.tendsto.comp hseq_lim
    have hCompCont : Continuous (fun p : (Cartesian →L[ℝ] F) × (Cartesian →L[ℝ] Cartesian) ↦ p.1.comp p.2) :=
      continuous_fst.clm_comp continuous_snd
    have hPair : Tendsto (fun n ↦ (tubeFDerivCLM L k ν F u ⟨seq n, subset_cylinderClosure_of_mem_tube (hseq_tube n)⟩,
        inverseDifferential 1 (liftCircle L h) (seq n))) atTop
        (𝓝 (tubeFDerivCLM L k ν F u ⟨x, hx⟩, inverseDifferential 1 (liftCircle L h) x)) := by
      rw [nhds_prod_eq]
      exact hF1.prodMk hInv
    exact hCompCont.continuousAt.tendsto.comp hPair
  have hEqN : ∀ n, fderivWithin ℝ (liftField L (pushPeriodicField L h hh hp u)) (liftedClosedTube h) (Φ (seq n)) =
      (tubeFDerivCLM L k ν F u ⟨seq n, subset_cylinderClosure_of_mem_tube (hseq_tube n)⟩).comp
        (inverseDifferential 1 (liftCircle L h) (seq n)) := fun n ↦ by
    have hSn : Φ (seq n) ∈ liftedTube h := (graphMap_mem_liftedTube_iff hh.continuous hp _).mpr (hseq_tube n)
    have hEqF : fderivWithin ℝ (liftField L (pushPeriodicField L h hh hp u)) (liftedClosedTube h) (Φ (seq n)) =
        fderivWithin ℝ (liftField L (pushPeriodicField L h hh hp u)) (liftedTube h) (Φ (seq n)) := by
      rw [fderivWithin_of_isOpen (isOpen_liftedTube hc0) hSn]
      have hAt : DifferentiableAt ℝ (liftField L (pushPeriodicField L h hh hp u)) (Φ (seq n)) :=
        ((hC1.differentiableOn one_ne_zero).mono (fun _ hz ↦ subset_closure hz)).differentiableAt
          ((isOpen_liftedTube hc0).mem_nhds hSn)
      exact (hAt.hasFDerivAt.hasFDerivWithinAt).fderivWithin (hUnique _ (subset_closure hSn))
    rw [hEqF]
    exact fderivWithin_liftField_pushPeriodicField hh hp u (hseq_tube n)
  exact tendsto_nhds_unique (hLHS.congr fun n ↦ hEqN n) hRHS

theorem exists_pullToTubeJetTuple {L : ℝ} [Fact (0 < L)] {h : AddCircle L → ℝ}
    (hh : ContDiff ℝ 3 (liftCircle L h)) (hp : ∀ z, 0 < h z)
    {k : ℕ} (hk : k ≤ 2) {ν : ℝ} (hν₀ : 0 ≤ ν) (hν₁ : ν ≤ 1)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {f : PeriodicSpace L → F}, HasClosedTubeHolder L h k ν f →
      ∃ u : TubeJetTuple L k ν F,
        (∀ x : ↥cylinderClosure, tubeVal u x = liftField L f (graphMap h hh.continuous hp x)) ∧
        ‖u‖ ≤ C * closedTubeHolderNorm L h k ν f := by
  have hL : 0 < L := Fact.out
  have hc0 : Continuous h := continuous_coinduced_dom.mpr hh.continuous
  let aFwd : ℝ → ℝ := fun z ↦ liftCircle L h z / 1
  have haPer : ∀ z, aFwd (z + L) = aFwd z := fun z ↦ by
    have hEq : ((z + L : ℝ) : AddCircle L) = (z : AddCircle L) :=
      QuotientAddGroup.eq.mpr (AddSubgroup.mem_zmultiples_iff.mpr ⟨-1, by simp⟩)
    simp [aFwd, liftCircle, hEq]
  have ha3 : ContDiff ℝ 3 aFwd := hh.div_const 1
  have hStripCl : closure cylinderTube ⊆ strip 1 := by
    rw [show closure cylinderTube = cylinderClosure from rfl, cylinderClosure_eq_strip_one]
  obtain ⟨C₁, _, _, hC₁, _, _, hN1, _, _, _, _⟩ := radialMap_strip_bounds hL haPer ha3 1
  let Φ := graphMap h hh.continuous hp
  have hMaps : ∀ x ∈ cylinderTube, radialMap aFwd x ∈ liftedTube h := fun x hx ↦
    (graphMap_mem_liftedTube_iff hh.continuous hp x).mpr hx
  have hMaps_cl : ∀ x ∈ closure cylinderTube, radialMap aFwd x ∈ closure (liftedTube h) := fun x hx ↦ by
    rw [← liftedClosedTube_eq_closure hc0 hp]
    exact (graphMap_mem_liftedClosedTube_iff hh.continuous hp x).mpr hx
  obtain ⟨C_comp, hCcomp_nn, hEx⟩ := radialMap_closedPatchJets_comp hL haPer ha3
    isOpen_cylinderTube (isOpen_liftedTube hc0) hStripCl hMaps hMaps_cl hk hν₀ hν₁ F
  let C_L1 : ℝ := max C₁ 2
  let C_tot : ℝ := 2 * (C_comp + C_comp * (1 + C_L1)) + 1
  refine ⟨C_tot, by positivity, fun {f} hf ↦ ?_⟩
  obtain ⟨J, hVal, M₀, H₀, hB₀⟩ := hf
  obtain ⟨M, H, hB, hSumB⟩ :=
    (closedTubeHolderNorm_eq_holderNorm J hVal) ▸ holderBudget_of_holderBound hB₀
  let B := closedTubeHolderNorm L h k ν f
  have hB_nn : 0 ≤ B := closedTubeHolderNorm_nonneg f
  have hJ1_hol : k = 2 → ∀ x ∈ closure cylinderTube, ∀ y ∈ closure cylinderTube,
      ‖J.jet 1 (radialMap aFwd x) - J.jet 1 (radialMap aFwd y)‖ ≤ (C_L1 * B) * dist x y ^ ν := by
    intro hk2 x hx y hy
    subst hk2
    have hM1 : M 1 ≤ B := (Finset.single_le_sum
      (fun j hj ↦ hB.M_nonneg j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)))
      (Finset.mem_range.mpr (by decide))).trans (by linarith [hB.H_nonneg, hSumB])
    have hM2 : M 2 ≤ B := (Finset.single_le_sum
      (fun j hj ↦ hB.M_nonneg j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)))
      (Finset.mem_range.mpr (by decide))).trans (by linarith [hB.H_nonneg, hSumB])
    have hCont : ContinuousOn (fun z ↦ J.jet 1 (Φ z)) cylinderClosure :=
      (J.continuous 1 (by decide)).comp Φ.continuous.continuousOn
        (fun z hz ↦ by rw [← liftedClosedTube_eq_closure hc0 hp]; exact (graphMap_mem_liftedClosedTube_iff hh.continuous hp z).mpr hz)
    have hDiff : ∀ z ∈ cylinderTube, DifferentiableAt ℝ (fun w ↦ J.jet 1 (Φ w)) z := fun z hz ↦ by
      have hzV : Φ z ∈ liftedTube h := hMaps z hz
      have hCont2 : ContDiffAt ℝ 2 (liftField L f) (Φ z) :=
        J.contDiffOn.contDiffAt ((isOpen_liftedTube hc0).mem_nhds hzV)
      have hF1 : ContDiffAt ℝ 1 (fderiv ℝ (liftField L f)) (Φ z) := hCont2.fderiv_right (m := 1) (by decide)
      have hEqV : (fun w ↦ J.jet 1 w) =ᶠ[𝓝 (Φ z)]
          (fun w ↦ (continuousMultilinearCurryFin1 ℝ Cartesian F).symm (fderiv ℝ (liftField L f) w)) := by
        filter_upwards [(isOpen_liftedTube hc0).mem_nhds hzV] with w hw
        have hA := J.agree 1 (by decide) hw
        rw [iteratedFDerivWithin_of_isOpen _ (isOpen_liftedTube hc0) hw] at hA
        ext v; rw [hA, iteratedFDeriv_one_apply]; rfl
      have hDJ : DifferentiableAt ℝ (J.jet 1) (Φ z) :=
        ((continuousMultilinearCurryFin1 ℝ Cartesian F).symm.toLinearIsometry.toContinuousLinearMap.differentiableAt.comp
          (Φ z) (hF1.differentiableAt (by decide))).congr_of_eventuallyEq hEqV
      exact hDJ.comp z ((contDiff_radialMap ha3).differentiable (by decide) z)
    have hSup : ∀ z ∈ cylinderClosure, ‖J.jet 1 (Φ z)‖ ≤ M 1 := fun z hz ↦
      hB.jet_le 1 (by decide) (Φ z) (hMaps_cl z hz)
    have hDeriv : ∀ z ∈ cylinderTube, ‖fderiv ℝ (fun w ↦ J.jet 1 (Φ w)) z‖ ≤ M 2 * C₁ := fun z hz ↦ by
      have hzV : Φ z ∈ liftedTube h := hMaps z hz
      have hCont2 : ContDiffAt ℝ 2 (liftField L f) (Φ z) :=
        J.contDiffOn.contDiffAt ((isOpen_liftedTube hc0).mem_nhds hzV)
      have hF1 : DifferentiableAt ℝ (fderiv ℝ (liftField L f)) (Φ z) :=
        (hCont2.fderiv_right (m := 1) (by decide)).differentiableAt (by decide)
      have hEqV : (fun w ↦ J.jet 1 w) =ᶠ[𝓝 (Φ z)]
          (fun w ↦ (continuousMultilinearCurryFin1 ℝ Cartesian F).symm (fderiv ℝ (liftField L f) w)) := by
        filter_upwards [(isOpen_liftedTube hc0).mem_nhds hzV] with w hw
        have hA := J.agree 1 (by decide) hw
        rw [iteratedFDerivWithin_of_isOpen _ (isOpen_liftedTube hc0) hw] at hA
        ext v; rw [hA, iteratedFDeriv_one_apply]; rfl
      have hDFJ : fderiv ℝ (J.jet 1) (Φ z) =
          (continuousMultilinearCurryFin1 ℝ Cartesian F).symm.toLinearIsometry.toContinuousLinearMap.comp
            (fderiv ℝ (fderiv ℝ (liftField L f)) (Φ z)) := by
        rw [hEqV.fderiv_eq]
        exact ((continuousMultilinearCurryFin1 ℝ Cartesian F).symm.toLinearIsometry.toContinuousLinearMap.hasFDerivAt.comp
          (Φ z) hF1.hasFDerivAt).fderiv
      have hDJ_at : DifferentiableAt ℝ (J.jet 1) (Φ z) :=
        ((continuousMultilinearCurryFin1 ℝ Cartesian F).symm.toLinearIsometry.toContinuousLinearMap.differentiableAt.comp
          (Φ z) hF1).congr_of_eventuallyEq hEqV
      have hDPhi : DifferentiableAt ℝ Φ z :=
        (contDiff_radialMap ha3).differentiable (by decide) z
      change ‖fderiv ℝ (J.jet 1 ∘ Φ) z‖ ≤ _
      rw [(hDJ_at.hasFDerivAt.comp z hDPhi.hasFDerivAt).fderiv]
      refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
      have hNorm2 : ‖fderiv ℝ (J.jet 1) (Φ z)‖ ≤ M 2 := by
        rw [hDFJ]
        refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
        have hId : ‖(continuousMultilinearCurryFin1 ℝ Cartesian F).symm.toLinearIsometry.toContinuousLinearMap‖ ≤ 1 :=
          ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by simp
        have hN_f2 : ‖fderiv ℝ (fderiv ℝ (liftField L f)) (Φ z)‖ ≤ M 2 := by
          have h2 := J.agree 2 le_rfl hzV
          rw [iteratedFDerivWithin_of_isOpen _ (isOpen_liftedTube hc0) hzV] at h2
          refine ContinuousLinearMap.opNorm_le_bound _ (hB.M_nonneg 2 le_rfl) fun v ↦ ?_
          refine ContinuousLinearMap.opNorm_le_bound _
            (mul_nonneg (hB.M_nonneg 2 le_rfl) (norm_nonneg v)) fun w ↦ ?_
          have hVal2 : fderiv ℝ (fderiv ℝ (liftField L f)) (Φ z) v w = J.jet 2 (Φ z) ![v, w] := by
            have := congrArg (fun M : SpatialJet Cartesian F 2 ↦ M ![v, w]) h2
            rw [iteratedFDeriv_two_apply] at this
            simpa using this.symm
          rw [hVal2]
          have hOp := (J.jet 2 (Φ z)).le_opNorm ![v, w]
          have hPr : (∏ i : Fin 2, ‖![v, w] i‖) = ‖v‖ * ‖w‖ := by simp [Fin.prod_univ_two]
          rw [hPr] at hOp
          exact (hOp.trans (mul_le_mul_of_nonneg_right
            (hB.jet_le 2 le_rfl (Φ z) (subset_closure hzV))
            (mul_nonneg (norm_nonneg v) (norm_nonneg w)))).trans_eq (by ring)
        calc
          _ ≤ 1 * ‖fderiv ℝ (fderiv ℝ (liftField L f)) (Φ z)‖ :=
            mul_le_mul_of_nonneg_right hId (norm_nonneg (fderiv ℝ (fderiv ℝ (liftField L f)) (Φ z)))
          _ ≤ M 2 := by linarith
      exact mul_le_mul hNorm2 (hN1 z (hStripCl (subset_closure hz))) (norm_nonneg _) (hB.M_nonneg 2 le_rfl)
    have hCyl := cylHolder_of_fderiv_bound hν₀ hν₁ (hB.M_nonneg 1 (by decide))
      (mul_nonneg (hB.M_nonneg 2 le_rfl) hC₁) hCont hDiff hSup hDeriv hx hy
    have hMax : max (M 2 * C₁) (2 * M 1) ≤ C_L1 * B := by
      have h1 : M 2 * C₁ ≤ C_L1 * B :=
        mul_le_mul hM2 (le_max_left _ _) hC₁ (by positivity) |>.trans_eq (mul_comm _ _)
      have h2 : 2 * M 1 ≤ C_L1 * B :=
        mul_le_mul (le_max_right _ _) hM1 (hB.M_nonneg 1 (by decide)) (by positivity)
      exact max_le h1 h2
    exact hCyl.trans (mul_le_mul_of_nonneg_right hMax (Real.rpow_nonneg dist_nonneg _))
  have hValCl : EqOn J.value (liftField L f) (closure (liftedTube h)) :=
    (liftedClosedTube_eq_closure hc0 hp) ▸ hVal
  obtain ⟨J', M', H', hVal', hB', hM'_bd, hH'_bd⟩ := hEx J hValCl hB (by positivity) hJ1_hol
  have hM'_B : ∀ j ≤ k, M' j ≤ C_comp * B := fun j hj ↦
    (hM'_bd j hj).trans (mul_le_mul_of_nonneg_left (hSumB.trans' (by linarith [hB.H_nonneg])) hCcomp_nn)
  have hH'_B : H' ≤ C_comp * (1 + C_L1) * B := by
    have hSum3 : (∑ i ∈ Finset.range (k + 1), M i) + H + C_L1 * B ≤ (1 + C_L1) * B := by
      linarith
    exact hH'_bd.trans ((mul_le_mul_of_nonneg_left hSum3 hCcomp_nn).trans_eq (by ring))
  let H_j : Fin (k + 1) → ℝ := fun j ↦
    if j.val = k then H' else max (M' (j.val + 1)) (2 * M' j.val)
  have hHj_nn : ∀ j : Fin (k + 1), 0 ≤ H_j j := fun j ↦ by
    dsimp only [H_j]
    split_ifs with hj
    · exact hB'.H_nonneg
    · have hj_lt : j.val < k := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp j.isLt) hj
      have hM_nn1 := hB'.M_nonneg (j.val + 1) hj_lt
      have hM_nn0 := hB'.M_nonneg j.val hj_lt.le
      positivity
  let mkCH : ∀ (j : Fin (k + 1)), CylinderHolder ν (SpatialJet Cartesian F j) := fun j ↦
    CylinderHolder.ofBounds
      (continuousOn_iff_continuous_domRestrict.mp (J'.continuous j.val (Nat.lt_succ_iff.mp j.isLt)))
      (M' j.val) (H_j j) (hB'.M_nonneg j.val (Nat.lt_succ_iff.mp j.isLt)) (hHj_nn j)
      (fun x ↦ hB'.jet_le j.val (Nat.lt_succ_iff.mp j.isLt) x.1 x.2)
      (fun x y ↦ by
        dsimp only [H_j]
        split_ifs with hj
        · by_cases hxy : x.1 = y.1
          · have hxy' : x = y := Subtype.ext hxy
            rw [hxy', sub_self, norm_zero]
            exact mul_nonneg hB'.H_nonneg (Real.rpow_nonneg dist_nonneg _)
          · rw [hj]
            exact hB'.increment_le x.1 x.2 y.1 y.2 hxy
        · have hj_lt : j.val < k := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp j.isLt) hj
          have hPhiEq : liftField L f ∘ Φ = liftField L f ∘ radialMap aFwd := rfl
          exact cylHolder_of_fderiv_bound hν₀ hν₁ (hB'.M_nonneg j.val hj_lt.le)
            (hB'.M_nonneg (j.val + 1) hj_lt)
            (J'.continuous j.val hj_lt.le)
            (fun z hz ↦ by
              have hz_c : ContDiffAt ℝ (j.val + 1) (liftField L f ∘ radialMap aFwd) z :=
                (J'.contDiffOn.of_le (by exact_mod_cast hj_lt)).contDiffAt (isOpen_cylinderTube.mem_nhds hz)
              have hEq : (fun w ↦ J'.jet j.val w) =ᶠ[𝓝 z]
                  (fun w ↦ iteratedFDeriv ℝ j.val (liftField L f ∘ radialMap aFwd) w) := by
                filter_upwards [isOpen_cylinderTube.mem_nhds hz] with w hw
                rw [J'.agree j.val hj_lt.le hw, iteratedFDerivWithin_of_isOpen _ isOpen_cylinderTube hw]
              exact (hz_c.differentiableAt_iteratedFDeriv (by exact_mod_cast Nat.lt_succ_self j.val)).congr_of_eventuallyEq
                hEq)
            (fun z hz ↦ hB'.jet_le j.val hj_lt.le z hz)
            (fun z hz ↦ by
              have hEq : (fun w ↦ J'.jet j.val w) =ᶠ[𝓝 z]
                  (fun w ↦ iteratedFDeriv ℝ j.val (liftField L f ∘ radialMap aFwd) w) := by
                filter_upwards [isOpen_cylinderTube.mem_nhds hz] with w hw
                rw [J'.agree j.val hj_lt.le hw, iteratedFDerivWithin_of_isOpen _ isOpen_cylinderTube hw]
              rw [hEq.fderiv_eq]
              have hI := congrFun (iteratedFDeriv_succ_eq_comp_left (𝕜 := ℝ)
                (f := liftField L f ∘ radialMap aFwd) (n := j.val)) z
              have hN : ‖fderiv ℝ (iteratedFDeriv ℝ j.val (liftField L f ∘ radialMap aFwd)) z‖ =
                  ‖iteratedFDeriv ℝ (j.val + 1) (liftField L f ∘ radialMap aFwd) z‖ := by
                rw [hI]
                exact ((continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j.val + 1) ↦ Cartesian) F).symm.norm_map _).symm
              rw [hN, ← iteratedFDerivWithin_of_isOpen _ isOpen_cylinderTube hz, ← J'.agree (j.val + 1) hj_lt hz]
              exact hB'.jet_le (j.val + 1) hj_lt z (subset_closure hz))
            x.2 y.2)
  have hMkCH_apply : ∀ (j : Fin (k + 1)) (x : ↥cylinderClosure), mkCH j x = J'.jet j.val x.1 := fun _ _ ↦ rfl
  have hDeriv : tubeHasFDeriv k ν F mkCH := by
    intro j x hx
    have hContS : ContDiffAt ℝ (j.val + 1) (liftField L f ∘ Φ) x :=
      (J'.contDiffOn.of_le (by exact_mod_cast j.isLt)).contDiffAt (isOpen_cylinderTube.mem_nhds hx)
    have hEq0 : (mkCH j.castSucc).toCartesian =ᶠ[𝓝 x]
        fun w ↦ iteratedFDeriv ℝ j.val (liftField L f ∘ Φ) w := by
      filter_upwards [isOpen_cylinderTube.mem_nhds hx] with w hw
      rw [CylinderHolder.toCartesian_apply_mem _ (subset_cylinderClosure_of_mem_tube hw),
        hMkCH_apply]
      change J'.jet j.val w = iteratedFDeriv ℝ j.val (liftField L f ∘ Φ) w
      rw [J'.agree j.val j.isLt.le hw, iteratedFDerivWithin_of_isOpen _ isOpen_cylinderTube hw]
      rfl
    have hAt := ((hContS.differentiableAt_iteratedFDeriv
        (by exact_mod_cast Nat.lt_succ_self j.val)).hasFDerivAt).congr_of_eventuallyEq hEq0
    refine hAt.congr_fderiv ?_
    rw [CylinderHolder.toCartesian_apply_mem _ (subset_cylinderClosure_of_mem_tube hx), hMkCH_apply]
    have hAg := J'.agree (j.val + 1) j.isLt hx
    rw [iteratedFDerivWithin_of_isOpen _ isOpen_cylinderTube hx, iteratedFDeriv_succ_eq_comp_left] at hAg
    have hAg' := congrArg (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j.val + 1) ↦ Cartesian) F) hAg
    dsimp only [Function.comp_apply] at hAg'
    rw [LinearIsometryEquiv.apply_symm_apply] at hAg'
    exact hAg'.symm
  have hPer : tubePeriodic L k ν F mkCH := by
    have hPerPhi : ∀ w, (liftField L f ∘ Φ) (w + axialShift L) = (liftField L f ∘ Φ) w := fun w ↦ by
      have hAdd := graphMap_add_zsmul hh.continuous hp 1 w
      simp only [Int.cast_one, one_smul] at hAdd
      change liftField L f (Φ (w + axialShift L)) = liftField L f (Φ w)
      rw [hAdd]
      have hPrj : periodicProjection L (Φ w + axialShift L) = periodicProjection L (Φ w) := by
        apply Prod.ext
        · ext i; fin_cases i <;> simp [periodicProjection, axialShift]
        · change (((Φ w) 2 + L : ℝ) : AddCircle L) = ((Φ w) 2 : AddCircle L)
          exact QuotientAddGroup.eq.mpr (AddSubgroup.mem_zmultiples_iff.mpr ⟨-1, by simp⟩)
      exact congrArg f hPrj
    have hIterPer : ∀ m : ℕ, m ≤ k → ∀ y ∈ cylinderTube,
        iteratedFDeriv ℝ m (liftField L f ∘ Φ) (y + axialShift L) =
          iteratedFDeriv ℝ m (liftField L f ∘ Φ) y := by
      intro m
      induction m with
      | zero =>
        intro _ y _
        ext w
        rw [iteratedFDeriv_zero_apply, iteratedFDeriv_zero_apply, hPerPhi y]
      | succ m ih =>
        intro hm y hy
        have hyS : y + axialShift L ∈ cylinderTube := (mem_cylinderTube_add_axialShift_iff L y).mpr hy
        have hEqShift : (fun z ↦ iteratedFDeriv ℝ m (liftField L f ∘ Φ) (z + axialShift L)) =ᶠ[𝓝 y]
            (fun z ↦ iteratedFDeriv ℝ m (liftField L f ∘ Φ) z) := by
          filter_upwards [isOpen_cylinderTube.mem_nhds hy] with z hz
          exact ih (Nat.le_of_succ_le hm) z hz
        have hD1 : DifferentiableAt ℝ (iteratedFDeriv ℝ m (liftField L f ∘ Φ)) (y + axialShift L) :=
          ((J'.contDiffOn.of_le (by exact_mod_cast hm : ((m + 1 : ℕ) : WithTop ℕ∞) ≤ k)).contDiffAt
            (isOpen_cylinderTube.mem_nhds hyS)).differentiableAt_iteratedFDeriv
            (by exact_mod_cast Nat.lt_succ_self m)
        have hF1 : fderiv ℝ (fun z ↦ iteratedFDeriv ℝ m (liftField L f ∘ Φ) (z + axialShift L)) y =
            fderiv ℝ (iteratedFDeriv ℝ m (liftField L f ∘ Φ)) (y + axialShift L) :=
          (hD1.hasFDerivAt.comp y ((hasFDerivAt_id y).add_const (axialShift L))).fderiv
        rw [iteratedFDeriv_succ_eq_comp_left]
        dsimp only [Function.comp_apply]
        rw [← hF1, hEqShift.fderiv_eq]
    intro j x
    rw [hMkCH_apply, hMkCH_apply]
    have hApprox : ∃ seq : ℕ → Cartesian, (∀ n, seq n ∈ cylinderTube) ∧ Tendsto seq atTop (𝓝 x.1) := by
      have hx_m := x.2
      rw [mem_cylinderClosure_iff] at hx_m
      let t : ℕ → ℝ := fun n ↦ 1 - 1 / ((n : ℝ) + 2)
      let seq : ℕ → Cartesian := fun n ↦ WithLp.toLp 2 ![t n * x.1 0, t n * x.1 1, x.1 2]
      refine ⟨seq, fun n ↦ ?_, ?_⟩
      · have ht0 : 0 ≤ t n := by
          dsimp only [t]; have : (1 : ℝ) / ((n : ℝ) + 2) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
          linarith
        have ht1 : t n < 1 := by dsimp only [t]; exact sub_lt_self 1 (by positivity)
        change ‖(WithLp.toLp 2 ![(seq n) 0, (seq n) 1] : Transverse)‖ < 1
        have hEq : (WithLp.toLp 2 ![(seq n) 0, (seq n) 1] : Transverse) =
            t n • (WithLp.toLp 2 ![x.1 0, x.1 1] : Transverse) := by ext i; fin_cases i <;> simp [seq]
        rw [hEq, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht0]
        exact (mul_le_of_le_one_right ht0 hx_m).trans_lt ht1
      · have htLim : Tendsto t atTop (𝓝 (1 : ℝ)) := by
          simpa [t, add_assoc, one_add_one_eq_two] using (tendsto_const_nhds (x := (1 : ℝ))).sub
            (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1))
        have hPi : Tendsto (fun n ↦ ![t n * x.1 0, t n * x.1 1, x.1 2]) atTop (𝓝 ![x.1 0, x.1 1, x.1 2]) := by
          rw [tendsto_pi_nhds]; intro i; fin_cases i
          · simpa using htLim.mul_const (x.1 0)
          · simpa using htLim.mul_const (x.1 1)
          · exact tendsto_const_nhds
        have hToLp : (WithLp.toLp 2 ![x.1 0, x.1 1, x.1 2] : Cartesian) = x.1 := by ext i; fin_cases i <;> rfl
        rw [← hToLp]
        exact (PiLp.continuous_toLp 2 (fun _ : Fin 3 ↦ ℝ)).continuousAt.tendsto.comp hPi
    obtain ⟨seq, hseq_tube, hseq_lim⟩ := hApprox
    have hL1 : Tendsto (fun n ↦ J'.jet j.val (seq n + axialShift L)) atTop
        (𝓝 (J'.jet j.val (x.1 + axialShift L))) :=
      ((J'.continuous j.val (Nat.lt_succ_iff.mp j.isLt)).continuousWithinAt
        (shiftCylinderClosure L x).2).tendsto.comp
        (tendsto_nhdsWithin_iff.mpr ⟨hseq_lim.add tendsto_const_nhds,
          Eventually.of_forall fun n ↦ subset_closure ((mem_cylinderTube_add_axialShift_iff L (seq n)).mpr (hseq_tube n))⟩)
    have hL2 : Tendsto (fun n ↦ J'.jet j.val (seq n)) atTop (𝓝 (J'.jet j.val x.1)) :=
      ((J'.continuous j.val (Nat.lt_succ_iff.mp j.isLt)).continuousWithinAt x.2).tendsto.comp
        (tendsto_nhdsWithin_iff.mpr ⟨hseq_lim, Eventually.of_forall fun n ↦ subset_closure (hseq_tube n)⟩)
    have hEqN : ∀ n, J'.jet j.val (seq n + axialShift L) = J'.jet j.val (seq n) := fun n ↦ by
      have hS := (mem_cylinderTube_add_axialShift_iff L (seq n)).mpr (hseq_tube n)
      rw [J'.agree j.val (Nat.lt_succ_iff.mp j.isLt) hS, J'.agree j.val (Nat.lt_succ_iff.mp j.isLt) (hseq_tube n),
        iteratedFDerivWithin_of_isOpen _ isOpen_cylinderTube hS,
        iteratedFDerivWithin_of_isOpen _ isOpen_cylinderTube (hseq_tube n)]
      exact hIterPer j.val (Nat.lt_succ_iff.mp j.isLt) (seq n) (hseq_tube n)
    exact tendsto_nhds_unique (hL1.congr fun n ↦ hEqN n) hL2
  refine ⟨⟨mkCH, ⟨hDeriv, hPer⟩⟩, fun x ↦ ?_, ?_⟩
  · change mkCH ⟨0, Nat.zero_lt_succ k⟩ x Fin.elim0 = liftField L f (Φ x)
    rw [hMkCH_apply]
    exact hVal' x.2
  · refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun j ↦ ?_
    change ‖mkCH j‖ ≤ C_tot * B
    dsimp only [mkCH]
    refine (CylinderHolder.norm_ofBounds_le _ _ _ _ _ _ _).trans ?_
    dsimp only [H_j]
    split_ifs with hj
    · have hMk : M' k ≤ C_comp * B := hM'_B k le_rfl
      rw [hj]
      calc
        M' k + H' ≤ C_comp * B + C_comp * (1 + C_L1) * B := add_le_add hMk hH'_B
        _ = (C_comp + C_comp * (1 + C_L1)) * B := by ring
        _ ≤ C_tot * B := by
          apply mul_le_mul_of_nonneg_right _ hB_nn
          dsimp only [C_tot]
          have hPos : 0 ≤ C_comp * (1 + C_L1) := by positivity
          linarith [hCcomp_nn, hPos]
    · have hj_lt : j.val < k := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp j.isLt) hj
      have hMj := hM'_B j.val hj_lt.le
      have hMj1 := hM'_B (j.val + 1) hj_lt
      have hMax : max (M' (j.val + 1)) (2 * M' j.val) ≤ 2 * C_comp * B :=
        max_le (by linarith [mul_nonneg hCcomp_nn hB_nn]) (by linarith)
      calc
        M' j.val + max (M' (j.val + 1)) (2 * M' j.val) ≤ C_comp * B + 2 * C_comp * B :=
          add_le_add hMj hMax
        _ = (3 * C_comp) * B := by ring
        _ ≤ C_tot * B := by
          apply mul_le_mul_of_nonneg_right _ hB_nn
          dsimp only [C_tot]
          have h2 : (2 : ℝ) ≤ C_L1 := le_max_right _ _
          have h3 : 3 * C_comp ≤ C_comp * (1 + C_L1) := by nlinarith [hCcomp_nn, h2]
          have hPos : 0 ≤ C_comp + C_comp * (1 + C_L1) := by positivity
          linarith [h3, hPos]

theorem exists_pullToTubeVel {L : ℝ} [Fact (0 < L)] {h : AddCircle L → ℝ}
    (hh : ContDiff ℝ 3 (liftCircle L h)) (hp : ∀ z, 0 < h z)
    {k : ℕ} (hk : k ≤ 2) {ν : ℝ} (hν₀ : 0 ≤ ν) (hν₁ : ν ≤ 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {f : Velocity L},
      HasClosedTubeHolder L h k ν f → VelocityO2EquivariantOn (closure (tube h)) f →
      ∃ u : TubeVel L k ν,
        (∀ x : ↥cylinderClosure, tubeVal u.1 x = liftField L f (graphMap h hh.continuous hp x)) ∧
        ‖u‖ ≤ C * closedTubeHolderNorm L h k ν f := by
  have hc0 : Continuous h := continuous_coinduced_dom.mpr hh.continuous
  obtain ⟨C, hC, hPull⟩ := exists_pullToTubeJetTuple (L := L) hh hp hk hν₀ hν₁ (F := Cartesian)
  refine ⟨C, hC, fun {f} hf hfEq ↦ ?_⟩
  obtain ⟨u, hVal, hNorm⟩ := hPull hf
  let Φ := graphMap h hh.continuous hp
  have huMem : u ∈ tubeVelSubmodule L k ν := by
    intro x
    have hxPhi : Φ x.1 ∈ liftedClosedTube h :=
      (graphMap_mem_liftedClosedTube_iff hh.continuous hp x.1).mpr x.2
    have hq : periodicProjection L (Φ x.1) ∈ closure (tube h) := by
      rw [mem_closure_tube_iff hc0 hp]
      rw [mem_liftedClosedTube_iff_definingFunction_le hc0 hp] at hxPhi
      have hSq : (Φ x.1) 0 ^ 2 + (Φ x.1) 1 ^ 2 ≤ liftCircle L h ((Φ x.1) 2) ^ 2 :=
        sub_nonpos.mp (by simpa [tubeDefiningFunction] using hxPhi)
      rw [← sq_le_sq₀ (norm_nonneg _) (hp _).le, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
      exact hSq
    refine ⟨fun θ ↦ ?_, ?_⟩
    · have hRotX : rotateCartesian θ (Φ x.1) =
          Φ (WithLp.toLp 2 ![Real.cos θ * x.1 0 - Real.sin θ * x.1 1,
            Real.sin θ * x.1 0 + Real.cos θ * x.1 1, x.1 2]) :=
        (radialMap_rotateCartesian (fun z ↦ liftCircle L h z / 1) θ x.1).symm
      change tubeVal u ⟨WithLp.toLp 2 ![Real.cos θ * x.1 0 - Real.sin θ * x.1 1,
          Real.sin θ * x.1 0 + Real.cos θ * x.1 1, x.1 2], _⟩ = rotateCartesian θ (tubeVal u x)
      rw [hVal, hVal, ← hRotX]
      exact (hfEq (periodicProjection L (Φ x.1)) hq).1 θ
    · have hRefX : WithLp.toLp 2 ![(Φ x.1) 0, -(Φ x.1) 1, (Φ x.1) 2] =
          Φ (WithLp.toLp 2 ![x.1 0, -x.1 1, x.1 2]) :=
        (radialMap_reflect (fun z ↦ liftCircle L h z / 1) x.1).symm
      rw [hVal, hVal, ← hRefX]
      exact (hfEq (periodicProjection L (Φ x.1)) hq).2
  exact ⟨⟨u, huMem⟩, hVal, hNorm⟩

theorem exists_pullToTubePres {L : ℝ} [Fact (0 < L)] {h : AddCircle L → ℝ}
    (hh : ContDiff ℝ 3 (liftCircle L h)) (hp : ∀ z, 0 < h z)
    {k : ℕ} (hk : k ≤ 2) {ν : ℝ} (hν₀ : 0 ≤ ν) (hν₁ : ν ≤ 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {p : Pressure L},
      HasClosedTubeHolder L h k ν p → ScalarO2InvariantOn (closure (tube h)) p →
      ∃ q : TubePres L k ν,
        (∀ x : ↥cylinderClosure, tubeVal q.1 x = liftField L p (graphMap h hh.continuous hp x)) ∧
        ‖q‖ ≤ C * closedTubeHolderNorm L h k ν p := by
  have hc0 : Continuous h := continuous_coinduced_dom.mpr hh.continuous
  obtain ⟨C, hC, hPull⟩ := exists_pullToTubeJetTuple (L := L) hh hp hk hν₀ hν₁ (F := ℝ)
  refine ⟨C, hC, fun {p} hpH hpInv ↦ ?_⟩
  obtain ⟨q, hVal, hNorm⟩ := hPull hpH
  let Φ := graphMap h hh.continuous hp
  have hqMem : q ∈ tubePresSubmodule L k ν := by
    intro x
    have hxPhi : Φ x.1 ∈ liftedClosedTube h :=
      (graphMap_mem_liftedClosedTube_iff hh.continuous hp x.1).mpr x.2
    have hq : periodicProjection L (Φ x.1) ∈ closure (tube h) := by
      rw [mem_closure_tube_iff hc0 hp]
      rw [mem_liftedClosedTube_iff_definingFunction_le hc0 hp] at hxPhi
      have hSq : (Φ x.1) 0 ^ 2 + (Φ x.1) 1 ^ 2 ≤ liftCircle L h ((Φ x.1) 2) ^ 2 :=
        sub_nonpos.mp (by simpa [tubeDefiningFunction] using hxPhi)
      rw [← sq_le_sq₀ (norm_nonneg _) (hp _).le, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
      exact hSq
    refine ⟨fun θ ↦ ?_, ?_⟩
    · have hRotX : rotateCartesian θ (Φ x.1) =
          Φ (WithLp.toLp 2 ![Real.cos θ * x.1 0 - Real.sin θ * x.1 1,
            Real.sin θ * x.1 0 + Real.cos θ * x.1 1, x.1 2]) :=
        (radialMap_rotateCartesian (fun z ↦ liftCircle L h z / 1) θ x.1).symm
      change tubeVal q ⟨WithLp.toLp 2 ![Real.cos θ * x.1 0 - Real.sin θ * x.1 1,
          Real.sin θ * x.1 0 + Real.cos θ * x.1 1, x.1 2], _⟩ = tubeVal q x
      rw [hVal, hVal, ← hRotX]
      exact (hpInv (periodicProjection L (Φ x.1)) hq).1 θ
    · have hRefX : WithLp.toLp 2 ![(Φ x.1) 0, -(Φ x.1) 1, (Φ x.1) 2] =
          Φ (WithLp.toLp 2 ![x.1 0, -x.1 1, x.1 2]) :=
        (radialMap_reflect (fun z ↦ liftCircle L h z / 1) x.1).symm
      rw [hVal, hVal, ← hRefX]
      exact (hpInv (periodicProjection L (Φ x.1)) hq).2
  exact ⟨⟨q, hqMem⟩, hVal, hNorm⟩

end GraphBridge

end Lemma03CylinderSpaces

