import DropFormation.Manuscript.S07.Prop01PullbackSpaces
import DropFormation.Manuscript.S07.Prop01AxialDerivative
import DropFormation.Manuscript.AppC.Prop01CylinderHolder
import DropFormation.Manuscript.AppC.Prop01GraphChange
import DropFormation.Manuscript.AppC.Prop01GraphBoundary
import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.Normed.Operator.Banach

/-!
# Pullback Stokes operator and capillary load on the reference cylinder

For each positive `h ∈ LittleHolder L 3 ν`, pulling back the augmented Stokes
traction problem along the radial diffeomorphism `Φ_h(y) = (h(y₂) y₀, h(y₂) y₁, y₂)`
produces a bounded linear operator `stokesOp h : SolSpace L ν →L[ℝ] DataSpace L ν`
and a capillary boundary load `capillaryLoad h : DataSpace L ν`, both real-analytic
at any positive `h₀ : LittleHolder L 3 ν`.
-/

namespace DropFormation.Manuscript.S07.Prop01PullbackStokesOp

open MeasureTheory Set Filter
open scoped BigOperators ContDiff InnerProductSpace Topology
open DropFormation.Manuscript.AppC.Prop01CylinderHolder
open DropFormation.Manuscript.AppC.Prop01GraphChange
open DropFormation.Manuscript.AppC.Prop01GraphBoundary
open DropFormation.Manuscript.S07.Lemma02Statement
open DropFormation.Manuscript.S07.Lemma02ClassicalWeak
open DropFormation.Manuscript.S07.Lemma02HolderBridge
open DropFormation.Manuscript.S07.Lemma03HolderProduct
open DropFormation.Manuscript.S07.Lemma03CylinderSpaces
open DropFormation.Manuscript.S07.Prop01AxialDerivative
open DropFormation.Manuscript.S07.Prop01PullbackSpaces

noncomputable section

local instance (priority := 2000) instProp01StokesOpTubeVelNormedAddCommGroup (L : ℝ) (k : ℕ) (ν : ℝ) :
    NormedAddCommGroup (TubeVel L k ν) :=
  Submodule.normedAddCommGroup (tubeVelSubmodule L k ν)

local instance (priority := 2000) instProp01StokesOpTubeVelNormedSpace (L : ℝ) (k : ℕ) (ν : ℝ) :
    NormedSpace ℝ (TubeVel L k ν) :=
  Submodule.normedSpace (tubeVelSubmodule L k ν)

local instance (priority := 2000) instProp01StokesOpTubePresNormedAddCommGroup (L : ℝ) (k : ℕ) (ν : ℝ) :
    NormedAddCommGroup (TubePres L k ν) :=
  Submodule.normedAddCommGroup (tubePresSubmodule L k ν)

local instance (priority := 2000) instProp01StokesOpTubePresNormedSpace (L : ℝ) (k : ℕ) (ν : ℝ) :
    NormedSpace ℝ (TubePres L k ν) :=
  Submodule.normedSpace (tubePresSubmodule L k ν)

section Holder1PowerSeries

variable {L : ℝ} [Fact (0 < L)] {ν : ℝ}

/-- Constant unit `1 : HolderProfile L k α`. -/
def holderOne (k : ℕ) (hα₀ : 0 ≤ ν) (hα₁ : ν ≤ 1) : HolderProfile L k ν :=
  HolderProfile.ofContDiffSucc (Fact.out : 0 < L) hα₀ hα₁
    (show ContDiff ℝ ((k + 1 : ℕ) : ℕ∞ω) (liftCircle L (fun _ : AddCircle L => (1 : ℝ))) from
      contDiff_const)

@[simp]
theorem holderOne_apply (k : ℕ) (hα₀ : 0 ≤ ν) (hα₁ : ν ≤ 1) (z : AddCircle L) :
    holderOne (L := L) k hα₀ hα₁ z = 1 :=
  rfl

private def holderMulPow (M : HolderProfile L 1 ν →L[ℝ] HolderProfile L 1 ν →L[ℝ] HolderProfile L 1 ν)
    (e : HolderProfile L 1 ν) :
    (n : ℕ) → ContinuousMultilinearMap ℝ (fun _ : Fin n => HolderProfile L 1 ν) (HolderProfile L 1 ν)
  | 0 => ContinuousMultilinearMap.constOfIsEmpty ℝ (fun _ : Fin 0 => HolderProfile L 1 ν) e
  | n + 1 =>
    let tail := holderMulPow M e n
    { toFun := fun v => M (v 0) (tail (Fin.tail v))
      map_update_add' := @fun _ v i x y => by
        cases i using Fin.cases with
        | zero =>
            have htail : ∀ w : HolderProfile L 1 ν,
                Fin.tail (Function.update v 0 w) = Fin.tail v := fun w =>
              funext fun j => by simp [Fin.tail]
            simp only [Function.update_self, htail x, htail y, htail (x + y), map_add, add_apply]
        | succ j =>
            have hhead : ∀ w : HolderProfile L 1 ν,
                Function.update v j.succ w 0 = v 0 := fun w =>
              Function.update_of_ne (Fin.succ_ne_zero j).symm w v
            have htail : ∀ w : HolderProfile L 1 ν,
                Fin.tail (Function.update v j.succ w) = Function.update (Fin.tail v) j w := fun w =>
              funext fun t => by simp [Fin.tail, Function.update_apply, Fin.succ_inj]
            rw [hhead (x + y), hhead x, hhead y, htail (x + y), htail x, htail y,
              tail.map_update_add, map_add]
      map_update_smul' := @fun _ v i c x => by
        cases i using Fin.cases with
        | zero =>
            have htail : ∀ w : HolderProfile L 1 ν,
                Fin.tail (Function.update v 0 w) = Fin.tail v := fun w =>
              funext fun j => by simp [Fin.tail]
            simp only [Function.update_self, htail x, htail (c • x), map_smul, smul_apply]
        | succ j =>
            have hhead : ∀ w : HolderProfile L 1 ν,
                Function.update v j.succ w 0 = v 0 := fun w =>
              Function.update_of_ne (Fin.succ_ne_zero j).symm w v
            have htail : ∀ w : HolderProfile L 1 ν,
                Fin.tail (Function.update v j.succ w) = Function.update (Fin.tail v) j w := fun w =>
              funext fun t => by simp [Fin.tail, Function.update_apply, Fin.succ_inj]
            rw [hhead (c • x), hhead x, htail (c • x), htail x, tail.map_update_smul, map_smul]
      cont := by
        have hHead : Continuous (fun v : Fin (n + 1) → HolderProfile L 1 ν => v 0) :=
          continuous_apply 0
        have hTail : Continuous (fun v : Fin (n + 1) → HolderProfile L 1 ν => tail (Fin.tail v)) :=
          tail.cont.comp (continuous_pi fun j => continuous_apply j.succ)
        exact M.isBoundedBilinearMap.continuous.comp (hHead.prodMk hTail) }

omit [Fact (0 < L)] in
private theorem holderMulPow_apply_const
    (M : HolderProfile L 1 ν →L[ℝ] HolderProfile L 1 ν →L[ℝ] HolderProfile L 1 ν)
    (e u : HolderProfile L 1 ν)
    (z : AddCircle L) (hMul : ∀ a b : HolderProfile L 1 ν, M a b z = a z * b z)
    (he : e z = 1) (n : ℕ) :
    holderMulPow M e n (fun _ => u) z = (u z) ^ n := by
  induction n with
  | zero => simp [holderMulPow, he]
  | succ n ih =>
      have hStep : holderMulPow M e (n + 1) (fun _ => u) = M u (holderMulPow M e n fun _ => u) := rfl
      rw [hStep, hMul, ih, pow_succ']

private noncomputable def mul1Const (L : ℝ) [Fact (0 < L)] (ν : ℝ) (hν₀ : 0 ≤ ν) (hν₁ : ν ≤ 1) : ℝ :=
  max 1 ‖holderProfileMul (L := L) (k := 1) (α := ν) hν₀ hν₁‖

private theorem one_le_mul1Const (hν₀ : 0 ≤ ν) (hν₁ : ν ≤ 1) :
    (1 : ℝ) ≤ mul1Const L ν hν₀ hν₁ :=
  le_max_left _ _

private theorem mul1Const_pos (hν₀ : 0 ≤ ν) (hν₁ : ν ≤ 1) :
    (0 : ℝ) < mul1Const L ν hν₀ hν₁ :=
  zero_lt_one.trans_le (one_le_mul1Const hν₀ hν₁)

private theorem norm_holderMulPow_le (hν₀ : 0 ≤ ν) (hν₁ : ν ≤ 1)
    (e : HolderProfile L 1 ν) (n : ℕ) :
    ‖holderMulPow (holderProfileMul hν₀ hν₁) e n‖ ≤ ‖e‖ * (mul1Const L ν hν₀ hν₁) ^ n := by
  have hCnn : 0 ≤ mul1Const L ν hν₀ hν₁ := (mul1Const_pos hν₀ hν₁).le
  induction n with
  | zero =>
      simp only [holderMulPow, pow_zero, mul_one,
        ContinuousMultilinearMap.norm_constOfIsEmpty, le_rfl]
  | succ n ih =>
      refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun v => ?_
      change ‖holderProfileMul hν₀ hν₁ (v 0) (holderMulPow (holderProfileMul hν₀ hν₁) e n (Fin.tail v))‖ ≤ _
      have hMul : ‖holderProfileMul hν₀ hν₁ (v 0)
            (holderMulPow (holderProfileMul hν₀ hν₁) e n (Fin.tail v))‖ ≤
          mul1Const L ν hν₀ hν₁ * ‖v 0‖ *
            ‖holderMulPow (holderProfileMul hν₀ hν₁) e n (Fin.tail v)‖ := by
        calc
          _ ≤ ‖holderProfileMul (L := L) (k := 1) (α := ν) hν₀ hν₁‖ * ‖v 0‖ *
              ‖holderMulPow (holderProfileMul hν₀ hν₁) e n (Fin.tail v)‖ :=
            (holderProfileMul (L := L) (k := 1) (α := ν) hν₀ hν₁).le_opNorm₂ _ _
          _ ≤ mul1Const L ν hν₀ hν₁ * ‖v 0‖ *
              ‖holderMulPow (holderProfileMul hν₀ hν₁) e n (Fin.tail v)‖ := by
            gcongr; exact le_max_right _ _
      have hTail : ‖holderMulPow (holderProfileMul hν₀ hν₁) e n (Fin.tail v)‖ ≤
          ‖holderMulPow (holderProfileMul hν₀ hν₁) e n‖ * ∏ i : Fin n, ‖v i.succ‖ := by
        simpa [Fin.tail] using (holderMulPow (holderProfileMul hν₀ hν₁) e n).le_opNorm (Fin.tail v)
      have hProd : (∏ i : Fin n, ‖v i.succ‖) * ‖v 0‖ = ∏ i : Fin (n + 1), ‖v i‖ := by
        rw [Fin.prod_univ_succ, mul_comm]
      calc
        _ ≤ mul1Const L ν hν₀ hν₁ * ‖v 0‖ *
            ‖holderMulPow (holderProfileMul hν₀ hν₁) e n (Fin.tail v)‖ := hMul
        _ ≤ mul1Const L ν hν₀ hν₁ * ‖v 0‖ *
            (‖holderMulPow (holderProfileMul hν₀ hν₁) e n‖ * ∏ i : Fin n, ‖v i.succ‖) := by
          gcongr
        _ ≤ mul1Const L ν hν₀ hν₁ * ‖v 0‖ *
            ((‖e‖ * (mul1Const L ν hν₀ hν₁) ^ n) * ∏ i : Fin n, ‖v i.succ‖) := by
          gcongr
        _ = (‖e‖ * (mul1Const L ν hν₀ hν₁) ^ (n + 1)) * ((∏ i : Fin n, ‖v i.succ‖) * ‖v 0‖) := by
          rw [pow_succ]; ring
        _ = (‖e‖ * (mul1Const L ν hν₀ hν₁) ^ (n + 1)) * ∏ i : Fin (n + 1), ‖v i‖ := by rw [hProd]

/-- Binomial formal multilinear series for `(1 + u)^a` in `HolderProfile L 1 ν`. -/
def holder1BinomialSeries (L : ℝ) [Fact (0 < L)] {ν : ℝ} (hν₀ : 0 ≤ ν) (hν₁ : ν ≤ 1)
    (a : ℝ) : FormalMultilinearSeries ℝ (HolderProfile L 1 ν) (HolderProfile L 1 ν) :=
  fun n => Ring.choose a n • holderMulPow (holderProfileMul hν₀ hν₁) (holderOne 1 hν₀ hν₁) n

/-- Pointwise binomial power `(1 + u z)^a` inside `HolderProfile L 1 ν`. -/
def oneAddRpowHolder1 (hν₀ : 0 ≤ ν) (hν₁ : ν ≤ 1) (a : ℝ) (u : HolderProfile L 1 ν) :
    HolderProfile L 1 ν :=
  (holder1BinomialSeries L hν₀ hν₁ a).sum u

private def holder1Radius (L : ℝ) [Fact (0 < L)] (ν : ℝ) (hν₀ : 0 ≤ ν) (hν₁ : ν ≤ 1) : ℝ :=
  (2 * mul1Const L ν hν₀ hν₁)⁻¹

private theorem holder1Radius_pos (hν₀ : 0 ≤ ν) (hν₁ : ν ≤ 1) :
    (0 : ℝ) < holder1Radius L ν hν₀ hν₁ := by
  have hc : 0 < mul1Const L ν hν₀ hν₁ := mul1Const_pos hν₀ hν₁
  exact inv_pos.mpr (by linarith)

private theorem norm_holder1BinomialSeries_le (hν₀ : 0 ≤ ν) (hν₁ : ν ≤ 1) (a : ℝ) (n : ℕ) :
    ‖holder1BinomialSeries L hν₀ hν₁ a n‖ ≤
      |Ring.choose a n| * ‖holderOne (L := L) 1 hν₀ hν₁‖ * (mul1Const L ν hν₀ hν₁) ^ n := by
  change ‖Ring.choose a n • holderMulPow (holderProfileMul hν₀ hν₁) (holderOne 1 hν₀ hν₁) n‖ ≤ _
  rw [norm_smul, Real.norm_eq_abs]
  calc
    |Ring.choose a n| * ‖holderMulPow (holderProfileMul hν₀ hν₁) (holderOne 1 hν₀ hν₁) n‖
        ≤ |Ring.choose a n| * (‖holderOne (L := L) 1 hν₀ hν₁‖ * (mul1Const L ν hν₀ hν₁) ^ n) :=
      mul_le_mul_of_nonneg_left (norm_holderMulPow_le hν₀ hν₁ _ n) (abs_nonneg _)
    _ = |Ring.choose a n| * ‖holderOne (L := L) 1 hν₀ hν₁‖ * (mul1Const L ν hν₀ hν₁) ^ n := by ring

theorem oneAddRpowHolder1_hasFPowerSeriesOnBall (hν₀ : 0 ≤ ν) (hν₁ : ν ≤ 1) (a : ℝ) :
    HasFPowerSeriesOnBall (oneAddRpowHolder1 (L := L) hν₀ hν₁ a)
      (holder1BinomialSeries L hν₀ hν₁ a) 0 (ENNReal.ofReal (holder1Radius L ν hν₀ hν₁)) := by
  let R : NNReal := ⟨holder1Radius L ν hν₀ hν₁, (holder1Radius_pos hν₀ hν₁).le⟩
  have hR_eq : ENNReal.ofReal (holder1Radius L ν hν₀ hν₁) = (R : ENNReal) :=
    ENNReal.ofReal_eq_coe_nnreal _
  have hR_le : (R : ENNReal) ≤ (holder1BinomialSeries L hν₀ hν₁ a).radius := by
    have hSum : Summable (fun n : ℕ => |Ring.choose a n| * (1 / 2 : ℝ) ^ n) :=
      summable_abs_ringChoose_mul_pow a (by norm_num) (by norm_num)
    have hSum' : Summable (fun n : ℕ =>
        ‖holderOne (L := L) 1 hν₀ hν₁‖ * (|Ring.choose a n| * (1 / 2 : ℝ) ^ n)) :=
      hSum.mul_left _
    obtain ⟨C, hC⟩ := hSum'.tendsto_atTop_zero.bddAbove_range
    refine FormalMultilinearSeries.le_radius_of_bound _ C fun n => ?_
    have hm_pos : (0 : ℝ) < mul1Const L ν hν₀ hν₁ := mul1Const_pos hν₀ hν₁
    have hEq : (mul1Const L ν hν₀ hν₁) ^ n * (R : ℝ) ^ n = (1 / 2 : ℝ) ^ n := by
      rw [← mul_pow]
      congr 1
      change mul1Const L ν hν₀ hν₁ * (2 * mul1Const L ν hν₀ hν₁)⁻¹ = 1 / 2
      field_simp [hm_pos.ne']
    calc
      ‖holder1BinomialSeries L hν₀ hν₁ a n‖ * (R : ℝ) ^ n
          ≤ (|Ring.choose a n| * ‖holderOne (L := L) 1 hν₀ hν₁‖ *
              (mul1Const L ν hν₀ hν₁) ^ n) * (R : ℝ) ^ n :=
        mul_le_mul_of_nonneg_right (norm_holder1BinomialSeries_le hν₀ hν₁ a n)
          (pow_nonneg R.2 n)
      _ = ‖holderOne (L := L) 1 hν₀ hν₁‖ *
          (|Ring.choose a n| * ((mul1Const L ν hν₀ hν₁) ^ n * (R : ℝ) ^ n)) := by
        ring
      _ = ‖holderOne (L := L) 1 hν₀ hν₁‖ * (|Ring.choose a n| * (1 / 2 : ℝ) ^ n) := by rw [hEq]
      _ ≤ C := hC ⟨n, rfl⟩
  rw [hR_eq]
  exact
    { r_le := hR_le
      r_pos := ENNReal.coe_pos.mpr (Subtype.mk_lt_mk.mpr (holder1Radius_pos hν₀ hν₁))
      hasSum := fun {y} hy => by
        rw [zero_add]
        exact (holder1BinomialSeries L hν₀ hν₁ a).hasSum ((Metric.mem_eball.mp hy).trans_le hR_le) }

theorem oneAddRpowHolder1_analyticAt (hν₀ : 0 ≤ ν) (hν₁ : ν ≤ 1) (a : ℝ)
    {u : HolderProfile L 1 ν} (hu : ‖u‖ < holder1Radius L ν hν₀ hν₁) :
    AnalyticAt ℝ (oneAddRpowHolder1 (L := L) hν₀ hν₁ a) u := by
  refine (oneAddRpowHolder1_hasFPowerSeriesOnBall (L := L) hν₀ hν₁ a).analyticAt_of_mem ?_
  rw [Metric.mem_eball, edist_dist, dist_zero_right]
  exact ENNReal.ofReal_lt_ofReal_iff (holder1Radius_pos hν₀ hν₁) |>.mpr hu

theorem oneAddRpowHolder1_apply (hν₀ : 0 ≤ ν) (hν₁ : ν ≤ 1) (a : ℝ)
    {u : HolderProfile L 1 ν} (hu : ‖u‖ < holder1Radius L ν hν₀ hν₁) (z : AddCircle L) :
    oneAddRpowHolder1 (L := L) hν₀ hν₁ a u z = (1 + u z) ^ a := by
  let ev : HolderProfile L 1 ν →L[ℝ] ℝ :=
    LinearMap.mkContinuous
      { toFun := fun f => f z
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
      1 (fun f => by
        rw [one_mul]
        exact Quotient.inductionOn z fun x => by
          have h := abs_circleJet_le_norm (L := L) (k := 1) (α := ν) f (Nat.zero_le 1) x
          change |f (x : AddCircle L)| ≤ ‖f‖
          simpa [circleJet, iteratedDeriv_zero, liftCircle] using h)
  have hev_term (n : ℕ) :
      ev ((holder1BinomialSeries L hν₀ hν₁ a n) fun _ => u) = Ring.choose a n * (u z) ^ n := by
    change Ring.choose a n *
        (holderMulPow (holderProfileMul hν₀ hν₁) (holderOne 1 hν₀ hν₁) n fun _ => u) z = _
    congr 1
    exact holderMulPow_apply_const (holderProfileMul hν₀ hν₁) (holderOne 1 hν₀ hν₁) u
      z (fun a b => rfl) (holderOne_apply 1 hν₀ hν₁ z) n
  have hHasSum :
      HasSum (fun n => (holder1BinomialSeries L hν₀ hν₁ a n) fun _ => u)
        (oneAddRpowHolder1 (L := L) hν₀ hν₁ a u) := by
    have hMem : u ∈ Metric.eball (0 : HolderProfile L 1 ν) (ENNReal.ofReal (holder1Radius L ν hν₀ hν₁)) := by
      rw [Metric.mem_eball, edist_dist, dist_zero_right]
      exact ENNReal.ofReal_lt_ofReal_iff (holder1Radius_pos hν₀ hν₁) |>.mpr hu
    simpa only [zero_add] using (oneAddRpowHolder1_hasFPowerSeriesOnBall (L := L) hν₀ hν₁ a).hasSum hMem
  have hSumR1 : HasSum (fun n : ℕ => Ring.choose a n * (u z) ^ n)
      ((oneAddRpowHolder1 (L := L) hν₀ hν₁ a u) z) := by
    have hM := hHasSum.map ev ev.continuous
    change HasSum (fun n => ev ((holder1BinomialSeries L hν₀ hν₁ a n) fun _ => u))
      ((oneAddRpowHolder1 (L := L) hν₀ hν₁ a u) z) at hM
    simpa only [hev_term] using hM
  have huz : ‖u z‖ < 1 := by
    have hle : |u z| ≤ ‖u‖ := Quotient.inductionOn z fun x => by
      have h := abs_circleJet_le_norm (L := L) (k := 1) (α := ν) u (Nat.zero_le 1) x
      simpa [circleJet, iteratedDeriv_zero, liftCircle] using h
    calc
      ‖u z‖ = |u z| := Real.norm_eq_abs _
      _ ≤ ‖u‖ := hle
      _ < holder1Radius L ν hν₀ hν₁ := hu
      _ ≤ 1 := by
        rw [holder1Radius, inv_le_one_iff₀]
        right; linarith [one_le_mul1Const (L := L) hν₀ hν₁]
  have hSumR2 : HasSum (fun n : ℕ => Ring.choose a n * (u z) ^ n) ((1 + u z) ^ a) := by
    have hPS := Real.one_add_rpow_hasFPowerSeriesOnBall_zero (a := a)
    have hzball : u z ∈ Metric.eball (0 : ℝ) 1 := by
      rw [Metric.mem_eball, edist_dist, dist_zero_right, ENNReal.ofReal_lt_one]
      exact huz
    have h := hPS.hasSum hzball
    rw [zero_add] at h
    refine h.congr_fun fun n => ?_
    change Ring.choose a n * (u z) ^ n = (binomialSeries ℝ a n) (fun _ => u z)
    rw [binomialSeries_apply]
    simp
  exact hSumR1.unique hSumR2

end Holder1PowerSeries

section PullbackSpacesAndCoeffMaps

variable {L : ℝ} [Fact (0 < L)] {ν : ℝ}

/-- Solution Banach space `(U, P, ℓ)` on the reference cylinder. -/
abbrev SolSpace (L ν : ℝ) := TubeVel L 2 ν × TubePres L 1 ν × ℝ

/-- Data Banach space `(F, D, B, c)` on the reference cylinder and wall. -/
abbrev DataSpace (L ν : ℝ) := TubeVel L 0 ν × TubePres L 1 ν × WallProfile L ν × ℝ

/-- View `h : LittleHolder L 3 ν` in `HolderProfile L 1 ν`. -/
def toHolder1 (L : ℝ) [Fact (0 < L)] (ν : ℝ) (hν₀ : 0 ≤ ν) (hν₁ : ν ≤ 1) :
    LittleHolder L 3 ν →L[ℝ] HolderProfile L 1 ν :=
  (littleToHolderCLM L 1 ν).comp
    ((lowerAxialOrder (Fact.out : 0 < L) hν₀ hν₁).comp
      (lowerAxialOrder (Fact.out : 0 < L) hν₀ hν₁))

@[simp]
theorem toHolder1_apply (hν₀ : 0 ≤ ν) (hν₁ : ν ≤ 1)
    (h : LittleHolder L 3 ν) (z : ℝ) :
    liftCircle L (toHolder1 L ν hν₀ hν₁ h) z = liftCircle L h z := rfl

/-- View `h'` in `HolderProfile L 1 ν`. -/
def dhToHolder1 (L : ℝ) [Fact (0 < L)] (ν : ℝ) (hν₀ : 0 ≤ ν) (hν₁ : ν ≤ 1) :
    LittleHolder L 3 ν →L[ℝ] HolderProfile L 1 ν :=
  (littleToHolderCLM L 1 ν).comp
    ((lowerAxialOrder (Fact.out : 0 < L) hν₀ hν₁).comp (axialDerivative (k := 2)))

@[simp]
theorem dhToHolder1_apply (hν₀ : 0 ≤ ν) (hν₁ : ν ≤ 1)
    (h : LittleHolder L 3 ν) (z : ℝ) :
    liftCircle L (dhToHolder1 L ν hν₀ hν₁ h) z = deriv (liftCircle L h) z := by
  change liftCircle L (axialDerivative (k := 2) h) z = _
  rw [liftCircle_axialDerivative]

/-- View `h''` in `HolderProfile L 1 ν`. -/
def d2hToHolder1 (L : ℝ) [Fact (0 < L)] (ν : ℝ) :
    LittleHolder L 3 ν →L[ℝ] HolderProfile L 1 ν :=
  (littleToHolderCLM L 1 ν).comp ((axialDerivative (k := 1)).comp (axialDerivative (k := 2)))

@[simp]
theorem d2hToHolder1_apply (h : LittleHolder L 3 ν) (z : ℝ) :
    liftCircle L (d2hToHolder1 L ν h) z = deriv (deriv (liftCircle L h)) z := by
  change liftCircle L (axialDerivative (k := 1) (axialDerivative (k := 2) h)) z = _
  rw [liftCircle_axialDerivative, liftCircle_axialDerivative]

private def holderProfileOfContDiff2
    (hν₀ : 0 ≤ ν) (hν₁ : ν ≤ 1) {f : ℝ → ℝ}
    (hf : ContDiff ℝ 2 f) (hper : Function.Periodic f L) :
    HolderProfile L 1 ν :=
  let g := profileOfPeriodic f hper
  have hg : liftCircle L g = f := liftCircle_profileOfPeriodic f hper
  have hCD : ContDiff ℝ ((1 + 1 : ℕ) : ℕ∞ω) (liftCircle L g) := by rw [hg]; exact hf
  HolderProfile.ofContDiffSucc (Fact.out : 0 < L) hν₀ hν₁ hCD

private theorem liftCircle_holderProfileOfContDiff2
    (hν₀ : 0 ≤ ν) (hν₁ : ν ≤ 1) {f : ℝ → ℝ}
    (hf : ContDiff ℝ 2 f) (hper : Function.Periodic f L) (z : ℝ) :
    liftCircle L (holderProfileOfContDiff2 hν₀ hν₁ hf hper) z = f z :=
  congrFun (liftCircle_profileOfPeriodic f hper) z

private def holder1InvFun (h₀ : LittleHolder L 3 ν) (z : ℝ) : ℝ :=
  (liftCircle L h₀ z)⁻¹

omit [Fact (0 < L)] in
private theorem holder1InvFun_contDiff (h₀ : LittleHolder L 3 ν) (hh₀ : ∀ z, 0 < h₀ z) :
    ContDiff ℝ 2 (holder1InvFun h₀) :=
  (h₀.val.property.1.of_le (by norm_num)).inv fun z => (hh₀ (z : AddCircle L)).ne'

omit [Fact (0 < L)] in
private theorem holder1InvFun_periodic (h₀ : LittleHolder L 3 ν) :
    Function.Periodic (holder1InvFun h₀) L := fun z => by
  simp [holder1InvFun, liftCircle_periodic h₀.val.val z]

private def holder1InvBase (hν₀ : 0 ≤ ν) (hν₁ : ν ≤ 1)
    (h₀ : LittleHolder L 3 ν) (hh₀ : ∀ z, 0 < h₀ z) : HolderProfile L 1 ν :=
  holderProfileOfContDiff2 hν₀ hν₁ (holder1InvFun_contDiff h₀ hh₀) (holder1InvFun_periodic h₀)

@[simp]
private theorem liftCircle_holder1InvBase (hν₀ : 0 ≤ ν) (hν₁ : ν ≤ 1)
    (h₀ : LittleHolder L 3 ν) (hh₀ : ∀ z, 0 < h₀ z) (z : ℝ) :
    liftCircle L (holder1InvBase hν₀ hν₁ h₀ hh₀) z = (liftCircle L h₀ z)⁻¹ :=
  liftCircle_holderProfileOfContDiff2 hν₀ hν₁
    (holder1InvFun_contDiff h₀ hh₀) (holder1InvFun_periodic h₀) z

private def holder1NormalPowFun (h₀ : LittleHolder L 3 ν) (a z : ℝ) : ℝ :=
  (1 + deriv (liftCircle L h₀) z ^ 2) ^ a

omit [Fact (0 < L)] in
private theorem holder1NormalPowFun_contDiff (h₀ : LittleHolder L 3 ν) (a : ℝ) :
    ContDiff ℝ 2 (holder1NormalPowFun h₀ a) := by
  have h3 : ContDiff ℝ ((2 + 1 : ℕ) : ℕ∞ω) (liftCircle L h₀) := h₀.val.property.1
  have hbase : ContDiff ℝ 2 (fun z => 1 + deriv (liftCircle L h₀) z ^ 2) :=
    contDiff_const.add (h3.deriv'.pow 2)
  exact ContDiff.rpow hbase contDiff_const fun z => by positivity

omit [Fact (0 < L)] in
private theorem holder1NormalPowFun_periodic (h₀ : LittleHolder L 3 ν) (a : ℝ) :
    Function.Periodic (holder1NormalPowFun h₀ a) L := fun z => by
  have hdh : Function.Periodic (deriv (liftCircle L h₀)) L := fun w => by
    rw [← deriv_comp_add_const (liftCircle L h₀) L w,
      show (fun t => liftCircle L h₀ (t + L)) = liftCircle L h₀ from
        funext (liftCircle_periodic h₀.val.val)]
  simp [holder1NormalPowFun, hdh z]

private def holder1NormalPowBase (hν₀ : 0 ≤ ν) (hν₁ : ν ≤ 1)
    (h₀ : LittleHolder L 3 ν) (a : ℝ) : HolderProfile L 1 ν :=
  holderProfileOfContDiff2 hν₀ hν₁
    (holder1NormalPowFun_contDiff h₀ a) (holder1NormalPowFun_periodic h₀ a)

@[simp]
private theorem liftCircle_holder1NormalPowBase (hν₀ : 0 ≤ ν) (hν₁ : ν ≤ 1)
    (h₀ : LittleHolder L 3 ν) (a : ℝ) (z : ℝ) :
    liftCircle L (holder1NormalPowBase hν₀ hν₁ h₀ a) z =
      (1 + deriv (liftCircle L h₀) z ^ 2) ^ a :=
  liftCircle_holderProfileOfContDiff2 hν₀ hν₁
    (holder1NormalPowFun_contDiff h₀ a) (holder1NormalPowFun_periodic h₀ a) z

/-- Local analytic reciprocal `h⁻¹` in `HolderProfile L 1 ν` centered at positive `h₀`. -/
def invHNear (hν₀ : 0 ≤ ν) (hν₁ : ν ≤ 1)
    (h₀ : LittleHolder L 3 ν) (hh₀ : ∀ z, 0 < h₀ z)
    (h : LittleHolder L 3 ν) : HolderProfile L 1 ν :=
  let m1 := holderProfileMul (L := L) (k := 1) hν₀ hν₁
  let inv₀ := holder1InvBase hν₀ hν₁ h₀ hh₀
  let δ := m1 inv₀ (toHolder1 L ν hν₀ hν₁ h - toHolder1 L ν hν₀ hν₁ h₀)
  m1 inv₀ (oneAddRpowHolder1 hν₀ hν₁ (-1) δ)

theorem analyticAt_invHNear (hν₀ : 0 ≤ ν) (hν₁ : ν ≤ 1)
    (h₀ : LittleHolder L 3 ν) (hh₀ : ∀ z, 0 < h₀ z) :
    AnalyticAt ℝ (invHNear hν₀ hν₁ h₀ hh₀) h₀ := by
  let m1 := holderProfileMul (L := L) (k := 1) hν₀ hν₁
  let inv₀ := holder1InvBase hν₀ hν₁ h₀ hh₀
  let Lδ : LittleHolder L 3 ν →L[ℝ] HolderProfile L 1 ν :=
    (m1 inv₀).comp (toHolder1 L ν hν₀ hν₁)
  have hδ : AnalyticAt ℝ (fun h => Lδ (h - h₀)) h₀ :=
    (Lδ.analyticAt 0).comp_of_eq (analyticAt_id.sub analyticAt_const) (sub_self h₀)
  have hpow : AnalyticAt ℝ (fun h => oneAddRpowHolder1 (L := L) hν₀ hν₁ (-1) (Lδ (h - h₀))) h₀ :=
    (oneAddRpowHolder1_analyticAt (L := L) hν₀ hν₁ (-1) (u := 0)
      (by simpa using holder1Radius_pos hν₀ hν₁)).comp_of_eq hδ (by simp)
  exact (((m1 inv₀).analyticAt _).comp hpow).congr
    (Filter.Eventually.of_forall fun h => by
      dsimp [invHNear, Lδ]
      simp only [map_sub]
      rfl)

theorem invHNear_eq_inv (hν₀ : 0 ≤ ν) (hν₁ : ν ≤ 1)
    (h₀ : LittleHolder L 3 ν) (hh₀ : ∀ z, 0 < h₀ z) :
    ∀ᶠ h in 𝓝 h₀, ∀ z : ℝ,
      liftCircle L (invHNear hν₀ hν₁ h₀ hh₀ h) z = (liftCircle L h z)⁻¹ := by
  let m1 := holderProfileMul (L := L) (k := 1) hν₀ hν₁
  let inv₀ := holder1InvBase hν₀ hν₁ h₀ hh₀
  let δ : LittleHolder L 3 ν → HolderProfile L 1 ν :=
    fun h => m1 inv₀ (toHolder1 L ν hν₀ hν₁ h - toHolder1 L ν hν₀ hν₁ h₀)
  have hδCont : Continuous δ :=
    (m1 inv₀).continuous.comp ((toHolder1 L ν hν₀ hν₁).continuous.sub continuous_const)
  have hδ0 : ‖δ h₀‖ < holder1Radius L ν hν₀ hν₁ := by
    simpa [δ] using holder1Radius_pos hν₀ hν₁
  have hBall : ∀ᶠ h in 𝓝 h₀, ‖δ h‖ < holder1Radius L ν hν₀ hν₁ :=
    hδCont.continuousAt.eventually (isOpen_lt continuous_norm continuous_const |>.mem_nhds hδ0)
  filter_upwards [hBall] with h hh z
  change liftCircle L (m1 inv₀ (oneAddRpowHolder1 hν₀ hν₁ (-1) (δ h))) z = _
  change inv₀ (z : AddCircle L) * oneAddRpowHolder1 hν₀ hν₁ (-1) (δ h) (z : AddCircle L) = _
  rw [oneAddRpowHolder1_apply hν₀ hν₁ (-1) hh (z : AddCircle L)]
  have hinv₀ : inv₀ (z : AddCircle L) = (liftCircle L h₀ z)⁻¹ :=
    liftCircle_holder1InvBase hν₀ hν₁ h₀ hh₀ z
  have hδval : δ h (z : AddCircle L) = (liftCircle L h₀ z)⁻¹ * (liftCircle L h z - liftCircle L h₀ z) := by
    change inv₀ (z : AddCircle L) * (liftCircle L h z - liftCircle L h₀ z) = _
    rw [hinv₀]
  have hh0pos : 0 < liftCircle L h₀ z := hh₀ (z : AddCircle L)
  have hAdd : 1 + δ h (z : AddCircle L) = (liftCircle L h₀ z)⁻¹ * liftCircle L h z := by
    rw [hδval]
    field_simp [hh0pos.ne']
    ring
  rw [hinv₀, hAdd, Real.rpow_neg_one, mul_inv, inv_inv]
  field_simp [hh0pos.ne']

/-- Local analytic normal factor `(1 + (h')²)^(-1/2)` in `HolderProfile L 1 ν` around `h₀`. -/
def invNormalNear (hν₀ : 0 ≤ ν) (hν₁ : ν ≤ 1)
    (h₀ : LittleHolder L 3 ν) (h : LittleHolder L 3 ν) : HolderProfile L 1 ν :=
  let m1 := holderProfileMul (L := L) (k := 1) hν₀ hν₁
  let baseSq := holder1NormalPowBase hν₀ hν₁ h₀ (-1)
  let baseHalf := holder1NormalPowBase hν₀ hν₁ h₀ (-(1 / 2 : ℝ))
  let dh := dhToHolder1 L ν hν₀ hν₁ h
  let dh₀ := dhToHolder1 L ν hν₀ hν₁ h₀
  let δ := m1 baseSq (m1 dh dh - m1 dh₀ dh₀)
  m1 baseHalf (oneAddRpowHolder1 hν₀ hν₁ (-(1 / 2 : ℝ)) δ)

theorem analyticAt_invNormalNear (hν₀ : 0 ≤ ν) (hν₁ : ν ≤ 1)
    (h₀ : LittleHolder L 3 ν) :
    AnalyticAt ℝ (invNormalNear hν₀ hν₁ h₀) h₀ := by
  let m1 := holderProfileMul (L := L) (k := 1) hν₀ hν₁
  let baseSq := holder1NormalPowBase hν₀ hν₁ h₀ (-1)
  let baseHalf := holder1NormalPowBase hν₀ hν₁ h₀ (-(1 / 2 : ℝ))
  let dh := dhToHolder1 L ν hν₀ hν₁
  have hdh : AnalyticAt ℝ dh h₀ := dh.analyticAt h₀
  have hsq : AnalyticAt ℝ (fun h => m1 (dh h) (dh h)) h₀ :=
    (m1.analyticAt_bilinear _).comp (hdh.prod hdh)
  have hδ : AnalyticAt ℝ (fun h => m1 baseSq (m1 (dh h) (dh h) - m1 (dh h₀) (dh h₀))) h₀ :=
    ((m1 baseSq).analyticAt _).comp (hsq.sub analyticAt_const)
  have hpow : AnalyticAt ℝ (fun h => oneAddRpowHolder1 (L := L) hν₀ hν₁ (-(1 / 2 : ℝ))
      (m1 baseSq (m1 (dh h) (dh h) - m1 (dh h₀) (dh h₀)))) h₀ :=
    (oneAddRpowHolder1_analyticAt (L := L) hν₀ hν₁ (-(1 / 2 : ℝ)) (u := 0)
      (by simpa using holder1Radius_pos hν₀ hν₁)).comp_of_eq hδ (by simp)
  exact ((m1 baseHalf).analyticAt _).comp hpow

theorem invNormalNear_eq (hν₀ : 0 ≤ ν) (hν₁ : ν ≤ 1)
    (h₀ : LittleHolder L 3 ν) :
    ∀ᶠ h in 𝓝 h₀, ∀ z : ℝ,
      liftCircle L (invNormalNear hν₀ hν₁ h₀ h) z =
        (Real.sqrt (1 + deriv (liftCircle L h) z ^ 2))⁻¹ := by
  let m1 := holderProfileMul (L := L) (k := 1) hν₀ hν₁
  let baseSq := holder1NormalPowBase hν₀ hν₁ h₀ (-1)
  let baseHalf := holder1NormalPowBase hν₀ hν₁ h₀ (-(1 / 2 : ℝ))
  let δ : LittleHolder L 3 ν → HolderProfile L 1 ν := fun h =>
    m1 baseSq (m1 (dhToHolder1 L ν hν₀ hν₁ h) (dhToHolder1 L ν hν₀ hν₁ h) -
      m1 (dhToHolder1 L ν hν₀ hν₁ h₀) (dhToHolder1 L ν hν₀ hν₁ h₀))
  have hδCont : Continuous δ :=
    (m1 baseSq).continuous.comp
      (((m1.continuous₂.comp ((dhToHolder1 L ν hν₀ hν₁).continuous.prodMk
        (dhToHolder1 L ν hν₀ hν₁).continuous))).sub continuous_const)
  have hδ0 : ‖δ h₀‖ < holder1Radius L ν hν₀ hν₁ := by
    simpa [δ] using holder1Radius_pos hν₀ hν₁
  have hBall : ∀ᶠ h in 𝓝 h₀, ‖δ h‖ < holder1Radius L ν hν₀ hν₁ :=
    hδCont.continuousAt.eventually (isOpen_lt continuous_norm continuous_const |>.mem_nhds hδ0)
  filter_upwards [hBall] with h hh z
  change baseHalf (z : AddCircle L) *
      oneAddRpowHolder1 hν₀ hν₁ (-(1 / 2 : ℝ)) (δ h) (z : AddCircle L) = _
  rw [oneAddRpowHolder1_apply hν₀ hν₁ (-(1 / 2 : ℝ)) hh (z : AddCircle L)]
  have hbSq : baseSq (z : AddCircle L) = (1 + deriv (liftCircle L h₀) z ^ 2) ^ (-1 : ℝ) :=
    liftCircle_holder1NormalPowBase hν₀ hν₁ h₀ (-1) z
  have hbHalf : baseHalf (z : AddCircle L) =
      (1 + deriv (liftCircle L h₀) z ^ 2) ^ (-(1 / 2 : ℝ)) :=
    liftCircle_holder1NormalPowBase hν₀ hν₁ h₀ (-(1 / 2 : ℝ)) z
  have hpos₀ : 0 < 1 + deriv (liftCircle L h₀) z ^ 2 := by positivity
  have hpos : 0 < 1 + deriv (liftCircle L h) z ^ 2 := by positivity
  have hδval : δ h (z : AddCircle L) =
      (1 + deriv (liftCircle L h₀) z ^ 2)⁻¹ *
        (deriv (liftCircle L h) z ^ 2 - deriv (liftCircle L h₀) z ^ 2) := by
    change baseSq (z : AddCircle L) *
        (liftCircle L (dhToHolder1 L ν hν₀ hν₁ h) z * liftCircle L (dhToHolder1 L ν hν₀ hν₁ h) z -
          liftCircle L (dhToHolder1 L ν hν₀ hν₁ h₀) z * liftCircle L (dhToHolder1 L ν hν₀ hν₁ h₀) z) = _
    rw [hbSq, Real.rpow_neg_one, dhToHolder1_apply, dhToHolder1_apply, sq, sq]
  have hAdd : 1 + δ h (z : AddCircle L) =
      (1 + deriv (liftCircle L h₀) z ^ 2)⁻¹ * (1 + deriv (liftCircle L h) z ^ 2) := by
    rw [hδval]
    field_simp [hpos₀.ne']
    ring
  rw [hbHalf, hAdd, Real.mul_rpow (inv_nonneg.mpr hpos₀.le) hpos.le,
    Real.inv_rpow hpos₀.le, ← mul_assoc, mul_inv_cancel₀ (Real.rpow_pos_of_pos hpos₀ _).ne',
    one_mul, Real.rpow_neg hpos.le, Real.sqrt_eq_rpow]

end PullbackSpacesAndCoeffMaps

section StokesOperatorAndLoad

variable {L : ℝ} [Fact (0 < L)] {η γ ν : ℝ}

private def mul1CLM {L : ℝ} [Fact (0 < L)] {ν : ℝ} (hν₀ : 0 ≤ ν) (hν₁ : ν ≤ 1) :
    HolderProfile L 1 ν →L[ℝ] HolderProfile L 1 ν →L[ℝ] HolderProfile L 1 ν :=
  holderProfileMul (L := L) (k := 1) hν₀ hν₁

private def to0CLM (L : ℝ) [Fact (0 < L)] (ν : ℝ) (hν₀ : 0 ≤ ν) (hν₁ : ν ≤ 1) :
    HolderProfile L 1 ν →L[ℝ] HolderProfile L 0 ν :=
  holderProfileLowerCLM (Fact.out : 0 < L) 0 hν₀ hν₁

private def compVelPair {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (B : X →L[ℝ] TubeVel L 0 ν →L[ℝ] TubeVel L 0 ν)
    (op : SolSpace L ν →L[ℝ] TubeVel L 0 ν) :
    X →L[ℝ] (SolSpace L ν →L[ℝ] TubeVel L 0 ν) :=
  ((ContinuousLinearMap.compL ℝ (SolSpace L ν) (TubeVel L 0 ν) (TubeVel L 0 ν)).flip op).comp B

private def compPresPair {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (B : X →L[ℝ] TubePres L 1 ν →L[ℝ] TubePres L 1 ν) (op : SolSpace L ν →L[ℝ] TubePres L 1 ν) :
    X →L[ℝ] (SolSpace L ν →L[ℝ] TubePres L 1 ν) :=
  ((ContinuousLinearMap.compL ℝ (SolSpace L ν) (TubePres L 1 ν) (TubePres L 1 ν)).flip op).comp B

private def compWallPair {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (B : X →L[ℝ] HolderProfile L 1 ν →L[ℝ] HolderProfile L 1 ν)
    (op : SolSpace L ν →L[ℝ] HolderProfile L 1 ν) :
    X →L[ℝ] (SolSpace L ν →L[ℝ] HolderProfile L 1 ν) :=
  ((ContinuousLinearMap.compL ℝ (SolSpace L ν) (HolderProfile L 1 ν) (HolderProfile L 1 ν)).flip op).comp B

private def prodCLMLin (E F G : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G] :
    (E →L[ℝ] F) × (E →L[ℝ] G) →L[ℝ] (E →L[ℝ] F × G) :=
  LinearMap.mkContinuous
    { toFun := fun q => q.1.prod q.2
      map_add' := fun _ _ => by ext x <;> rfl
      map_smul' := fun _ _ => by ext x <;> rfl }
    1
    (fun q => by
      rw [one_mul]
      refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg q) fun x => ?_
      change ‖(q.1 x, q.2 x)‖ ≤ ‖q‖ * ‖x‖
      rw [Prod.norm_def, Prod.norm_def]
      exact max_le
        ((q.1.le_opNorm x).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg x)))
        ((q.2.le_opNorm x).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg x))))

private theorem analyticAt_prodCLM {P E F G : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {p₀ : P}
    {f : P → E →L[ℝ] F} {g : P → E →L[ℝ] G}
    (hf : AnalyticAt ℝ f p₀) (hg : AnalyticAt ℝ g p₀) :
    AnalyticAt ℝ (fun p => (f p).prod (g p)) p₀ :=
  AnalyticAt.comp (f := fun p => (f p, g p))
    ((prodCLMLin E F G).analyticAt (f p₀, g p₀)) (hf.prod hg)

private theorem analyticAt_mul1 {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    (hν₀ : 0 ≤ ν) (hν₁ : ν ≤ 1) {p₀ : P}
    {f g : P → HolderProfile L 1 ν} (hf : AnalyticAt ℝ f p₀) (hg : AnalyticAt ℝ g p₀) :
    AnalyticAt ℝ (fun p => mul1CLM (L := L) hν₀ hν₁ (f p) (g p)) p₀ :=
  AnalyticAt.comp (f := fun p => (f p, g p))
    ((mul1CLM (L := L) hν₀ hν₁).analyticAt_bilinear _) (hf.prod hg)

omit [Fact (0 < L)] in
private theorem analyticAt_comp1 {P X : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup X] [NormedSpace ℝ X] {p₀ : P}
    {A : P → HolderProfile L 1 ν →L[ℝ] HolderProfile L 1 ν}
    {B : P → X →L[ℝ] HolderProfile L 1 ν}
    (hA : AnalyticAt ℝ A p₀) (hB : AnalyticAt ℝ B p₀) :
    AnalyticAt ℝ (fun p => (A p).comp (B p)) p₀ :=
  AnalyticAt.comp (f := fun p => (A p, B p))
    ((ContinuousLinearMap.compL ℝ X (HolderProfile L 1 ν) (HolderProfile L 1 ν)).analyticAt_bilinear _)
    (hA.prod hB)

private def projU (L ν : ℝ) : SolSpace L ν →L[ℝ] TubeVel L 2 ν :=
  ContinuousLinearMap.fst ℝ _ _

private def projP (L ν : ℝ) : SolSpace L ν →L[ℝ] TubePres L 1 ν :=
  (ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)

private def projL (L ν : ℝ) : SolSpace L ν →L[ℝ] ℝ :=
  (ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)

private def stokesMomOfCoeffs (L : ℝ) [Fact (0 < L)] (η ν : ℝ) (hν₀ : 0 ≤ ν) (hν₁ : ν ≤ 1)
    (invH dh d2h : HolderProfile L 1 ν) : SolSpace L ν →L[ℝ] TubeVel L 0 ν :=
  let m1 := mul1CLM (L := L) hν₀ hν₁
  let invH2 := m1 invH invH
  let alpha := m1 dh invH
  let alpha2 := m1 alpha alpha
  let d2hInvH := m1 d2h invH
  let to0 := to0CLM L ν hν₀ hν₁
  let mulV := axialMulVelCLM L hν₀
  (-η) • ((mulV (to0 invH2)).comp ((lapPerpOp L ν).comp (projU L ν))) +
  (-η) • ((dz2VelOp L ν).comp (projU L ν)) +
  (2 * η) • ((mulV (to0 alpha)).comp ((rDzHessOp L ν hν₀ hν₁).comp (projU L ν))) +
  (-η) • ((mulV (to0 alpha2)).comp ((rHessOp L ν hν₀ hν₁).comp (projU L ν))) +
  (-η) • ((mulV (to0 ((2 : ℝ) • alpha2 - d2hInvH))).comp
    ((rVelOp L ν hν₀ hν₁).comp (projU L ν))) +
  (mulV (to0 invH)).comp ((gradPerpOp L ν).comp (projP L ν)) +
  (dzGradAxialOp L ν).comp (projP L ν) -
  (mulV (to0 alpha)).comp ((rGradAxialOp L ν hν₀ hν₁).comp (projP L ν)) -
  (constAxialVelCLM L ν).comp (projL L ν)

private def stokesDivOfCoeffs (L : ℝ) [Fact (0 < L)] (ν : ℝ) (hν₀ : 0 ≤ ν) (hν₁ : ν ≤ 1)
    (invH dh : HolderProfile L 1 ν) : SolSpace L ν →L[ℝ] TubePres L 1 ν :=
  let alpha := mul1CLM (L := L) hν₀ hν₁ dh invH
  let mulP := axialMulPresCLM L hν₀ hν₁
  (mulP invH).comp ((divPerpOp L ν).comp (projU L ν)) +
  (dzDivOp L ν).comp (projU L ν) -
  (mulP alpha).comp ((rDivOp L ν hν₀ hν₁).comp (projU L ν))

private def stokesWallOfCoeffs (L : ℝ) [Fact (0 < L)] (η ν : ℝ) (hν₀ : 0 ≤ ν) (hν₁ : ν ≤ 1)
    (invH dh invN : HolderProfile L 1 ν) : SolSpace L ν →L[ℝ] WallProfile L ν :=
  let m1 := mul1CLM (L := L) hν₀ hν₁
  let alpha := m1 dh invH
  let dh2 := m1 dh dh
  let dh2Inv := m1 dh2 invH
  let pW : SolSpace L ν →L[ℝ] HolderProfile L 1 ν := (wallPresCLM L hν₀ hν₁).comp (projP L ν)
  let u00 : SolSpace L ν →L[ℝ] HolderProfile L 1 ν := (wallVelDerivCLM L hν₀ hν₁ 0 0).comp (projU L ν)
  let u02 : SolSpace L ν →L[ℝ] HolderProfile L 1 ν := (wallVelDerivCLM L hν₀ hν₁ 0 2).comp (projU L ν)
  let u20 : SolSpace L ν →L[ℝ] HolderProfile L 1 ν := (wallVelDerivCLM L hν₀ hν₁ 2 0).comp (projU L ν)
  let u22 : SolSpace L ν →L[ℝ] HolderProfile L 1 ν := (wallVelDerivCLM L hν₀ hν₁ 2 2).comp (projU L ν)
  let tr0Unnorm : SolSpace L ν →L[ℝ] HolderProfile L 1 ν :=
    -pW + η • ((m1 ((2 : ℝ) • invH + dh2Inv)).comp u00 - (m1 dh).comp u20 - (m1 alpha).comp u02)
  let tr2Unnorm : SolSpace L ν →L[ℝ] HolderProfile L 1 ν :=
    (m1 dh).comp pW + η • ((m1 (invH + (2 : ℝ) • dh2Inv)).comp u02 + u20 -
      (m1 alpha).comp u00 - (2 : ℝ) • ((m1 dh).comp u22))
  ((m1 invN).comp tr0Unnorm).prod ((m1 invN).comp tr2Unnorm)

private def stokesAxialOfCoeffs (L : ℝ) [Fact (0 < L)] (ν : ℝ) (hν₀ : 0 ≤ ν) (hν₁ : ν ≤ 1)
    (hSq : HolderProfile L 1 ν) : SolSpace L ν →L[ℝ] ℝ :=
  (axialIntegralBilinCLM L ν (to0CLM L ν hν₀ hν₁ hSq)).comp (projU L ν)

/-- Pullback Stokes operator built from explicit `HolderProfile L 1 ν` coefficients
`(invH, dh, d2h, invN, hSq)` representing `(h⁻¹, h', h'', (1 + h'²)^(-1/2), h²)`. -/
def stokesOpOfCoeffs (L : ℝ) [Fact (0 < L)] (η ν : ℝ) (hν₀ : 0 ≤ ν) (hν₁ : ν ≤ 1)
    (invH dh d2h invN hSq : HolderProfile L 1 ν) : SolSpace L ν →L[ℝ] DataSpace L ν :=
  (stokesMomOfCoeffs L η ν hν₀ hν₁ invH dh d2h).prod
    ((stokesDivOfCoeffs L ν hν₀ hν₁ invH dh).prod
      ((stokesWallOfCoeffs L η ν hν₀ hν₁ invH dh invN).prod
        (stokesAxialOfCoeffs L ν hν₀ hν₁ hSq)))

/-- Capillary boundary load in `DataSpace L ν` built from explicit coefficients
`(invH, dh, d2h, invN)` representing `(h⁻¹, h', h'', (1 + h'²)^(-1/2))`. -/
def capillaryLoadOfCoeffs (L : ℝ) [Fact (0 < L)] (γ ν : ℝ) (hν₀ : 0 ≤ ν) (hν₁ : ν ≤ 1)
    (invH dh d2h invN : HolderProfile L 1 ν) : DataSpace L ν :=
  let m1 := mul1CLM (L := L) hν₀ hν₁
  let invN2 := m1 invN invN
  let invN4 := m1 invN2 invN2
  let kappaNorm := m1 invH invN2 - m1 d2h invN4
  let b0 := (-γ) • kappaNorm
  let b2 := γ • m1 dh kappaNorm
  (0, 0, (b0, b2), 0)

private theorem analyticAt_velComp {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    (hν₀ : 0 ≤ ν) (hν₁ : ν ≤ 1) {p₀ : P}
    (op : SolSpace L ν →L[ℝ] TubeVel L 0 ν) {c : P → HolderProfile L 1 ν}
    (hc : AnalyticAt ℝ c p₀) :
    AnalyticAt ℝ (fun p => (axialMulVelCLM L hν₀ (to0CLM L ν hν₀ hν₁ (c p))).comp op) p₀ :=
  ((compVelPair (L := L) (ν := ν) ((axialMulVelCLM L hν₀).comp (to0CLM L ν hν₀ hν₁)) op).analyticAt
    (c p₀)).comp hc

private theorem analyticAt_stokesMomOfCoeffs {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {hν₀ : 0 ≤ ν} {hν₁ : ν ≤ 1} {p₀ : P}
    {invH dh d2h : P → HolderProfile L 1 ν}
    (hinvH : AnalyticAt ℝ invH p₀) (hdh : AnalyticAt ℝ dh p₀)
    (hd2h : AnalyticAt ℝ d2h p₀) :
    AnalyticAt ℝ (fun p => stokesMomOfCoeffs L η ν hν₀ hν₁ (invH p) (dh p) (d2h p)) p₀ := by
  have hinvH2 := analyticAt_mul1 hν₀ hν₁ hinvH hinvH
  have halpha := analyticAt_mul1 hν₀ hν₁ hdh hinvH
  have halpha2 := analyticAt_mul1 hν₀ hν₁ halpha halpha
  have hd2hInvH := analyticAt_mul1 hν₀ hν₁ hd2h hinvH
  have t1 := (analyticAt_const (v := (-η : ℝ))).smul
    (analyticAt_velComp hν₀ hν₁ ((lapPerpOp L ν).comp (projU L ν)) hinvH2)
  have t2 : AnalyticAt ℝ (fun _ : P => (-η) • ((dz2VelOp L ν).comp (projU L ν))) p₀ := analyticAt_const
  have t3 := (analyticAt_const (v := (2 * η : ℝ))).smul
    (analyticAt_velComp hν₀ hν₁ ((rDzHessOp L ν hν₀ hν₁).comp (projU L ν)) halpha)
  have t4 := (analyticAt_const (v := (-η : ℝ))).smul
    (analyticAt_velComp hν₀ hν₁ ((rHessOp L ν hν₀ hν₁).comp (projU L ν)) halpha2)
  have hc5 := ((analyticAt_const (v := (2 : ℝ))).smul halpha2).sub hd2hInvH
  have t5 := (analyticAt_const (v := (-η : ℝ))).smul
    (analyticAt_velComp hν₀ hν₁ ((rVelOp L ν hν₀ hν₁).comp (projU L ν)) hc5)
  have t6 := analyticAt_velComp hν₀ hν₁ ((gradPerpOp L ν).comp (projP L ν)) hinvH
  have t7 : AnalyticAt ℝ (fun _ : P => (dzGradAxialOp L ν).comp (projP L ν)) p₀ := analyticAt_const
  have t8 := analyticAt_velComp hν₀ hν₁ ((rGradAxialOp L ν hν₀ hν₁).comp (projP L ν)) halpha
  have t9 : AnalyticAt ℝ (fun _ : P => (constAxialVelCLM L ν).comp (projL L ν)) p₀ := analyticAt_const
  exact (((((((t1.add t2).add t3).add t4).add t5).add t6).add t7).sub t8).sub t9

private theorem analyticAt_stokesDivOfCoeffs {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {hν₀ : 0 ≤ ν} {hν₁ : ν ≤ 1} {p₀ : P}
    {invH dh : P → HolderProfile L 1 ν}
    (hinvH : AnalyticAt ℝ invH p₀) (hdh : AnalyticAt ℝ dh p₀) :
    AnalyticAt ℝ (fun p => stokesDivOfCoeffs L ν hν₀ hν₁ (invH p) (dh p)) p₀ := by
  have halpha := analyticAt_mul1 hν₀ hν₁ hdh hinvH
  have hPres : ∀ (op : SolSpace L ν →L[ℝ] TubePres L 1 ν)
      {c : P → HolderProfile L 1 ν}, AnalyticAt ℝ c p₀ →
      AnalyticAt ℝ (fun p => (axialMulPresCLM L hν₀ hν₁ (c p)).comp op) p₀ := fun op _ hc =>
    ((compPresPair (L := L) (ν := ν) (axialMulPresCLM L hν₀ hν₁) op).analyticAt _).comp hc
  exact ((hPres ((divPerpOp L ν).comp (projU L ν)) hinvH).add analyticAt_const).sub
    (hPres ((rDivOp L ν hν₀ hν₁).comp (projU L ν)) halpha)

private theorem analyticAt_stokesWallOfCoeffs {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {hν₀ : 0 ≤ ν} {hν₁ : ν ≤ 1} {p₀ : P}
    {invH dh invN : P → HolderProfile L 1 ν}
    (hinvH : AnalyticAt ℝ invH p₀) (hdh : AnalyticAt ℝ dh p₀)
    (hinvN : AnalyticAt ℝ invN p₀) :
    AnalyticAt ℝ (fun p => stokesWallOfCoeffs L η ν hν₀ hν₁ (invH p) (dh p) (invN p)) p₀ := by
  have halpha := analyticAt_mul1 hν₀ hν₁ hdh hinvH
  have hdh2 := analyticAt_mul1 hν₀ hν₁ hdh hdh
  have hdh2Inv := analyticAt_mul1 hν₀ hν₁ hdh2 hinvH
  have hWallOp : ∀ (op : SolSpace L ν →L[ℝ] HolderProfile L 1 ν)
      {c : P → HolderProfile L 1 ν}, AnalyticAt ℝ c p₀ →
      AnalyticAt ℝ (fun p => (mul1CLM (L := L) hν₀ hν₁ (c p)).comp op) p₀ := fun op _ hc =>
    ((compWallPair (L := L) (ν := ν) (mul1CLM hν₀ hν₁) op).analyticAt _).comp hc
  let pW : SolSpace L ν →L[ℝ] HolderProfile L 1 ν := (wallPresCLM L hν₀ hν₁).comp (projP L ν)
  let u00 : SolSpace L ν →L[ℝ] HolderProfile L 1 ν := (wallVelDerivCLM L hν₀ hν₁ 0 0).comp (projU L ν)
  let u02 : SolSpace L ν →L[ℝ] HolderProfile L 1 ν := (wallVelDerivCLM L hν₀ hν₁ 0 2).comp (projU L ν)
  let u20 : SolSpace L ν →L[ℝ] HolderProfile L 1 ν := (wallVelDerivCLM L hν₀ hν₁ 2 0).comp (projU L ν)
  let u22 : SolSpace L ν →L[ℝ] HolderProfile L 1 ν := (wallVelDerivCLM L hν₀ hν₁ 2 2).comp (projU L ν)
  have hc00 := ((analyticAt_const (v := (2 : ℝ))).smul hinvH).add hdh2Inv
  have hTr0U := (analyticAt_const (v := -pW)).add
    ((analyticAt_const (v := η)).smul (((hWallOp u00 hc00).sub (hWallOp u20 hdh)).sub (hWallOp u02 halpha)))
  have hc02 := hinvH.add ((analyticAt_const (v := (2 : ℝ))).smul hdh2Inv)
  have hTr2U := (hWallOp pW hdh).add
    ((analyticAt_const (v := η)).smul
      ((((hWallOp u02 hc02).add (analyticAt_const (v := u20))).sub (hWallOp u00 halpha)).sub
        ((analyticAt_const (v := (2 : ℝ))).smul (hWallOp u22 hdh))))
  have hMulN : AnalyticAt ℝ (fun p => mul1CLM (L := L) hν₀ hν₁ (invN p)) p₀ :=
    ((mul1CLM (L := L) hν₀ hν₁).analyticAt _).comp hinvN
  exact analyticAt_prodCLM (analyticAt_comp1 hMulN hTr0U) (analyticAt_comp1 hMulN hTr2U)

private theorem analyticAt_stokesAxialOfCoeffs {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {hν₀ : 0 ≤ ν} {hν₁ : ν ≤ 1} {p₀ : P}
    {hSq : P → HolderProfile L 1 ν} (hhSq : AnalyticAt ℝ hSq p₀) :
    AnalyticAt ℝ (fun p => stokesAxialOfCoeffs L ν hν₀ hν₁ (hSq p)) p₀ := by
  let axialCLM : HolderProfile L 1 ν →L[ℝ] (SolSpace L ν →L[ℝ] ℝ) :=
    ((ContinuousLinearMap.compL ℝ (SolSpace L ν) (TubeVel L 2 ν) ℝ).flip (projU L ν)).comp
      ((axialIntegralBilinCLM L ν).comp (to0CLM L ν hν₀ hν₁))
  exact (axialCLM.analyticAt _).comp hhSq

theorem analyticAt_stokesOpOfCoeffs {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {hν₀ : 0 ≤ ν} {hν₁ : ν ≤ 1} {p₀ : P}
    {invH dh d2h invN hSq : P → HolderProfile L 1 ν}
    (hinvH : AnalyticAt ℝ invH p₀) (hdh : AnalyticAt ℝ dh p₀)
    (hd2h : AnalyticAt ℝ d2h p₀) (hinvN : AnalyticAt ℝ invN p₀)
    (hhSq : AnalyticAt ℝ hSq p₀) :
    AnalyticAt ℝ (fun p =>
      stokesOpOfCoeffs L η ν hν₀ hν₁ (invH p) (dh p) (d2h p) (invN p) (hSq p)) p₀ :=
  analyticAt_prodCLM (analyticAt_stokesMomOfCoeffs hinvH hdh hd2h)
    (analyticAt_prodCLM (analyticAt_stokesDivOfCoeffs hinvH hdh)
      (analyticAt_prodCLM (analyticAt_stokesWallOfCoeffs hinvH hdh hinvN)
        (analyticAt_stokesAxialOfCoeffs hhSq)))

theorem analyticAt_capillaryLoadOfCoeffs {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {hν₀ : 0 ≤ ν} {hν₁ : ν ≤ 1} {p₀ : P}
    {invH dh d2h invN : P → HolderProfile L 1 ν}
    (hinvH : AnalyticAt ℝ invH p₀) (hdh : AnalyticAt ℝ dh p₀)
    (hd2h : AnalyticAt ℝ d2h p₀) (hinvN : AnalyticAt ℝ invN p₀) :
    AnalyticAt ℝ (fun p =>
      capillaryLoadOfCoeffs L γ ν hν₀ hν₁ (invH p) (dh p) (d2h p) (invN p)) p₀ := by
  have hinvN2 := analyticAt_mul1 hν₀ hν₁ hinvN hinvN
  have hinvN4 := analyticAt_mul1 hν₀ hν₁ hinvN2 hinvN2
  have hkappa := (analyticAt_mul1 hν₀ hν₁ hinvH hinvN2).sub (analyticAt_mul1 hν₀ hν₁ hd2h hinvN4)
  have hb0 := (analyticAt_const (v := (-γ : ℝ))).smul hkappa
  have hb2 := (analyticAt_const (v := γ)).smul (analyticAt_mul1 hν₀ hν₁ hdh hkappa)
  exact analyticAt_const.prod (analyticAt_const.prod ((hb0.prod hb2).prod analyticAt_const))

/-- Local analytic pullback Stokes operator centered at positive `h₀`. -/
def stokesOpNear (L : ℝ) [Fact (0 < L)] (η ν : ℝ) (hν₀ : 0 ≤ ν) (hν₁ : ν ≤ 1)
    (h₀ : LittleHolder L 3 ν) (hh₀ : ∀ z, 0 < h₀ z)
    (h : LittleHolder L 3 ν) : SolSpace L ν →L[ℝ] DataSpace L ν :=
  let h1 := toHolder1 L ν hν₀ hν₁ h
  stokesOpOfCoeffs L η ν hν₀ hν₁
    (invHNear hν₀ hν₁ h₀ hh₀ h)
    (dhToHolder1 L ν hν₀ hν₁ h)
    (d2hToHolder1 L ν h)
    (invNormalNear hν₀ hν₁ h₀ h)
    (mul1CLM (L := L) hν₀ hν₁ h1 h1)

/-- Local analytic capillary boundary load centered at positive `h₀`. -/
def capillaryLoadNear (L : ℝ) [Fact (0 < L)] (γ ν : ℝ) (hν₀ : 0 ≤ ν) (hν₁ : ν ≤ 1)
    (h₀ : LittleHolder L 3 ν) (hh₀ : ∀ z, 0 < h₀ z)
    (h : LittleHolder L 3 ν) : DataSpace L ν :=
  capillaryLoadOfCoeffs L γ ν hν₀ hν₁
    (invHNear hν₀ hν₁ h₀ hh₀ h)
    (dhToHolder1 L ν hν₀ hν₁ h)
    (d2hToHolder1 L ν h)
    (invNormalNear hν₀ hν₁ h₀ h)

theorem analyticAt_stokesOpNear (hν₀ : 0 ≤ ν) (hν₁ : ν ≤ 1)
    (h₀ : LittleHolder L 3 ν) (hh₀ : ∀ z, 0 < h₀ z) :
    AnalyticAt ℝ (stokesOpNear L η ν hν₀ hν₁ h₀ hh₀) h₀ :=
  analyticAt_stokesOpOfCoeffs
    (analyticAt_invHNear hν₀ hν₁ h₀ hh₀)
    ((dhToHolder1 L ν hν₀ hν₁).analyticAt h₀)
    ((d2hToHolder1 L ν).analyticAt h₀)
    (analyticAt_invNormalNear hν₀ hν₁ h₀)
    (analyticAt_mul1 hν₀ hν₁ ((toHolder1 L ν hν₀ hν₁).analyticAt h₀)
      ((toHolder1 L ν hν₀ hν₁).analyticAt h₀))

theorem analyticAt_capillaryLoadNear (hν₀ : 0 ≤ ν) (hν₁ : ν ≤ 1)
    (h₀ : LittleHolder L 3 ν) (hh₀ : ∀ z, 0 < h₀ z) :
    AnalyticAt ℝ (capillaryLoadNear L γ ν hν₀ hν₁ h₀ hh₀) h₀ :=
  analyticAt_capillaryLoadOfCoeffs
    (analyticAt_invHNear hν₀ hν₁ h₀ hh₀)
    ((dhToHolder1 L ν hν₀ hν₁).analyticAt h₀)
    ((d2hToHolder1 L ν).analyticAt h₀)
    (analyticAt_invNormalNear hν₀ hν₁ h₀)

/-- Global pullback Stokes operator at a positive profile `h : LittleHolder L 3 ν`. -/
def stokesOp (L : ℝ) [Fact (0 < L)] (η ν : ℝ) (hν₀ : 0 ≤ ν) (hν₁ : ν ≤ 1)
    (h : LittleHolder L 3 ν) (hh : ∀ z, 0 < h z) : SolSpace L ν →L[ℝ] DataSpace L ν :=
  let h1 := toHolder1 L ν hν₀ hν₁ h
  stokesOpOfCoeffs L η ν hν₀ hν₁
    (holder1InvBase hν₀ hν₁ h hh)
    (dhToHolder1 L ν hν₀ hν₁ h)
    (d2hToHolder1 L ν h)
    (holder1NormalPowBase hν₀ hν₁ h (-(1 / 2 : ℝ)))
    (mul1CLM (L := L) hν₀ hν₁ h1 h1)

/-- Global capillary boundary load at a positive profile `h : LittleHolder L 3 ν`. -/
def capillaryLoad (L : ℝ) [Fact (0 < L)] (γ ν : ℝ) (hν₀ : 0 ≤ ν) (hν₁ : ν ≤ 1)
    (h : LittleHolder L 3 ν) (hh : ∀ z, 0 < h z) : DataSpace L ν :=
  capillaryLoadOfCoeffs L γ ν hν₀ hν₁
    (holder1InvBase hν₀ hν₁ h hh)
    (dhToHolder1 L ν hν₀ hν₁ h)
    (d2hToHolder1 L ν h)
    (holder1NormalPowBase hν₀ hν₁ h (-(1 / 2 : ℝ)))

theorem stokesOpNear_eventuallyEq (hν₀ : 0 ≤ ν) (hν₁ : ν ≤ 1)
    (h₀ : LittleHolder L 3 ν) (hh₀ : ∀ z, 0 < h₀ z) :
    ∀ᶠ h in 𝓝 h₀, ∀ hh : ∀ z, 0 < h z,
      stokesOpNear L η ν hν₀ hν₁ h₀ hh₀ h = stokesOp L η ν hν₀ hν₁ h hh := by
  filter_upwards [invHNear_eq_inv hν₀ hν₁ h₀ hh₀, invNormalNear_eq hν₀ hν₁ h₀] with h hinv hnorm hh
  have hInvEq : invHNear hν₀ hν₁ h₀ hh₀ h = holder1InvBase hν₀ hν₁ h hh := by
    apply Subtype.ext; funext q
    refine Quotient.inductionOn q fun z => ?_
    change liftCircle L (invHNear hν₀ hν₁ h₀ hh₀ h) z =
      liftCircle L (holder1InvBase hν₀ hν₁ h hh) z
    rw [hinv z, liftCircle_holder1InvBase hν₀ hν₁ h hh z]
  have hNormEq : invNormalNear hν₀ hν₁ h₀ h = holder1NormalPowBase hν₀ hν₁ h (-(1 / 2 : ℝ)) := by
    apply Subtype.ext; funext q
    refine Quotient.inductionOn q fun z => ?_
    change liftCircle L (invNormalNear hν₀ hν₁ h₀ h) z =
      liftCircle L (holder1NormalPowBase hν₀ hν₁ h (-(1 / 2 : ℝ))) z
    rw [hnorm z, liftCircle_holder1NormalPowBase, Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow]
  simp only [stokesOpNear, stokesOp, hInvEq, hNormEq]

theorem capillaryLoadNear_eventuallyEq (hν₀ : 0 ≤ ν) (hν₁ : ν ≤ 1)
    (h₀ : LittleHolder L 3 ν) (hh₀ : ∀ z, 0 < h₀ z) :
    ∀ᶠ h in 𝓝 h₀, ∀ hh : ∀ z, 0 < h z,
      capillaryLoadNear L γ ν hν₀ hν₁ h₀ hh₀ h = capillaryLoad L γ ν hν₀ hν₁ h hh := by
  filter_upwards [invHNear_eq_inv hν₀ hν₁ h₀ hh₀, invNormalNear_eq hν₀ hν₁ h₀] with h hinv hnorm hh
  have hInvEq : invHNear hν₀ hν₁ h₀ hh₀ h = holder1InvBase hν₀ hν₁ h hh := by
    apply Subtype.ext; funext q
    refine Quotient.inductionOn q fun z => ?_
    change liftCircle L (invHNear hν₀ hν₁ h₀ hh₀ h) z =
      liftCircle L (holder1InvBase hν₀ hν₁ h hh) z
    rw [hinv z, liftCircle_holder1InvBase hν₀ hν₁ h hh z]
  have hNormEq : invNormalNear hν₀ hν₁ h₀ h = holder1NormalPowBase hν₀ hν₁ h (-(1 / 2 : ℝ)) := by
    apply Subtype.ext; funext q
    refine Quotient.inductionOn q fun z => ?_
    change liftCircle L (invNormalNear hν₀ hν₁ h₀ h) z =
      liftCircle L (holder1NormalPowBase hν₀ hν₁ h (-(1 / 2 : ℝ))) z
    rw [hnorm z, liftCircle_holder1NormalPowBase, Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow]
  simp only [capillaryLoadNear, capillaryLoad, hInvEq, hNormEq]

end StokesOperatorAndLoad

section PullbackStokesCalculus

variable {L : ℝ} [Fact (0 < L)] {η γ ν : ℝ}

private def e0 : Cartesian := EuclideanSpace.single (0 : Fin 3) (1 : ℝ)
private def e1 : Cartesian := EuclideanSpace.single (1 : Fin 3) (1 : ℝ)
private def e2 : Cartesian := EuclideanSpace.single (2 : Fin 3) (1 : ℝ)

omit [Fact (0 < L)] in
private theorem hasFDerivAt_tubeValueCLM_of_mem {k : ℕ} {ν : ℝ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (u : TubeJetTuple L (k + 1) ν F) {x : Cartesian} (hx : x ∈ cylinderTube) :
    HasFDerivAt (tubeValueCLM L (k + 1) ν F u).toCartesian
      (tubeFDerivCLM L k ν F u ⟨x, subset_cylinderClosure_of_mem_tube hx⟩) x := by
  let valCurry : SpatialJet Cartesian F 0 →L[ℝ] F :=
    (continuousMultilinearCurryFin0 ℝ Cartesian F).toLinearIsometry.toContinuousLinearMap
  have hD0 : HasFDerivAt (u.1 0).toCartesian
      (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin 1 => Cartesian) F
        ((u.1 1).toCartesian x)) x :=
    u.2.1 0 x hx
  have hD : HasFDerivAt (fun y => valCurry ((u.1 0).toCartesian y))
      (valCurry.comp (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin 1 => Cartesian) F
        ((u.1 1).toCartesian x))) x :=
    valCurry.hasFDerivAt.comp x hD0
  have hEq : (fun y => valCurry ((u.1 0).toCartesian y)) =
      (tubeValueCLM L (k + 1) ν F u).toCartesian := by
    funext y
    by_cases hy : y ∈ cylinderClosure
    · rw [CylinderHolder.toCartesian_apply_mem (u.1 0) hy,
        CylinderHolder.toCartesian_apply_mem _ hy, tubeValueCLM_apply]
      dsimp only [valCurry]
      exact congrArg (u.1 0 ⟨y, hy⟩) (funext fun i => i.elim0)
    · rw [CylinderHolder.toCartesian_apply_notMem (u.1 0) hy,
        CylinderHolder.toCartesian_apply_notMem _ hy]
      exact valCurry.map_zero
  rw [hEq] at hD
  refine hD.congr_fderiv ?_
  ext v
  change (u.1 1).toCartesian x (Fin.cons v 0) =
    (tubeFDerivCLM L k ν F u ⟨x, subset_cylinderClosure_of_mem_tube hx⟩) v
  have hM : (u.1 1).toCartesian x = u.1 1 ⟨x, subset_cylinderClosure_of_mem_tube hx⟩ :=
    CylinderHolder.toCartesian_apply_mem (u.1 1) (subset_cylinderClosure_of_mem_tube hx)
  rw [hM, tubeFDerivCLM_apply]
  exact congrArg (u.1 1 ⟨x, subset_cylinderClosure_of_mem_tube hx⟩) (by ext i; fin_cases i; rfl)

omit [Fact (0 < L)] in
private theorem hasFDerivAt_tubeFDerivCLM_of_mem {ν : ℝ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (u : TubeJetTuple L 2 ν F) {x : Cartesian} (hx : x ∈ cylinderTube) :
    HasFDerivAt (tubeFDerivCLM L 1 ν F u).toCartesian
      (tubeHessianCLM L ν F u ⟨x, subset_cylinderClosure_of_mem_tube hx⟩) x := by
  let fderivCurry : SpatialJet Cartesian F 1 →L[ℝ] (Cartesian →L[ℝ] F) :=
    (continuousMultilinearCurryFin1 ℝ Cartesian F).toLinearIsometry.toContinuousLinearMap
  have hD1 : HasFDerivAt (u.1 1).toCartesian
      (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin 2 => Cartesian) F
        ((u.1 2).toCartesian x)) x :=
    u.2.1 1 x hx
  have hR : HasFDerivAt (fun y => fderivCurry ((u.1 1).toCartesian y))
      (fderivCurry.comp (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin 2 => Cartesian) F
        ((u.1 2).toCartesian x))) x :=
    fderivCurry.hasFDerivAt.comp x hD1
  have hEq : (fun y => fderivCurry ((u.1 1).toCartesian y)) =
      (tubeFDerivCLM L 1 ν F u).toCartesian := by
    funext y
    by_cases hy : y ∈ cylinderClosure
    · have hL : (u.1 1).toCartesian y = u.1 1 ⟨y, hy⟩ :=
        CylinderHolder.toCartesian_apply_mem (u.1 1) hy
      have hR' : (tubeFDerivCLM L 1 ν F u).toCartesian y =
          tubeFDerivCLM L 1 ν F u ⟨y, hy⟩ :=
        CylinderHolder.toCartesian_apply_mem _ hy
      rw [hL, hR']
      ext v
      change (u.1 1 ⟨y, hy⟩) (fun _ => v) = (u.1 1 ⟨y, hy⟩) (fun _ => v)
      rfl
    · have hL : (u.1 1).toCartesian y = 0 :=
        CylinderHolder.toCartesian_apply_notMem (u.1 1) hy
      have hR' : (tubeFDerivCLM L 1 ν F u).toCartesian y = 0 :=
        CylinderHolder.toCartesian_apply_notMem _ hy
      rw [hL, hR', map_zero]
  rw [hEq] at hR
  refine hR.congr_fderiv ?_
  ext v w
  change (u.1 2).toCartesian x (Fin.cons v (fun _ => w)) =
    (tubeHessianCLM L ν F u ⟨x, subset_cylinderClosure_of_mem_tube hx⟩ v) w
  have hM : (u.1 2).toCartesian x = u.1 2 ⟨x, subset_cylinderClosure_of_mem_tube hx⟩ :=
    CylinderHolder.toCartesian_apply_mem (u.1 2) (subset_cylinderClosure_of_mem_tube hx)
  rw [hM, tubeHessianCLM_apply]
  exact congrArg (u.1 2 ⟨x, subset_cylinderClosure_of_mem_tube hx⟩)
    (by ext i; fin_cases i <;> rfl)

private def perpProjCLM : Cartesian →L[ℝ] Cartesian :=
  LinearMap.mkContinuous
    { toFun := fun v => !₂[v 0, v 1, 0]
      map_add' := fun a b => by ext i; fin_cases i <;> simp
      map_smul' := fun r a => by ext i; fin_cases i <;> simp }
    1
    (fun v => by
      rw [one_mul]
      refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
      rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three,
        Fin.sum_univ_three]
      change v 0 ^ 2 + v 1 ^ 2 + 0 ^ 2 ≤ v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2
      linarith [sq_nonneg (v 2)])

@[simp]
private theorem perpProjCLM_apply (v : Cartesian) : perpProjCLM v = !₂[v 0, v 1, 0] := rfl

omit [Fact (0 < L)] in
private theorem graphMap_symm_eq_radialMap {h : AddCircle L → ℝ}
    (hc : Continuous (liftCircle L h)) (hp : ∀ z, 0 < h z) (x : Cartesian) :
    (graphMap h hc hp).symm x = radialMap (fun z => (liftCircle L h z)⁻¹) x := by
  ext i; fin_cases i <;> simp [graphMap, graphChart, radialMap, div_eq_inv_mul]

omit [Fact (0 < L)] in
private theorem hasDerivAt_invLift {h : AddCircle L → ℝ}
    (hh : ContDiff ℝ 3 (liftCircle L h)) (hp : ∀ z, 0 < h z) (z : ℝ) :
    HasDerivAt (fun t => (liftCircle L h t)⁻¹)
      (-deriv (liftCircle L h) z / (liftCircle L h z) ^ 2) z := by
  have hd : HasDerivAt (liftCircle L h) (deriv (liftCircle L h) z) z :=
    (hh.differentiable (by norm_num) z).hasDerivAt
  have hpos : liftCircle L h z ≠ 0 := (hp (z : AddCircle L)).ne'
  exact (hd.fun_inv hpos).congr_deriv (by ring)

omit [Fact (0 < L)] in
private theorem hasFDerivAt_graphMap_symm {h : AddCircle L → ℝ}
    (hh : ContDiff ℝ 3 (liftCircle L h)) (hp : ∀ z, 0 < h z) (x : Cartesian) :
    HasFDerivAt (graphMap h hh.continuous hp).symm
      (radialDifferential ((liftCircle L h (x 2))⁻¹)
        (-deriv (liftCircle L h) (x 2) / (liftCircle L h (x 2)) ^ 2) x) x := by
  have hEq : (graphMap h hh.continuous hp).symm = radialMap (fun z => (liftCircle L h z)⁻¹) :=
    funext (graphMap_symm_eq_radialMap hh.continuous hp)
  rw [hEq]
  exact hasFDerivAt_radialMap (hasDerivAt_invLift hh hp (x 2))

omit [Fact (0 < L)] in
private theorem radialDifferential_symm_e0 {h : AddCircle L → ℝ} (x : Cartesian) :
    radialDifferential ((liftCircle L h (x 2))⁻¹)
      (-deriv (liftCircle L h) (x 2) / (liftCircle L h (x 2)) ^ 2) x e0 =
      (liftCircle L h (x 2))⁻¹ • e0 := by
  ext i; fin_cases i <;> simp [e0]

omit [Fact (0 < L)] in
private theorem radialDifferential_symm_e1 {h : AddCircle L → ℝ} (x : Cartesian) :
    radialDifferential ((liftCircle L h (x 2))⁻¹)
      (-deriv (liftCircle L h) (x 2) / (liftCircle L h (x 2)) ^ 2) x e1 =
      (liftCircle L h (x 2))⁻¹ • e1 := by
  ext i; fin_cases i <;> simp [e1]

omit [Fact (0 < L)] in
private theorem radialDifferential_symm_e2 {h : AddCircle L → ℝ}
    (hh : ContDiff ℝ 3 (liftCircle L h)) (hp : ∀ z, 0 < h z) (x : Cartesian) :
    let y := (graphMap h hh.continuous hp).symm x
    radialDifferential ((liftCircle L h (x 2))⁻¹)
      (-deriv (liftCircle L h) (x 2) / (liftCircle L h (x 2)) ^ 2) x e2 =
      e2 - (deriv (liftCircle L h) (x 2) / liftCircle L h (x 2)) • !₂[y 0, y 1, 0] := by
  intro y
  have hy0 : y 0 = (liftCircle L h (x 2))⁻¹ * x 0 := by
    dsimp [y]; rw [graphMap_symm_eq_radialMap]; rfl
  have hy1 : y 1 = (liftCircle L h (x 2))⁻¹ * x 1 := by
    dsimp [y]; rw [graphMap_symm_eq_radialMap]; rfl
  have hpos : liftCircle L h (x 2) ≠ 0 := (hp _).ne'
  ext i; fin_cases i
  · simp [e2, hy0]
    field_simp [hpos]
  · simp [e2, hy1]
    field_simp [hpos]
  · simp [e2]

omit [Fact (0 < L)] in
private theorem fderiv_pushPeriodicField_tube {k : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {h : AddCircle L → ℝ}
    (hh : ContDiff ℝ 3 (liftCircle L h)) (hp : ∀ z, 0 < h z)
    (u : TubeJetTuple L (k + 1) ν F) {x : Cartesian} (hx : x ∈ liftedTube h) :
    let y : ↥cylinderClosure :=
      ⟨(graphMap h hh.continuous hp).symm x,
        subset_cylinderClosure_of_mem_tube
          ((graphMap_mem_liftedTube_iff hh.continuous hp ((graphMap h hh.continuous hp).symm x)).mp
            (by rw [Homeomorph.apply_symm_apply]; exact hx))⟩
    HasFDerivAt (liftField L (pushPeriodicField L h hh hp u))
      ((tubeFDerivCLM L k ν F u y).comp
        (radialDifferential ((liftCircle L h (x 2))⁻¹)
          (-deriv (liftCircle L h) (x 2) / (liftCircle L h (x 2)) ^ 2) x)) x := by
  intro y
  have hyTube : (graphMap h hh.continuous hp).symm x ∈ cylinderTube :=
    (graphMap_mem_liftedTube_iff hh.continuous hp _).mp
      (by rw [Homeomorph.apply_symm_apply]; exact hx)
  have hComp : HasFDerivAt (fun z => (tubeValueCLM L (k + 1) ν F u).toCartesian
        ((graphMap h hh.continuous hp).symm z))
      ((tubeFDerivCLM L k ν F u y).comp
        (radialDifferential ((liftCircle L h (x 2))⁻¹)
          (-deriv (liftCircle L h) (x 2) / (liftCircle L h (x 2)) ^ 2) x)) x :=
    (hasFDerivAt_tubeValueCLM_of_mem u hyTube).comp x (hasFDerivAt_graphMap_symm hh hp x)
  have hc0 : Continuous h := continuous_coinduced_dom.mpr hh.continuous
  have hEq : (fun z => (tubeValueCLM L (k + 1) ν F u).toCartesian
        ((graphMap h hh.continuous hp).symm z)) =ᶠ[𝓝 x]
      liftField L (pushPeriodicField L h hh hp u) := by
    filter_upwards [(isOpen_liftedTube hc0).mem_nhds hx] with z hz
    have hzc : z ∈ liftedClosedTube h :=
      (liftedClosedTube_eq_closure hc0 hp).symm ▸ subset_closure hz
    rw [liftField_pushPeriodicField hh hp u hzc,
      CylinderHolder.toCartesian_apply_mem _ ((graphMap_symm_mem_cylinderClosure_iff hh.continuous hp z).mpr hzc)]
    exact tubeValueCLM_apply u _
  exact hComp.congr_of_eventuallyEq hEq.symm

private theorem fderivWithin_pushPeriodicField_closedTube (hν₀ : 0 ≤ ν) (hν₁ : ν ≤ 1)
    {h : AddCircle L → ℝ} (hh : ContDiff ℝ 3 (liftCircle L h)) (hp : ∀ z, 0 < h z)
    (u : TubeVel L 2 ν) {x : Cartesian} (hx : x ∈ liftedClosedTube h) :
    let y : ↥cylinderClosure :=
      ⟨(graphMap h hh.continuous hp).symm x,
        (graphMap_symm_mem_cylinderClosure_iff hh.continuous hp x).mpr hx⟩
    fderivWithin ℝ (liftField L (pushPeriodicField L h hh hp u.1)) (liftedClosedTube h) x =
      (tubeFDerivCLM L 1 ν Cartesian u.1 y).comp
        (radialDifferential ((liftCircle L h (x 2))⁻¹)
          (-deriv (liftCircle L h) (x 2) / (liftCircle L h (x 2)) ^ 2) x) := by
  classical
  intro y
  have hc0 : Continuous h := continuous_coinduced_dom.mpr hh.continuous
  obtain ⟨⟨J, hVal, M, H, hB⟩, _⟩ :=
    (hasClosedTubeHolder_pushPeriodicField (F := Cartesian) hh hp (by norm_num : (2 : ℕ) ≤ 2) hν₀ hν₁).choose_spec.2 u.1
  have hCD1 : ContDiffOn ℝ 1 (liftField L (pushPeriodicField L h hh hp u.1)) (liftedClosedTube h) :=
    contDiffOn_one_of_closedPatchJets hc0 (hh.of_le (by norm_num)) hp (by norm_num) J hVal
  have hUnique : UniqueDiffOn ℝ (liftedClosedTube h) :=
    uniqueDiffOn_liftedClosedTube hc0 hp ((hh.of_le (by norm_num)).differentiable one_ne_zero)
  have hContL : ContinuousOn
      (fderivWithin ℝ (liftField L (pushPeriodicField L h hh hp u.1)) (liftedClosedTube h))
      (liftedClosedTube h) :=
    hCD1.continuousOn_fderivWithin hUnique (by simp)
  let aInv : ℝ → ℝ := fun z => (liftCircle L h z)⁻¹
  have haInv2 : ContDiff ℝ 2 aInv := (hh.of_le (by norm_num)).inv fun z => (hp z).ne'
  have hSymmEq : (graphMap h hh.continuous hp).symm = radialMap aInv :=
    funext (graphMap_symm_eq_radialMap hh.continuous hp)
  have hSymmCD2 : ContDiff ℝ 2 (graphMap h hh.continuous hp).symm := by
    rw [hSymmEq]
    exact contDiff_radialMap haInv2
  have hSymmDerivCont : Continuous (fderiv ℝ (graphMap h hh.continuous hp).symm) :=
    hSymmCD2.continuous_fderiv (by norm_num)
  have hACont : Continuous (fun z : Cartesian =>
      radialDifferential ((liftCircle L h (z 2))⁻¹)
        (-deriv (liftCircle L h) (z 2) / (liftCircle L h (z 2)) ^ 2) z) := by
    have hEqF : (fun z : Cartesian =>
        radialDifferential ((liftCircle L h (z 2))⁻¹)
          (-deriv (liftCircle L h) (z 2) / (liftCircle L h (z 2)) ^ 2) z) =
        fderiv ℝ (graphMap h hh.continuous hp).symm :=
      funext fun z => (hasFDerivAt_graphMap_symm hh hp z).fderiv.symm
    rw [hEqF]
    exact hSymmDerivCont
  let R : Cartesian → (Cartesian →L[ℝ] Cartesian) := fun z =>
    if hz : z ∈ liftedClosedTube h then
      (tubeFDerivCLM L 1 ν Cartesian u.1
        ⟨(graphMap h hh.continuous hp).symm z,
          (graphMap_symm_mem_cylinderClosure_iff hh.continuous hp z).mpr hz⟩).comp
        (radialDifferential ((liftCircle L h (z 2))⁻¹)
          (-deriv (liftCircle L h) (z 2) / (liftCircle L h (z 2)) ^ 2) z)
    else 0
  have hRCont : ContinuousOn R (liftedClosedTube h) := by
    let F1 : ↥(liftedClosedTube h) → (Cartesian →L[ℝ] Cartesian) := fun z =>
      tubeFDerivCLM L 1 ν Cartesian u.1
        ⟨(graphMap h hh.continuous hp).symm z.1,
          (graphMap_symm_mem_cylinderClosure_iff hh.continuous hp z.1).mpr z.2⟩
    let F2 : ↥(liftedClosedTube h) → (Cartesian →L[ℝ] Cartesian) := fun z =>
      radialDifferential ((liftCircle L h (z.1 2))⁻¹)
        (-deriv (liftCircle L h) (z.1 2) / (liftCircle L h (z.1 2)) ^ 2) z.1
    have hF1 : Continuous F1 :=
      (tubeFDerivCLM L 1 ν Cartesian u.1).continuous_toFun.comp
        ((hSymmCD2.continuous.comp continuous_subtype_val).subtype_mk _)
    have hF2 : Continuous F2 := hACont.comp continuous_subtype_val
    have hComp : Continuous (fun z : ↥(liftedClosedTube h) => (F1 z).comp (F2 z)) :=
      (ContinuousLinearMap.compL ℝ Cartesian Cartesian Cartesian).isBoundedBilinearMap.continuous.comp
        (hF1.prodMk hF2)
    rw [continuousOn_iff_continuous_domRestrict]
    refine hComp.congr fun z => ?_
    change F1 z ∘SL F2 z = R z.1
    simp [R, z.2, F1, F2]
  have hSub : liftedTube h ⊆ liftedClosedTube h := by
    rw [liftedClosedTube_eq_closure hc0 hp]
    exact subset_closure
  have hEqTube : EqOn (fderivWithin ℝ (liftField L (pushPeriodicField L h hh hp u.1)) (liftedClosedTube h))
      R (liftedTube h) := by
    intro z hz
    have hzc : z ∈ liftedClosedTube h := hSub hz
    have hOpenN : liftedClosedTube h ∈ 𝓝 z :=
      Filter.mem_of_superset ((isOpen_liftedTube hc0).mem_nhds hz) hSub
    rw [fderivWithin_of_mem_nhds hOpenN, (fderiv_pushPeriodicField_tube hh hp u.1 hz).fderiv]
    simp [R, hzc]
  have hxCl : x ∈ closure (liftedTube h) := (liftedClosedTube_eq_closure hc0 hp) ▸ hx
  have : (𝓝[liftedTube h] x).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hxCl
  have h1 : Filter.Tendsto
      (fderivWithin ℝ (liftField L (pushPeriodicField L h hh hp u.1)) (liftedClosedTube h))
      (𝓝[liftedTube h] x)
      (𝓝 (fderivWithin ℝ (liftField L (pushPeriodicField L h hh hp u.1)) (liftedClosedTube h) x)) :=
    (hContL x hx).mono_left (nhdsWithin_mono x hSub)
  have h2 : Filter.Tendsto R (𝓝[liftedTube h] x) (𝓝 (R x)) :=
    (hRCont x hx).mono_left (nhdsWithin_mono x hSub)
  have hEv : fderivWithin ℝ (liftField L (pushPeriodicField L h hh hp u.1)) (liftedClosedTube h)
      =ᶠ[𝓝[liftedTube h] x] R :=
    eventually_nhdsWithin_of_forall hEqTube
  have hEqx := tendsto_nhds_unique (h1.congr' hEv) h2
  simpa [R, hx] using hEqx

private theorem contDiffOn_two_pushPeriodicField (hν₀ : 0 ≤ ν) (hν₁ : ν ≤ 1)
    {h : AddCircle L → ℝ} (hh : ContDiff ℝ 3 (liftCircle L h)) (hp : ∀ z, 0 < h z)
    (u : TubeVel L 2 ν) :
    ContDiffOn ℝ 2 (liftField L (pushPeriodicField L h hh hp u.1)) (liftedTube h) := by
  obtain ⟨⟨J, _, _, _, _⟩, _⟩ :=
    (hasClosedTubeHolder_pushPeriodicField (F := Cartesian) hh hp (by norm_num : (2 : ℕ) ≤ 2) hν₀ hν₁).choose_spec.2 u.1
  exact J.contDiffOn

private theorem contDiffOn_one_pushPeriodicField_pres (hν₀ : 0 ≤ ν) (hν₁ : ν ≤ 1)
    {h : AddCircle L → ℝ} (hh : ContDiff ℝ 3 (liftCircle L h)) (hp : ∀ z, 0 < h z)
    (p : TubePres L 1 ν) :
    ContDiffOn ℝ 1 (liftField L (pushPeriodicField L h hh hp p.1)) (liftedTube h) := by
  obtain ⟨⟨J, _, _, _, _⟩, _⟩ :=
    (hasClosedTubeHolder_pushPeriodicField (F := ℝ) hh hp (by norm_num : (1 : ℕ) ≤ 2) hν₀ hν₁).choose_spec.2 p.1
  exact J.contDiffOn

private theorem differentiableAt_pushPeriodicField_fderiv {h : AddCircle L → ℝ}
    (hν₀ : 0 ≤ ν) (hν₁ : ν ≤ 1) (hh : ContDiff ℝ 3 (liftCircle L h)) (hp : ∀ z, 0 < h z)
    (u : TubeVel L 2 ν) {x : Cartesian} (hx : x ∈ liftedTube h) (v : Cartesian) :
    DifferentiableAt ℝ (fun z => fderiv ℝ (liftField L (pushPeriodicField L h hh hp u.1)) z v) x := by
  have hc0 : Continuous h := continuous_coinduced_dom.mpr hh.continuous
  have hCD2 := contDiffOn_two_pushPeriodicField hν₀ hν₁ hh hp u
  have hOpen := isOpen_liftedTube hc0
  have hFDeriv : ContDiffOn ℝ 1 (fderivWithin ℝ (liftField L (pushPeriodicField L h hh hp u.1))
      (liftedTube h)) (liftedTube h) :=
    (contDiffOn_succ_iff_fderivWithin hOpen.uniqueDiffOn).mp hCD2 |>.2.2
  have hDiffF : DifferentiableAt ℝ (fderivWithin ℝ (liftField L (pushPeriodicField L h hh hp u.1))
      (liftedTube h)) x :=
    (hFDeriv.differentiableOn one_ne_zero x hx).differentiableAt (hOpen.mem_nhds hx)
  have hEq : fderivWithin ℝ (liftField L (pushPeriodicField L h hh hp u.1)) (liftedTube h) =ᶠ[𝓝 x]
      fderiv ℝ (liftField L (pushPeriodicField L h hh hp u.1)) := by
    filter_upwards [hOpen.mem_nhds hx] with z hz
    exact fderivWithin_of_isOpen hOpen hz
  exact ((ContinuousLinearMap.apply ℝ Cartesian v).differentiableAt.comp x
    (hDiffF.congr_of_eventuallyEq hEq.symm))

private theorem iteratedFDerivWithin_two_pushPeriodicField (hν₀ : 0 ≤ ν) (hν₁ : ν ≤ 1)
    {h : AddCircle L → ℝ} (hh : ContDiff ℝ 3 (liftCircle L h)) (hp : ∀ z, 0 < h z)
    (u : TubeVel L 2 ν) {x : Cartesian} (hx : x ∈ liftedTube h) (i : Fin 3) :
    iteratedFDerivWithin ℝ 2 (liftField L (pushPeriodicField L h hh hp u.1)) (liftedTube h) x
        ![EuclideanSpace.single i (1 : ℝ), EuclideanSpace.single i (1 : ℝ)] =
      deriv (fun t : ℝ => fderiv ℝ (liftField L (pushPeriodicField L h hh hp u.1))
        (x + t • EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single i (1 : ℝ))) 0 := by
  have hc0 : Continuous h := continuous_coinduced_dom.mpr hh.continuous
  have hOpen := isOpen_liftedTube hc0
  rw [iteratedFDerivWithin_two_apply' _ hOpen.uniqueDiffOn hx]
  have hEq : fderivWithin ℝ (liftField L (pushPeriodicField L h hh hp u.1)) (liftedTube h) =ᶠ[𝓝 x]
      fderiv ℝ (liftField L (pushPeriodicField L h hh hp u.1)) := by
    filter_upwards [hOpen.mem_nhds hx] with z hz
    exact fderivWithin_of_isOpen hOpen hz
  rw [fderivWithin_of_isOpen hOpen hx, hEq.fderiv_eq]
  have hDiff := differentiableAt_pushPeriodicField_fderiv hν₀ hν₁ hh hp u hx (EuclideanSpace.single i 1)
  have hAt : HasFDerivAt (fun z => fderiv ℝ (liftField L (pushPeriodicField L h hh hp u.1)) z
      (EuclideanSpace.single i 1))
      (fderiv ℝ (fun z => fderiv ℝ (liftField L (pushPeriodicField L h hh hp u.1)) z
        (EuclideanSpace.single i 1)) x) x := hDiff.hasFDerivAt
  have hAt0 : HasFDerivAt (fun z => fderiv ℝ (liftField L (pushPeriodicField L h hh hp u.1)) z
      (EuclideanSpace.single i 1))
      (fderiv ℝ (fun z => fderiv ℝ (liftField L (pushPeriodicField L h hh hp u.1)) z
        (EuclideanSpace.single i 1)) x) (x + (0 : ℝ) • EuclideanSpace.single i (1 : ℝ)) := by
    simpa using hAt
  have hLine : HasDerivAt (fun t : ℝ => x + t • EuclideanSpace.single i (1 : ℝ))
      (EuclideanSpace.single i (1 : ℝ)) (0 : ℝ) := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single i (1 : ℝ))).const_add x
  have hDeriv := (hAt0.comp_hasDerivAt (0 : ℝ) hLine).deriv
  have hFDerivComm : fderiv ℝ (fderiv ℝ (liftField L (pushPeriodicField L h hh hp u.1))) x
        (EuclideanSpace.single i 1) (EuclideanSpace.single i 1) =
      fderiv ℝ (fun z => fderiv ℝ (liftField L (pushPeriodicField L h hh hp u.1)) z
        (EuclideanSpace.single i 1)) x (EuclideanSpace.single i 1) := by
    have hDiff2 : DifferentiableAt ℝ (fderiv ℝ (liftField L (pushPeriodicField L h hh hp u.1))) x := by
      have hCD2 := contDiffOn_two_pushPeriodicField hν₀ hν₁ hh hp u
      have hFD : DifferentiableAt ℝ (fderivWithin ℝ (liftField L (pushPeriodicField L h hh hp u.1))
          (liftedTube h)) x :=
        ((contDiffOn_succ_iff_fderivWithin hOpen.uniqueDiffOn).mp hCD2 |>.2.2.differentiableOn
          one_ne_zero x hx).differentiableAt (hOpen.mem_nhds hx)
      exact hFD.congr_of_eventuallyEq hEq.symm
    have hC := (ContinuousLinearMap.apply ℝ Cartesian (EuclideanSpace.single i 1)).hasFDerivAt.comp x
      hDiff2.hasFDerivAt
    exact (congrArg (fun L => L (EuclideanSpace.single i 1)) hC.fderiv).symm
  rw [hFDerivComm]
  exact hDeriv.symm

omit [Fact (0 < L)] in
private theorem deriv_pushPeriodicField_line_e0
    {h : AddCircle L → ℝ} (hh : ContDiff ℝ 3 (liftCircle L h)) (hp : ∀ z, 0 < h z)
    (u : TubeVel L 2 ν) {x : Cartesian} (hx : x ∈ liftedTube h) :
    let y : ↥cylinderClosure :=
      ⟨(graphMap h hh.continuous hp).symm x,
        subset_cylinderClosure_of_mem_tube ((graphMap_mem_liftedTube_iff hh.continuous hp _).mp
          (by rw [Homeomorph.apply_symm_apply]; exact hx))⟩
    deriv (fun t : ℝ => fderiv ℝ (liftField L (pushPeriodicField L h hh hp u.1))
        (x + t • e0) e0) 0 =
      (liftCircle L h (y.1 2))⁻¹ ^ 2 •
        tubeHessianCLM L ν Cartesian u.1 y e0 e0 := by
  intro y
  have hc0 : Continuous h := continuous_coinduced_dom.mpr hh.continuous
  have hyTube : y.1 ∈ cylinderTube :=
    (graphMap_mem_liftedTube_iff hh.continuous hp _).mp
      (by dsimp [y]; rw [Homeomorph.apply_symm_apply]; exact hx)
  have hLine := by
    have hL0 : HasDerivAt (fun t : ℝ => x + t • e0) e0 (0 : ℝ) := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e0).const_add x
    have hF0 : HasFDerivAt (graphMap h hh.continuous hp).symm
        (radialDifferential ((liftCircle L h (x 2))⁻¹)
          (-deriv (liftCircle L h) (x 2) / (liftCircle L h (x 2)) ^ 2) x)
        (x + (0 : ℝ) • e0) := by
      simpa using hasFDerivAt_graphMap_symm hh hp x
    have hAt := hF0.comp_hasDerivAt (0 : ℝ) hL0
    rw [radialDifferential_symm_e0] at hAt
    have hy2 : y.1 2 = x 2 := by rw [show y.1 = (graphMap h hh.continuous hp).symm x from rfl,
      graphMap_symm_eq_radialMap]; rfl
    exact hy2 ▸ hAt
  have hGLine := by
    have hBase : (graphMap h hh.continuous hp).symm (x + (0 : ℝ) • e0) = y.1 := by simp [y]
    have hFD : HasFDerivAt (fun z => (tubeFDerivCLM L 1 ν Cartesian u.1).toCartesian z e0)
        ((ContinuousLinearMap.apply ℝ Cartesian e0).comp (tubeHessianCLM L ν Cartesian u.1 y))
        ((graphMap h hh.continuous hp).symm (x + (0 : ℝ) • e0)) := by
      rw [hBase]
      exact (ContinuousLinearMap.apply ℝ Cartesian e0).hasFDerivAt.comp y.1
        (hasFDerivAt_tubeFDerivCLM_of_mem u.1 hyTube)
    exact hFD.comp_hasDerivAt (0 : ℝ) hLine
  have hNear : (fun t : ℝ => fderiv ℝ (liftField L (pushPeriodicField L h hh hp u.1))
      (x + t • e0) e0) =ᶠ[𝓝 (0 : ℝ)]
      (fun t : ℝ => (liftCircle L h (y.1 2))⁻¹ •
        ((tubeFDerivCLM L 1 ν Cartesian u.1).toCartesian
          ((graphMap h hh.continuous hp).symm (x + t • e0)) e0)) := by
    have hContL : Continuous (fun t : ℝ => x + t • e0) :=
      continuous_const.add (continuous_id.smul continuous_const)
    filter_upwards [hContL.continuousAt.eventually
      ((isOpen_liftedTube hc0).mem_nhds (by simpa using hx))] with t ht
    have htTube : (graphMap h hh.continuous hp).symm (x + t • e0) ∈ cylinderTube :=
      (graphMap_mem_liftedTube_iff hh.continuous hp _).mp
        (by rw [Homeomorph.apply_symm_apply]; exact ht)
    have hfd := (fderiv_pushPeriodicField_tube hh hp u.1 ht).fderiv
    rw [hfd, ContinuousLinearMap.comp_apply, radialDifferential_symm_e0, map_smul]
    have h2 : (x + t • e0) 2 = y.1 2 := by
      have hy2 : y.1 2 = x 2 := by rw [show y.1 = (graphMap h hh.continuous hp).symm x from rfl,
        graphMap_symm_eq_radialMap]; rfl
      simp [e0, hy2]
    rw [h2, CylinderHolder.toCartesian_apply_mem _ (subset_cylinderClosure_of_mem_tube htTube)]
  have hScaledDeriv : deriv (fun t : ℝ => (liftCircle L h (y.1 2))⁻¹ •
      ((tubeFDerivCLM L 1 ν Cartesian u.1).toCartesian
        ((graphMap h hh.continuous hp).symm (x + t • e0)) e0)) 0 =
      (liftCircle L h (y.1 2))⁻¹ •
        (((ContinuousLinearMap.apply ℝ Cartesian e0).comp (tubeHessianCLM L ν Cartesian u.1 y))
          ((liftCircle L h (y.1 2))⁻¹ • e0)) :=
    (hGLine.fun_const_smul (liftCircle L h (y.1 2))⁻¹).deriv
  rw [hNear.deriv_eq, hScaledDeriv]
  change (liftCircle L h (y.1 2))⁻¹ •
      ((ContinuousLinearMap.apply ℝ Cartesian e0)
        (tubeHessianCLM L ν Cartesian u.1 y ((liftCircle L h (y.1 2))⁻¹ • e0))) =
    (liftCircle L h (y.1 2))⁻¹ ^ 2 • tubeHessianCLM L ν Cartesian u.1 y e0 e0
  rw [ContinuousLinearMap.apply_apply, map_smul, smul_apply, smul_smul, ← sq]

omit [Fact (0 < L)] in
private theorem deriv_pushPeriodicField_line_e1
    {h : AddCircle L → ℝ} (hh : ContDiff ℝ 3 (liftCircle L h)) (hp : ∀ z, 0 < h z)
    (u : TubeVel L 2 ν) {x : Cartesian} (hx : x ∈ liftedTube h) :
    let y : ↥cylinderClosure :=
      ⟨(graphMap h hh.continuous hp).symm x,
        subset_cylinderClosure_of_mem_tube ((graphMap_mem_liftedTube_iff hh.continuous hp _).mp
          (by rw [Homeomorph.apply_symm_apply]; exact hx))⟩
    deriv (fun t : ℝ => fderiv ℝ (liftField L (pushPeriodicField L h hh hp u.1))
        (x + t • e1) e1) 0 =
      (liftCircle L h (y.1 2))⁻¹ ^ 2 •
        tubeHessianCLM L ν Cartesian u.1 y e1 e1 := by
  intro y
  have hc0 : Continuous h := continuous_coinduced_dom.mpr hh.continuous
  have hyTube : y.1 ∈ cylinderTube :=
    (graphMap_mem_liftedTube_iff hh.continuous hp _).mp
      (by dsimp [y]; rw [Homeomorph.apply_symm_apply]; exact hx)
  have hLine := by
    have hL0 : HasDerivAt (fun t : ℝ => x + t • e1) e1 (0 : ℝ) := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e1).const_add x
    have hF0 : HasFDerivAt (graphMap h hh.continuous hp).symm
        (radialDifferential ((liftCircle L h (x 2))⁻¹)
          (-deriv (liftCircle L h) (x 2) / (liftCircle L h (x 2)) ^ 2) x)
        (x + (0 : ℝ) • e1) := by
      simpa using hasFDerivAt_graphMap_symm hh hp x
    have hAt := hF0.comp_hasDerivAt (0 : ℝ) hL0
    rw [radialDifferential_symm_e1] at hAt
    have hy2 : y.1 2 = x 2 := by rw [show y.1 = (graphMap h hh.continuous hp).symm x from rfl,
      graphMap_symm_eq_radialMap]; rfl
    exact hy2 ▸ hAt
  have hGLine := by
    have hBase : (graphMap h hh.continuous hp).symm (x + (0 : ℝ) • e1) = y.1 := by simp [y]
    have hFD : HasFDerivAt (fun z => (tubeFDerivCLM L 1 ν Cartesian u.1).toCartesian z e1)
        ((ContinuousLinearMap.apply ℝ Cartesian e1).comp (tubeHessianCLM L ν Cartesian u.1 y))
        ((graphMap h hh.continuous hp).symm (x + (0 : ℝ) • e1)) := by
      rw [hBase]
      exact (ContinuousLinearMap.apply ℝ Cartesian e1).hasFDerivAt.comp y.1
        (hasFDerivAt_tubeFDerivCLM_of_mem u.1 hyTube)
    exact hFD.comp_hasDerivAt (0 : ℝ) hLine
  have hNear : (fun t : ℝ => fderiv ℝ (liftField L (pushPeriodicField L h hh hp u.1))
      (x + t • e1) e1) =ᶠ[𝓝 (0 : ℝ)]
      (fun t : ℝ => (liftCircle L h (y.1 2))⁻¹ •
        ((tubeFDerivCLM L 1 ν Cartesian u.1).toCartesian
          ((graphMap h hh.continuous hp).symm (x + t • e1)) e1)) := by
    have hContL : Continuous (fun t : ℝ => x + t • e1) :=
      continuous_const.add (continuous_id.smul continuous_const)
    filter_upwards [hContL.continuousAt.eventually
      ((isOpen_liftedTube hc0).mem_nhds (by simpa using hx))] with t ht
    have htTube : (graphMap h hh.continuous hp).symm (x + t • e1) ∈ cylinderTube :=
      (graphMap_mem_liftedTube_iff hh.continuous hp _).mp
        (by rw [Homeomorph.apply_symm_apply]; exact ht)
    have hfd := (fderiv_pushPeriodicField_tube hh hp u.1 ht).fderiv
    rw [hfd, ContinuousLinearMap.comp_apply, radialDifferential_symm_e1, map_smul]
    have h2 : (x + t • e1) 2 = y.1 2 := by
      have hy2 : y.1 2 = x 2 := by rw [show y.1 = (graphMap h hh.continuous hp).symm x from rfl,
        graphMap_symm_eq_radialMap]; rfl
      simp [e1, hy2]
    rw [h2, CylinderHolder.toCartesian_apply_mem _ (subset_cylinderClosure_of_mem_tube htTube)]
  have hScaledDeriv : deriv (fun t : ℝ => (liftCircle L h (y.1 2))⁻¹ •
      ((tubeFDerivCLM L 1 ν Cartesian u.1).toCartesian
        ((graphMap h hh.continuous hp).symm (x + t • e1)) e1)) 0 =
      (liftCircle L h (y.1 2))⁻¹ •
        (((ContinuousLinearMap.apply ℝ Cartesian e1).comp (tubeHessianCLM L ν Cartesian u.1 y))
          ((liftCircle L h (y.1 2))⁻¹ • e1)) :=
    (hGLine.fun_const_smul (liftCircle L h (y.1 2))⁻¹).deriv
  rw [hNear.deriv_eq, hScaledDeriv]
  change (liftCircle L h (y.1 2))⁻¹ •
      ((ContinuousLinearMap.apply ℝ Cartesian e1)
        (tubeHessianCLM L ν Cartesian u.1 y ((liftCircle L h (y.1 2))⁻¹ • e1))) =
    (liftCircle L h (y.1 2))⁻¹ ^ 2 • tubeHessianCLM L ν Cartesian u.1 y e1 e1
  rw [ContinuousLinearMap.apply_apply, map_smul, smul_apply, smul_smul, ← sq]

omit [Fact (0 < L)] in
private theorem hasDerivAt_clm_apply {A : ℝ → (Cartesian →L[ℝ] Cartesian)}
    {A' : Cartesian →L[ℝ] Cartesian} {g : ℝ → Cartesian} {v' : Cartesian} {t : ℝ}
    (hA : HasDerivAt A A' t) (hg : HasDerivAt g v' t) :
    HasDerivAt (fun s => A s (g s)) (A t v' + A' (g t)) t := by
  let evalB : (Cartesian →L[ℝ] Cartesian) →L[ℝ] Cartesian →L[ℝ] Cartesian :=
    ContinuousLinearMap.id ℝ (Cartesian →L[ℝ] Cartesian)
  have hF : HasFDerivAt (fun p : (Cartesian →L[ℝ] Cartesian) × Cartesian => evalB p.1 p.2)
      (evalB.isBoundedBilinearMap.deriv (A t, g t)) (A t, g t) :=
    evalB.isBoundedBilinearMap.hasFDerivAt (A t, g t)
  have hC := hF.comp_hasDerivAt t (hA.prodMk hg)
  have hDer : evalB.isBoundedBilinearMap.deriv (A t, g t) (A', v') = A t v' + A' (g t) := by
    rw [IsBoundedBilinearMap.deriv_apply]; rfl
  exact hDer ▸ hC

omit [Fact (0 < L)] in
private theorem deriv_pushPeriodicField_line_e2
    {h : AddCircle L → ℝ} (hh : ContDiff ℝ 3 (liftCircle L h)) (hp : ∀ z, 0 < h z)
    (u : TubeVel L 2 ν) {x : Cartesian} (hx : x ∈ liftedTube h) :
    let y : ↥cylinderClosure :=
      ⟨(graphMap h hh.continuous hp).symm x,
        subset_cylinderClosure_of_mem_tube ((graphMap_mem_liftedTube_iff hh.continuous hp _).mp
          (by rw [Homeomorph.apply_symm_apply]; exact hx))⟩
    let α : ℝ := deriv (liftCircle L h) (y.1 2) / liftCircle L h (y.1 2)
    let β : ℝ := deriv (deriv (liftCircle L h)) (y.1 2) / liftCircle L h (y.1 2)
    let yperp : Cartesian := !₂[y.1 0, y.1 1, 0]
    deriv (fun t : ℝ => fderiv ℝ (liftField L (pushPeriodicField L h hh hp u.1))
        (x + t • e2) e2) 0 =
      tubeHessianCLM L ν Cartesian u.1 y e2 e2 -
      (2 * α) • tubeHessianCLM L ν Cartesian u.1 y e2 yperp +
      (α ^ 2) • tubeHessianCLM L ν Cartesian u.1 y yperp yperp +
      (2 * α ^ 2 - β) • tubeFDerivCLM L 1 ν Cartesian u.1 y yperp := by
  intro y α β yperp
  have hc0 : Continuous h := continuous_coinduced_dom.mpr hh.continuous
  have hyTube : y.1 ∈ cylinderTube :=
    (graphMap_mem_liftedTube_iff hh.continuous hp _).mp
      (by dsimp [y]; rw [Homeomorph.apply_symm_apply]; exact hx)
  have hy2 : y.1 2 = x 2 := by
    rw [show y.1 = (graphMap h hh.continuous hp).symm x from rfl, graphMap_symm_eq_radialMap]; rfl
  have hBase : (graphMap h hh.continuous hp).symm (x + (0 : ℝ) • e2) = y.1 := by simp [y]
  have hLine := by
    have hL0 : HasDerivAt (fun t : ℝ => x + t • e2) e2 (0 : ℝ) := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e2).const_add x
    have hF0 : HasFDerivAt (graphMap h hh.continuous hp).symm
        (radialDifferential ((liftCircle L h (x 2))⁻¹)
          (-deriv (liftCircle L h) (x 2) / (liftCircle L h (x 2)) ^ 2) x)
        (x + (0 : ℝ) • e2) := by
      simpa using hasFDerivAt_graphMap_symm hh hp x
    have hAt := hF0.comp_hasDerivAt (0 : ℝ) hL0
    rw [radialDifferential_symm_e2 hh hp x] at hAt
    have hE2 : e2 - (deriv (liftCircle L h) (x 2) / liftCircle L h (x 2)) •
        !₂[((graphMap h hh.continuous hp).symm x) 0,
          ((graphMap h hh.continuous hp).symm x) 1, 0] = e2 - α • yperp := by
      simp [α, yperp, hy2]; rfl
    exact hE2 ▸ hAt
  have hPerpLine := by
    have hP := perpProjCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hLine
    have hPe2 : perpProjCLM (e2 - α • yperp) = (-α) • yperp := by
      ext i; fin_cases i <;> simp [e2, yperp]
    exact hPe2 ▸ hP
  have hGLine := by
    have hFD : HasFDerivAt (fun z => (tubeFDerivCLM L 1 ν Cartesian u.1).toCartesian z e2)
        ((ContinuousLinearMap.apply ℝ Cartesian e2).comp (tubeHessianCLM L ν Cartesian u.1 y))
        ((graphMap h hh.continuous hp).symm (x + (0 : ℝ) • e2)) := by
      rw [hBase]
      exact (ContinuousLinearMap.apply ℝ Cartesian e2).hasFDerivAt.comp y.1
        (hasFDerivAt_tubeFDerivCLM_of_mem u.1 hyTube)
    exact hFD.comp_hasDerivAt (0 : ℝ) hLine
  have hG2 := by
    have hFD : HasFDerivAt (tubeFDerivCLM L 1 ν Cartesian u.1).toCartesian
        (tubeHessianCLM L ν Cartesian u.1 y)
        ((graphMap h hh.continuous hp).symm (x + (0 : ℝ) • e2)) := by
      rw [hBase]
      exact hasFDerivAt_tubeFDerivCLM_of_mem u.1 hyTube
    exact hFD.comp_hasDerivAt (0 : ℝ) hLine
  have hGPerpLine := hasDerivAt_clm_apply hG2 hPerpLine
  have hAlphaLine : HasDerivAt
      (fun t : ℝ => deriv (liftCircle L h) ((x + t • e2) 2) / liftCircle L h ((x + t • e2) 2))
      (β - α ^ 2) 0 := by
    have hLift : HasDerivAt (fun t : ℝ => liftCircle L h (x 2 + t))
        (deriv (liftCircle L h) (x 2)) 0 := by
      simpa using ((hh.differentiable (by norm_num) (x 2 + 0)).hasDerivAt.comp_const_add (x 2) (0 : ℝ))
    have hDeriv : HasDerivAt (fun t : ℝ => deriv (liftCircle L h) (x 2 + t))
        (deriv (deriv (liftCircle L h)) (x 2)) 0 := by
      have hcd : ContDiff ℝ 2 (deriv (liftCircle L h)) := by
        have h3 : ContDiff ℝ ((2 + 1 : ℕ) : ℕ∞ω) (liftCircle L h) := hh
        exact h3.deriv'
      simpa using ((hcd.differentiable (by norm_num) (x 2 + 0)).hasDerivAt.comp_const_add (x 2) (0 : ℝ))
    have hQuot := hDeriv.div hLift (by rw [add_zero]; exact (hp (x 2 : AddCircle L)).ne')
    have hEqA : (fun t : ℝ => deriv (liftCircle L h) ((x + t • e2) 2) /
        liftCircle L h ((x + t • e2) 2)) =
        fun t : ℝ => deriv (liftCircle L h) (x 2 + t) / liftCircle L h (x 2 + t) := by
      funext t; simp [e2]
    rw [hEqA]
    refine hQuot.congr_deriv ?_
    have hpos : liftCircle L h (x 2) ≠ 0 := (hp _).ne'
    simp only [add_zero, α, β, hy2]
    field_simp [hpos]
  have hProd := hGLine.fun_sub (hAlphaLine.fun_smul hGPerpLine)
  have hNear : (fun t : ℝ => fderiv ℝ (liftField L (pushPeriodicField L h hh hp u.1))
      (x + t • e2) e2) =ᶠ[𝓝 (0 : ℝ)]
      (fun t : ℝ =>
        (tubeFDerivCLM L 1 ν Cartesian u.1).toCartesian
          ((graphMap h hh.continuous hp).symm (x + t • e2)) e2 -
        (deriv (liftCircle L h) ((x + t • e2) 2) / liftCircle L h ((x + t • e2) 2)) •
          (tubeFDerivCLM L 1 ν Cartesian u.1).toCartesian
            ((graphMap h hh.continuous hp).symm (x + t • e2))
            (perpProjCLM ((graphMap h hh.continuous hp).symm (x + t • e2)))) := by
    have hContL : Continuous (fun t : ℝ => x + t • e2) :=
      continuous_const.add (continuous_id.smul continuous_const)
    filter_upwards [hContL.continuousAt.eventually
      ((isOpen_liftedTube hc0).mem_nhds (by simpa using hx))] with t ht
    have htTube : (graphMap h hh.continuous hp).symm (x + t • e2) ∈ cylinderTube :=
      (graphMap_mem_liftedTube_iff hh.continuous hp _).mp
        (by rw [Homeomorph.apply_symm_apply]; exact ht)
    have hfd := (fderiv_pushPeriodicField_tube hh hp u.1 ht).fderiv
    rw [hfd, ContinuousLinearMap.comp_apply, radialDifferential_symm_e2 hh hp,
      map_sub, map_smul, CylinderHolder.toCartesian_apply_mem _ (subset_cylinderClosure_of_mem_tube htTube)]
    rfl
  have hProdDeriv : deriv (fun t : ℝ =>
      (tubeFDerivCLM L 1 ν Cartesian u.1).toCartesian
        ((graphMap h hh.continuous hp).symm (x + t • e2)) e2 -
      (deriv (liftCircle L h) ((x + t • e2) 2) / liftCircle L h ((x + t • e2) 2)) •
        (tubeFDerivCLM L 1 ν Cartesian u.1).toCartesian
          ((graphMap h hh.continuous hp).symm (x + t • e2))
          (perpProjCLM ((graphMap h hh.continuous hp).symm (x + t • e2)))) 0 =
      ((ContinuousLinearMap.apply ℝ Cartesian e2).comp (tubeHessianCLM L ν Cartesian u.1 y))
        (e2 - α • yperp) -
      ((deriv (liftCircle L h) ((x + (0 : ℝ) • e2) 2) /
          liftCircle L h ((x + (0 : ℝ) • e2) 2)) •
        ((tubeFDerivCLM L 1 ν Cartesian u.1).toCartesian
            ((graphMap h hh.continuous hp).symm (x + (0 : ℝ) • e2)) ((-α) • yperp) +
          tubeHessianCLM L ν Cartesian u.1 y (e2 - α • yperp)
            (perpProjCLM ((graphMap h hh.continuous hp).symm (x + (0 : ℝ) • e2)))) +
        (β - α ^ 2) •
          ((tubeFDerivCLM L 1 ν Cartesian u.1).toCartesian
              ((graphMap h hh.continuous hp).symm (x + (0 : ℝ) • e2))
              (perpProjCLM ((graphMap h hh.continuous hp).symm (x + (0 : ℝ) • e2))))) :=
    hProd.deriv
  rw [hNear.deriv_eq, hProdDeriv]
  have hSym : tubeHessianCLM L ν Cartesian u.1 y yperp e2 =
      tubeHessianCLM L ν Cartesian u.1 y e2 yperp :=
    second_derivative_symmetric_of_eventually_of_real
      (f := (tubeValueCLM L 2 ν Cartesian u.1).toCartesian)
      (f' := (tubeFDerivCLM L 1 ν Cartesian u.1).toCartesian)
      (f'' := tubeHessianCLM L ν Cartesian u.1 y)
      (by
        filter_upwards [isOpen_cylinderTube.mem_nhds hyTube] with z hz
        rw [CylinderHolder.toCartesian_apply_mem _ (subset_cylinderClosure_of_mem_tube hz)]
        exact hasFDerivAt_tubeValueCLM_of_mem u.1 hz)
      (hasFDerivAt_tubeFDerivCLM_of_mem u.1 hyTube)
      yperp e2
  have hZero2 : (x + (0 : ℝ) • e2) 2 = y.1 2 := by
    rw [zero_smul, add_zero, hy2]
  rw [hZero2, hBase, CylinderHolder.toCartesian_apply_mem _ y.2, perpProjCLM_apply]
  change ((ContinuousLinearMap.apply ℝ Cartesian e2).comp (tubeHessianCLM L ν Cartesian u.1 y))
        (e2 - α • yperp) -
      (α • (tubeFDerivCLM L 1 ν Cartesian u.1 y ((-α) • yperp) +
          tubeHessianCLM L ν Cartesian u.1 y (e2 - α • yperp) yperp) +
        (β - α ^ 2) • tubeFDerivCLM L 1 ν Cartesian u.1 y yperp) =
      tubeHessianCLM L ν Cartesian u.1 y e2 e2 -
      (2 * α) • tubeHessianCLM L ν Cartesian u.1 y e2 yperp +
      (α ^ 2) • tubeHessianCLM L ν Cartesian u.1 y yperp yperp +
      (2 * α ^ 2 - β) • tubeFDerivCLM L 1 ν Cartesian u.1 y yperp
  set H := tubeHessianCLM L ν Cartesian u.1 y
  set G := tubeFDerivCLM L 1 ν Cartesian u.1 y
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply, map_sub, map_smul,
    sub_apply, smul_apply, hSym]
  module

end PullbackStokesCalculus

section PullbackStokesEquiv

variable {L : ℝ} [Fact (0 < L)] {η γ ν : ℝ}

omit [Fact (0 < L)] in
@[simp]
private theorem tubeVal_vel0_add' {u₁ u₂ : TubeVel L 0 ν} (x : ↥cylinderClosure) :
    tubeVal (u₁ + u₂).1 x = tubeVal u₁.1 x + tubeVal u₂.1 x := rfl

omit [Fact (0 < L)] in
@[simp]
private theorem tubeVal_vel0_sub' {u₁ u₂ : TubeVel L 0 ν} (x : ↥cylinderClosure) :
    tubeVal (u₁ - u₂).1 x = tubeVal u₁.1 x - tubeVal u₂.1 x := rfl

omit [Fact (0 < L)] in
@[simp]
private theorem tubeVal_vel0_smul' (r : ℝ) (u : TubeVel L 0 ν) (x : ↥cylinderClosure) :
    tubeVal (r • u).1 x = r • tubeVal u.1 x := rfl

omit [Fact (0 < L)] in
@[simp]
private theorem tubeVal_pres1_add' {p₁ p₂ : TubePres L 1 ν} (x : ↥cylinderClosure) :
    tubeVal (p₁ + p₂).1 x = tubeVal p₁.1 x + tubeVal p₂.1 x := rfl

omit [Fact (0 < L)] in
@[simp]
private theorem tubeVal_pres1_sub' {p₁ p₂ : TubePres L 1 ν} (x : ↥cylinderClosure) :
    tubeVal (p₁ - p₂).1 x = tubeVal p₁.1 x - tubeVal p₂.1 x := rfl

omit [Fact (0 < L)] in
@[simp]
private theorem tubeVal_pres1_smul' (r : ℝ) (p : TubePres L 1 ν) (x : ↥cylinderClosure) :
    tubeVal (r • p).1 x = r • tubeVal p.1 x := rfl

omit [Fact (0 < L)] in
@[simp]
private theorem liftCircle_holder1_add (a b : HolderProfile L 1 ν) (z : ℝ) :
    liftCircle L (a + b) z = liftCircle L a z + liftCircle L b z := rfl

omit [Fact (0 < L)] in
@[simp]
private theorem liftCircle_holder1_sub (a b : HolderProfile L 1 ν) (z : ℝ) :
    liftCircle L (a - b) z = liftCircle L a z - liftCircle L b z := rfl

omit [Fact (0 < L)] in
@[simp]
private theorem liftCircle_holder1_neg (a : HolderProfile L 1 ν) (z : ℝ) :
    liftCircle L (-a) z = -liftCircle L a z := rfl

omit [Fact (0 < L)] in
@[simp]
private theorem liftCircle_holder1_smul (r : ℝ) (a : HolderProfile L 1 ν) (z : ℝ) :
    liftCircle L (r • a) z = r * liftCircle L a z := rfl

@[simp]
private theorem liftCircle_mul1CLM (hν₀ : 0 ≤ ν) (hν₁ : ν ≤ 1)
    (a b : HolderProfile L 1 ν) (z : ℝ) :
    liftCircle L (mul1CLM (L := L) hν₀ hν₁ a b) z = liftCircle L a z * liftCircle L b z := rfl

@[simp]
private theorem liftCircle_to0CLM (hν₀ : 0 ≤ ν) (hν₁ : ν ≤ 1)
    (a : HolderProfile L 1 ν) (z : ℝ) :
    liftCircle L (to0CLM L ν hν₀ hν₁ a) z = liftCircle L a z := rfl

omit [Fact (0 < L)] in
private theorem cylinderHolder_eq_zero_of_eqOn_tube {ν : ℝ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] (f : CylinderHolder ν F)
    (hf : ∀ x (hx : x ∈ cylinderTube), f ⟨x, subset_cylinderClosure_of_mem_tube hx⟩ = 0) :
    f = 0 := by
  ext z
  by_contra hne
  have hOpenPre : IsOpen (f ⁻¹' ({(0 : F)}ᶜ)) :=
    isOpen_compl_singleton.preimage f.continuous_toFun
  rw [isOpen_induced_iff] at hOpenPre
  obtain ⟨U, hUopen, hUeq⟩ := hOpenPre
  have hzU : z.1 ∈ U := by
    have hzMem : z ∈ Subtype.val ⁻¹' U := hUeq.symm ▸ hne
    exact hzMem
  have hzCl : z.1 ∈ closure cylinderTube := z.2
  obtain ⟨w, hwU, hwT⟩ := mem_closure_iff.mp hzCl U hUopen hzU
  have hwMem : (⟨w, subset_cylinderClosure_of_mem_tube hwT⟩ : ↥cylinderClosure) ∈
      f ⁻¹' ({(0 : F)}ᶜ) :=
    hUeq ▸ hwU
  exact hwMem (hf w hwT)

omit [Fact (0 < L)] in
private theorem tubeVel_eq_zero_of_val_eq_zero {u : TubeVel L 2 ν}
    (hu : ∀ y : ↥cylinderClosure, tubeVal u.1 y = 0) : u = 0 := by
  have h0 : u.1.1 0 = 0 := by
    apply CylinderHolder.ext; intro y
    apply ContinuousMultilinearMap.ext; intro w
    have hw : u.1.1 0 y w = tubeVal u.1 y :=
      congrArg (u.1.1 0 y) (funext fun i => i.elim0)
    rw [hw, hu y]
    rfl
  have hCart0 : (tubeValueCLM L 2 ν Cartesian u.1).toCartesian = 0 := by
    funext z
    by_cases hz : z ∈ cylinderClosure
    · rw [CylinderHolder.toCartesian_apply_mem _ hz, tubeValueCLM_apply, hu ⟨z, hz⟩]
      rfl
    · rw [CylinderHolder.toCartesian_apply_notMem _ hz]
      rfl
  have h1Tube : ∀ x (hx : x ∈ cylinderTube),
      tubeFDerivCLM L 1 ν Cartesian u.1 ⟨x, subset_cylinderClosure_of_mem_tube hx⟩ = 0 := by
    intro x hx
    have hD := hasFDerivAt_tubeValueCLM_of_mem u.1 hx
    rw [hCart0] at hD
    exact hD.unique (hasFDerivAt_const (0 : Cartesian) x)
  have h1CLM : tubeFDerivCLM L 1 ν Cartesian u.1 = 0 :=
    cylinderHolder_eq_zero_of_eqOn_tube _ h1Tube
  have h1 : u.1.1 1 = 0 := by
    apply CylinderHolder.ext; intro y
    apply ContinuousMultilinearMap.ext; intro v
    have hv : u.1.1 1 y v = tubeFDerivCLM L 1 ν Cartesian u.1 y (v ⟨0, by decide⟩) := by
      rw [tubeFDerivCLM_apply]
      refine congrArg (u.1.1 1 y) (funext fun ⟨i, hi⟩ => ?_)
      cases i with
      | zero => rfl
      | succ i => exact absurd hi (by dsimp; omega)
    rw [hv, h1CLM]
    rfl
  have hCart1 : (tubeFDerivCLM L 1 ν Cartesian u.1).toCartesian = 0 := by
    rw [h1CLM]
    funext z
    by_cases hz : z ∈ cylinderClosure
    · rw [CylinderHolder.toCartesian_apply_mem _ hz]; rfl
    · rw [CylinderHolder.toCartesian_apply_notMem _ hz]; rfl
  have h2Tube : ∀ x (hx : x ∈ cylinderTube),
      tubeHessianCLM L ν Cartesian u.1 ⟨x, subset_cylinderClosure_of_mem_tube hx⟩ = 0 := by
    intro x hx
    have hD := hasFDerivAt_tubeFDerivCLM_of_mem u.1 hx
    rw [hCart1] at hD
    exact hD.unique (hasFDerivAt_const (0 : Cartesian →L[ℝ] Cartesian) x)
  have h2CLM : tubeHessianCLM L ν Cartesian u.1 = 0 :=
    cylinderHolder_eq_zero_of_eqOn_tube _ h2Tube
  have h2 : u.1.1 2 = 0 := by
    apply CylinderHolder.ext; intro y
    apply ContinuousMultilinearMap.ext; intro v
    have hv : u.1.1 2 y v =
        tubeHessianCLM L ν Cartesian u.1 y (v ⟨0, by decide⟩) (v ⟨1, by decide⟩) := by
      rw [tubeHessianCLM_apply]
      refine congrArg (u.1.1 2 y) (funext fun ⟨i, hi⟩ => ?_)
      cases i with
      | zero => rfl
      | succ i =>
        cases i with
        | zero => rfl
        | succ i => exact absurd hi (by dsimp; omega)
    rw [hv, h2CLM]
    rfl
  apply Subtype.ext
  apply Subtype.ext
  funext j
  fin_cases j
  · exact h0
  · exact h1
  · exact h2

omit [Fact (0 < L)] in
private theorem tubePres_eq_zero_of_val_eq_zero {p : TubePres L 1 ν}
    (hp : ∀ y : ↥cylinderClosure, tubeVal p.1 y = 0) : p = 0 := by
  have h0 : p.1.1 0 = 0 := by
    apply CylinderHolder.ext; intro y
    apply ContinuousMultilinearMap.ext; intro w
    have hw : p.1.1 0 y w = tubeVal p.1 y :=
      congrArg (p.1.1 0 y) (funext fun i => i.elim0)
    rw [hw, hp y]
    rfl
  have hCart0 : (tubeValueCLM L 1 ν ℝ p.1).toCartesian = 0 := by
    funext z
    by_cases hz : z ∈ cylinderClosure
    · rw [CylinderHolder.toCartesian_apply_mem _ hz, tubeValueCLM_apply, hp ⟨z, hz⟩]
      rfl
    · rw [CylinderHolder.toCartesian_apply_notMem _ hz]
      rfl
  have h1Tube : ∀ x (hx : x ∈ cylinderTube),
      tubeFDerivCLM L 0 ν ℝ p.1 ⟨x, subset_cylinderClosure_of_mem_tube hx⟩ = 0 := by
    intro x hx
    have hD := hasFDerivAt_tubeValueCLM_of_mem p.1 hx
    rw [hCart0] at hD
    exact hD.unique (hasFDerivAt_const (0 : ℝ) x)
  have h1CLM : tubeFDerivCLM L 0 ν ℝ p.1 = 0 :=
    cylinderHolder_eq_zero_of_eqOn_tube _ h1Tube
  have h1 : p.1.1 1 = 0 := by
    apply CylinderHolder.ext; intro y
    apply ContinuousMultilinearMap.ext; intro v
    have hv : p.1.1 1 y v = tubeFDerivCLM L 0 ν ℝ p.1 y (v ⟨0, by decide⟩) := by
      rw [tubeFDerivCLM_apply]
      refine congrArg (p.1.1 1 y) (funext fun ⟨i, hi⟩ => ?_)
      cases i with
      | zero => rfl
      | succ i => exact absurd hi (by dsimp; omega)
    rw [hv, h1CLM]
    rfl
  apply Subtype.ext
  apply Subtype.ext
  funext j
  fin_cases j
  · exact h0
  · exact h1

omit [Fact (0 < L)] in
private theorem toDual_symm_eq (A : Cartesian →L[ℝ] ℝ) :
    (InnerProductSpace.toDual ℝ Cartesian).symm A = !₂[A e0, A e1, A e2] := by
  ext i; fin_cases i <;> dsimp only
  · change ((InnerProductSpace.toDual ℝ Cartesian).symm A) 0 = A e0
    have hi : ⟪(InnerProductSpace.toDual ℝ Cartesian).symm A, e0⟫_ℝ =
        ((InnerProductSpace.toDual ℝ Cartesian).symm A) 0 := by
      rw [PiLp.inner_apply]; simp [e0, RCLike.inner_apply]
    rw [← hi]; exact InnerProductSpace.toDual_symm_apply
  · change ((InnerProductSpace.toDual ℝ Cartesian).symm A) 1 = A e1
    have hi : ⟪(InnerProductSpace.toDual ℝ Cartesian).symm A, e1⟫_ℝ =
        ((InnerProductSpace.toDual ℝ Cartesian).symm A) 1 := by
      rw [PiLp.inner_apply]; simp [e1, RCLike.inner_apply]
    rw [← hi]; exact InnerProductSpace.toDual_symm_apply
  · change ((InnerProductSpace.toDual ℝ Cartesian).symm A) 2 = A e2
    have hi : ⟪(InnerProductSpace.toDual ℝ Cartesian).symm A, e2⟫_ℝ =
        ((InnerProductSpace.toDual ℝ Cartesian).symm A) 2 := by
      rw [PiLp.inner_apply]; simp [e2, RCLike.inner_apply]
    rw [← hi]; exact InnerProductSpace.toDual_symm_apply

private theorem laplacian_pushPeriodicField_tube (hν₀ : 0 ≤ ν) (hν₁ : ν ≤ 1)
    {h : AddCircle L → ℝ} (hh : ContDiff ℝ 3 (liftCircle L h)) (hp : ∀ z, 0 < h z)
    (u : TubeVel L 2 ν) {x : Cartesian} (hx : x ∈ liftedTube h) :
    let y : ↥cylinderClosure :=
      ⟨(graphMap h hh.continuous hp).symm x,
        subset_cylinderClosure_of_mem_tube ((graphMap_mem_liftedTube_iff hh.continuous hp _).mp
          (by rw [Homeomorph.apply_symm_apply]; exact hx))⟩
    let invH : ℝ := (liftCircle L h (y.1 2))⁻¹
    let α : ℝ := deriv (liftCircle L h) (y.1 2) / liftCircle L h (y.1 2)
    let β : ℝ := deriv (deriv (liftCircle L h)) (y.1 2) / liftCircle L h (y.1 2)
    InnerProductSpace.laplacianWithin (liftField L (pushPeriodicField L h hh hp u.1))
        (liftedTube h) x =
      invH ^ 2 • tubeVal (lapPerpOp L ν u).1 y +
      tubeVal (dz2VelOp L ν u).1 y -
      (2 * α) • tubeVal (rDzHessOp L ν hν₀ hν₁ u).1 y +
      α ^ 2 • tubeVal (rHessOp L ν hν₀ hν₁ u).1 y +
      (2 * α ^ 2 - β) • tubeVal (rVelOp L ν hν₀ hν₁ u).1 y := by
  intro y invH α β
  have hc0 : Continuous h := continuous_coinduced_dom.mpr hh.continuous
  have hOpen := isOpen_liftedTube hc0
  rw [InnerProductSpace.laplacianWithin_eq_iteratedFDerivWithin_orthonormalBasis _
    hOpen.uniqueDiffOn hx (EuclideanSpace.basisFun (Fin 3) ℝ), Fin.sum_univ_three]
  set H := tubeHessianCLM L ν Cartesian u.1 y
  set G := tubeFDerivCLM L 1 ν Cartesian u.1 y
  have ht0 : iteratedFDerivWithin ℝ 2 (liftField L (pushPeriodicField L h hh hp u.1))
      (liftedTube h) x ![(EuclideanSpace.basisFun (Fin 3) ℝ) 0,
        (EuclideanSpace.basisFun (Fin 3) ℝ) 0] = invH ^ 2 • H e0 e0 := by
    have hb0 : ![(EuclideanSpace.basisFun (Fin 3) ℝ) 0, (EuclideanSpace.basisFun (Fin 3) ℝ) 0] =
        ![EuclideanSpace.single 0 (1 : ℝ), EuclideanSpace.single 0 (1 : ℝ)] := by
      ext k; fin_cases k <;> simp [EuclideanSpace.basisFun_apply]
    rw [hb0, iteratedFDerivWithin_two_pushPeriodicField hν₀ hν₁ hh hp u hx 0]
    exact deriv_pushPeriodicField_line_e0 hh hp u hx
  have ht1 : iteratedFDerivWithin ℝ 2 (liftField L (pushPeriodicField L h hh hp u.1))
      (liftedTube h) x ![(EuclideanSpace.basisFun (Fin 3) ℝ) 1,
        (EuclideanSpace.basisFun (Fin 3) ℝ) 1] = invH ^ 2 • H e1 e1 := by
    have hb1 : ![(EuclideanSpace.basisFun (Fin 3) ℝ) 1, (EuclideanSpace.basisFun (Fin 3) ℝ) 1] =
        ![EuclideanSpace.single 1 (1 : ℝ), EuclideanSpace.single 1 (1 : ℝ)] := by
      ext k; fin_cases k <;> simp [EuclideanSpace.basisFun_apply]
    rw [hb1, iteratedFDerivWithin_two_pushPeriodicField hν₀ hν₁ hh hp u hx 1]
    exact deriv_pushPeriodicField_line_e1 hh hp u hx
  have ht2 : iteratedFDerivWithin ℝ 2 (liftField L (pushPeriodicField L h hh hp u.1))
      (liftedTube h) x ![(EuclideanSpace.basisFun (Fin 3) ℝ) 2,
        (EuclideanSpace.basisFun (Fin 3) ℝ) 2] =
      H e2 e2 - (2 * α) • H e2 !₂[y.1 0, y.1 1, 0] +
        α ^ 2 • H !₂[y.1 0, y.1 1, 0] !₂[y.1 0, y.1 1, 0] +
        (2 * α ^ 2 - β) • G !₂[y.1 0, y.1 1, 0] := by
    have hb2 : ![(EuclideanSpace.basisFun (Fin 3) ℝ) 2, (EuclideanSpace.basisFun (Fin 3) ℝ) 2] =
        ![EuclideanSpace.single 2 (1 : ℝ), EuclideanSpace.single 2 (1 : ℝ)] := by
      ext k; fin_cases k <;> simp [EuclideanSpace.basisFun_apply]
    rw [hb2, iteratedFDerivWithin_two_pushPeriodicField hν₀ hν₁ hh hp u hx 2]
    exact deriv_pushPeriodicField_line_e2 hh hp u hx
  have hl0 : tubeVal (lapPerpOp L ν u).1 y = H e0 e0 + H e1 e1 := lapPerpOp_val u y
  have hl1 : tubeVal (dz2VelOp L ν u).1 y = H e2 e2 := dz2VelOp_val u y
  have hl2 : tubeVal (rDzHessOp L ν hν₀ hν₁ u).1 y = H e2 !₂[y.1 0, y.1 1, 0] :=
    rDzHessOp_val hν₀ hν₁ u y
  have hl3 : tubeVal (rHessOp L ν hν₀ hν₁ u).1 y = H !₂[y.1 0, y.1 1, 0] !₂[y.1 0, y.1 1, 0] :=
    rHessOp_val hν₀ hν₁ u y
  have hl4 : tubeVal (rVelOp L ν hν₀ hν₁ u).1 y = G !₂[y.1 0, y.1 1, 0] :=
    rVelOp_val hν₀ hν₁ u y
  rw [ht0, ht1, ht2, hl0, hl1, hl2, hl3, hl4, smul_add]
  abel

omit [Fact (0 < L)] in
private theorem gradient_pushPeriodicField_tube (hν₀ : 0 ≤ ν) (hν₁ : ν ≤ 1)
    {h : AddCircle L → ℝ} (hh : ContDiff ℝ 3 (liftCircle L h)) (hp : ∀ z, 0 < h z)
    (p : TubePres L 1 ν) {x : Cartesian} (hx : x ∈ liftedTube h) :
    let y : ↥cylinderClosure :=
      ⟨(graphMap h hh.continuous hp).symm x,
        subset_cylinderClosure_of_mem_tube ((graphMap_mem_liftedTube_iff hh.continuous hp _).mp
          (by rw [Homeomorph.apply_symm_apply]; exact hx))⟩
    let invH : ℝ := (liftCircle L h (y.1 2))⁻¹
    let α : ℝ := deriv (liftCircle L h) (y.1 2) / liftCircle L h (y.1 2)
    gradientWithin (liftField L (pushPeriodicField L h hh hp p.1)) (liftedTube h) x =
      invH • tubeVal (gradPerpOp L ν p).1 y +
      tubeVal (dzGradAxialOp L ν p).1 y -
      α • tubeVal (rGradAxialOp L ν hν₀ hν₁ p).1 y := by
  intro y invH α
  have hc0 : Continuous h := continuous_coinduced_dom.mpr hh.continuous
  have hOpen := isOpen_liftedTube hc0
  unfold gradientWithin
  rw [fderivWithin_of_isOpen hOpen hx, (fderiv_pushPeriodicField_tube hh hp p.1 hx).fderiv,
    toDual_symm_eq, gradPerpOp_val, dzGradAxialOp_val, rGradAxialOp_val]
  have hy2 : y.1 2 = x 2 := by
    rw [show y.1 = (graphMap h hh.continuous hp).symm x from rfl, graphMap_symm_eq_radialMap]; rfl
  set D := tubeFDerivCLM L 0 ν ℝ p.1 y
  have he0 : ((D.comp (radialDifferential ((liftCircle L h (x 2))⁻¹)
      (-deriv (liftCircle L h) (x 2) / (liftCircle L h (x 2)) ^ 2) x)) e0) = invH * D e0 := by
    rw [ContinuousLinearMap.comp_apply, radialDifferential_symm_e0, map_smul, smul_eq_mul, ← hy2]
  have he1 : ((D.comp (radialDifferential ((liftCircle L h (x 2))⁻¹)
      (-deriv (liftCircle L h) (x 2) / (liftCircle L h (x 2)) ^ 2) x)) e1) = invH * D e1 := by
    rw [ContinuousLinearMap.comp_apply, radialDifferential_symm_e1, map_smul, smul_eq_mul, ← hy2]
  have he2 : ((D.comp (radialDifferential ((liftCircle L h (x 2))⁻¹)
      (-deriv (liftCircle L h) (x 2) / (liftCircle L h (x 2)) ^ 2) x)) e2) =
      D e2 - α * D !₂[y.1 0, y.1 1, 0] := by
    rw [ContinuousLinearMap.comp_apply, radialDifferential_symm_e2 hh hp, map_sub, map_smul,
      smul_eq_mul, ← hy2]
  rw [he0, he1, he2]
  ext i; fin_cases i <;> simp [e0, e1, e2]

omit [Fact (0 < L)] in
private theorem divergence_pushPeriodicField_tube (hν₀ : 0 ≤ ν) (hν₁ : ν ≤ 1)
    {h : AddCircle L → ℝ} (hh : ContDiff ℝ 3 (liftCircle L h)) (hp : ∀ z, 0 < h z)
    (u : TubeVel L 2 ν) {x : Cartesian} (hx : x ∈ liftedTube h) :
    let y : ↥cylinderClosure :=
      ⟨(graphMap h hh.continuous hp).symm x,
        subset_cylinderClosure_of_mem_tube ((graphMap_mem_liftedTube_iff hh.continuous hp _).mp
          (by rw [Homeomorph.apply_symm_apply]; exact hx))⟩
    let invH : ℝ := (liftCircle L h (y.1 2))⁻¹
    let α : ℝ := deriv (liftCircle L h) (y.1 2) / liftCircle L h (y.1 2)
    divergenceOf (fderivWithin ℝ (liftField L (pushPeriodicField L h hh hp u.1)) (liftedTube h) x) =
      invH * tubeVal (divPerpOp L ν u).1 y +
      tubeVal (dzDivOp L ν u).1 y -
      α * tubeVal (rDivOp L ν hν₀ hν₁ u).1 y := by
  intro y invH α
  have hc0 : Continuous h := continuous_coinduced_dom.mpr hh.continuous
  have hOpen := isOpen_liftedTube hc0
  rw [fderivWithin_of_isOpen hOpen hx, (fderiv_pushPeriodicField_tube hh hp u.1 hx).fderiv]
  unfold divergenceOf
  rw [Fin.sum_univ_three]
  have hy2 : y.1 2 = x 2 := by
    rw [show y.1 = (graphMap h hh.continuous hp).symm x from rfl, graphMap_symm_eq_radialMap]; rfl
  set D := tubeFDerivCLM L 1 ν Cartesian u.1 y
  have he0 : (D.comp (radialDifferential ((liftCircle L h (x 2))⁻¹)
      (-deriv (liftCircle L h) (x 2) / (liftCircle L h (x 2)) ^ 2) x)) e0 = invH • D e0 := by
    rw [ContinuousLinearMap.comp_apply, radialDifferential_symm_e0, map_smul, ← hy2]
  have he1 : (D.comp (radialDifferential ((liftCircle L h (x 2))⁻¹)
      (-deriv (liftCircle L h) (x 2) / (liftCircle L h (x 2)) ^ 2) x)) e1 = invH • D e1 := by
    rw [ContinuousLinearMap.comp_apply, radialDifferential_symm_e1, map_smul, ← hy2]
  have he2 : (D.comp (radialDifferential ((liftCircle L h (x 2))⁻¹)
      (-deriv (liftCircle L h) (x 2) / (liftCircle L h (x 2)) ^ 2) x)) e2 =
      D e2 - α • D !₂[y.1 0, y.1 1, 0] := by
    rw [ContinuousLinearMap.comp_apply, radialDifferential_symm_e2 hh hp, map_sub, map_smul, ← hy2]
  change ((D.comp _) e0) 0 + ((D.comp _) e1) 1 + ((D.comp _) e2) 2 = _
  rw [he0, he1, he2, divPerpOp_val, dzDivOp_val, rDivOp_val]
  have hlin : !₂[y.1 0, y.1 1, 0] = y.1 0 • e0 + y.1 1 • e1 := by
    ext i; fin_cases i <;> simp [e0, e1]
  rw [hlin, map_add, map_smul, map_smul]
  simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, e0, e1, e2,
    Fin.isValue]
  ring

omit [Fact (0 < L)] in
private theorem rotCLM_adjoint (θ : ℝ) :
    ContinuousLinearMap.adjoint (rotCLM θ) = rotCLM (-θ) := by
  apply ContinuousLinearMap.ext
  intro v
  apply ext_inner_right ℝ
  intro w
  rw [ContinuousLinearMap.adjoint_inner_left]
  change ⟪v, rotCLM θ w⟫_ℝ = ⟪rotCLM (-θ) v, w⟫_ℝ
  simp only [PiLp.inner_apply, Fin.sum_univ_three, rotCLM_apply, rotateCartesian,
    Real.cos_neg, Real.sin_neg, RCLike.inner_apply, conj_trivial,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

omit [Fact (0 < L)] in
private theorem stress_rotCLM_conj (θ η p : ℝ) (A₀ : Cartesian →L[ℝ] Cartesian)
    (n₀ : Cartesian) :
    stress η p ((rotCLM θ).comp (A₀.comp (rotCLM (-θ)))) (rotCLM θ n₀) =
      rotCLM θ (stress η p A₀ n₀) := by
  have hAdj : ContinuousLinearMap.adjoint ((rotCLM θ).comp (A₀.comp (rotCLM (-θ)))) =
      (rotCLM θ).comp (ContinuousLinearMap.adjoint A₀ |>.comp (rotCLM (-θ))) := by
    rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp,
      rotCLM_adjoint θ, rotCLM_adjoint (-θ), neg_neg, ContinuousLinearMap.comp_assoc]
  have hNeg : rotCLM (-θ) (rotCLM θ n₀) = n₀ := by
    change rotateCartesian (-θ) (rotateCartesian θ n₀) = n₀
    ext i; fin_cases i <;> simp [rotateCartesian, Real.cos_neg, Real.sin_neg]
    · linear_combination n₀ 0 * Real.sin_sq_add_cos_sq θ
    · linear_combination n₀ 1 * Real.sin_sq_add_cos_sq θ
  simp only [stress, strain, add_apply, smul_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.comp_apply, hAdj, hNeg, map_add, map_smul]

omit [Fact (0 < L)] in
private theorem radialDifferential_rotCLM (a b θ : ℝ) (x₀ v : Cartesian) :
    radialDifferential a b (rotCLM θ x₀) (rotCLM θ v) =
      rotCLM θ (radialDifferential a b x₀ v) := by
  ext i; fin_cases i <;>
    simp [rotCLM_apply, rotateCartesian] <;> ring

omit [Fact (0 < L)] in
private theorem tubeVel_fderiv_refl_wall (u : TubeVel L 2 ν) (z : ℝ) :
    let y₀ : ↥cylinderClosure := ⟨cylWallPt 1 z, cylWallPt_mem_cylinderClosure zero_le_one le_rfl⟩
    let G := tubeFDerivCLM L 1 ν Cartesian u.1 y₀
    (G e0) 1 = 0 ∧ (G e2) 1 = 0 ∧ (G e1) 0 = 0 ∧ (G e1) 2 = 0 := by
  intro y₀ G
  have hyRefl : reflCLM y₀.1 = y₀.1 := by
    ext i; fin_cases i <;> simp [y₀, cylWallPt, reflCLM_apply]
  have h0 : (G e0) 1 = 0 := by
    have hr := (congrArg (fun z : ↥cylinderClosure =>
        tubeFDerivCLM L 1 ν Cartesian u.1 z (reflCLM e0)) (Subtype.ext hyRefl)).symm.trans
      (tubeVel_fderiv_reflect u y₀ e0)
    have hRe0 : reflCLM e0 = e0 := by ext i; fin_cases i <;> simp [e0, reflCLM_apply]
    rw [hRe0] at hr
    have h1 := congrArg (fun v : Cartesian => v 1) hr
    change (G e0) 1 = -(G e0) 1 at h1
    linarith
  have h2 : (G e2) 1 = 0 := by
    have hr := (congrArg (fun z : ↥cylinderClosure =>
        tubeFDerivCLM L 1 ν Cartesian u.1 z (reflCLM e2)) (Subtype.ext hyRefl)).symm.trans
      (tubeVel_fderiv_reflect u y₀ e2)
    have hRe2 : reflCLM e2 = e2 := by ext i; fin_cases i <;> simp [e2, reflCLM_apply]
    rw [hRe2] at hr
    have h1 := congrArg (fun v : Cartesian => v 1) hr
    change (G e2) 1 = -(G e2) 1 at h1
    linarith
  have h10 : (G e1) 0 = 0 := by
    have hr := (congrArg (fun z : ↥cylinderClosure =>
        tubeFDerivCLM L 1 ν Cartesian u.1 z (reflCLM e1)) (Subtype.ext hyRefl)).symm.trans
      (tubeVel_fderiv_reflect u y₀ e1)
    have hRe1 : reflCLM e1 = -e1 := by ext i; fin_cases i <;> simp [e1, reflCLM_apply]
    rw [hRe1, map_neg] at hr
    have h0' := congrArg (fun v : Cartesian => v 0) hr
    change -(G e1) 0 = (G e1) 0 at h0'
    linarith
  have h12 : (G e1) 2 = 0 := by
    have hr := (congrArg (fun z : ↥cylinderClosure =>
        tubeFDerivCLM L 1 ν Cartesian u.1 z (reflCLM e1)) (Subtype.ext hyRefl)).symm.trans
      (tubeVel_fderiv_reflect u y₀ e1)
    have hRe1 : reflCLM e1 = -e1 := by ext i; fin_cases i <;> simp [e1, reflCLM_apply]
    rw [hRe1, map_neg] at hr
    have h2' := congrArg (fun v : Cartesian => v 2) hr
    change -(G e1) 2 = (G e1) 2 at h2'
    linarith
  exact ⟨h0, h2, h10, h12⟩

omit [Fact (0 < L)] in
private theorem cylWallPt_lift_eq_graphMap {h : AddCircle L → ℝ}
    (hc : Continuous (liftCircle L h)) (hp : ∀ z, 0 < h z) (z : ℝ) :
    cylWallPt (liftCircle L h z) z = graphMap h hc hp (cylWallPt 1 z) := by
  ext i; fin_cases i <;> simp [cylWallPt, graphMap, graphChart, radialMap]

omit [Fact (0 < L)] in
private theorem mem_liftedClosedTube_of_wall {h : AddCircle L → ℝ}
    (hc : Continuous (liftCircle L h)) (hp : ∀ z, 0 < h z) (z : ℝ) :
    cylWallPt (liftCircle L h z) z ∈ liftedClosedTube h := by
  rw [cylWallPt_lift_eq_graphMap hc hp z, graphMap_mem_liftedClosedTube_iff hc hp]
  exact cylWallPt_mem_cylinderClosure zero_le_one le_rfl

private theorem stress_pushPeriodicField_cylWallPt (hν₀ : 0 ≤ ν) (hν₁ : ν ≤ 1)
    {h : LittleHolder L 3 ν} (hp : ∀ z, 0 < h z)
    (s : SolSpace L ν) (z : ℝ) :
    let hP : HolderProfile L 3 ν := h.val
    let hh : ContDiff ℝ 3 (liftCircle L hP) := hP.property.1
    let x₀ : Cartesian := cylWallPt (liftCircle L h z) z
    let n₀ : Cartesian := outwardNormal h (periodicProjection L x₀).1 (x₀ 2)
    let w := stokesWallOfCoeffs L η ν hν₀ hν₁
      (holder1InvBase hν₀ hν₁ h hp) (dhToHolder1 L ν hν₀ hν₁ h)
      (holder1NormalPowBase hν₀ hν₁ h (-(1 / 2 : ℝ))) s
    stress η (liftField L (pushPeriodicField L hP hh hp s.2.1.1) x₀)
        (fderivWithin ℝ (liftField L (pushPeriodicField L hP hh hp s.1.1))
          (liftedClosedTube hP) x₀) n₀ =
      !₂[liftCircle L w.1 z, 0, liftCircle L w.2 z] := by
  intro hP hh x₀ n₀ w
  have hx₀ : x₀ ∈ liftedClosedTube hP := mem_liftedClosedTube_of_wall hh.continuous hp z
  let y₀ : ↥cylinderClosure := ⟨cylWallPt 1 z, cylWallPt_mem_cylinderClosure zero_le_one le_rfl⟩
  have hy₀Eq : (graphMap hP hh.continuous hp).symm x₀ = y₀.1 := by
    apply (graphMap hP hh.continuous hp).injective
    rw [(graphMap hP hh.continuous hp).apply_symm_apply]
    exact cylWallPt_lift_eq_graphMap hh.continuous hp z
  have hySub : (⟨(graphMap hP hh.continuous hp).symm x₀,
      (graphMap_symm_mem_cylinderClosure_iff hh.continuous hp x₀).mpr hx₀⟩ : ↥cylinderClosure) = y₀ :=
    Subtype.ext hy₀Eq
  have hPVal : liftField L (pushPeriodicField L hP hh hp s.2.1.1) x₀ = tubeVal s.2.1.1 y₀ := by
    rw [liftField_pushPeriodicField hh hp s.2.1.1 hx₀]
    exact congrArg (tubeVal s.2.1.1) hySub
  have hFD := fderivWithin_pushPeriodicField_closedTube hν₀ hν₁ hh hp s.1 hx₀
  rw [hySub] at hFD
  have hx02 : x₀ 2 = z := by simp [x₀, cylWallPt]
  have hx00 : x₀ 0 = liftCircle L h z := by simp [x₀, cylWallPt]
  have hx01 : x₀ 1 = 0 := by simp [x₀, cylWallPt]
  have hrpos : 0 < liftCircle L h z := hp (z : AddCircle L)
  let invH : ℝ := (liftCircle L h z)⁻¹
  let dhv : ℝ := deriv (liftCircle L h) z
  let α : ℝ := dhv * invH
  let N : ℝ := Real.sqrt (1 + dhv ^ 2)
  have hNpos : 0 < N := Real.sqrt_pos.mpr (by positivity)
  rw [hx02] at hFD
  set A₀ := fderivWithin ℝ (liftField L (pushPeriodicField L hP hh hp s.1.1))
    (liftedClosedTube hP) x₀
  set G := tubeFDerivCLM L 1 ν Cartesian s.1.1 y₀
  have hAe0 : A₀ e0 = invH • G e0 := by
    rw [hFD, ContinuousLinearMap.comp_apply]
    have hre0 : radialDifferential invH (-dhv / (liftCircle L h z) ^ 2) x₀ e0 = invH • e0 := by
      ext i; fin_cases i <;> simp [e0]
    rw [show radialDifferential (liftCircle L hP z)⁻¹ (-deriv (liftCircle L hP) z / liftCircle L hP z ^ 2) x₀ =
      radialDifferential invH (-dhv / (liftCircle L h z) ^ 2) x₀ from rfl, hre0, map_smul]
  have hAe1 : A₀ e1 = invH • G e1 := by
    rw [hFD, ContinuousLinearMap.comp_apply]
    have hre1 : radialDifferential invH (-dhv / (liftCircle L h z) ^ 2) x₀ e1 = invH • e1 := by
      ext i; fin_cases i <;> simp [e1]
    rw [show radialDifferential (liftCircle L hP z)⁻¹ (-deriv (liftCircle L hP) z / liftCircle L hP z ^ 2) x₀ =
      radialDifferential invH (-dhv / (liftCircle L h z) ^ 2) x₀ from rfl, hre1, map_smul]
  have hAe2 : A₀ e2 = G e2 - α • G e0 := by
    rw [hFD, ContinuousLinearMap.comp_apply]
    have hre2 : radialDifferential invH (-dhv / (liftCircle L h z) ^ 2) x₀ e2 = e2 - α • e0 := by
      ext i; fin_cases i
      · simp [e0, e2, hx00, α, invH]
        field_simp [hrpos.ne']
      · simp [e0, e2, hx01]
      · simp [e0, e2]
    rw [show radialDifferential (liftCircle L hP z)⁻¹ (-deriv (liftCircle L hP) z / liftCircle L hP z ^ 2) x₀ =
      radialDifferential invH (-dhv / (liftCircle L h z) ^ 2) x₀ from rfl, hre2, map_sub, map_smul]
  have hn0Eq : n₀ = N⁻¹ • (e0 - dhv • e2) := by
    ext i; fin_cases i
    · simp [n₀, outwardNormal, periodicProjection, hx00, hx02, N, dhv, e0, e2, div_eq_inv_mul,
        hrpos.ne']
    · simp [n₀, outwardNormal, periodicProjection, hx01, hx02, N, dhv, e0, e2]
    · simp [n₀, outwardNormal, periodicProjection, hx02, N, dhv, e0, e2, div_eq_inv_mul]
  obtain ⟨hg01, hg21, hg10, hg12⟩ := tubeVel_fderiv_refl_wall s.1 z
  have hA01 : (A₀ e0) 1 = 0 := by rw [hAe0, PiLp.smul_apply, smul_eq_mul, hg01, mul_zero]
  have hA21 : (A₀ e2) 1 = 0 := by
    rw [hAe2, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, hg21, hg01, mul_zero, sub_zero]
  have hA10 : (A₀ e1) 0 = 0 := by rw [hAe1, PiLp.smul_apply, smul_eq_mul, hg10, mul_zero]
  have hA12 : (A₀ e1) 2 = 0 := by rw [hAe1, PiLp.smul_apply, smul_eq_mul, hg12, mul_zero]
  have hAdj (k : Fin 3) (v : Cartesian) :
      (ContinuousLinearMap.adjoint A₀ v) k = ⟪v, A₀ (EuclideanSpace.single k 1)⟫_ℝ := by
    have hi : ⟪ContinuousLinearMap.adjoint A₀ v, EuclideanSpace.single k (1 : ℝ)⟫_ℝ =
        (ContinuousLinearMap.adjoint A₀ v) k := by
      rw [PiLp.inner_apply]; simp [RCLike.inner_apply]
    rw [← hi, ContinuousLinearMap.adjoint_inner_left]
  have hFst : ∀ (x : TubeVel L 2 ν × TubePres L 1 ν × ℝ),
      ContinuousLinearMap.fst ℝ (TubeVel L 2 ν) (TubePres L 1 ν × ℝ) x = x.1 := fun _ => rfl
  have hFst2 : ∀ (x : TubePres L 1 ν × ℝ),
      ContinuousLinearMap.fst ℝ (TubePres L 1 ν) ℝ x = x.1 := fun _ => rfl
  have hSnd : ∀ (x : TubeVel L 2 ν × TubePres L 1 ν × ℝ),
      ContinuousLinearMap.snd ℝ (TubeVel L 2 ν) (TubePres L 1 ν × ℝ) x = x.2 := fun _ => rfl
  have hWallAdd : ∀ (A B : SolSpace L ν →L[ℝ] HolderProfile L 1 ν) (z : SolSpace L ν),
      (A + B) z = A z + B z := fun _ _ _ => rfl
  have hWallSub : ∀ (A B : SolSpace L ν →L[ℝ] HolderProfile L 1 ν) (z : SolSpace L ν),
      (A - B) z = A z - B z := fun _ _ _ => rfl
  have hWallNeg : ∀ (A : SolSpace L ν →L[ℝ] HolderProfile L 1 ν) (z : SolSpace L ν),
      (-A) z = -A z := fun _ _ => rfl
  have hWallSmul : ∀ (r : ℝ) (A : SolSpace L ν →L[ℝ] HolderProfile L 1 ν) (z : SolSpace L ν),
      (r • A) z = r • A z := fun _ _ _ => rfl
  have hW1 : liftCircle L w.1 z =
      N⁻¹ * (-tubeVal s.2.1.1 y₀ +
        η * ((2 * invH + dhv ^ 2 * invH) * (G e0) 0 - dhv * (G e2) 0 - α * (G e0) 2)) := by
    dsimp only [w, stokesWallOfCoeffs, projP, projU]
    simp only [ContinuousLinearMap.prod_apply, hWallAdd, hWallSub, hWallNeg, hWallSmul,
      ContinuousLinearMap.comp_apply, hFst, hFst2, hSnd]
    rw [liftCircle_mul1CLM, liftCircle_holder1NormalPowBase, Real.rpow_neg (by positivity),
      ← Real.sqrt_eq_rpow]
    change N⁻¹ * _ = _
    congr 1
    simp only [liftCircle_holder1_add, liftCircle_holder1_smul, liftCircle_holder1_sub,
      liftCircle_holder1_neg, liftCircle_mul1CLM, liftCircle_holder1InvBase, dhToHolder1_apply,
      liftCircle_wallPresCLM, liftCircle_wallVelDerivCLM]
    dsimp [y₀, G, e0, e2, invH, dhv, α]
    ring
  have hW2 : liftCircle L w.2 z =
      N⁻¹ * (dhv * tubeVal s.2.1.1 y₀ +
        η * ((invH + 2 * dhv ^ 2 * invH) * (G e0) 2 + (G e2) 0 - α * (G e0) 0 -
          2 * dhv * (G e2) 2)) := by
    dsimp only [w, stokesWallOfCoeffs, projP, projU]
    simp only [ContinuousLinearMap.prod_apply, hWallAdd, hWallSub, hWallSmul,
      ContinuousLinearMap.comp_apply, hFst, hFst2, hSnd]
    rw [liftCircle_mul1CLM, liftCircle_holder1NormalPowBase, Real.rpow_neg (by positivity),
      ← Real.sqrt_eq_rpow]
    change N⁻¹ * _ = _
    congr 1
    simp only [liftCircle_holder1_add, liftCircle_holder1_smul, liftCircle_holder1_sub,
      liftCircle_mul1CLM, liftCircle_holder1InvBase, dhToHolder1_apply, liftCircle_wallPresCLM,
      liftCircle_wallVelDerivCLM]
    dsimp [y₀, G, e0, e2, invH, dhv, α]
    ring
  rw [hPVal]
  change stress η (tubeVal s.2.1.1 y₀) A₀ n₀ = !₂[liftCircle L w.1 z, 0, liftCircle L w.2 z]
  ext i; fin_cases i
  · simp only [stress, strain, add_apply, smul_apply,
      ContinuousLinearMap.id_apply, hn0Eq, map_smul, map_sub,
      PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
    rw [hW1]
    have hAdj0 : (ContinuousLinearMap.adjoint A₀ e0) 0 - dhv * (ContinuousLinearMap.adjoint A₀ e2) 0 =
        (A₀ e0) 0 - dhv * (A₀ e0) 2 := by
      have hs0 := hAdj 0 (e0 - dhv • e2)
      rw [map_sub, map_smul, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] at hs0
      rw [hs0]
      change ⟪e0 - dhv • e2, A₀ e0⟫_ℝ = _
      rw [inner_sub_left, inner_smul_left]
      simp [e0, e2, EuclideanSpace.inner_single_left]
    change N⁻¹ * (-tubeVal s.2.1.1 y₀ * e0 0 +
        2 * η * (1 / 2 * ((A₀ e0) 0 + (ContinuousLinearMap.adjoint A₀ e0) 0)) -
        dhv * (-tubeVal s.2.1.1 y₀ * e2 0 +
          2 * η * (1 / 2 * ((A₀ e2) 0 + (ContinuousLinearMap.adjoint A₀ e2) 0)))) =
      N⁻¹ * (-tubeVal s.2.1.1 y₀ +
        η * ((2 * invH + dhv ^ 2 * invH) * (G e0) 0 - dhv * (G e2) 0 - α * (G e0) 2))
    have hE00 : e0 0 = 1 := by simp [e0]
    have hE20 : e2 0 = 0 := by simp [e2]
    have hA00' : (A₀ e0) 0 = invH * (G e0) 0 := by rw [hAe0]; rfl
    have hA20' : (A₀ e2) 0 = (G e2) 0 - α * (G e0) 0 := by rw [hAe2]; rfl
    have hA02' : (A₀ e0) 2 = invH * (G e0) 2 := by rw [hAe0]; rfl
    have hα : dhv * invH = α := rfl
    rw [hE00, hE20]
    have hComb : (A₀ e0) 0 + (ContinuousLinearMap.adjoint A₀ e0) 0 -
        dhv * ((A₀ e2) 0 + (ContinuousLinearMap.adjoint A₀ e2) 0) =
        (2 * invH + dhv ^ 2 * invH) * (G e0) 0 - dhv * (G e2) 0 - α * (G e0) 2 := by
      calc
        (A₀ e0) 0 + (ContinuousLinearMap.adjoint A₀ e0) 0 -
            dhv * ((A₀ e2) 0 + (ContinuousLinearMap.adjoint A₀ e2) 0)
            = (A₀ e0) 0 + ((ContinuousLinearMap.adjoint A₀ e0) 0 -
                dhv * (ContinuousLinearMap.adjoint A₀ e2) 0) - dhv * (A₀ e2) 0 := by ring
        _ = (A₀ e0) 0 + ((A₀ e0) 0 - dhv * (A₀ e0) 2) - dhv * (A₀ e2) 0 := by rw [hAdj0]
        _ = 2 * (invH * (G e0) 0) - dhv * (invH * (G e0) 2) - dhv * ((G e2) 0 - α * (G e0) 0) := by
            rw [hA00', hA02', hA20']; ring
        _ = (2 * invH + dhv ^ 2 * invH) * (G e0) 0 - dhv * (G e2) 0 - α * (G e0) 2 := by
            rw [← hα]; ring
    linear_combination (N⁻¹ * η) * hComb
  · simp only [stress, strain, add_apply, smul_apply,
      ContinuousLinearMap.id_apply, hn0Eq, map_smul, map_sub,
      PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
    have hAdj1 : (ContinuousLinearMap.adjoint A₀ e0) 1 - dhv * (ContinuousLinearMap.adjoint A₀ e2) 1 = 0 := by
      have hs1 := hAdj 1 (e0 - dhv • e2)
      rw [map_sub, map_smul, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] at hs1
      rw [hs1]
      change ⟪e0 - dhv • e2, A₀ e1⟫_ℝ = 0
      rw [inner_sub_left, inner_smul_left]
      simp [e0, e2, EuclideanSpace.inner_single_left, hA10, hA12]
    have hE01 : e0 1 = 0 := by simp [e0]
    have hE21 : e2 1 = 0 := by simp [e2]
    change N⁻¹ * (-tubeVal s.2.1.1 y₀ * e0 1 +
        2 * η * (1 / 2 * ((A₀ e0) 1 + (ContinuousLinearMap.adjoint A₀ e0) 1)) -
        dhv * (-tubeVal s.2.1.1 y₀ * e2 1 +
          2 * η * (1 / 2 * ((A₀ e2) 1 + (ContinuousLinearMap.adjoint A₀ e2) 1)))) = 0
    rw [hE01, hE21, hA01, hA21]
    linear_combination (N⁻¹ * η) * hAdj1
  · simp only [stress, strain, add_apply, smul_apply,
      ContinuousLinearMap.id_apply, hn0Eq, map_smul, map_sub,
      PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
    rw [hW2]
    have hAdj2 : (ContinuousLinearMap.adjoint A₀ e0) 2 - dhv * (ContinuousLinearMap.adjoint A₀ e2) 2 =
        (A₀ e2) 0 - dhv * (A₀ e2) 2 := by
      have hs2 := hAdj 2 (e0 - dhv • e2)
      rw [map_sub, map_smul, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] at hs2
      rw [hs2]
      change ⟪e0 - dhv • e2, A₀ e2⟫_ℝ = _
      rw [inner_sub_left, inner_smul_left]
      simp [e0, e2, EuclideanSpace.inner_single_left]
    change N⁻¹ * (-tubeVal s.2.1.1 y₀ * e0 2 +
        2 * η * (1 / 2 * ((A₀ e0) 2 + (ContinuousLinearMap.adjoint A₀ e0) 2)) -
        dhv * (-tubeVal s.2.1.1 y₀ * e2 2 +
          2 * η * (1 / 2 * ((A₀ e2) 2 + (ContinuousLinearMap.adjoint A₀ e2) 2)))) =
      N⁻¹ * (dhv * tubeVal s.2.1.1 y₀ +
        η * ((invH + 2 * dhv ^ 2 * invH) * (G e0) 2 + (G e2) 0 - α * (G e0) 0 -
          2 * dhv * (G e2) 2))
    have hE02 : e0 2 = 0 := by simp [e0]
    have hE22 : e2 2 = 1 := by simp [e2]
    have hA02' : (A₀ e0) 2 = invH * (G e0) 2 := by rw [hAe0]; rfl
    have hA20' : (A₀ e2) 0 = (G e2) 0 - α * (G e0) 0 := by rw [hAe2]; rfl
    have hA22' : (A₀ e2) 2 = (G e2) 2 - α * (G e0) 2 := by rw [hAe2]; rfl
    have hα : dhv * invH = α := rfl
    rw [hE02, hE22]
    have hComb : (A₀ e0) 2 + (ContinuousLinearMap.adjoint A₀ e0) 2 -
        dhv * ((A₀ e2) 2 + (ContinuousLinearMap.adjoint A₀ e2) 2) =
        (invH + 2 * dhv ^ 2 * invH) * (G e0) 2 + (G e2) 0 - α * (G e0) 0 - 2 * dhv * (G e2) 2 := by
      calc
        (A₀ e0) 2 + (ContinuousLinearMap.adjoint A₀ e0) 2 -
            dhv * ((A₀ e2) 2 + (ContinuousLinearMap.adjoint A₀ e2) 2)
            = (A₀ e0) 2 + ((ContinuousLinearMap.adjoint A₀ e0) 2 -
                dhv * (ContinuousLinearMap.adjoint A₀ e2) 2) - dhv * (A₀ e2) 2 := by ring
        _ = (A₀ e0) 2 + ((A₀ e2) 0 - dhv * (A₀ e2) 2) - dhv * (A₀ e2) 2 := by rw [hAdj2]
        _ = invH * (G e0) 2 + ((G e2) 0 - α * (G e0) 0) - 2 * dhv * ((G e2) 2 - α * (G e0) 2) := by
            rw [hA02', hA20', hA22']; ring
        _ = (invH + 2 * dhv ^ 2 * invH) * (G e0) 2 + (G e2) 0 - α * (G e0) 0 - 2 * dhv * (G e2) 2 := by
            rw [← hα]; ring
    linear_combination (N⁻¹ * η) * hComb

private theorem stress_pushPeriodicField_surface (hν₀ : 0 ≤ ν) (hν₁ : ν ≤ 1)
    {h : LittleHolder L 3 ν} (hp : ∀ z, 0 < h z)
    (s : SolSpace L ν) {x : Cartesian} (hx : x ∈ liftedSurface h) :
    let hP : HolderProfile L 3 ν := h.val
    let hh : ContDiff ℝ 3 (liftCircle L hP) := hP.property.1
    let w := stokesWallOfCoeffs L η ν hν₀ hν₁
      (holder1InvBase hν₀ hν₁ h hp) (dhToHolder1 L ν hν₀ hν₁ h)
      (holder1NormalPowBase hν₀ hν₁ h (-(1 / 2 : ℝ))) s
    stress η (liftField L (pushPeriodicField L hP hh hp s.2.1.1) x)
        (fderivWithin ℝ (liftField L (pushPeriodicField L hP hh hp s.1.1))
          (liftedClosedTube hP) x)
        (outwardNormal h (periodicProjection L x).1 (x 2)) =
      liftField L (wallFieldOfProfile L w) x := by
  intro hP hh w
  have hc0 : Continuous hP := continuous_coinduced_dom.mpr hh.continuous
  have hxRad : periodicProjection L x ∈ radiusGraph hP := by
    rw [← surface_eq_radiusGraph hc0 hp]
    exact hx
  have hxNorm : ‖(periodicProjection L x).1‖ = liftCircle L h (x 2) := hxRad
  have hrpos : 0 < liftCircle L h (x 2) := hp (x 2 : AddCircle L)
  have hSq : x 0 ^ 2 + x 1 ^ 2 = liftCircle L h (x 2) ^ 2 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) hrpos.le] at hxNorm
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two] at hxNorm
    exact hxNorm
  let r : ℝ := liftCircle L h (x 2)
  let c : ℝ := x 0 / r
  let si : ℝ := x 1 / r
  have hcs : c ^ 2 + si ^ 2 = 1 := by
    dsimp [c, si, r]
    field_simp [hrpos.ne']
    exact hSq
  have hcBd : -1 ≤ c ∧ c ≤ 1 := by
    have hc2 : c ^ 2 ≤ 1 := by linarith [sq_nonneg si]
    exact ⟨by nlinarith [sq_nonneg (c + 1)], by nlinarith [sq_nonneg (1 - c)]⟩
  let θ : ℝ := if 0 ≤ si then Real.arccos c else -Real.arccos c
  have hcos : Real.cos θ = c := by
    by_cases hsi : 0 ≤ si
    · simp [θ, hsi, Real.cos_arccos hcBd.1 hcBd.2]
    · simp [θ, hsi, Real.cos_neg, Real.cos_arccos hcBd.1 hcBd.2]
  have hsin : Real.sin θ = si := by
    have hs1 : Real.sin (Real.arccos c) = Real.sqrt (1 - c ^ 2) := Real.sin_arccos c
    have hsSq : 1 - c ^ 2 = si ^ 2 := by linarith
    rw [hsSq] at hs1
    by_cases hsi : 0 ≤ si
    · simp [θ, hsi, hs1, Real.sqrt_sq hsi]
    · simp only [θ, hsi, ↓reduceIte, Real.sin_neg, hs1]
      have hsiNeg : si ≤ 0 := le_of_not_ge hsi
      rw [Real.sqrt_sq_eq_abs, abs_of_nonpos hsiNeg, neg_neg]
  let x₀ : Cartesian := cylWallPt r (x 2)
  have hxEq : x = rotCLM θ x₀ := by
    ext i; fin_cases i
    · simp [rotCLM_apply, rotateCartesian, x₀, cylWallPt, hcos, c, r, hrpos.ne']
    · simp [rotCLM_apply, rotateCartesian, x₀, cylWallPt, hsin, si, r, hrpos.ne']
    · simp [rotCLM_apply, rotateCartesian, x₀, cylWallPt]
  have hxCl : x ∈ liftedClosedTube hP := frontier_subset_closure hx
  have hx₀Cl : x₀ ∈ liftedClosedTube hP := mem_liftedClosedTube_of_wall hh.continuous hp (x 2)
  let y : ↥cylinderClosure :=
    ⟨(graphMap hP hh.continuous hp).symm x,
      (graphMap_symm_mem_cylinderClosure_iff hh.continuous hp x).mpr hxCl⟩
  let y₀ : ↥cylinderClosure :=
    ⟨cylWallPt 1 (x 2), cylWallPt_mem_cylinderClosure zero_le_one le_rfl⟩
  have hy₀Eq : (graphMap hP hh.continuous hp).symm x₀ = y₀.1 := by
    apply (graphMap hP hh.continuous hp).injective
    rw [(graphMap hP hh.continuous hp).apply_symm_apply]
    exact cylWallPt_lift_eq_graphMap hh.continuous hp (x 2)
  have hyRot : y.1 = rotCLM θ y₀.1 := by
    have hEq := congrArg (graphMap hP hh.continuous hp).symm hxEq
    change y.1 = (graphMap hP hh.continuous hp).symm (rotateCartesian θ x₀) at hEq
    rw [hEq]
    ext i; fin_cases i
    · rw [graphMap_symm_eq_radialMap, ← hy₀Eq, graphMap_symm_eq_radialMap]
      simp [radialMap, rotCLM_apply, rotateCartesian]; ring
    · rw [graphMap_symm_eq_radialMap, ← hy₀Eq, graphMap_symm_eq_radialMap]
      simp [radialMap, rotCLM_apply, rotateCartesian]; ring
    · rw [graphMap_symm_eq_radialMap, ← hy₀Eq, graphMap_symm_eq_radialMap]
      simp [radialMap, rotCLM_apply, rotateCartesian]
  have hpEq : liftField L (pushPeriodicField L hP hh hp s.2.1.1) x =
      liftField L (pushPeriodicField L hP hh hp s.2.1.1) x₀ := by
    rw [liftField_pushPeriodicField hh hp s.2.1.1 hxCl,
      liftField_pushPeriodicField hh hp s.2.1.1 hx₀Cl]
    have hySub : (⟨(graphMap hP hh.continuous hp).symm x₀,
        (graphMap_symm_mem_cylinderClosure_iff hh.continuous hp x₀).mpr hx₀Cl⟩ :
        ↥cylinderClosure) = y₀ := Subtype.ext hy₀Eq
    rw [hySub]
    have hyRotSub : (⟨(graphMap hP hh.continuous hp).symm x,
        (graphMap_symm_mem_cylinderClosure_iff hh.continuous hp x).mpr hxCl⟩ :
        ↥cylinderClosure) = ⟨rotateCartesian θ y₀.1, by rw [← rotCLM_apply, ← hyRot]; exact y.2⟩ :=
      Subtype.ext hyRot
    have hPV : tubeVal s.2.1.1 ⟨(graphMap hP hh.continuous hp).symm x,
        (graphMap_symm_mem_cylinderClosure_iff hh.continuous hp x).mpr hxCl⟩ =
        tubeVal s.2.1.1 ⟨rotateCartesian θ y₀.1, by rw [← rotCLM_apply, ← hyRot]; exact y.2⟩ :=
      congrArg (tubeVal s.2.1.1) hyRotSub
    rw [hPV]
    exact (s.2.1.2 y₀).1 θ
  have hFD := fderivWithin_pushPeriodicField_closedTube hν₀ hν₁ hh hp s.1 hxCl
  have hFD₀ := fderivWithin_pushPeriodicField_closedTube hν₀ hν₁ hh hp s.1 hx₀Cl
  have hySub : (⟨(graphMap hP hh.continuous hp).symm x₀,
      (graphMap_symm_mem_cylinderClosure_iff hh.continuous hp x₀).mpr hx₀Cl⟩ :
      ↥cylinderClosure) = y₀ := Subtype.ext hy₀Eq
  rw [hySub] at hFD₀
  set A := fderivWithin ℝ (liftField L (pushPeriodicField L hP hh hp s.1.1))
    (liftedClosedTube hP) x
  set A₀ := fderivWithin ℝ (liftField L (pushPeriodicField L hP hh hp s.1.1))
    (liftedClosedTube hP) x₀
  have hAConj : A = (rotCLM θ).comp (A₀.comp (rotCLM (-θ))) := by
    apply ContinuousLinearMap.ext
    intro v
    have hyRotSub : (⟨(graphMap hP hh.continuous hp).symm x,
        (graphMap_symm_mem_cylinderClosure_iff hh.continuous hp x).mpr hxCl⟩ :
        ↥cylinderClosure) = ⟨rotateCartesian θ y₀.1, by rw [← rotCLM_apply, ← hyRot]; exact y.2⟩ :=
      Subtype.ext hyRot
    rw [hFD, hFD₀, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
    have hxEq2 : x 2 = x₀ 2 := by simp [x₀, cylWallPt]
    have hRotCancel : rotCLM θ (rotCLM (-θ) v) = v := by
      ext i; fin_cases i <;> simp [rotCLM_apply, rotateCartesian, Real.cos_neg, Real.sin_neg]
      · linear_combination v 0 * Real.sin_sq_add_cos_sq θ
      · linear_combination v 1 * Real.sin_sq_add_cos_sq θ
    have hRadRot : radialDifferential ((liftCircle L hP (x 2))⁻¹)
        (-deriv (liftCircle L hP) (x 2) / (liftCircle L hP (x 2)) ^ 2) x v =
        rotCLM θ (radialDifferential ((liftCircle L hP (x₀ 2))⁻¹)
          (-deriv (liftCircle L hP) (x₀ 2) / (liftCircle L hP (x₀ 2)) ^ 2) x₀ (rotCLM (-θ) v)) := by
      rw [hxEq2]
      calc radialDifferential ((liftCircle L hP (x₀ 2))⁻¹)
              (-deriv (liftCircle L hP) (x₀ 2) / (liftCircle L hP (x₀ 2)) ^ 2) x v
        _ = radialDifferential ((liftCircle L hP (x₀ 2))⁻¹)
              (-deriv (liftCircle L hP) (x₀ 2) / (liftCircle L hP (x₀ 2)) ^ 2)
              (rotCLM θ x₀) (rotCLM θ (rotCLM (-θ) v)) := by rw [← hxEq, hRotCancel]
        _ = _ := radialDifferential_rotCLM _ _ θ x₀ (rotCLM (-θ) v)
    rw [hRadRot]
    have hV1 : tubeFDerivCLM L 1 ν Cartesian s.1.1 ⟨(graphMap hP hh.continuous hp).symm x,
        (graphMap_symm_mem_cylinderClosure_iff hh.continuous hp x).mpr hxCl⟩ =
        tubeFDerivCLM L 1 ν Cartesian s.1.1
          ⟨rotateCartesian θ y₀.1, by rw [← rotCLM_apply, ← hyRot]; exact y.2⟩ :=
      congrArg (tubeFDerivCLM L 1 ν Cartesian s.1.1) hyRotSub
    change (tubeFDerivCLM L 1 ν Cartesian s.1.1 ⟨(graphMap hP hh.continuous hp).symm x,
        (graphMap_symm_mem_cylinderClosure_iff hh.continuous hp x).mpr hxCl⟩) _ =
      (rotCLM θ) ((tubeFDerivCLM L 1 ν Cartesian s.1.1 y₀) _)
    rw [hV1]
    exact tubeVel_fderiv_rotate s.1 y₀ θ
      (radialDifferential ((liftCircle L hP (x₀ 2))⁻¹)
        (-deriv (liftCircle L hP) (x₀ 2) / (liftCircle L hP (x₀ 2)) ^ 2) x₀ (rotCLM (-θ) v))
  have hnEq : outwardNormal h (periodicProjection L x).1 (x 2) =
      rotCLM θ (outwardNormal h (periodicProjection L x₀).1 (x₀ 2)) := by
    ext i; fin_cases i
    · simp [outwardNormal, periodicProjection, rotCLM_apply, rotateCartesian, x₀, cylWallPt,
        hcos, c, r, hrpos.ne', div_eq_mul_inv]
    · simp [outwardNormal, periodicProjection, rotCLM_apply, rotateCartesian, x₀, cylWallPt,
        hsin, si, r, hrpos.ne', div_eq_mul_inv]
    · simp [outwardNormal, periodicProjection, rotCLM_apply, rotateCartesian, x₀, cylWallPt]
  have hBase := stress_pushPeriodicField_cylWallPt (η := η) hν₀ hν₁ hp s (x 2)
  change stress η (liftField L (pushPeriodicField L hP hh hp s.2.1.1) x₀) A₀
      (outwardNormal h (periodicProjection L x₀).1 (x₀ 2)) =
    !₂[liftCircle L w.1 (x 2), 0, liftCircle L w.2 (x 2)] at hBase
  have hx02 : x₀ 2 = x 2 := by simp [x₀, cylWallPt]
  rw [hpEq, hAConj, hnEq, stress_rotCLM_conj, hBase]
  have hWallEq : liftField L (wallFieldOfProfile L w) x =
      rotCLM θ !₂[liftCircle L w.1 (x 2), 0, liftCircle L w.2 (x 2)] := by
    change wallFieldOfProfile L w (periodicProjection L x) = _
    dsimp only [wallFieldOfProfile]
    rw [hxNorm]
    simp only [hrpos.ne', ↓reduceIte, periodicProjection, rotCLM_apply, rotateCartesian]
    rw [show liftCircle L w.1 (x 2) = (w.1 : AddCircle L → ℝ) (x 2 : AddCircle L) from rfl,
      show liftCircle L w.2 (x 2) = (w.2 : AddCircle L → ℝ) (x 2 : AddCircle L) from rfl]
    ext i; fin_cases i
    · simp [hcos, c, r, div_eq_mul_inv]; ring
    · simp [hsin, si, r, div_eq_mul_inv]; ring
    · simp
  exact hWallEq.symm

private theorem axialIntegral_pushPeriodicField (hν₀ : 0 ≤ ν) (hν₁ : ν ≤ 1)
    {h : LittleHolder L 3 ν} (hp : ∀ z, 0 < h z) (s : SolSpace L ν) :
    let hP : HolderProfile L 3 ν := h.val
    let hh : ContDiff ℝ 3 (liftCircle L hP) := hP.property.1
    let h1 := toHolder1 L ν hν₀ hν₁ h
    let hSq := mul1CLM (L := L) hν₀ hν₁ h1 h1
    (∫ x in fundamentalTube hP, liftField L (pushPeriodicField L hP hh hp s.1.1) x 2) =
      stokesAxialOfCoeffs L ν hν₀ hν₁ hSq s := by
  intro hP hh h1 hSq
  have hIm : graphMap hP hh.continuous hp '' cylinderFund L = fundamentalTube hP := by
    ext x
    constructor
    · rintro ⟨y, ⟨hy2, hyT⟩, rfl⟩
      refine ⟨(graphMap_mem_liftedTube_iff hh.continuous hp y).mpr hyT, ?_⟩
      change (graphMap hP hh.continuous hp y) 2 ∈ Set.Ico 0 L
      simpa [graphMap, graphChart, radialMap] using hy2
    · rintro ⟨hxT, hx2⟩
      refine ⟨(graphMap hP hh.continuous hp).symm x, ⟨?_, ?_⟩,
        (graphMap hP hh.continuous hp).apply_symm_apply x⟩
      · simpa [graphMap, graphChart, radialMap] using hx2
      · exact (graphMap_mem_liftedTube_iff hh.continuous hp _).mp (by simpa using hxT)
  rw [← hIm]
  change (∫ x in graphChart one_pos hh.continuous (fun z => hp (z : AddCircle L)) ''
      cylinderFund L,
      liftField L (pushPeriodicField L hP hh hp s.1.1) x 2) = _
  rw [integral_graphChart one_pos (hh.of_le (by norm_num)) (fun z => hp (z : AddCircle L))
    (measurableSet_cylinderFund L)]
  change (∫ y in cylinderFund L, (liftCircle L hP (y 2) / 1) ^ 2 *
      liftField L (pushPeriodicField L hP hh hp s.1.1)
        (graphChart one_pos hh.continuous (fun z => hp (z : AddCircle L)) y) 2) =
    axialIntegralBilinCLM L ν (to0CLM L ν hν₀ hν₁ hSq) s.1
  rw [axialIntegralBilinCLM_apply]
  refine setIntegral_congr_fun (measurableSet_cylinderFund L) fun y hy => ?_
  have hyCl : y ∈ cylinderClosure := subset_cylinderClosure_of_mem_tube hy.2
  have hPhiCl : graphMap hP hh.continuous hp y ∈ liftedClosedTube hP :=
    (graphMap_mem_liftedClosedTube_iff hh.continuous hp y).mpr hyCl
  have hMapEq : graphChart one_pos hh.continuous (fun z => hp (z : AddCircle L)) y =
      graphMap hP hh.continuous hp y := rfl
  rw [hMapEq]
  dsimp only
  simp only [hyCl, ↓reduceDIte]
  change (liftCircle L hP (y 2) / 1) ^ 2 *
      liftField L (pushPeriodicField L hP hh hp s.1.1) (graphMap hP hh.continuous hp y) 2 =
    liftCircle L (to0CLM L ν hν₀ hν₁ hSq) (y 2) * (tubeVal s.1.1 ⟨y, hyCl⟩) 2
  rw [liftField_pushPeriodicField hh hp s.1.1 hPhiCl]
  have hSymm : (⟨(graphMap hP hh.continuous hp).symm (graphMap hP hh.continuous hp y),
      (graphMap_symm_mem_cylinderClosure_iff hh.continuous hp _).mpr hPhiCl⟩ :
      ↥cylinderClosure) = ⟨y, hyCl⟩ :=
    Subtype.ext ((graphMap hP hh.continuous hp).symm_apply_apply y)
  rw [hSymm]
  have hSqVal : liftCircle L (to0CLM L ν hν₀ hν₁ hSq) (y 2) = liftCircle L hP (y 2) ^ 2 := by
    rw [liftCircle_to0CLM, liftCircle_mul1CLM, sq]
    rfl
  rw [hSqVal, div_one]

theorem isAugmentedStokesSolution_of_stokesOp (hν₀ : 0 ≤ ν) (hν₁ : ν ≤ 1)
    (h : LittleHolder L 3 ν) (hp : ∀ z, 0 < h z) (s : SolSpace L ν) :
    let hP : HolderProfile L 3 ν := h.val
    let hh : ContDiff ℝ 3 (liftCircle L hP) := hP.property.1
    let rhs := stokesOp L η ν hν₀ hν₁ h hp s
    IsAugmentedStokesSolution η hP
      (pushPeriodicField L hP hh hp rhs.1.1)
      (pushPeriodicField L hP hh hp rhs.2.1.1)
      (wallFieldOfProfile L rhs.2.2.1)
      rhs.2.2.2
      (pushPeriodicField L hP hh hp s.1.1)
      (pushPeriodicField L hP hh hp s.2.1.1)
      s.2.2 := by
  intro hP hh rhs
  refine ⟨contDiffOn_two_pushPeriodicField hν₀ hν₁ hh hp s.1, ?_,
    contDiffOn_one_pushPeriodicField_pres hν₀ hν₁ hh hp s.2.1, ?_,
    velocityO2EquivariantOn_pushPeriodicField hh hp s.1,
    scalarO2InvariantOn_pushPeriodicField hh hp s.2.1, ?_, ?_, ?_, ?_⟩
  · obtain ⟨⟨J, hVal, _, _, _⟩, _⟩ :=
      (hasClosedTubeHolder_pushPeriodicField (F := Cartesian) hh hp
        (by norm_num : (2 : ℕ) ≤ 2) hν₀ hν₁).choose_spec.2 s.1.1
    exact (contDiffOn_one_of_closedPatchJets (continuous_coinduced_dom.mpr hh.continuous)
      (hh.of_le (by norm_num)) hp (by norm_num) J hVal)
  · obtain ⟨⟨J, hVal, _, _, _⟩, _⟩ :=
      (hasClosedTubeHolder_pushPeriodicField (F := ℝ) hh hp
        (by norm_num : (1 : ℕ) ≤ 2) hν₀ hν₁).choose_spec.2 s.2.1.1
    have hC0 : ContinuousOn J.value (liftedClosedTube hP) := by
      have hJ0 : ContinuousOn (J.jet 0) (liftedClosedTube hP) :=
        (liftedClosedTube_eq_closure (continuous_coinduced_dom.mpr hh.continuous) hp) ▸
          J.continuous 0 (by simp)
      have hContCurry : ContinuousOn (fun x => (continuousMultilinearCurryFin0 ℝ Cartesian ℝ) (J.jet 0 x))
          (liftedClosedTube hP) :=
        (continuousMultilinearCurryFin0 ℝ Cartesian ℝ).continuous.comp_continuousOn hJ0
      exact hContCurry.congr fun x _ => (congrArg (J.jet 0 x) (Subsingleton.elim _ _)).symm
    exact hC0.congr (fun x hx => (hVal hx).symm)
  · intro x hx
    have hc0 : Continuous hP := continuous_coinduced_dom.mpr hh.continuous
    have hxCl : x ∈ liftedClosedTube hP := (liftedClosedTube_eq_closure hc0 hp).symm ▸ subset_closure hx
    let y : ↥cylinderClosure :=
      ⟨(graphMap hP hh.continuous hp).symm x,
        (graphMap_symm_mem_cylinderClosure_iff hh.continuous hp x).mpr hxCl⟩
    rw [laplacian_pushPeriodicField_tube hν₀ hν₁ hh hp s.1 hx,
      gradient_pushPeriodicField_tube hν₀ hν₁ hh hp s.2.1 hx,
      liftField_pushPeriodicField hh hp rhs.1.1 hxCl]
    have hRhs : tubeVal rhs.1.1 y = tubeVal (stokesMomOfCoeffs L η ν hν₀ hν₁
        (holder1InvBase hν₀ hν₁ h hp) (dhToHolder1 L ν hν₀ hν₁ h)
        (d2hToHolder1 L ν h) s).1 y := rfl
    rw [hRhs]
    have hFst : ∀ (z : TubeVel L 2 ν × TubePres L 1 ν × ℝ),
        ContinuousLinearMap.fst ℝ (TubeVel L 2 ν) (TubePres L 1 ν × ℝ) z = z.1 := fun _ => rfl
    have hFst2 : ∀ (z : TubePres L 1 ν × ℝ),
        ContinuousLinearMap.fst ℝ (TubePres L 1 ν) ℝ z = z.1 := fun _ => rfl
    have hSnd : ∀ (z : TubeVel L 2 ν × TubePres L 1 ν × ℝ),
        ContinuousLinearMap.snd ℝ (TubeVel L 2 ν) (TubePres L 1 ν × ℝ) z = z.2 := fun _ => rfl
    have hSnd2 : ∀ (z : TubePres L 1 ν × ℝ),
        ContinuousLinearMap.snd ℝ (TubePres L 1 ν) ℝ z = z.2 := fun _ => rfl
    have hVelAdd : ∀ (A B : SolSpace L ν →L[ℝ] TubeVel L 0 ν) (z : SolSpace L ν),
        (A + B) z = A z + B z := fun _ _ _ => rfl
    have hVelSub : ∀ (A B : SolSpace L ν →L[ℝ] TubeVel L 0 ν) (z : SolSpace L ν),
        (A - B) z = A z - B z := fun _ _ _ => rfl
    have hVelSmul : ∀ (r : ℝ) (A : SolSpace L ν →L[ℝ] TubeVel L 0 ν) (z : SolSpace L ν),
        (r • A) z = r • A z := fun _ _ _ => rfl
    dsimp only [stokesMomOfCoeffs, projU, projP, projL]
    simp only [hVelAdd, hVelSub, hVelSmul, ContinuousLinearMap.comp_apply,
      hFst, hFst2, hSnd, hSnd2]
    have hy2 : (graphMap hP hh.continuous hp).symm x 2 = x 2 := by
      rw [graphMap_symm_eq_radialMap]; rfl
    have hNegT : ∀ a : TubeVel L 0 ν, tubeVal (-a).1 y = -tubeVal a.1 y := fun _ => rfl
    have hAddT : ∀ a b : TubeVel L 0 ν, tubeVal (a + b).1 y = tubeVal a.1 y + tubeVal b.1 y :=
      fun _ _ => rfl
    have hSubT : ∀ a b : TubeVel L 0 ν, tubeVal (a - b).1 y = tubeVal a.1 y - tubeVal b.1 y :=
      fun _ _ => rfl
    have hSmulT : ∀ (r : ℝ) (a : TubeVel L 0 ν), tubeVal (r • a).1 y = r • tubeVal a.1 y :=
      fun _ _ => rfl
    have hTo0 : ∀ (a : HolderProfile L 1 ν) (q : AddCircle L),
        (to0CLM L ν hν₀ hν₁ a) q = a q := fun _ _ => rfl
    have hMul1 : ∀ (a b : HolderProfile L 1 ν) (q : AddCircle L),
        (mul1CLM (L := L) hν₀ hν₁ a b) q = a q * b q := fun _ _ _ => rfl
    have hSub1 : ∀ (a b : HolderProfile L 1 ν) (q : AddCircle L),
        (a - b) q = a q - b q := fun _ _ _ => rfl
    have hSmul1 : ∀ (r : ℝ) (a : HolderProfile L 1 ν) (q : AddCircle L),
        (r • a) q = r * a q := fun _ _ _ => rfl
    have hInv1 : (holder1InvBase hν₀ hν₁ h hp) (y.1 2 : AddCircle L) =
        (liftCircle L hP (y.1 2))⁻¹ :=
      liftCircle_holder1InvBase hν₀ hν₁ h hp (y.1 2)
    have hDh1 : (dhToHolder1 L ν hν₀ hν₁ h) (y.1 2 : AddCircle L) =
        deriv (liftCircle L hP) (y.1 2) :=
      dhToHolder1_apply hν₀ hν₁ h (y.1 2)
    have hD2h1 : (d2hToHolder1 L ν h) (y.1 2 : AddCircle L) =
        deriv (deriv (liftCircle L hP)) (y.1 2) :=
      d2hToHolder1_apply h (y.1 2)
    simp only [hAddT, hSubT, hSmulT, axialMulVelCLM_val, constAxialVelCLM_val,
      hTo0, hSmul1, hMul1, hSub1, hInv1, hDh1, hD2h1]
    dsimp only [y]
    have hx2' : ((graphMap hP hh.continuous hp).symm x).ofLp 2 = x 2 := hy2
    ext i; fin_cases i <;>
      simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
        PiLp.single_apply, Fin.isValue, hx2'] <;>
      ring
  · intro x hx
    have hc0 : Continuous hP := continuous_coinduced_dom.mpr hh.continuous
    have hxCl : x ∈ liftedClosedTube hP := (liftedClosedTube_eq_closure hc0 hp).symm ▸ subset_closure hx
    let y : ↥cylinderClosure :=
      ⟨(graphMap hP hh.continuous hp).symm x,
        (graphMap_symm_mem_cylinderClosure_iff hh.continuous hp x).mpr hxCl⟩
    rw [divergence_pushPeriodicField_tube hν₀ hν₁ hh hp s.1 hx,
      liftField_pushPeriodicField hh hp rhs.2.1.1 hxCl]
    have hRhs : tubeVal rhs.2.1.1 y = tubeVal (stokesDivOfCoeffs L ν hν₀ hν₁
        (holder1InvBase hν₀ hν₁ h hp) (dhToHolder1 L ν hν₀ hν₁ h) s).1 y := rfl
    rw [hRhs]
    have hFst : ∀ (z : TubeVel L 2 ν × TubePres L 1 ν × ℝ),
        ContinuousLinearMap.fst ℝ (TubeVel L 2 ν) (TubePres L 1 ν × ℝ) z = z.1 := fun _ => rfl
    have hPresAdd : ∀ (A B : SolSpace L ν →L[ℝ] TubePres L 1 ν) (z : SolSpace L ν),
        (A + B) z = A z + B z := fun _ _ _ => rfl
    have hPresSub : ∀ (A B : SolSpace L ν →L[ℝ] TubePres L 1 ν) (z : SolSpace L ν),
        (A - B) z = A z - B z := fun _ _ _ => rfl
    dsimp only [stokesDivOfCoeffs, projU]
    simp only [hPresAdd, hPresSub, ContinuousLinearMap.comp_apply, hFst]
    have hAddP : ∀ a b : TubePres L 1 ν, tubeVal (a + b).1 y = tubeVal a.1 y + tubeVal b.1 y :=
      fun _ _ => rfl
    have hSubP : ∀ a b : TubePres L 1 ν, tubeVal (a - b).1 y = tubeVal a.1 y - tubeVal b.1 y :=
      fun _ _ => rfl
    simp only [hSubP, hAddP, axialMulPresCLM_val]
    have hMul1 : (mul1CLM (L := L) hν₀ hν₁ (dhToHolder1 L ν hν₀ hν₁ h)
          (holder1InvBase hν₀ hν₁ h hp)) (y.1 2 : AddCircle L) =
        deriv (liftCircle L hP) (y.1 2) * (liftCircle L hP (y.1 2))⁻¹ := by
      change liftCircle L (mul1CLM (L := L) hν₀ hν₁ (dhToHolder1 L ν hν₀ hν₁ h)
          (holder1InvBase hν₀ hν₁ h hp)) (y.1 2) = _
      rw [liftCircle_mul1CLM, liftCircle_holder1InvBase, dhToHolder1_apply]
    have hInv1 : (holder1InvBase hν₀ hν₁ h hp) (y.1 2 : AddCircle L) =
        (liftCircle L hP (y.1 2))⁻¹ :=
      liftCircle_holder1InvBase hν₀ hν₁ h hp (y.1 2)
    have hRHS' : (holder1InvBase hν₀ hν₁ h hp) (y.1 2 : AddCircle L) *
          tubeVal (divPerpOp L ν s.1).1 y +
        tubeVal (dzDivOp L ν s.1).1 y -
        (mul1CLM (L := L) hν₀ hν₁ (dhToHolder1 L ν hν₀ hν₁ h)
          (holder1InvBase hν₀ hν₁ h hp)) (y.1 2 : AddCircle L) *
          tubeVal (rDivOp L ν hν₀ hν₁ s.1).1 y =
      (liftCircle L hP (y.1 2))⁻¹ * tubeVal (divPerpOp L ν s.1).1 y +
        tubeVal (dzDivOp L ν s.1).1 y -
        deriv (liftCircle L hP) (y.1 2) * (liftCircle L hP (y.1 2))⁻¹ *
          tubeVal (rDivOp L ν hν₀ hν₁ s.1).1 y := by
      rw [hInv1, hMul1]
    rw [hRHS']
    dsimp only [y]
    ring
  · intro x hx
    exact stress_pushPeriodicField_surface hν₀ hν₁ hp s hx
  · exact axialIntegral_pushPeriodicField hν₀ hν₁ hp s

private theorem stokesOp_eq_of_eqOn (hν₀ : 0 ≤ ν) (hν₁ : ν ≤ 1)
    {h : LittleHolder L 3 ν} (hp : ∀ z, 0 < h z) (s : SolSpace L ν)
    {f₀ : TubeVel L 0 ν} {d₀ : TubePres L 1 ν} {w₀ : WallProfile L ν} {c₀ : ℝ}
    {uPhys : Velocity L} {pPhys : Pressure L}
    (huEq : EqOn (liftField L (pushPeriodicField L h.val h.val.property.1 hp s.1.1))
      (liftField L uPhys) (liftedClosedTube h.val))
    (hpEq : EqOn (liftField L (pushPeriodicField L h.val h.val.property.1 hp s.2.1.1))
      (liftField L pPhys) (liftedClosedTube h.val))
    (hSol : IsAugmentedStokesSolution η h.val
      (pushPeriodicField L h.val h.val.property.1 hp f₀.1)
      (pushPeriodicField L h.val h.val.property.1 hp d₀.1)
      (wallFieldOfProfile L w₀) c₀ uPhys pPhys s.2.2) :
    stokesOp L η ν hν₀ hν₁ h hp s = (f₀, d₀, w₀, c₀) := by
  let hP := h.val
  let hh := hP.property.1
  have hc0 : Continuous hP := continuous_coinduced_dom.mpr hh.continuous
  have hSub : liftedTube hP ⊆ liftedClosedTube hP :=
    fun _ hx => (liftedClosedTube_eq_closure hc0 hp).symm ▸ subset_closure hx
  have hAug := isAugmentedStokesSolution_of_stokesOp (η := η) hν₀ hν₁ h hp s
  set rhs := stokesOp L η ν hν₀ hν₁ h hp s
  have hMomEq : ∀ x ∈ liftedTube hP,
      liftField L (pushPeriodicField L hP hh hp rhs.1.1) x =
        liftField L (pushPeriodicField L hP hh hp f₀.1) x := by
    intro x hx
    have hOpen := isOpen_liftedTube hc0
    have hN : liftedTube hP ∈ 𝓝 x := hOpen.mem_nhds hx
    have hUEv : liftField L (pushPeriodicField L hP hh hp s.1.1) =ᶠ[𝓝 x] liftField L uPhys :=
      Filter.eventuallyEq_iff_exists_mem.mpr ⟨liftedTube hP, hN, fun z hz => huEq (hSub hz)⟩
    have hPEv : liftField L (pushPeriodicField L hP hh hp s.2.1.1) =ᶠ[𝓝 x] liftField L pPhys :=
      Filter.eventuallyEq_iff_exists_mem.mpr ⟨liftedTube hP, hN, fun z hz => hpEq (hSub hz)⟩
    have hLap : InnerProductSpace.laplacianWithin
        (liftField L (pushPeriodicField L hP hh hp s.1.1)) (liftedTube hP) x =
        InnerProductSpace.laplacianWithin (liftField L uPhys) (liftedTube hP) x := by
      rw [InnerProductSpace.laplacianWithin_eq_iteratedFDerivWithin_orthonormalBasis _
          hOpen.uniqueDiffOn hx (EuclideanSpace.basisFun (Fin 3) ℝ),
        InnerProductSpace.laplacianWithin_eq_iteratedFDerivWithin_orthonormalBasis _
          hOpen.uniqueDiffOn hx (EuclideanSpace.basisFun (Fin 3) ℝ)]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [iteratedFDerivWithin_congr (huEq.mono hSub) hx]
    have hGrad : gradientWithin
        (liftField L (pushPeriodicField L hP hh hp s.2.1.1)) (liftedTube hP) x =
        gradientWithin (liftField L pPhys) (liftedTube hP) x := by
      unfold gradientWithin
      rw [fderivWithin_of_isOpen hOpen hx, fderivWithin_of_isOpen hOpen hx, hPEv.fderiv_eq]
    have hM1 := hAug.momentum x hx
    have hM2 := hSol.momentum x hx
    rw [hLap, hGrad] at hM1
    rw [hM2] at hM1
    exact (add_right_cancel hM1).symm
  have hfEq : rhs.1 = f₀ := by
    have hDiff0 : tubeValueCLM L 0 ν Cartesian (rhs.1.1 - f₀.1) = 0 := by
      refine cylinderHolder_eq_zero_of_eqOn_tube _ fun y hy => ?_
      rw [tubeValueCLM_apply]
      let x := graphMap hP hh.continuous hp y
      have hxT : x ∈ liftedTube hP := (graphMap_mem_liftedTube_iff hh.continuous hp y).mpr hy
      have hxCl : x ∈ liftedClosedTube hP := hSub hxT
      have hySym : (⟨(graphMap hP hh.continuous hp).symm x,
          (graphMap_symm_mem_cylinderClosure_iff hh.continuous hp x).mpr hxCl⟩ :
          ↥cylinderClosure) = ⟨y, subset_cylinderClosure_of_mem_tube hy⟩ :=
        Subtype.ext ((graphMap hP hh.continuous hp).symm_apply_apply y)
      have hM := hMomEq x hxT
      rw [liftField_pushPeriodicField hh hp rhs.1.1 hxCl,
        liftField_pushPeriodicField hh hp f₀.1 hxCl, hySym] at hM
      change tubeVal rhs.1.1 ⟨y, _⟩ - tubeVal f₀.1 ⟨y, _⟩ = 0
      rw [hM, sub_self]
    apply Subtype.ext; apply Subtype.ext
    funext j
    have hj : j = 0 := Fin.ext (Nat.eq_zero_of_le_zero (Nat.lt_succ_iff.mp j.isLt))
    subst hj
    apply CylinderHolder.ext; intro y
    apply ContinuousMultilinearMap.ext; intro w
    have hw1 : (rhs.1.1.1 0 y w) = tubeVal rhs.1.1 y :=
      congrArg (rhs.1.1.1 0 y) (funext fun i => i.elim0)
    have hw2 : (f₀.1.1 0 y w) = tubeVal f₀.1 y :=
      congrArg (f₀.1.1 0 y) (funext fun i => i.elim0)
    have hZero : tubeVal (rhs.1.1 - f₀.1) y = 0 := by
      have hY := congrArg (fun f : CylinderHolder ν Cartesian => f y) hDiff0
      exact (tubeValueCLM_apply (rhs.1.1 - f₀.1) y).symm.trans hY
    have hSubVal : tubeVal rhs.1.1 y - tubeVal f₀.1 y = 0 := hZero
    rw [hw1, hw2, sub_eq_zero.mp hSubVal]
  have hdTubeEq : ∀ x ∈ liftedTube hP,
      liftField L (pushPeriodicField L hP hh hp rhs.2.1.1) x =
        liftField L (pushPeriodicField L hP hh hp d₀.1) x := by
    intro x hx
    have hOpen := isOpen_liftedTube hc0
    have hN : liftedTube hP ∈ 𝓝 x := hOpen.mem_nhds hx
    have hUEv : liftField L (pushPeriodicField L hP hh hp s.1.1) =ᶠ[𝓝 x] liftField L uPhys :=
      Filter.eventuallyEq_iff_exists_mem.mpr ⟨liftedTube hP, hN, fun z hz => huEq (hSub hz)⟩
    have hD1 := hAug.incompressible x hx
    have hD2 := hSol.incompressible x hx
    rw [fderivWithin_of_isOpen hOpen hx, hUEv.fderiv_eq, ← fderivWithin_of_isOpen hOpen hx, hD2] at hD1
    exact hD1.symm
  have hdEq : rhs.2.1 = d₀ := by
    have hDiff0 : tubeValueCLM L 1 ν ℝ (rhs.2.1.1 - d₀.1) = 0 := by
      refine cylinderHolder_eq_zero_of_eqOn_tube _ fun y hy => ?_
      rw [tubeValueCLM_apply]
      let x := graphMap hP hh.continuous hp y
      have hxT : x ∈ liftedTube hP := (graphMap_mem_liftedTube_iff hh.continuous hp y).mpr hy
      have hxCl : x ∈ liftedClosedTube hP := hSub hxT
      have hySym : (⟨(graphMap hP hh.continuous hp).symm x,
          (graphMap_symm_mem_cylinderClosure_iff hh.continuous hp x).mpr hxCl⟩ :
          ↥cylinderClosure) = ⟨y, subset_cylinderClosure_of_mem_tube hy⟩ :=
        Subtype.ext ((graphMap hP hh.continuous hp).symm_apply_apply y)
      have hD := hdTubeEq x hxT
      rw [liftField_pushPeriodicField hh hp rhs.2.1.1 hxCl,
        liftField_pushPeriodicField hh hp d₀.1 hxCl, hySym] at hD
      change tubeVal rhs.2.1.1 ⟨y, _⟩ - tubeVal d₀.1 ⟨y, _⟩ = 0
      rw [hD, sub_self]
    have hSub0 : rhs.2.1 - d₀ = 0 := tubePres_eq_zero_of_val_eq_zero fun y => by
      have hY := congrArg (fun f : CylinderHolder ν ℝ => f y) hDiff0
      exact (tubeValueCLM_apply (rhs.2.1.1 - d₀.1) y).symm.trans hY
    exact sub_eq_zero.mp hSub0
  have hwEq : rhs.2.2.1 = w₀ := by
    have hwComp (z : ℝ) :
        !₂[liftCircle L rhs.2.2.1.1 z, 0, liftCircle L rhs.2.2.1.2 z] =
          !₂[liftCircle L w₀.1 z, 0, liftCircle L w₀.2 z] := by
      let x₀ : Cartesian := cylWallPt (liftCircle L hP z) z
      have hrpos : 0 < liftCircle L hP z := hp (z : AddCircle L)
      have hx₀S : x₀ ∈ liftedSurface hP := by
        rw [liftedSurface, Set.mem_preimage, surface_eq_radiusGraph hc0 hp]
        change ‖(periodicProjection L x₀).1‖ = liftCircle L hP z
        rw [← sq_eq_sq₀ (norm_nonneg _) hrpos.le,
          EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
        simp [x₀, cylWallPt, periodicProjection]
      have hx₀Cl : x₀ ∈ liftedClosedTube hP := mem_liftedClosedTube_of_wall hh.continuous hp z
      have hFD : fderivWithin ℝ (liftField L (pushPeriodicField L hP hh hp s.1.1))
          (liftedClosedTube hP) x₀ =
          fderivWithin ℝ (liftField L uPhys) (liftedClosedTube hP) x₀ :=
        fderivWithin_congr huEq (huEq hx₀Cl)
      have hT1 := hAug.traction x₀ hx₀S
      have hT2 : (stress η (liftField L pPhys x₀)
          (fderivWithin ℝ (liftField L uPhys) (liftedClosedTube hP) x₀))
          (outwardNormal hP (periodicProjection L x₀).1 (x₀ 2)) =
          liftField L (wallFieldOfProfile L w₀) x₀ := hSol.traction x₀ hx₀S
      rw [hpEq hx₀Cl, hFD] at hT1
      have hT1' : (stress η (liftField L pPhys x₀)
          (fderivWithin ℝ (liftField L uPhys) (liftedClosedTube hP) x₀))
          (outwardNormal hP (periodicProjection L x₀).1 (x₀ 2)) =
          liftField L (wallFieldOfProfile L rhs.2.2.1) x₀ := hT1
      rw [hT2] at hT1'
      have hWall (w : WallProfile L ν) :
          liftField L (wallFieldOfProfile L w) x₀ = !₂[liftCircle L w.1 z, 0, liftCircle L w.2 z] := by
        change wallFieldOfProfile L w (periodicProjection L x₀) = _
        have hNorm : ‖!₂[x₀ 0, x₀ 1]‖ = liftCircle L hP z := by
          rw [← sq_eq_sq₀ (norm_nonneg _) hrpos.le,
            EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
          simp [x₀, cylWallPt]
        dsimp [wallFieldOfProfile, periodicProjection]
        rw [hNorm]
        simp only [hrpos.ne', ↓reduceIte]
        ext i; fin_cases i
        · simp [x₀, cylWallPt, div_self hrpos.ne']; rfl
        · simp [x₀, cylWallPt]
        · simp [x₀, cylWallPt]; rfl
      rw [hWall rhs.2.2.1, hWall w₀] at hT1'
      exact hT1'.symm
    ext1
    · apply Subtype.ext; funext q
      refine Quotient.inductionOn q fun z => ?_
      exact congrArg (fun v : Cartesian => v 0) (hwComp z)
    · apply Subtype.ext; funext q
      refine Quotient.inductionOn q fun z => ?_
      exact congrArg (fun v : Cartesian => v 2) (hwComp z)
  have hcEq : rhs.2.2.2 = c₀ := by
    have hA1 := hAug.axialIntegral
    have hA2 := hSol.axialIntegral
    have hInt : (∫ x in fundamentalTube hP, liftField L (pushPeriodicField L hP hh hp s.1.1) x 2) =
        ∫ x in fundamentalTube hP, liftField L uPhys x 2 :=
      setIntegral_congr_fun (measurableSet_fundamentalTube hc0) fun x hx =>
        congrArg (fun v : Cartesian => v 2) (huEq (hSub hx.1))
    rw [hInt, hA2] at hA1
    exact hA1.symm
  exact Prod.ext hfEq (Prod.ext hdEq (Prod.ext hwEq hcEq))

theorem stokesOp_injective_of_lemma02 (hL2 : Lemma02Statement.statement)
    (hη : 0 < η) (hν₀ : 0 < ν) (hν₁ : ν < 1)
    (h : LittleHolder L 3 ν) (hp : ∀ z, 0 < h z) :
    Function.Injective (stokesOp L η ν hν₀.le hν₁.le h hp) := by
  rw [injective_iff_map_eq_zero]
  intro s hs
  let hP := h.val
  let hh := hP.property.1
  have hc0 : Continuous hP := continuous_coinduced_dom.mpr hh.continuous
  have hAug := isAugmentedStokesSolution_of_stokesOp (η := η) hν₀.le hν₁.le h hp s
  rw [hs] at hAug
  have hZeroRHS :
      pushPeriodicField L hP hh hp (0 : TubeVel L 0 ν).1 = 0 ∧
      pushPeriodicField L hP hh hp (0 : TubePres L 1 ν).1 = 0 ∧
      wallFieldOfProfile L (0 : WallProfile L ν) = 0 := by
    refine ⟨?_, ?_, ?_⟩
    · funext q
      change pushPeriodicField L hP hh hp (0 : TubeVel L 0 ν).1 q = 0
      dsimp [pushPeriodicField]
      split_ifs <;> rfl
    · funext q
      change pushPeriodicField L hP hh hp (0 : TubePres L 1 ν).1 q = 0
      dsimp [pushPeriodicField]
      split_ifs <;> rfl
    · funext q
      change wallFieldOfProfile L (0 : WallProfile L ν) q = 0
      have h0prof : ∀ z, (0 : HolderProfile L 1 ν) z = 0 := fun _ => rfl
      dsimp [wallFieldOfProfile]
      split_ifs <;> simp [h0prof]
  have hAug0 : IsAugmentedStokesSolution η hP 0 0 0 0
      (pushPeriodicField L hP hh hp s.1.1)
      (pushPeriodicField L hP hh hp s.2.1.1) s.2.2 := by
    have hAug' : IsAugmentedStokesSolution η hP
        (pushPeriodicField L hP hh hp (0 : TubeVel L 0 ν).1)
        (pushPeriodicField L hP hh hp (0 : TubePres L 1 ν).1)
        (wallFieldOfProfile L (0 : WallProfile L ν)) 0
        (pushPeriodicField L hP hh hp s.1.1)
        (pushPeriodicField L hP hh hp s.2.1.1) s.2.2 := hAug
    rw [hZeroRHS.1, hZeroRHS.2.1, hZeroRHS.2.2] at hAug'
    exact hAug'
  have hzV : HasClosedTubeHolder L hP 0 ν (0 : Velocity L) := by
    obtain ⟨C, _, hPull⟩ := hasClosedTubeHolder_pushPeriodicField (L := L) (h := hP) hh hp
      (k := 0) (by norm_num) hν₀.le hν₁.le (F := Cartesian)
    rw [← hZeroRHS.1]
    exact (hPull (0 : TubeVel L 0 ν).1).1
  have hzP : HasClosedTubeHolder L hP 1 ν (0 : Pressure L) := by
    obtain ⟨C, _, hPull⟩ := hasClosedTubeHolder_pushPeriodicField (L := L) (h := hP) hh hp
      (k := 1) (by norm_num) hν₀.le hν₁.le (F := ℝ)
    rw [← hZeroRHS.2.1]
    exact (hPull (0 : TubePres L 1 ν).1).1
  have hzW : HasWallHolder L hP 1 ν (0 : PeriodicSpace L → Cartesian) := by
    rw [← hZeroRHS.2.2]
    exact hasWallHolder_wallFieldOfProfile (L := L) hp hν₀.le hν₁.le (0 : WallProfile L ν)
  have hzVEq : VelocityO2EquivariantOn (closure (tube hP)) (0 : Velocity L) := by
    intro q _
    refine ⟨fun θ => ?_, ?_⟩
    · ext i; fin_cases i <;> simp [rotateCartesian]
    · ext i; fin_cases i <;> simp
  have hzPEq : ScalarO2InvariantOn (closure (tube hP)) (0 : Pressure L) :=
    fun _ _ => ⟨fun _ => rfl, rfl⟩
  have hzWEq : VelocityO2EquivariantOn (surface hP) (0 : PeriodicSpace L → Cartesian) := by
    intro q _
    refine ⟨fun θ => ?_, ?_⟩
    · ext i; fin_cases i <;> simp [rotateCartesian]
    · ext i; fin_cases i <;> simp
  have hSol0 : IsAugmentedStokesSolution η hP 0 0 0 0 (0 : Velocity L) (0 : Pressure L) 0 := by
    refine ⟨contDiffOn_const, contDiffOn_const, contDiffOn_const, continuousOn_const,
      hzVEq, hzPEq, ?_, ?_, ?_, ?_⟩
    · intro x hx
      have hOpen := isOpen_liftedTube hc0
      have hLap : InnerProductSpace.laplacianWithin (0 : Cartesian → Cartesian) (liftedTube hP) x = 0 := by
        rw [InnerProductSpace.laplacianWithin_eq_iteratedFDerivWithin_orthonormalBasis _
            hOpen.uniqueDiffOn hx (EuclideanSpace.basisFun (Fin 3) ℝ), Finset.sum_eq_zero]
        intro i _
        have hZeroC : (0 : Cartesian → Cartesian) = Function.const Cartesian (0 : Cartesian) := rfl
        have hIt : iteratedFDeriv ℝ 2 (Function.const Cartesian (0 : Cartesian)) x = 0 :=
          congrFun (iteratedFDeriv_const_of_ne (by decide : (2 : ℕ) ≠ 0) (0 : Cartesian)) x
        rw [hZeroC, iteratedFDerivWithin_of_isOpen 2 hOpen hx, hIt]
        simp
      have hGrad : gradientWithin (0 : Cartesian → ℝ) (liftedTube hP) x = 0 := by
        unfold gradientWithin
        have hZeroR : (0 : Cartesian → ℝ) = Function.const Cartesian (0 : ℝ) := rfl
        have hFd : fderiv ℝ (Function.const Cartesian (0 : ℝ)) x = 0 := fderiv_const_apply (0 : ℝ)
        rw [hZeroR, fderivWithin_of_isOpen hOpen hx, hFd]
        simp
      change (-η) • InnerProductSpace.laplacianWithin (0 : Cartesian → Cartesian) (liftedTube hP) x +
          gradientWithin (0 : Cartesian → ℝ) (liftedTube hP) x =
          (0 : Cartesian → Cartesian) x + (0 : ℝ) • EuclideanSpace.single 2 1
      rw [hLap, hGrad]; simp
    · intro x hx
      have hOpen := isOpen_liftedTube hc0
      have hZeroC : (0 : Cartesian → Cartesian) = Function.const Cartesian (0 : Cartesian) := rfl
      have hFd : fderiv ℝ (Function.const Cartesian (0 : Cartesian)) x = 0 :=
        fderiv_const_apply (0 : Cartesian)
      change divergenceOf (fderivWithin ℝ (0 : Cartesian → Cartesian) (liftedTube hP) x) =
        (0 : Cartesian → ℝ) x
      rw [hZeroC, fderivWithin_of_isOpen hOpen hx, hFd]
      simp [divergenceOf]
    · intro x hxS
      have hUniqueCl : UniqueDiffOn ℝ (liftedClosedTube hP) :=
        uniqueDiffOn_liftedClosedTube hc0 hp ((hh.of_le (by norm_num)).differentiable one_ne_zero)
      change stress η 0 (fderivWithin ℝ (0 : Cartesian → Cartesian) (liftedClosedTube hP) x) _ = 0
      have hCl : x ∈ liftedClosedTube hP := frontier_subset_closure hxS
      have hFd0 : fderivWithin ℝ (0 : Cartesian → Cartesian) (liftedClosedTube hP) x = 0 := by
        rw [show (0 : Cartesian → Cartesian) = Function.const Cartesian (0 : Cartesian) from rfl]
        exact (hasFDerivWithinAt_const (𝕜 := ℝ) (0 : Cartesian) x (liftedClosedTube hP)).fderivWithin
          (hUniqueCl x hCl)
      rw [hFd0]
      ext i; simp [stress, strain]
    · change (∫ x in fundamentalTube hP, (0 : ℝ)) = 0
      simp
  obtain ⟨C, U, P, Λ, _, hMain, _, _⟩ := hL2 L η hη 0 ν hν₀ hν₁ hP hp
  obtain ⟨_, _, _, _, hUniq⟩ := hMain 0 0 0 0 hzV hzVEq hzP hzPEq hzW hzWEq
  obtain ⟨⟨hU1, hP1⟩, hL1⟩ := hUniq _ _ _
    ((hasClosedTubeHolder_pushPeriodicField (F := Cartesian) hh hp (by norm_num)
      hν₀.le hν₁.le).choose_spec.2 s.1.1).1
    ((hasClosedTubeHolder_pushPeriodicField (F := ℝ) hh hp (by norm_num)
      hν₀.le hν₁.le).choose_spec.2 s.2.1.1).1
    hAug0
  obtain ⟨⟨hU0, hP0⟩, hL0⟩ := hUniq 0 0 0
    (by
      obtain ⟨_, _, hPull⟩ := hasClosedTubeHolder_pushPeriodicField (L := L) (h := hP) hh hp
        (k := 2) (by norm_num) hν₀.le hν₁.le (F := Cartesian)
      have hZ2 : pushPeriodicField L hP hh hp (0 : TubeVel L 2 ν).1 = 0 := by
        funext q; dsimp [pushPeriodicField]; split_ifs <;> rfl
      rw [← hZ2]
      exact (hPull (0 : TubeVel L 2 ν).1).1)
    hzP hSol0
  have huZero : s.1 = 0 := tubeVel_eq_zero_of_val_eq_zero fun y => by
    have hyPhi : graphMap hP hh.continuous hp y.1 ∈ liftedClosedTube hP :=
      (graphMap_mem_liftedClosedTube_iff hh.continuous hp y.1).mpr y.2
    have hProj : periodicProjection L (graphMap hP hh.continuous hp y.1) ∈ closure (tube hP) := hyPhi
    have h1 := hU1 hProj
    have h0 := hU0 hProj
    have hSym : (⟨(graphMap hP hh.continuous hp).symm (graphMap hP hh.continuous hp y.1),
        (graphMap_symm_mem_cylinderClosure_iff hh.continuous hp _).mpr hyPhi⟩ : ↥cylinderClosure) = y :=
      Subtype.ext ((graphMap hP hh.continuous hp).symm_apply_apply y.1)
    calc tubeVal s.1.1 y
      _ = tubeVal s.1.1 ⟨(graphMap hP hh.continuous hp).symm (graphMap hP hh.continuous hp y.1),
            (graphMap_symm_mem_cylinderClosure_iff hh.continuous hp _).mpr hyPhi⟩ :=
          congrArg (tubeVal s.1.1) hSym.symm
      _ = liftField L (pushPeriodicField L hP hh hp s.1.1) (graphMap hP hh.continuous hp y.1) :=
          (liftField_pushPeriodicField hh hp s.1.1 hyPhi).symm
      _ = (0 : Cartesian) := h1.trans h0.symm
  have hpZero : s.2.1 = 0 := tubePres_eq_zero_of_val_eq_zero fun y => by
    have hyPhi : graphMap hP hh.continuous hp y.1 ∈ liftedClosedTube hP :=
      (graphMap_mem_liftedClosedTube_iff hh.continuous hp y.1).mpr y.2
    have hProj : periodicProjection L (graphMap hP hh.continuous hp y.1) ∈ closure (tube hP) := hyPhi
    have h1 := hP1 hProj
    have h0 := hP0 hProj
    have hSym : (⟨(graphMap hP hh.continuous hp).symm (graphMap hP hh.continuous hp y.1),
        (graphMap_symm_mem_cylinderClosure_iff hh.continuous hp _).mpr hyPhi⟩ : ↥cylinderClosure) = y :=
      Subtype.ext ((graphMap hP hh.continuous hp).symm_apply_apply y.1)
    calc tubeVal s.2.1.1 y
      _ = tubeVal s.2.1.1 ⟨(graphMap hP hh.continuous hp).symm (graphMap hP hh.continuous hp y.1),
            (graphMap_symm_mem_cylinderClosure_iff hh.continuous hp _).mpr hyPhi⟩ :=
          congrArg (tubeVal s.2.1.1) hSym.symm
      _ = liftField L (pushPeriodicField L hP hh hp s.2.1.1) (graphMap hP hh.continuous hp y.1) :=
          (liftField_pushPeriodicField hh hp s.2.1.1 hyPhi).symm
      _ = (0 : ℝ) := h1.trans h0.symm
  have hlZero : s.2.2 = 0 := hL1.trans hL0.symm
  exact Prod.ext huZero (Prod.ext hpZero hlZero)

theorem stokesOp_surjective_of_lemma02 (hL2 : Lemma02Statement.statement)
    (hη : 0 < η) (hν₀ : 0 < ν) (hν₁ : ν < 1)
    (h : LittleHolder L 3 ν) (hp : ∀ z, 0 < h z) :
    Function.Surjective (stokesOp L η ν hν₀.le hν₁.le h hp) := by
  rintro ⟨f₀, d₀, w₀, c₀⟩
  let hP := h.val
  let hh := hP.property.1
  let fPhys := pushPeriodicField L hP hh hp f₀.1
  let dPhys := pushPeriodicField L hP hh hp d₀.1
  let bPhys := wallFieldOfProfile L w₀
  have hfH : HasClosedTubeHolder L hP 0 ν fPhys :=
    ((hasClosedTubeHolder_pushPeriodicField (F := Cartesian) hh hp (k := 0) (by norm_num)
      hν₀.le hν₁.le).choose_spec.2 f₀.1).1
  have hfEq : VelocityO2EquivariantOn (closure (tube hP)) fPhys :=
    velocityO2EquivariantOn_pushPeriodicField hh hp f₀
  have hdH : HasClosedTubeHolder L hP 1 ν dPhys :=
    ((hasClosedTubeHolder_pushPeriodicField (F := ℝ) hh hp (k := 1) (by norm_num)
      hν₀.le hν₁.le).choose_spec.2 d₀.1).1
  have hdEq : ScalarO2InvariantOn (closure (tube hP)) dPhys :=
    scalarO2InvariantOn_pushPeriodicField hh hp d₀
  have hbH : HasWallHolder L hP 1 ν bPhys :=
    hasWallHolder_wallFieldOfProfile hp hν₀.le hν₁.le w₀
  have hbEq : VelocityO2EquivariantOn (surface hP) bPhys :=
    velocityO2EquivariantOn_wallFieldOfProfile L hP w₀
  obtain ⟨_, U, P, Λ, _, hMain, _, _⟩ := hL2 L η hη 0 ν hν₀ hν₁ hP hp
  obtain ⟨hU, hP', hSol, _, _⟩ := hMain fPhys dPhys bPhys c₀ hfH hfEq hdH hdEq hbH hbEq
  obtain ⟨_, _, hPullU⟩ := exists_pullToTubeVel (L := L) hh hp (k := 2) (by norm_num) hν₀.le hν₁.le
  obtain ⟨u, huVal, _⟩ := hPullU hU hSol.velocityEquivariant
  obtain ⟨_, _, hPullP⟩ := exists_pullToTubePres (L := L) hh hp (k := 1) (by norm_num) hν₀.le hν₁.le
  obtain ⟨p, hpVal, _⟩ := hPullP hP' hSol.pressureInvariant
  refine ⟨(u, p, Λ fPhys dPhys bPhys c₀), ?_⟩
  refine stokesOp_eq_of_eqOn hν₀.le hν₁.le hp (u, p, Λ fPhys dPhys bPhys c₀) ?_ ?_ hSol
  · intro x hx
    let y : ↥cylinderClosure :=
      ⟨(graphMap hP hh.continuous hp).symm x,
        (graphMap_symm_mem_cylinderClosure_iff hh.continuous hp x).mpr hx⟩
    rw [liftField_pushPeriodicField hh hp u.1 hx, huVal y]
    change liftField L (U fPhys dPhys bPhys c₀) (graphMap hP hh.continuous hp y.1) = _
    rw [(graphMap hP hh.continuous hp).apply_symm_apply x]
  · intro x hx
    let y : ↥cylinderClosure :=
      ⟨(graphMap hP hh.continuous hp).symm x,
        (graphMap_symm_mem_cylinderClosure_iff hh.continuous hp x).mpr hx⟩
    rw [liftField_pushPeriodicField hh hp p.1 hx, hpVal y]
    change liftField L (P fPhys dPhys bPhys c₀) (graphMap hP hh.continuous hp y.1) = _
    rw [(graphMap hP hh.continuous hp).apply_symm_apply x]

theorem stokesOp_bijective_of_lemma02 (hL2 : Lemma02Statement.statement)
    (hη : 0 < η) (hν₀ : 0 < ν) (hν₁ : ν < 1)
    (h : LittleHolder L 3 ν) (hp : ∀ z, 0 < h z) :
    Function.Bijective (stokesOp L η ν hν₀.le hν₁.le h hp) :=
  ⟨stokesOp_injective_of_lemma02 hL2 hη hν₀ hν₁ h hp,
   stokesOp_surjective_of_lemma02 hL2 hη hν₀ hν₁ h hp⟩

/-- Invertible bounded linear isomorphism `stokesOpEquiv` obtained via Banach's
open mapping theorem from `Lemma02Statement.statement`. -/
def stokesOpEquiv (hL2 : Lemma02Statement.statement)
    (hη : 0 < η) (hν₀ : 0 < ν) (hν₁ : ν < 1)
    (h : LittleHolder L 3 ν) (hp : ∀ z, 0 < h z) :
    SolSpace L ν ≃L[ℝ] DataSpace L ν :=
  ContinuousLinearEquiv.ofBijective
    (stokesOp L η ν hν₀.le hν₁.le h hp)
    (LinearMap.ker_eq_bot.mpr (stokesOp_injective_of_lemma02 hL2 hη hν₀ hν₁ h hp))
    (LinearMap.range_eq_top.mpr (stokesOp_surjective_of_lemma02 hL2 hη hν₀ hν₁ h hp))

private theorem zero_lt_volume_real_fundamentalTube {h : AddCircle L → ℝ}
    (hc : Continuous h) (hp : ∀ z, 0 < h z) :
    0 < volume.real (fundamentalTube h) := by
  have hL : 0 < L := Fact.out
  have hcLift : Continuous (liftCircle L h) := hc.comp (AddCircle.continuous_mk' L)
  obtain ⟨zMin, _, hzMin⟩ := isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.mpr hL.le)
    hcLift.continuousOn
  let r₀ : ℝ := liftCircle L h zMin
  have hr₀ : 0 < r₀ := hp (zMin : AddCircle L)
  let δ : ℝ := r₀ / 2
  have hδ : 0 < δ := half_pos hr₀
  let equiv := WithLp.equiv 2 (Fin 3 → ℝ)
  have hPres : MeasurePreserving equiv (volume : Measure Cartesian) (volume : Measure (Fin 3 → ℝ)) :=
    PiLp.volume_preserving_ofLp (Fin 3)
  let smallBox : Set (Fin 3 → ℝ) :=
    Set.pi Set.univ fun i => match i with | 0 => Set.Ioo (-δ) δ | 1 => Set.Ioo (-δ) δ | 2 => Set.Ioo 0 L
  obtain ⟨zMax, _, hzMax⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr hL.le)
    hcLift.continuousOn
  have hMaxPer : ∀ z : ℝ, liftCircle L h z ≤ liftCircle L h zMax := by
    intro z
    let m : ℤ := ⌊z / L⌋
    let z' : ℝ := z - m • L
    have hz'_mem : z' ∈ Set.Icc 0 L := by
      have hdiv : (m : ℝ) ≤ z / L ∧ z / L < (m : ℝ) + 1 := ⟨Int.floor_le _, Int.lt_floor_add_one _⟩
      have h1 : (m : ℝ) * L ≤ z := (le_div_iff₀ hL).mp hdiv.1
      have h2 : z < ((m : ℝ) + 1) * L := (div_lt_iff₀ hL).mp hdiv.2
      constructor <;> [dsimp [z']; dsimp [z']]
      · rw [zsmul_eq_mul]; linarith
      · rw [zsmul_eq_mul]; linarith
    have hzEq : liftCircle L h z = liftCircle L h z' := by
      rw [show z = z' + m • L by dsimp [z']; ring]
      simp [liftCircle]
    rw [hzEq]
    exact hzMax hz'_mem
  let R : ℝ := liftCircle L h zMax
  let bigBox' : Set (Fin 3 → ℝ) :=
    Set.pi Set.univ fun i => match i with
      | 0 => Set.Icc (-R) R | 1 => Set.Icc (-R) R | 2 => Set.Icc 0 L
  have hSubSmall : equiv ⁻¹' smallBox ⊆ fundamentalTube h := by
    intro x hx
    have hx0 : x 0 ∈ Set.Ioo (-δ) δ := hx 0 (Set.mem_univ 0)
    have hx1 : x 1 ∈ Set.Ioo (-δ) δ := hx 1 (Set.mem_univ 1)
    have hx2 : x 2 ∈ Set.Ioo 0 L := hx 2 (Set.mem_univ 2)
    have h0sq : x 0 ^ 2 < δ ^ 2 := sq_lt_sq' hx0.1 hx0.2
    have h1sq : x 1 ^ 2 < δ ^ 2 := sq_lt_sq' hx1.1 hx1.2
    have hMin : r₀ ≤ liftCircle L h (x 2) := hzMin ⟨hx2.1.le, hx2.2.le⟩
    have hRsq : 2 * δ ^ 2 < r₀ ^ 2 := by dsimp [δ]; nlinarith [sq_pos_of_pos hr₀]
    have hxRad : x 0 ^ 2 + x 1 ^ 2 < liftCircle L h (x 2) ^ 2 :=
      (add_lt_add h0sq h1sq).trans ((hRsq.trans_eq' (by ring)).trans_le
        (sq_le_sq₀ hr₀.le (hp _).le |>.mpr hMin))
    refine ⟨?_, Set.Ioo_subset_Ico_self hx2⟩
    change ‖(periodicProjection L x).1‖ < h (x 2 : AddCircle L)
    rw [← sq_lt_sq₀ (norm_nonneg _) (hp _).le, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    exact hxRad
  have hSubBig : fundamentalTube h ⊆ equiv ⁻¹' bigBox' := by
    intro x hx
    have hNorm : ‖(periodicProjection L x).1‖ ≤ R := (hx.1 : ‖(periodicProjection L x).1‖ < h _).le.trans (hMaxPer (x 2))
    intro i _
    fin_cases i
    · change x 0 ∈ Set.Icc (-R) R
      have h0 : |x 0| ≤ R := by
        have h0' := (PiLp.norm_apply_le (periodicProjection L x).1 0).trans hNorm
        simpa [periodicProjection, Real.norm_eq_abs] using h0'
      exact abs_le.mp h0
    · change x 1 ∈ Set.Icc (-R) R
      have h1 : |x 1| ≤ R := by
        have h1' := (PiLp.norm_apply_le (periodicProjection L x).1 1).trans hNorm
        simpa [periodicProjection, Real.norm_eq_abs] using h1'
      exact abs_le.mp h1
    · exact Set.Ico_subset_Icc_self hx.2
  have hMeasSmall : MeasurableSet smallBox :=
    MeasurableSet.univ_pi fun i => by fin_cases i <;> exact measurableSet_Ioo
  have hMeasBig : MeasurableSet bigBox' :=
    MeasurableSet.univ_pi fun i => by fin_cases i <;> exact measurableSet_Icc
  have hVolPos : 0 < volume (fundamentalTube h) := by
    have hSmallPos : 0 < volume smallBox := by
      rw [volume_pi, Measure.pi_pi, Fin.prod_univ_three]
      dsimp only [smallBox]
      simp only [Real.volume_Ioo, sub_zero]
      exact ENNReal.mul_pos
        (ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (by linarith)).ne'
          (ENNReal.ofReal_pos.mpr (by linarith)).ne').ne'
        (ENNReal.ofReal_pos.mpr hL).ne'
    rw [← hPres.measure_preimage hMeasSmall.nullMeasurableSet] at hSmallPos
    exact lt_of_lt_of_le hSmallPos (measure_mono hSubSmall)
  have hVolFin : volume (fundamentalTube h) < ⊤ := by
    have hBigFin : volume bigBox' < ⊤ := by
      rw [volume_pi, Measure.pi_pi, lt_top_iff_ne_top]
      exact ENNReal.prod_ne_top fun i _ => by fin_cases i <;> simp [Real.volume_Icc]
    rw [← hPres.measure_preimage hMeasBig.nullMeasurableSet] at hBigFin
    exact lt_of_le_of_lt (measure_mono hSubBig) hBigFin
  exact ENNReal.toReal_pos hVolPos.ne' hVolFin.ne

theorem lagrange_zero_of_capillaryLoad (hν₀ : 0 ≤ ν) (hν₁ : ν ≤ 1)
    {h : LittleHolder L 3 ν} (hp : ∀ z, 0 < h z) (s : SolSpace L ν)
    (hs : stokesOp L η ν hν₀ hν₁ h hp s = capillaryLoad L γ ν hν₀ hν₁ h hp) :
    s.2.2 = 0 := by
  have hL : 0 < L := Fact.out
  let hP := h.val
  let hh := hP.property.1
  have hh2 : ContDiff ℝ 2 (liftCircle L hP) := hh.of_le (by norm_num)
  have hc0 : Continuous hP := continuous_coinduced_dom.mpr hh.continuous
  have hOpenU : IsOpen (liftedTube hP) := isOpen_liftedTube hc0
  have hAug := isAugmentedStokesSolution_of_stokesOp (η := η) hν₀ hν₁ h hp s
  rw [hs] at hAug
  let capW := (capillaryLoad L γ ν hν₀ hν₁ h hp).2.2.1
  let bCap := wallFieldOfProfile L capW
  have hbCont : ContinuousOn (wallPullback L hP bCap) Set.univ := by
    have hEq : wallPullback L hP bCap = fun q : ℝ × ℝ =>
        WithLp.toLp 2 ![liftCircle L capW.1 q.2 * Real.cos q.1,
          liftCircle L capW.1 q.2 * Real.sin q.1, liftCircle L capW.2 q.2] :=
      funext fun q => wallFieldOfProfile_wallPullback L hP hp capW q.1 q.2
    rw [hEq]
    refine ((PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp (continuous_pi fun i => ?_)).continuousOn
    fin_cases i
    · exact (capW.1.property.1.continuous.comp continuous_snd).mul
        (Real.continuous_cos.comp continuous_fst)
    · exact (capW.1.property.1.continuous.comp continuous_snd).mul
        (Real.continuous_sin.comp continuous_fst)
    · exact capW.2.property.1.continuous.comp continuous_snd
  let ψ : PeriodicSpace L → Cartesian := fun _ => e2
  let f_tot : Velocity L := fun _ => s.2.2 • e2
  have hCap0 : (capillaryLoad L γ ν hν₀ hν₁ h hp).1 = 0 := rfl
  have hCap1 : (capillaryLoad L γ ν hν₀ hν₁ h hp).2.1 = 0 := rfl
  have hMom : ∀ x ∈ liftedTube hP,
      (-η) • InnerProductSpace.laplacianWithin (liftField L (pushPeriodicField L hP hh hp s.1.1))
          (liftedTube hP) x +
        gradientWithin (liftField L (pushPeriodicField L hP hh hp s.2.1.1)) (liftedTube hP) x =
        liftField L f_tot x := by
    intro x hx
    have hM : (-η) • InnerProductSpace.laplacianWithin
          (liftField L (pushPeriodicField L hP hh hp s.1.1)) (liftedTube hP) x +
        gradientWithin (liftField L (pushPeriodicField L hP hh hp s.2.1.1)) (liftedTube hP) x =
        liftField L (pushPeriodicField L hP hh hp (0 : TubeVel L 0 ν).1) x +
          s.2.2 • EuclideanSpace.single 2 1 := by
      simpa only [hCap0] using hAug.momentum x hx
    have hf0 : liftField L (pushPeriodicField L hP hh hp (0 : TubeVel L 0 ν).1) x = 0 := by
      have hxCl : x ∈ liftedClosedTube hP :=
        (liftedClosedTube_eq_closure hc0 hp).symm ▸ subset_closure hx
      rw [liftField_pushPeriodicField hh hp (0 : TubeVel L 0 ν).1 hxCl]
      rfl
    rw [hf0, zero_add] at hM
    exact hM
  have hDiv0 : ∀ x ∈ liftedTube hP,
      divergenceOf (fderivWithin ℝ (liftField L (pushPeriodicField L hP hh hp s.1.1))
        (liftedTube hP) x) = liftField L (0 : Pressure L) x := by
    intro x hx
    have hD : divergenceOf (fderivWithin ℝ (liftField L (pushPeriodicField L hP hh hp s.1.1))
        (liftedTube hP) x) =
        liftField L (pushPeriodicField L hP hh hp (0 : TubePres L 1 ν).1) x := by
      simpa only [hCap1] using hAug.incompressible x hx
    have hd0 : liftField L (pushPeriodicField L hP hh hp (0 : TubePres L 1 ν).1) x = 0 := by
      have hxCl : x ∈ liftedClosedTube hP :=
        (liftedClosedTube_eq_closure hc0 hp).symm ▸ subset_closure hx
      rw [liftField_pushPeriodicField hh hp (0 : TubePres L 1 ν).1 hxCl]
      rfl
    rw [hd0] at hD
    exact hD
  have hIBP := stress_ibp_on_fundamentalTube hh2 hp η hAug.velocityInterior hAug.velocityClosure
    hAug.pressureInterior hAug.pressureClosure (d := (0 : Pressure L)) contDiffOn_const
    (dGrad := fun _ => (0 : Cartesian)) continuousOn_const
    (fun x hx => by
      unfold gradientWithin
      rw [fderivWithin_of_isOpen hOpenU hx]
      have hZeroF : liftField L (0 : Pressure L) = Function.const Cartesian (0 : ℝ) := rfl
      rw [hZeroF, fderiv_const]
      simp)
    (f_tot := f_tot) continuousOn_const hMom hDiv0
    (b := bCap) hbCont
    (fun x hx => hAug.traction x hx) (ψ := ψ) (contDiffOn_const (c := e2))
  have hLHS : (∫ x in fundamentalTube hP,
      AppC.Lemma02Stress.frobeniusPairing
        (stress η (liftField L (pushPeriodicField L hP hh hp s.2.1.1) x)
          (fderivWithin ℝ (liftField L (pushPeriodicField L hP hh hp s.1.1)) (liftedTube hP) x))
        (fderivWithin ℝ (liftField L ψ) (liftedTube hP) x)) = 0 := by
    refine setIntegral_eq_zero_of_forall_eq_zero fun x hx => ?_
    have hPsiF : liftField L ψ = Function.const Cartesian e2 := rfl
    have hFdPsi : fderivWithin ℝ (Function.const Cartesian e2) (liftedTube hP) x = 0 :=
      (hasFDerivAt_const e2 x).hasFDerivWithinAt.fderivWithin (hOpenU.uniqueDiffWithinAt hx.1)
    rw [hPsiF, hFdPsi]
    simp [AppC.Lemma02Stress.frobeniusPairing]
  have hVol : (∫ x in fundamentalTube hP, ⟪liftField L f_tot x - η • (0 : Cartesian), liftField L ψ x⟫_ℝ) =
      volume.real (fundamentalTube hP) * s.2.2 := by
    have hFun : (fun x : Cartesian =>
        ⟪liftField L f_tot x - η • (0 : Cartesian), liftField L ψ x⟫_ℝ) = fun _ => s.2.2 := by
      funext x
      change ⟪s.2.2 • e2 - η • (0 : Cartesian), e2⟫_ℝ = s.2.2
      simp only [e2, smul_zero, sub_zero, real_inner_smul_left,
        EuclideanSpace.inner_single_left, map_one, PiLp.single_apply, Fin.isValue,
        ↓reduceIte, mul_one]
    rw [hFun, setIntegral_const, smul_eq_mul]
  have hDeriv1 : ContDiff ℝ 1 (deriv (liftCircle L hP)) :=
    (contDiff_succ_iff_deriv (n := 1)).mp hh2 |>.2.2
  let w : ℝ → ℝ := fun z => Real.sqrt (1 + deriv (liftCircle L hP) z ^ 2)
  have hw_pos : ∀ z, 0 < w z := fun z => Real.sqrt_pos.mpr (by positivity)
  have hw_cont : Continuous w := (continuous_const.add (hDeriv1.continuous.pow 2)).sqrt
  have hCapDeriv (z : ℝ) :
      HasDerivAt (fun x => liftCircle L hP x / w x)
        (deriv (liftCircle L hP) z *
          (w z - liftCircle L hP z * (deriv (deriv (liftCircle L hP)) z / w z)) / w z ^ 2) z := by
    have hd1 : HasDerivAt (liftCircle L hP) (deriv (liftCircle L hP) z) z :=
      (hh2.differentiable (by norm_num) z).hasDerivAt
    have hd2 : HasDerivAt (deriv (liftCircle L hP)) (deriv (deriv (liftCircle L hP)) z) z :=
      (hDeriv1.differentiable one_ne_zero z).hasDerivAt
    have hwD : HasDerivAt w
        ((0 + 2 * deriv (liftCircle L hP) z ^ 1 * deriv (deriv (liftCircle L hP)) z) /
          (2 * w z)) z :=
      ((hasDerivAt_const z (1 : ℝ)).add (hd2.pow 2)).sqrt
        (ne_of_gt (add_pos_of_pos_of_nonneg zero_lt_one (sq_nonneg _)))
    refine (hd1.div hwD (hw_pos z).ne').congr_deriv ?_
    have hne : w z ≠ 0 := (hw_pos z).ne'
    field_simp [hne]
    ring
  have hCapDerivCont : Continuous (fun z => deriv (liftCircle L hP) z *
      (w z - liftCircle L hP z * (deriv (deriv (liftCircle L hP)) z / w z)) / w z ^ 2) :=
    (hDeriv1.continuous.mul
      (hw_cont.sub (hh2.continuous.mul (hDeriv1.continuous_deriv_one.div hw_cont
        fun z => (hw_pos z).ne')))).div (hw_cont.pow 2) fun z => pow_ne_zero 2 (hw_pos z).ne'
  have hWall : AppA.Lemma05Statement.tubeWallPairing L hP (liftField L bCap) (liftField L ψ) = 0 := by
    unfold AppA.Lemma05Statement.tubeWallPairing
    have hInner (z : ℝ) :
        (∫ θ in Set.Ico 0 (2 * Real.pi),
          ⟪liftField L bCap (AppA.Lemma05Statement.tubeWallPoint L hP (WithLp.toLp 2 ![θ, z])),
            liftField L ψ (AppA.Lemma05Statement.tubeWallPoint L hP (WithLp.toLp 2 ![θ, z]))⟫_ℝ *
            (liftCircle L hP z * Real.sqrt (1 + deriv (liftCircle L hP) z ^ 2))) =
          (2 * Real.pi) * (liftCircle L capW.2 z * (liftCircle L hP z * w z)) := by
      have hFun : (fun θ : ℝ =>
          ⟪liftField L bCap (AppA.Lemma05Statement.tubeWallPoint L hP (WithLp.toLp 2 ![θ, z])),
            liftField L ψ (AppA.Lemma05Statement.tubeWallPoint L hP (WithLp.toLp 2 ![θ, z]))⟫_ℝ *
            (liftCircle L hP z * Real.sqrt (1 + deriv (liftCircle L hP) z ^ 2))) =
          fun _ => liftCircle L capW.2 z * (liftCircle L hP z * w z) := by
        funext θ
        have hPt : AppA.Lemma05Statement.tubeWallPoint L hP (WithLp.toLp 2 ![θ, z]) =
            wallParam (liftCircle L hP) θ z := by
          ext i; fin_cases i <;> simp [AppA.Lemma05Statement.tubeWallPoint, wallParam]
        rw [hPt]
        change ⟪wallPullback L hP bCap (θ, z), e2⟫_ℝ * (liftCircle L hP z * w z) = _
        rw [wallFieldOfProfile_wallPullback L hP hp capW θ z]
        have he2 : ⟪(WithLp.toLp 2 ![liftCircle L capW.1 z * Real.cos θ,
            liftCircle L capW.1 z * Real.sin θ, liftCircle L capW.2 z] : Cartesian), e2⟫_ℝ =
            liftCircle L capW.2 z := by
          rw [PiLp.inner_apply]; simp [e2, RCLike.inner_apply]
        rw [he2]
      rw [hFun, setIntegral_const, smul_eq_mul]
      have hVol2pi : volume.real (Set.Ico (0 : ℝ) (2 * Real.pi)) = 2 * Real.pi := by
        rw [Measure.real_def, Real.volume_Ico, sub_zero, ENNReal.toReal_ofReal (by positivity)]
      rw [hVol2pi]
    simp_rw [hInner]
    rw [restrict_Ico_eq_restrict_Ioc, ← intervalIntegral.integral_of_le hL.le,
      intervalIntegral.integral_const_mul]
    have hEqInt : (∫ z in (0 : ℝ)..L, liftCircle L capW.2 z * (liftCircle L hP z * w z)) =
        ∫ z in (0 : ℝ)..L, γ * (deriv (liftCircle L hP) z *
          (w z - liftCircle L hP z * (deriv (deriv (liftCircle L hP)) z / w z)) / w z ^ 2) := by
      refine intervalIntegral.integral_congr fun z _ => ?_
      have hCap2 : liftCircle L capW.2 z = γ * deriv (liftCircle L hP) z *
          ((liftCircle L hP z)⁻¹ * ((1 + deriv (liftCircle L hP) z ^ 2) ^ (-(1 / 2 : ℝ)) *
            (1 + deriv (liftCircle L hP) z ^ 2) ^ (-(1 / 2 : ℝ))) -
            deriv (deriv (liftCircle L hP)) z *
              (((1 + deriv (liftCircle L hP) z ^ 2) ^ (-(1 / 2 : ℝ)) *
                  (1 + deriv (liftCircle L hP) z ^ 2) ^ (-(1 / 2 : ℝ))) *
                ((1 + deriv (liftCircle L hP) z ^ 2) ^ (-(1 / 2 : ℝ)) *
                  (1 + deriv (liftCircle L hP) z ^ 2) ^ (-(1 / 2 : ℝ))))) := by
        dsimp only [capW, capillaryLoad, capillaryLoadOfCoeffs]
        rw [liftCircle_holder1_smul, liftCircle_mul1CLM, liftCircle_holder1_sub,
          liftCircle_mul1CLM, liftCircle_mul1CLM, liftCircle_mul1CLM,
          liftCircle_mul1CLM, liftCircle_mul1CLM,
          liftCircle_holder1InvBase, dhToHolder1_apply, d2hToHolder1_apply,
          liftCircle_holder1NormalPowBase]
        ring
      rw [hCap2]
      have hN2 : w z ^ 2 = 1 + deriv (liftCircle L hP) z ^ 2 := Real.sq_sqrt (by positivity)
      have hHalf : (1 + deriv (liftCircle L hP) z ^ 2) ^ (-(1 / 2 : ℝ)) = (w z)⁻¹ := by
        rw [Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow]
      rw [hHalf]
      have hne : w z ≠ 0 := (hw_pos z).ne'
      have hpne : liftCircle L hP z ≠ 0 := (hp (z : AddCircle L)).ne'
      field_simp [hne, hpne]
    rw [hEqInt, intervalIntegral.integral_const_mul]
    have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun z _ => hCapDeriv z)
      (hCapDerivCont.intervalIntegrable 0 L)
    rw [hFTC]
    have hPerH : liftCircle L hP L = liftCircle L hP 0 := by
      simpa using liftCircle_periodic hP.val 0
    have hPerD : deriv (liftCircle L hP) L = deriv (liftCircle L hP) 0 := by
      have hFunPer : (fun x => liftCircle L hP (x + L)) = liftCircle L hP :=
        funext (liftCircle_periodic hP.val)
      have hD : deriv (fun x => liftCircle L hP (x + L)) 0 = deriv (liftCircle L hP) (0 + L) :=
        deriv_comp_add_const _ L 0
      simpa [hFunPer, zero_add] using hD.symm
    simp [w, hPerH, hPerD]
  rw [hLHS, hVol, hWall, add_zero] at hIBP
  have hVtPos := zero_lt_volume_real_fundamentalTube hc0 hp
  rcases mul_eq_zero.mp hIBP.symm with h0 | h0
  · exact absurd h0 hVtPos.ne'
  · exact h0

theorem classicalStokes_of_stokesOp (hν₀ : 0 ≤ ν) (hν₁ : ν ≤ 1)
    {h : LittleHolder L 3 ν} (hp : ∀ z, 0 < h z) (s : SolSpace L ν)
    (hs : stokesOp L η ν hν₀ hν₁ h hp s = capillaryLoad L γ ν hν₀ hν₁ h hp) :
    let hP : HolderProfile L 3 ν := h.val
    let hh : ContDiff ℝ 3 (liftCircle L hP) := hP.property.1
    ClassicalStokes η γ hP
      (pushPeriodicField L hP hh hp s.1.1)
      (pushPeriodicField L hP hh hp s.2.1.1) := by
  intro hP hh
  have hc0 : Continuous hP := continuous_coinduced_dom.mpr hh.continuous
  have hAug := isAugmentedStokesSolution_of_stokesOp (η := η) hν₀ hν₁ h hp s
  have hl0 : s.2.2 = 0 := lagrange_zero_of_capillaryLoad hν₀ hν₁ hp s hs
  rw [hs, hl0] at hAug
  have hCap0 : (capillaryLoad L γ ν hν₀ hν₁ h hp).1 = 0 := rfl
  have hCap1 : (capillaryLoad L γ ν hν₀ hν₁ h hp).2.1 = 0 := rfl
  refine ⟨hAug.velocityInterior, hAug.velocityClosure, hAug.pressureInterior, hAug.pressureClosure,
    axisymmetricOn_of_velocityO2EquivariantOn hAug.velocityEquivariant,
    swirlFreeOn_of_velocityO2EquivariantOn_closure_tube hAug.velocityEquivariant,
    ?_, ?_, ?_, hAug.axialIntegral⟩
  · intro x hx
    have hM : (-η) • InnerProductSpace.laplacianWithin
          (liftField L (pushPeriodicField L hP hh hp s.1.1)) (liftedTube hP) x +
        gradientWithin (liftField L (pushPeriodicField L hP hh hp s.2.1.1)) (liftedTube hP) x =
        liftField L (pushPeriodicField L hP hh hp (0 : TubeVel L 0 ν).1) x +
          (0 : ℝ) • EuclideanSpace.single 2 1 := by
      simpa only [hCap0] using hAug.momentum x hx
    have hf0 : liftField L (pushPeriodicField L hP hh hp (0 : TubeVel L 0 ν).1) x = 0 := by
      have hxCl : x ∈ liftedClosedTube hP :=
        (liftedClosedTube_eq_closure hc0 hp).symm ▸ subset_closure hx
      rw [liftField_pushPeriodicField hh hp (0 : TubeVel L 0 ν).1 hxCl]
      rfl
    rw [hf0, zero_smul, add_zero] at hM
    exact hM
  · intro x hx
    have hD : divergenceOf (fderivWithin ℝ (liftField L (pushPeriodicField L hP hh hp s.1.1))
        (liftedTube hP) x) =
        liftField L (pushPeriodicField L hP hh hp (0 : TubePres L 1 ν).1) x := by
      simpa only [hCap1] using hAug.incompressible x hx
    have hd0 : liftField L (pushPeriodicField L hP hh hp (0 : TubePres L 1 ν).1) x = 0 := by
      have hxCl : x ∈ liftedClosedTube hP :=
        (liftedClosedTube_eq_closure hc0 hp).symm ▸ subset_closure hx
      rw [liftField_pushPeriodicField hh hp (0 : TubePres L 1 ν).1 hxCl]
      rfl
    rw [hd0] at hD
    exact hD
  · intro x hxS
    dsimp only
    have hT : stress η (liftField L (pushPeriodicField L hP hh hp s.2.1.1) x)
        (fderivWithin ℝ (liftField L (pushPeriodicField L hP hh hp s.1.1)) (liftedClosedTube hP) x)
        (outwardNormal hP (periodicProjection L x).1 (x 2)) =
        liftField L (wallFieldOfProfile L (capillaryLoad L γ ν hν₀ hν₁ h hp).2.2.1) x :=
      hAug.traction x hxS
    rw [hT]
    let capW := (capillaryLoad L γ ν hν₀ hν₁ h hp).2.2.1
    let r := liftCircle L hP (x 2)
    have hrpos : 0 < r := hp (x 2 : AddCircle L)
    have hxRad : periodicProjection L x ∈ radiusGraph hP := by
      rw [← surface_eq_radiusGraph hc0 hp]; exact hxS
    have hxNorm : ‖(periodicProjection L x).1‖ = r := hxRad
    let dhv := deriv (liftCircle L hP) (x 2)
    let w := Real.sqrt (1 + dhv ^ 2)
    have hwpos : 0 < w := Real.sqrt_pos.mpr (by positivity)
    have hKap : curvature hP (x 2) =
        ((liftCircle L hP (x 2))⁻¹ * w⁻¹ ^ 2 - deriv (deriv (liftCircle L hP)) (x 2) * w⁻¹ ^ 4) * w := by
      unfold curvature
      have hw2 : w ^ 2 = 1 + dhv ^ 2 := Real.sq_sqrt (by positivity)
      have hrDef : r = liftCircle L hP (x 2) := rfl
      rw [← hrDef]
      have hne : w ≠ 0 := hwpos.ne'
      have hrne : r ≠ 0 := hrpos.ne'
      field_simp [hne, hrne]
      rw [show w ^ 3 = w * w ^ 2 by ring, hw2]
      ring
    change wallFieldOfProfile L capW (periodicProjection L x) =
      (-γ * curvature hP (x 2)) • outwardNormal hP (periodicProjection L x).1 (x 2)
    dsimp only [wallFieldOfProfile]
    rw [hxNorm]
    simp only [hrpos.ne', ↓reduceIte, periodicProjection]
    have hW0 : liftCircle L capW.1 (x 2) = (-γ * curvature hP (x 2)) / w := by
      rw [hKap]
      have hCap1 : liftCircle L capW.1 (x 2) = (-γ) * ((liftCircle L hP (x 2))⁻¹ *
          ((1 + deriv (liftCircle L hP) (x 2) ^ 2) ^ (-(1 / 2 : ℝ)) *
            (1 + deriv (liftCircle L hP) (x 2) ^ 2) ^ (-(1 / 2 : ℝ))) -
          deriv (deriv (liftCircle L hP)) (x 2) *
            (((1 + deriv (liftCircle L hP) (x 2) ^ 2) ^ (-(1 / 2 : ℝ)) *
                (1 + deriv (liftCircle L hP) (x 2) ^ 2) ^ (-(1 / 2 : ℝ))) *
              ((1 + deriv (liftCircle L hP) (x 2) ^ 2) ^ (-(1 / 2 : ℝ)) *
                (1 + deriv (liftCircle L hP) (x 2) ^ 2) ^ (-(1 / 2 : ℝ))))) := by
        dsimp only [capW, capillaryLoad, capillaryLoadOfCoeffs]
        rw [liftCircle_holder1_smul, liftCircle_holder1_sub,
          liftCircle_mul1CLM, liftCircle_mul1CLM, liftCircle_mul1CLM,
          liftCircle_mul1CLM, liftCircle_mul1CLM,
          liftCircle_holder1InvBase, d2hToHolder1_apply, liftCircle_holder1NormalPowBase]
      rw [hCap1]
      have hHalf : (1 + deriv (liftCircle L hP) (x 2) ^ 2) ^ (-(1 / 2 : ℝ)) = w⁻¹ := by
        rw [Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow]
      rw [hHalf]
      have hne : w ≠ 0 := hwpos.ne'
      field_simp [hne]
    have hW2 : liftCircle L capW.2 (x 2) = (-γ * curvature hP (x 2)) * (-dhv / w) := by
      have hEq : liftCircle L capW.2 (x 2) = -dhv * liftCircle L capW.1 (x 2) := by
        have hCap1' : liftCircle L capW.1 (x 2) = (-γ) * ((liftCircle L hP (x 2))⁻¹ *
            ((1 + deriv (liftCircle L hP) (x 2) ^ 2) ^ (-(1 / 2 : ℝ)) *
              (1 + deriv (liftCircle L hP) (x 2) ^ 2) ^ (-(1 / 2 : ℝ))) -
            deriv (deriv (liftCircle L hP)) (x 2) *
              (((1 + deriv (liftCircle L hP) (x 2) ^ 2) ^ (-(1 / 2 : ℝ)) *
                  (1 + deriv (liftCircle L hP) (x 2) ^ 2) ^ (-(1 / 2 : ℝ))) *
                ((1 + deriv (liftCircle L hP) (x 2) ^ 2) ^ (-(1 / 2 : ℝ)) *
                  (1 + deriv (liftCircle L hP) (x 2) ^ 2) ^ (-(1 / 2 : ℝ))))) := by
          dsimp only [capW, capillaryLoad, capillaryLoadOfCoeffs]
          rw [liftCircle_holder1_smul, liftCircle_holder1_sub,
            liftCircle_mul1CLM, liftCircle_mul1CLM, liftCircle_mul1CLM,
            liftCircle_mul1CLM, liftCircle_mul1CLM,
            liftCircle_holder1InvBase, d2hToHolder1_apply, liftCircle_holder1NormalPowBase]
        have hCap2' : liftCircle L capW.2 (x 2) = γ * deriv (liftCircle L hP) (x 2) *
            ((liftCircle L hP (x 2))⁻¹ * ((1 + deriv (liftCircle L hP) (x 2) ^ 2) ^ (-(1 / 2 : ℝ)) *
              (1 + deriv (liftCircle L hP) (x 2) ^ 2) ^ (-(1 / 2 : ℝ))) -
              deriv (deriv (liftCircle L hP)) (x 2) *
                (((1 + deriv (liftCircle L hP) (x 2) ^ 2) ^ (-(1 / 2 : ℝ)) *
                    (1 + deriv (liftCircle L hP) (x 2) ^ 2) ^ (-(1 / 2 : ℝ))) *
                  ((1 + deriv (liftCircle L hP) (x 2) ^ 2) ^ (-(1 / 2 : ℝ)) *
                    (1 + deriv (liftCircle L hP) (x 2) ^ 2) ^ (-(1 / 2 : ℝ))))) := by
          dsimp only [capW, capillaryLoad, capillaryLoadOfCoeffs]
          rw [liftCircle_holder1_smul, liftCircle_mul1CLM, liftCircle_holder1_sub,
            liftCircle_mul1CLM, liftCircle_mul1CLM, liftCircle_mul1CLM,
            liftCircle_mul1CLM, liftCircle_mul1CLM,
            liftCircle_holder1InvBase, dhToHolder1_apply, d2hToHolder1_apply,
            liftCircle_holder1NormalPowBase]
          ring
        rw [hCap1', hCap2']
        dsimp only [dhv]
        ring
      rw [hEq, hW0]
      ring
    ext i; fin_cases i
    · simp only [outwardNormal, Matrix.cons_val_zero, PiLp.smul_apply, smul_eq_mul]
      change liftCircle L capW.1 (x 2) * (x 0 / r) = (-γ * curvature hP (x 2)) * ((x 0 / r) / w)
      rw [hW0]; ring
    · simp only [outwardNormal, Matrix.cons_val_one, PiLp.smul_apply, smul_eq_mul]
      change liftCircle L capW.1 (x 2) * (x 1 / r) = (-γ * curvature hP (x 2)) * ((x 1 / r) / w)
      rw [hW0]; ring
    · simp only [outwardNormal, Matrix.cons_val, PiLp.smul_apply, smul_eq_mul]
      change liftCircle L capW.2 (x 2) = (-γ * curvature hP (x 2)) * (-dhv / w)
      exact hW2

/-- Solution of the pulled-back augmented Stokes operator yields a classical Stokes solution
whose lifted fields belong to `HasClosedTubeHolder` of orders `(2, 1)`. -/
theorem classicalStokes_with_closedTubeHolder (hν₀ : 0 ≤ ν) (hν₁ : ν ≤ 1)
    {h : LittleHolder L 3 ν} (hp : ∀ z, 0 < h z) (s : SolSpace L ν)
    (hs : stokesOp L η ν hν₀ hν₁ h hp s = capillaryLoad L γ ν hν₀ hν₁ h hp) :
    HasClosedTubeHolder L h.val 2 ν (pushPeriodicField L h.val h.val.property.1 hp s.1.1) ∧
    HasClosedTubeHolder L h.val 1 ν (pushPeriodicField L h.val h.val.property.1 hp s.2.1.1) ∧
    ClassicalStokes η γ h.val
      (pushPeriodicField L h.val h.val.property.1 hp s.1.1)
      (pushPeriodicField L h.val h.val.property.1 hp s.2.1.1) :=
  ⟨((hasClosedTubeHolder_pushPeriodicField (F := Cartesian) h.val.property.1 hp le_rfl hν₀ hν₁).choose_spec.2 s.1.1).1,
    ((hasClosedTubeHolder_pushPeriodicField (F := ℝ) h.val.property.1 hp (by norm_num) hν₀ hν₁).choose_spec.2 s.2.1.1).1,
    classicalStokes_of_stokesOp hν₀ hν₁ hp s hs⟩

end PullbackStokesEquiv

end

end DropFormation.Manuscript.S07.Prop01PullbackStokesOp
