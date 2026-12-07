import DropFormation.Manuscript.AppD.Lemma02FixedForceClosure
import DropFormation.Manuscript.AppD.Lemma02ShapePartitions
import DropFormation.Manuscript.S06.Prop01HolderCalculus

/-!
# Localizing the fixed-force shape derivatives

On the inner interval a remote direction contributes through the Stokes
velocity alone. A partition with only inner directions uses its full
graded weight.
-/

namespace DropFormation.Manuscript.AppD.Lemma02LocalizedPartitions

open Set
open scoped BigOperators
open AppC.Prop01RemoteGraphVelocity (WindowPerturbation)
open AppC.Prop01HolderRestriction
open S06.Prop01HolderCalculus (HolderBound)
open AppG.ExteriorShiftPartitions
open Lemma02FixedForceClosure Lemma02ShapePartitions

noncomputable section

private local instance {k : ℕ} {α M : ℝ} :
    SeminormedAddCommGroup (LineSupportedHolderProfile k α M) :=
  (lineSupportedHolderSubmodule k α M).seminormedAddCommGroup

private local instance {k : ℕ} {α M : ℝ} :
    NormedSpace ℝ (LineSupportedHolderProfile k α M) :=
  (lineSupportedHolderSubmodule k α M).normedSpace

/-- The interval norm in C.1(c) transfers directly to the actual
fixed-force closure derivative on the observation interval. -/
theorem remote_closure_holderBound {α M a b θ B : ℝ}
    (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) (hab : a ≤ b)
    {V : WindowPerturbation α M → LineHolderProfile 1 α} {w : WindowPerturbation α M} {n : ℕ}
    (hn : 0 < n) (hw : ‖w‖ < 1 / 48) (hV : ContDiffAt ℝ n V w)
    (v : Fin n → WindowPerturbation α M) (i : Fin n)
    (hi : ∀ z ∈ Icc a b, (v i).onReal z = 0)
    (hRemote : ‖restrictLineHolder hab hα₀ hα₁ (iteratedFDeriv ℝ n V w v)‖ ≤ B) :
    HolderBound (Icc a b) α (6 * B) (6 * B)
      (iteratedFDeriv ℝ n (closureShape hα₀ hα₁ θ V) w v).onReal := by
  let q := restrictLineHolder hab hα₀ hα₁ (iteratedFDeriv ℝ n V w v)
  have hB : 0 ≤ B := (norm_nonneg q).trans hRemote
  have hQ : HolderBound (Icc a b) α B B q.onReal := by
    refine ⟨hB, hB, fun z _ => (q.abs_apply_le z).trans hRemote, ?_⟩
    intro x _ y _
    have h := q.abs_topJet_sub_le y x
    simp only [iteratedDeriv_zero] at h
    exact h.trans (mul_le_mul_of_nonneg_right hRemote (Real.rpow_nonneg (abs_nonneg _) _))
  have hEq : EqOn (fun z => 6 * q.onReal z)
      (iteratedFDeriv ℝ n (closureShape hα₀ hα₁ θ V) w v).onReal (Icc a b) := by
    intro z hz
    rw [iteratedFDeriv_closureShape_onReal_of_direction_zero hα₀ hα₁ θ hn hw hV v z i (hi z hz)]
    dsimp only [q]
    rw [restrictLineHolder_apply_of_mem hab hα₀ hα₁ _ hz]
  simpa only [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 6)] using (hQ.scale 6).congr hEq

/-- The exterior part of the derivative of order four gains the
eighth power on the observation interval. -/
theorem remote_top_closure_holderBound {α M a b θ u P rate A : ℝ}
    (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) (hab : a ≤ b)
    {V : WindowPerturbation α M → LineHolderProfile 1 α} {w : WindowPerturbation α M}
    (hw : ‖w‖ < 1 / 48) (hV : ContDiffAt ℝ 1 V w) (v : WindowPerturbation α M)
    (hZero : ∀ z ∈ Icc a b, v.onReal z = 0) (hP : 0 ≤ P) (hRate : 0 ≤ rate)
    (hv : ‖v‖ ≤ 1) (hSmall : P * rate ≤ A * u ^ (8 : ℕ))
    (hRemote : ‖restrictLineHolder hab hα₀ hα₁ (fderiv ℝ V w v)‖ ≤ P * rate * ‖v‖) :
    HolderBound (Icc a b) α (6 * (A * u ^ (8 : ℕ))) (6 * (A * u ^ (8 : ℕ)))
      (fderiv ℝ (closureShape hα₀ hα₁ θ V) w v).onReal := by
  have hBound := hRemote.trans ((mul_le_of_le_one_right (mul_nonneg hP hRate) hv).trans hSmall)
  simpa only [iteratedFDeriv_one_apply] using remote_closure_holderBound hα₀ hα₁ hab
    (θ := θ) (B := A * u ^ (8 : ℕ)) (by decide : 0 < 1) hw hV (fun _ : Fin 1 => v) 0
    hZero (by simpa only [iteratedFDeriv_one_apply] using hBound)

/-- The estimate for a selected set of partitions is applied to the
actual pointwise evaluation of the closure shape derivatives. -/
theorem abs_closure_partition_sum_le {α M θ u C P x : ℝ} {j : ℕ}
    (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
    {V : WindowPerturbation α M → LineHolderProfile 1 α} {w : WindowPerturbation α M}
    (parts : Finset (OrderedFinpartition j))
    (direction inner outer : ℕ → WindowPerturbation α M)
    (hu : u ∈ Icc (0 : ℝ) 1) (hC : 1 ≤ C) (hP : 0 ≤ P) (hj : j ≤ 5)
    (hSplit : ∀ p ∈ parts, ∀ i : Fin p.length,
      direction (p.partSize i) = inner (p.partSize i) + outer (p.partSize i))
    (hAll : ∀ p ∈ parts, ‖iteratedFDeriv ℝ p.length (closureShape hα₀ hα₁ θ V) w‖ ≤ P)
    (hInner : ∀ p ∈ parts, ∀ i : Fin p.length,
      ‖inner (p.partSize i)‖ ≤ C * u ^ p.partSize i)
    (hNorm : ∀ p ∈ parts, ∀ i : Fin p.length,
      ‖inner (p.partSize i)‖ ≤ 1 ∧ ‖outer (p.partSize i)‖ ≤ 1)
    (hRemote : ∀ p ∈ parts, ∀ S : Finset (Fin p.length), S ≠ Finset.univ →
      let v := S.piecewise (fun i => inner (p.partSize i)) (fun i => outer (p.partSize i))
      |(iteratedFDeriv ℝ p.length (closureShape hα₀ hα₁ θ V) w v).onReal x| ≤
        P * u ^ (10 : ℕ) * ∏ i, ‖v i‖) :
    |∑ p ∈ parts, (iteratedFDeriv ℝ p.length (closureShape hα₀ hα₁ θ V) w
      (fun i => direction (p.partSize i))).onReal x| ≤ (parts.card : ℝ) * (2 * C) ^ j * P * u ^ j := by
  let G := closureShape hα₀ hα₁ θ V
  let ev : LineHolderProfile 1 α →L[ℝ] ℝ := LineHolderProfile.eval x
  let D (p : OrderedFinpartition j) :
      ContinuousMultilinearMap ℝ (fun _ : Fin p.length => WindowPerturbation α M) ℝ :=
    ev.compContinuousMultilinearMap (iteratedFDeriv ℝ p.length G w)
  have hEv : ‖ev‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun f => ?_
    simpa only [ev, LineHolderProfile.eval_apply, Real.norm_eq_abs, one_mul] using f.abs_apply_le x
  have hOp (p : OrderedFinpartition j) (hp : p ∈ parts) : ‖D p‖ ≤ P := by
    calc
      _ ≤ ‖ev‖ * ‖iteratedFDeriv ℝ p.length G w‖ := ev.norm_compContinuousMultilinearMap_le _
      _ ≤ 1 * ‖iteratedFDeriv ℝ p.length G w‖ :=
        mul_le_mul_of_nonneg_right hEv (norm_nonneg (iteratedFDeriv ℝ p.length G w))
      _ ≤ P := by simpa only [one_mul] using hAll p hp
  have h := norm_graded_partition_sum_le parts D direction inner outer hu hC hP hj hSplit hOp
    hInner hNorm (fun p hp S hS => by simpa only [D, ContinuousLinearMap.compContinuousMultilinearMap_coe,
      Function.comp_apply, ev, LineHolderProfile.eval_apply, Real.norm_eq_abs, G] using hRemote p hp S hS)
  simpa only [Real.norm_eq_abs, D, ContinuousLinearMap.compContinuousMultilinearMap_coe,
    Function.comp_apply, ev, LineHolderProfile.eval_apply, G] using h

end

end DropFormation.Manuscript.AppD.Lemma02LocalizedPartitions
