import DropFormation.Definitions.LittleHolderEstimates
import DropFormation.Manuscript.S07.Lemma03DyadicHolder
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Vanishing high blocks in the little Hölder space

Smooth profiles have one additional derivative, so their scaled high dyadic
blocks tend to zero. The uniform classical Hölder estimate passes this
property to the closure of the smooth profiles.
-/

open Filter
open scoped Topology ContDiff

namespace DropFormation.Manuscript.S07.Lemma03LittleDyadicHolder

open Lemma03DyadicHolder

private theorem norm_highDyadicBlock_scaled_le_geometric {L α : ℝ} {k : ℕ}
    (g : HolderProfile L k 1) (n : ℕ) (x : AddCircle L) :
    ((2 : ℝ) ^ n) ^ ((k : ℝ) + α) * ‖highDyadicBlock n g.val x‖ ≤
      (((2 : ℝ) ^ (α - 1)) ^ n) * (highKernelMoment ((k : ℝ) + 1) * ‖g‖) := by
  let N : ℝ := (2 : ℝ) ^ n
  let s : ℝ := (k : ℝ) + α
  let q : ℝ := (2 : ℝ) ^ (α - 1)
  let M : ℝ := highKernelMoment ((k : ℝ) + 1)
  have hN : 0 < N := by dsimp [N]; positivity
  have hpow : N ^ (α - 1) = q ^ n := by
    dsimp [N, q]
    rw [← Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 2), mul_comm (n : ℝ),
      Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2)]
  have hexp : s + -((k : ℝ) + 1) = α - 1 := by dsimp [s]; ring
  have hscale : N ^ s * N ^ (-((k : ℝ) + 1)) = q ^ n := by
    rw [← Real.rpow_add hN, hexp, hpow]
  calc
    _ ≤ N ^ s * (N ^ (-((k : ℝ) + 1)) * M * ‖g‖) :=
      mul_le_mul_of_nonneg_left (norm_highDyadicBlock_le_holder zero_le_one le_rfl g n x)
        (Real.rpow_nonneg hN.le _)
    _ = (N ^ s * N ^ (-((k : ℝ) + 1))) * (M * ‖g‖) := by ac_rfl
    _ = _ := by rw [hscale]

private theorem eventually_scaled_norm_highDyadicBlock_lt_of_holder_one {L α : ℝ} {k : ℕ}
    (hα₁ : α < 1) (g : HolderProfile L k 1) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ x : AddCircle L,
      ((2 : ℝ) ^ n) ^ ((k : ℝ) + α) * ‖highDyadicBlock n g.val x‖ < ε := by
  let B : ℝ := highKernelMoment ((k : ℝ) + 1) * ‖g‖
  let q : ℝ := (2 : ℝ) ^ (α - 1)
  have hq₀ : 0 ≤ q := Real.rpow_nonneg (by norm_num) _
  have hq₁ : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (sub_neg.mpr hα₁)
  have hdecay : Tendsto (fun n : ℕ => q ^ n * B) atTop (𝓝 0) := by
    simpa only [zero_mul] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one hq₀ hq₁).mul_const B
  exact (hdecay.eventually (gt_mem_nhds hε)).mono
    (fun n hn x => (norm_highDyadicBlock_scaled_le_geometric (α := α) g n x).trans_lt hn)

private theorem highKernelMoment_mul_sub_lt_half {L α : ℝ} {k : ℕ}
    (f g : HolderProfile L k α) {ε : ℝ}
    (hfg : dist f g < ε / (2 * (highKernelMoment ((k : ℝ) + α) + 1))) :
    highKernelMoment ((k : ℝ) + α) * ‖f - g‖ < ε / 2 := by
  let M : ℝ := highKernelMoment ((k : ℝ) + α)
  have hM : 0 ≤ M := highKernelMoment_nonneg _
  rw [dist_eq_norm] at hfg
  change M * ‖f - g‖ < ε / 2
  calc
    _ ≤ (M + 1) * ‖f - g‖ :=
      mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
    _ < (M + 1) * (ε / (2 * (M + 1))) :=
      mul_lt_mul_of_pos_left hfg (by positivity)
    _ = _ := by field_simp

set_option maxHeartbeats 1000000 in
private theorem exists_holder_one_near_littleHolder {L α : ℝ} {k : ℕ}
    (hL : 0 < L) (f : LittleHolder L k α) {δ : ℝ} (hδ : 0 < δ) :
    ∃ g : HolderProfile L k α, ∃ g₁ : HolderProfile L k 1,
      g₁.val = g.val ∧ (holderEDist L k α f.val.val g.val).toReal < δ := by
  obtain ⟨g, hg, hfg⟩ := (mem_closure_smoothHolderProfiles_iff f.val).mp f.property δ hδ
  have hg' : ContDiff ℝ (k + 1 : ℕ) (liftCircle L g.val) := hg.of_le (by simp)
  let g₁ : HolderProfile L k 1 :=
    HolderProfile.ofContDiffSucc hL zero_le_one le_rfl hg'
  have hval : g₁.val = g.val :=
    HolderProfile.ofContDiffSucc_val hL zero_le_one le_rfl hg'
  exact ⟨g, g₁, hval, hfg⟩

private theorem eventually_scaled_norm_highDyadicBlock_lt_of_near {L α : ℝ} {k : ℕ}
    (hα : 0 ≤ α) (hα₁ : α < 1) (f g : HolderProfile L k α)
    (g₁ : HolderProfile L k 1) (hval : g₁.val = g.val) {ε : ℝ}
    (hε : 0 < ε) (hsmall : highKernelMoment ((k : ℝ) + α) * ‖f - g‖ < ε / 2) :
    ∀ᶠ n : ℕ in atTop, ∀ x : AddCircle L,
      ((2 : ℝ) ^ n) ^ ((k : ℝ) + α) * ‖highDyadicBlock n f.val x‖ < ε := by
  have he := eventually_scaled_norm_highDyadicBlock_lt_of_holder_one hα₁ g₁
    (show 0 < ε / 2 by positivity)
  rw [hval] at he
  filter_upwards [he] with n hn x
  let w : ℝ := ((2 : ℝ) ^ n) ^ ((k : ℝ) + α)
  have hw : 0 ≤ w := Real.rpow_nonneg (pow_nonneg (by norm_num) _) _
  have hplus : highDyadicBlock n f.val x =
      highDyadicBlock n (f - g).val x + highDyadicBlock n g.val x := by
    rw [highDyadicBlock_sub, sub_add_cancel]
  change w * ‖highDyadicBlock n f.val x‖ < ε
  calc
    _ ≤ w * ‖highDyadicBlock n (f - g).val x‖ + w * ‖highDyadicBlock n g.val x‖ := by
      rw [hplus, ← mul_add]
      exact mul_le_mul_of_nonneg_left (norm_add_le _ _) hw
    _ < highKernelMoment ((k : ℝ) + α) * ‖f - g‖ + ε / 2 :=
      add_lt_add_of_le_of_lt (scaled_norm_highDyadicBlock_le_holder hα hα₁.le (f - g) n x)
        (hn x)
    _ ≤ ε := by linarith

/-- For a little Hölder profile the scaled high blocks tend to zero
uniformly in the point of evaluation. -/
theorem eventually_scaled_norm_highDyadicBlock_lt_of_littleHolder {L α : ℝ} {k : ℕ}
    (hL : 0 < L) (hα : 0 ≤ α) (hα₁ : α < 1) (f : LittleHolder L k α)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ x : AddCircle L,
      ((2 : ℝ) ^ n) ^ ((k : ℝ) + α) * ‖highDyadicBlock n f.val.val x‖ < ε := by
  let M : ℝ := highKernelMoment ((k : ℝ) + α)
  have hM : 0 ≤ M := highKernelMoment_nonneg _
  have hden : 0 < 2 * (M + 1) := by positivity
  obtain ⟨g, g₁, hval, hdist⟩ :=
    exists_holder_one_near_littleHolder hL f (div_pos hε hden)
  have hdist' : dist f.val g < ε / (2 * (M + 1)) := by
    simpa only [holderProfile_dist] using hdist
  exact eventually_scaled_norm_highDyadicBlock_lt_of_near hα hα₁ f.val g g₁ hval hε
    (highKernelMoment_mul_sub_lt_half f.val g hdist')

end DropFormation.Manuscript.S07.Lemma03LittleDyadicHolder
