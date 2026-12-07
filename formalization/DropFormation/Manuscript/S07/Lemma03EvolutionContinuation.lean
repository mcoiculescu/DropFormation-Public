import DropFormation.Definitions.LittleHolderComplete
import DropFormation.Definitions.LittleHolderEstimates
import DropFormation.Manuscript.S07.Lemma03Continuation
import DropFormation.Manuscript.S07.Lemma03FrozenEvolution
import DropFormation.Manuscript.S07.Lemma03HilbertCommutator
import DropFormation.Manuscript.S07.Lemma03HolderProduct
import DropFormation.Manuscript.S07.Lemma03Statement
import DropFormation.Manuscript.S07.Prop01AxialDerivative
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Variable-coefficient continuation and freezing for Lemma 7.3

Proves the abstract maximal-regularity continuation theorem
`exists_unique_linearEvolution_of_principal_decomposition` for any bounded linear operator
`A : LittleHolder L 3 ν →L[ℝ] LittleHolder L 2 ν` admitting a principal-plus-transport-plus-remainder
decomposition

`A v = a_prof * negAbsDCLM v + b_prof * ∂_z v + rem v`

with `a_prof > 0` everywhere on `AddCircle L` and `‖rem v‖ ≤ ε ‖v‖ + C_ε ‖lowerAxialOrder v‖`.

Method (`proof-evolution.tex`, lines 227–264):
1. Smooth periodic partition of unity on `AddCircle L` with overlap at most `3` and a
   mesh-independent patching estimate `‖v‖ ≤ 24 * ⨆ i, ‖χ_i * v‖`.
2. Freezing coefficients along the straight segment `A_s = (1 - s) a_* (-|D|) + s A`,
   applying `norm_littleHolderMul_le_sharp`, `exists_interp_top_circleJet_le`,
   `commutator_negAbsD_mul_le`, and `exists_unique_frozenEvolution` to absorb top-order terms
   uniformly on a short time interval `[0, T₁]`.
3. Segment continuation (`exists_inverse_of_segment_estimate`) on the zero-initial path Banach
   space `C([0, T]; c^{3,ν}) ∩ C¹([0, T]; c^{2,ν})`, followed by gluing steps of length
   `≤ T₁` to cover every `0 ≤ T ≤ Tmax`.
-/

open Filter MeasureTheory Set
open scoped BigOperators ENNReal ContDiff Topology

namespace DropFormation.Manuscript.S07.Lemma03EvolutionContinuation

open Lemma03Continuation Lemma03FrozenCutoffModes Lemma03FrozenEvolution Lemma03FrozenMode Lemma03FrozenOperator
open Lemma03HilbertCommutator Lemma03HolderProduct Lemma03Statement Prop01AxialDerivative

noncomputable section

section PartitionAndAlgebra

variable {L α : ℝ} {k : ℕ}

private lemma dist_addCircle_le_abs_sub_zsmul (x y : ℝ) (m : ℤ) :
    dist (x : AddCircle L) (y : AddCircle L) ≤ |x - y - (m : ℝ) * L| := by
  rw [dist_eq_norm, ← QuotientAddGroup.mk_sub, QuotientAddGroup.norm_mk]
  have hmem : (m • L : ℝ) ∈ (AddSubgroup.zmultiples L : Set ℝ) :=
    AddSubgroup.zsmul_mem_zmultiples L m
  refine (Metric.infDist_le_dist_of_mem hmem).trans_eq ?_
  rw [Real.dist_eq, zsmul_eq_mul, sub_sub]

/-- Constant profile `c` in `LittleHolder L k α`. -/
def constLittleHolder (hL : 0 < L) (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) (k : ℕ) (c : ℝ) :
    LittleHolder L k α :=
  let hOne : HolderProfile L k α :=
    HolderProfile.ofContDiffSucc hL hα₀ hα₁
      (show ContDiff ℝ ((k + 1 : ℕ) : ℕ∞ω) (liftCircle L (fun _ : AddCircle L => (1 : ℝ))) from
        contDiff_const)
  c • ⟨hOne, subset_closure (show ContDiff ℝ (↑(⊤ : ℕ∞)) (liftCircle L hOne.val) from contDiff_const)⟩

@[simp]
theorem constLittleHolder_apply (hL : 0 < L) (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) (k : ℕ) (c : ℝ)
    (z : AddCircle L) :
    constLittleHolder hL hα₀ hα₁ k c z = c := by
  change c * (1 : ℝ) = c
  ring

@[simp]
theorem liftCircle_constLittleHolder (hL : 0 < L) (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) (k : ℕ) (c : ℝ)
    (z : ℝ) :
    liftCircle L (constLittleHolder hL hα₀ hα₁ k c).val.val z = c := by
  exact constLittleHolder_apply hL hα₀ hα₁ k c (z : AddCircle L)

private theorem abs_sub_le_norm_mul_dist {L α : ℝ} [Fact (0 < L)]
    {k : ℕ} (hk : 1 ≤ k) (f : LittleHolder L k α) (x y : ℝ) :
    |liftCircle L f.val.val x - liftCircle L f.val.val y| ≤
      ‖f‖ * dist (x : AddCircle L) (y : AddCircle L) := by
  let u : ℝ → ℝ := liftCircle L f.val.val
  have huPer : Function.Periodic u L := liftCircle_periodic f.val.val
  have hCD : ContDiff ℝ (1 : ℕ) u := f.val.property.1.of_le (by exact_mod_cast hk)
  have hDiff : Differentiable ℝ u := hCD.differentiable (by norm_num)
  have hdu : ∀ z, ‖deriv u z‖ ≤ ‖f‖ := fun z => by
    have hc := abs_circleJet_le_norm f.val hk z
    change |iteratedDeriv 1 u z| ≤ ‖f‖ at hc
    rwa [iteratedDeriv_one, ← Real.norm_eq_abs] at hc
  let n : ℤ := round (L⁻¹ * (x - y))
  have hshift : u (y + n • L) = u y := huPer.zsmul n y
  have hmv := Convex.norm_image_sub_le_of_norm_deriv_le (s := Set.univ) (f := u)
    (fun z _ => hDiff z) (fun z _ => hdu z) convex_univ (mem_univ (y + n • L)) (mem_univ x)
  have hdist : dist (x : AddCircle L) (y : AddCircle L) = ‖x - (y + n • L)‖ := by
    rw [dist_eq_norm, ← QuotientAddGroup.mk_sub, AddCircle.norm_eq, Real.norm_eq_abs,
      zsmul_eq_mul, sub_add_eq_sub_sub]
  rw [hshift, Real.norm_eq_abs, ← hdist] at hmv
  exact hmv

private noncomputable def patchBump (s x : ℝ) : ℝ :=
  Real.smoothTransition (2 * (1 - (x / s) ^ 2))

private theorem patchBump_contDiff (s : ℝ) : ContDiff ℝ (↑(⊤ : ℕ∞)) (patchBump s) :=
  Real.smoothTransition.contDiff.comp
    (contDiff_const.mul (contDiff_const.sub ((contDiff_id.div_const s).pow 2)))

private theorem patchBump_nonneg (s x : ℝ) : 0 ≤ patchBump s x :=
  Real.smoothTransition.nonneg _

private theorem patchBump_one_of_le {s x : ℝ} (hs : 0 < s) (hx : |x| ≤ s / 2) :
    patchBump s x = 1 := by
  refine Real.smoothTransition.one_of_one_le ?_
  have h1 : |x / s| ≤ 1 / 2 := by
    rw [abs_div, abs_of_pos hs, div_le_iff₀ hs]
    linarith
  have h2 : (x / s) ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
    rw [← sq_abs (x / s)]
    exact sq_le_sq' (by linarith [abs_nonneg (x / s)]) h1
  linarith

private theorem patchBump_zero_of_le {s x : ℝ} (hs : 0 < s) (hx : s ≤ |x|) :
    patchBump s x = 0 := by
  refine Real.smoothTransition.zero_of_nonpos ?_
  have h1 : 1 ≤ |x / s| := by
    rw [abs_div, abs_of_pos hs, le_div_iff₀ hs, one_mul]
    exact hx
  have h2 : (1 : ℝ) ^ 2 ≤ (x / s) ^ 2 := by
    rw [← sq_abs (x / s)]
    exact sq_le_sq' (by linarith) h1
  linarith

private noncomputable def patchBumpSum (L s c x : ℝ) : ℝ :=
  ∑' m : ℤ, patchBump s (x - c - m * L)

private theorem patchBump_eq_zero_of_large_int (hL : 0 < L) {s : ℝ} (hs : 0 < s) (c R x : ℝ)
    (hx : x ∈ Ioo (-R) R) {m : ℤ}
    (hm : m ∉ Finset.Icc (-(Int.ceil ((|R| + |c| + s) / L) + 1))
      (Int.ceil ((|R| + |c| + s) / L) + 1)) :
    patchBump s (x - c - m * L) = 0 := by
  let M : ℤ := Int.ceil ((|R| + |c| + s) / L) + 1
  have hm_abs : M < |m| := by
    rw [Finset.mem_Icc] at hm
    rcases le_or_gt 0 m with hm0 | hm0
    · rw [abs_of_nonneg hm0]
      by_contra hle; push Not at hle
      exact hm ⟨by linarith, hle⟩
    · rw [abs_of_neg hm0]
      by_contra hle; push Not at hle
      exact hm ⟨by linarith, by linarith⟩
  have hM_real : (|R| + |c| + s) / L < (M : ℝ) := by
    have hceil := Int.le_ceil ((|R| + |c| + s) / L)
    push_cast [M]
    linarith
  have hm_real : |R| + |c| + s < |(m : ℝ)| * L := by
    have hm1 : (M : ℝ) < |(m : ℝ)| := by exact_mod_cast hm_abs
    exact (div_lt_iff₀ hL).mp (hM_real.trans hm1)
  have hx_abs : |x| < |R| :=
    abs_lt.mpr ⟨(neg_le_neg (le_abs_self R)).trans_lt hx.1, hx.2.trans_le (le_abs_self R)⟩
  have hdist : s ≤ |x - c - (m : ℝ) * L| := by
    have h1 : |(m : ℝ) * L| - |x - c| ≤ |(x - c) - (m : ℝ) * L| :=
      (abs_sub_abs_le_abs_sub _ _).trans_eq (by rw [abs_sub_comm])
    have h2 : |x - c| ≤ |x| + |c| := abs_sub _ _
    have h3 : |(m : ℝ) * L| = |(m : ℝ)| * L := by rw [abs_mul, abs_of_pos hL]
    linarith
  exact patchBump_zero_of_le hs hdist

private theorem patchBumpSum_eq_finset (hL : 0 < L) {s : ℝ} (hs : 0 < s) (c R : ℝ) :
    ∃ M : ℤ, 0 ≤ M ∧ ∀ x ∈ Ioo (-R) R,
      patchBumpSum L s c x = ∑ m ∈ Finset.Icc (-M) M, patchBump s (x - c - m * L) := by
  let M : ℤ := Int.ceil ((|R| + |c| + s) / L) + 1
  have hMnn : 0 ≤ M := by
    have h1 : 0 ≤ (|R| + |c| + s) / L := div_nonneg (by positivity) hL.le
    have h2 : (0 : ℤ) ≤ Int.ceil ((|R| + |c| + s) / L) := Int.ceil_nonneg h1
    omega
  exact ⟨M, hMnn, fun x hx =>
    tsum_eq_sum fun m hm => patchBump_eq_zero_of_large_int hL hs c R x hx hm⟩

private theorem patchBumpSum_periodic (L s c : ℝ) :
    Function.Periodic (patchBumpSum L s c) L := by
  intro x
  unfold patchBumpSum
  refine ((Equiv.addRight (1 : ℤ)).tsum_eq
    (fun m : ℤ => patchBump s (x + L - c - (m : ℝ) * L))).symm.trans ?_
  refine tsum_congr fun m => ?_
  congr 1
  simp only [Equiv.coe_addRight, Int.cast_add, Int.cast_one]
  ring

private theorem patchBumpSum_contDiff (hL : 0 < L) {s : ℝ} (hs : 0 < s) (c : ℝ) :
    ContDiff ℝ (↑(⊤ : ℕ∞)) (patchBumpSum L s c) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  obtain ⟨M, _, hEq⟩ := patchBumpSum_eq_finset hL hs c (|x| + 1)
  have hx_mem : x ∈ Ioo (-(|x| + 1)) (|x| + 1) := by
    constructor <;> linarith [neg_abs_le x, le_abs_self x]
  have hEv : patchBumpSum L s c =ᶠ[𝓝 x]
      fun y => ∑ m ∈ Finset.Icc (-M) M, patchBump s (y - c - (m : ℝ) * L) := by
    filter_upwards [isOpen_Ioo.mem_nhds hx_mem] with y hy
    exact hEq y hy
  have hSum : ContDiff ℝ (↑(⊤ : ℕ∞))
      (fun y => ∑ m ∈ Finset.Icc (-M) M, patchBump s (y - c - (m : ℝ) * L)) :=
    ContDiff.sum fun m _ =>
      (patchBump_contDiff s).comp ((contDiff_id.sub contDiff_const).sub contDiff_const)
  exact hSum.contDiffAt.congr_of_eventuallyEq hEv

private theorem patchBumpSum_nonneg (s c x : ℝ) :
    0 ≤ patchBumpSum L s c x :=
  tsum_nonneg fun _ => patchBump_nonneg _ _

private theorem patchBumpSum_ge_term (hL : 0 < L) {s : ℝ} (hs : 0 < s) (c x : ℝ) (m : ℤ) :
    patchBump s (x - c - m * L) ≤ patchBumpSum L s c x := by
  let M : ℤ := Int.ceil ((|(|x| + 1)| + |c| + s) / L) + 1
  have hx_mem : x ∈ Ioo (-(|x| + 1)) (|x| + 1) := by
    constructor <;> linarith [neg_abs_le x, le_abs_self x]
  have hEq : patchBumpSum L s c x = ∑ n ∈ Finset.Icc (-M) M, patchBump s (x - c - n * L) :=
    tsum_eq_sum fun n hn => patchBump_eq_zero_of_large_int hL hs c (|x| + 1) x hx_mem hn
  rw [hEq]
  by_cases hm : m ∈ Finset.Icc (-M) M
  · exact Finset.single_le_sum (f := fun n : ℤ => patchBump s (x - c - (n : ℝ) * L))
      (fun _ _ => patchBump_nonneg _ _) hm
  · rw [patchBump_eq_zero_of_large_int hL hs c (|x| + 1) x hx_mem hm]
    exact Finset.sum_nonneg fun _ _ => patchBump_nonneg _ _

private theorem circleJet_sum_fin {L : ℝ} {k : ℕ} {ι : Type*} (S : Finset ι)
    (f : ι → AddCircle L → ℝ) (hf : ∀ i ∈ S, ContDiff ℝ k (liftCircle L (f i)))
    {j : ℕ} (hj : j ≤ k) (z : ℝ) :
    circleJet L j (∑ i ∈ S, f i) z = ∑ i ∈ S, circleJet L j (f i) z := by
  classical
  induction S using Finset.induction with
  | empty => simp [circleJet_zero]
  | insert i S hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    have hfi : ContDiff ℝ k (liftCircle L (f i)) := hf i (Finset.mem_insert_self i S)
    have hfS : ContDiff ℝ k (liftCircle L (∑ s ∈ S, f s)) := by
      have hfun : liftCircle L (∑ s ∈ S, f s) = fun x => ∑ s ∈ S, liftCircle L (f s) x :=
        funext fun x => Finset.sum_apply _ _ _
      rw [hfun]
      exact ContDiff.sum fun s hs => hf s (Finset.mem_insert_of_mem hs)
    have hAdd : circleJet L j (f i + ∑ s ∈ S, f s) z =
        circleJet L j (f i) z + circleJet L j (∑ s ∈ S, f s) z := by
      change iteratedDeriv j (liftCircle L (f i) + liftCircle L (∑ s ∈ S, f s)) z =
        iteratedDeriv j (liftCircle L (f i)) z + iteratedDeriv j (liftCircle L (∑ s ∈ S, f s)) z
      exact iteratedDeriv_add (hfi.contDiffAt.of_le (by exact_mod_cast hj))
        (hfS.contDiffAt.of_le (by exact_mod_cast hj))
    rw [hAdd, ih (fun s hs => hf s (Finset.mem_insert_of_mem hs))]

private theorem exists_smooth_periodic_partition_overlap
    (hL : 0 < L) (hα₀ : 0 < α) (hα₁ : α ≤ 1) (k : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (N : ℕ) (_ : 0 < N) (center : Fin N → ℝ) (χ : Fin N → LittleHolder L k α),
      (∀ i, ContDiff ℝ (↑(⊤ : ℕ∞)) (liftCircle L (χ i).val.val)) ∧
      (∀ i (x : AddCircle L), 0 ≤ χ i x) ∧
      (∀ (x : AddCircle L), (∑ i, χ i x) = 1) ∧
      (∀ i (x : AddCircle L), χ i x ≠ 0 → dist x (center i : AddCircle L) < δ) ∧
      (∀ v : LittleHolder L k α,
        ‖v‖ ≤ (3 * (k + 1 : ℝ) + 12) * ⨆ i : Fin N, ‖littleHolderMul hα₀.le hα₁ (χ i) v‖) := by
  let N : ℕ := Nat.ceil (L / (δ / 2)) + 4
  have hNpos : 0 < N := by positivity
  have hN4 : 4 ≤ N := by dsimp [N]; omega
  let s : ℝ := L / (N : ℝ)
  have hs_pos : 0 < s := div_pos hL (Nat.cast_pos.mpr hNpos)
  have hs_lt : s < δ / 2 := by
    rw [div_lt_iff₀ (Nat.cast_pos.mpr hNpos)]
    have hceil := Nat.le_ceil (L / (δ / 2))
    have h1 : L / (δ / 2) < (N : ℝ) := by
      have : (Nat.ceil (L / (δ / 2)) : ℝ) + 4 = N := by push_cast [N]; rfl
      linarith
    rwa [div_lt_iff₀ (half_pos hδ), mul_comm] at h1
  have h4s_le : 4 * s ≤ L := by
    dsimp [s]
    have hNreal : (4 : ℝ) ≤ N := by exact_mod_cast hN4
    rw [mul_div_assoc', div_le_iff₀ (Nat.cast_pos.mpr hNpos)]
    linarith [mul_le_mul_of_nonneg_left hNreal hL.le]
  let center : Fin N → ℝ := fun i => (i : ℝ) * s
  let ψ : Fin N → ℝ → ℝ := fun i x => patchBumpSum L s (center i) x
  let denom : ℝ → ℝ := fun x => ∑ i : Fin N, ψ i x
  have hdenom_ge_one : ∀ x : ℝ, 1 ≤ denom x := by
    intro x
    let m : ℤ := Int.floor (x / L)
    let y : ℝ := x - (m : ℝ) * L
    have hy₀ : 0 ≤ y := by
      dsimp [y, m]
      have h1 : (m : ℝ) * L ≤ x := (le_div_iff₀ hL).mp (Int.floor_le (x / L))
      linarith
    have hyL : y < L := by
      dsimp [y, m]
      have h1 : x < ((m : ℝ) + 1) * L := (div_lt_iff₀ hL).mp (Int.lt_floor_add_one (x / L))
      linarith
    let j : ℕ := Nat.floor (y / s)
    have hj_lt : j < N := by
      refine (Nat.floor_lt (div_nonneg hy₀ hs_pos.le)).mpr ?_
      rw [div_lt_iff₀ hs_pos]
      have hNs : (N : ℝ) * s = L := mul_div_cancel₀ L (Nat.cast_pos.mpr hNpos).ne'
      linarith
    have hj_lo : (j : ℝ) * s ≤ y :=
      (le_div_iff₀ hs_pos).mp (Nat.floor_le (div_nonneg hy₀ hs_pos.le))
    have hj_hi : y < ((j : ℝ) + 1) * s :=
      (div_lt_iff₀ hs_pos).mp (Nat.lt_floor_add_one (y / s))
    by_cases hhalf : y - (j : ℝ) * s ≤ s / 2
    · let i0 : Fin N := ⟨j, hj_lt⟩
      have hb1 : patchBump s (x - center i0 - (m : ℝ) * L) = 1 := by
        refine patchBump_one_of_le hs_pos ?_
        have heq : x - center i0 - (m : ℝ) * L = y - (j : ℝ) * s := by
          dsimp [center, i0, y]; ring
        rw [heq, abs_of_nonneg (sub_nonneg.mpr hj_lo)]
        exact hhalf
      have hψ1 : 1 ≤ ψ i0 x := by
        rw [← hb1]
        exact patchBumpSum_ge_term hL hs_pos (center i0) x m
      exact hψ1.trans (Finset.single_le_sum (fun i _ => patchBumpSum_nonneg s (center i) x)
        (Finset.mem_univ i0))
    · push Not at hhalf
      have hhalf' : ((j : ℝ) + 1) * s - y ≤ s / 2 := by linarith
      by_cases hsucc : j + 1 < N
      · let i1 : Fin N := ⟨j + 1, hsucc⟩
        have hb1 : patchBump s (x - center i1 - (m : ℝ) * L) = 1 := by
          refine patchBump_one_of_le hs_pos ?_
          have heq : x - center i1 - (m : ℝ) * L = -(((j : ℝ) + 1) * s - y) := by
            dsimp [center, i1, y]; push_cast; ring
          rw [heq, abs_neg, abs_of_nonneg (by linarith)]
          exact hhalf'
        have hψ1 : 1 ≤ ψ i1 x := by
          rw [← hb1]; exact patchBumpSum_ge_term hL hs_pos (center i1) x m
        exact hψ1.trans (Finset.single_le_sum (fun i _ => patchBumpSum_nonneg s (center i) x)
          (Finset.mem_univ i1))
      · have hj_eq : j + 1 = N := by omega
        let i0 : Fin N := ⟨0, hNpos⟩
        have hb1 : patchBump s (x - center i0 - ((m + 1 : ℤ) : ℝ) * L) = 1 := by
          refine patchBump_one_of_le hs_pos ?_
          have hNL : (N : ℝ) * s = L := mul_div_cancel₀ L (Nat.cast_pos.mpr hNpos).ne'
          have heq : x - center i0 - ((m + 1 : ℤ) : ℝ) * L = -(((j : ℝ) + 1) * s - y) := by
            have hjN : (j : ℝ) + 1 = N := by exact_mod_cast hj_eq
            dsimp [center, i0, y]; push_cast; rw [hjN, hNL]; ring
          rw [heq, abs_neg, abs_of_nonneg (by linarith)]
          exact hhalf'
        have hψ1 : 1 ≤ ψ i0 x := by
          rw [← hb1]; exact patchBumpSum_ge_term hL hs_pos (center i0) x (m + 1)
        exact hψ1.trans (Finset.single_le_sum (fun i _ => patchBumpSum_nonneg s (center i) x)
          (Finset.mem_univ i0))
  let χ_lift : Fin N → ℝ → ℝ := fun i x => ψ i x / denom x
  have hχ_per : ∀ i, Function.Periodic (χ_lift i) L := fun i x => by
    dsimp [χ_lift, denom, ψ]
    rw [patchBumpSum_periodic L s (center i) x]
    congr 1
    exact Finset.sum_congr rfl fun j _ => patchBumpSum_periodic L s (center j) x
  have hχ_cd : ∀ i, ContDiff ℝ (↑(⊤ : ℕ∞)) (χ_lift i) := fun i => by
    refine (patchBumpSum_contDiff hL hs_pos (center i)).div
      (ContDiff.sum fun j _ => patchBumpSum_contDiff hL hs_pos (center j))
      fun x => (zero_lt_one.trans_le (hdenom_ge_one x)).ne'
  let χ_circle : Fin N → AddCircle L → ℝ := fun i => (hχ_per i).lift
  have hχ_lift_eq : ∀ i, liftCircle L (χ_circle i) = χ_lift i := fun i => by
    funext x; exact (hχ_per i).lift_coe x
  have hχ_circle_cd : ∀ i, ContDiff ℝ (↑(⊤ : ℕ∞)) (liftCircle L (χ_circle i)) := fun i => by
    rw [hχ_lift_eq i]; exact hχ_cd i
  let H : Fin N → HolderProfile L k α := fun i =>
    HolderProfile.ofContDiffSucc hL hα₀.le hα₁ ((hχ_circle_cd i).of_le (by simp))
  let χ : Fin N → LittleHolder L k α := fun i => ⟨H i, subset_closure (hχ_circle_cd i)⟩
  have hχ_eval : ∀ i (x : AddCircle L), χ i x = χ_circle i x := fun _ _ => rfl
  have hχ_zero_of_dist : ∀ (i : Fin N) (r : ℝ),
      s ≤ dist (r : AddCircle L) (center i : AddCircle L) → χ i (r : AddCircle L) = 0 := by
    intro i r hdist
    have hψ0 : ψ i r = 0 := by
      dsimp [ψ, patchBumpSum]
      have hzero : ∀ m : ℤ, patchBump s (r - center i - (m : ℝ) * L) = 0 := fun m =>
        patchBump_zero_of_le hs_pos (hdist.trans (dist_addCircle_le_abs_sub_zsmul r (center i) m))
      simp_rw [hzero, tsum_zero]
    rw [hχ_eval]
    change liftCircle L (χ_circle i) r = 0
    rw [hχ_lift_eq i]
    simp [χ_lift, hψ0]
  have hχ_lt_s : ∀ i (x : AddCircle L), χ i x ≠ 0 → dist x (center i : AddCircle L) < s := by
    intro i x hx
    refine Quotient.inductionOn x (fun r hr => ?_) hx
    by_contra hge; push Not at hge
    exact hr (hχ_zero_of_dist i r hge)
  have hχ_nonneg : ∀ i (x : AddCircle L), 0 ≤ χ i x := by
    intro i x
    refine Quotient.inductionOn x fun r => ?_
    rw [hχ_eval]
    change 0 ≤ liftCircle L (χ_circle i) r
    rw [hχ_lift_eq i]
    exact div_nonneg (patchBumpSum_nonneg s (center i) r) (zero_le_one.trans (hdenom_ge_one r))
  have hχ_sum : ∀ (x : AddCircle L), (∑ i, χ i x) = 1 := by
    intro x
    refine Quotient.inductionOn x fun r => ?_
    simp_rw [hχ_eval]
    change (∑ i : Fin N, liftCircle L (χ_circle i) r) = 1
    simp_rw [hχ_lift_eq]
    dsimp [χ_lift, denom]
    rw [← Finset.sum_div, div_self (zero_lt_one.trans_le (hdenom_ge_one r)).ne']
  have hOverlap : ∀ x : AddCircle L,
      (Finset.univ.filter fun i : Fin N => dist x (center i : AddCircle L) ≤ s).card ≤ 3 := by
    intro x
    refine Quotient.inductionOn x fun r => ?_
    let n₀ : ℤ := Int.floor (r / s) - 1
    let S : Finset ℤ := Finset.Icc n₀ (n₀ + 2)
    let fMap : ℤ → Fin N := fun n =>
      ⟨(n % (N : ℤ)).toNat, by
        have hNint : (0 : ℤ) < N := Int.natCast_pos.mpr hNpos
        have h1 : 0 ≤ n % (N : ℤ) := Int.emod_nonneg n hNint.ne'
        have h2 : n % (N : ℤ) < N := Int.emod_lt_of_pos n hNint
        omega⟩
    have hSub : (Finset.univ.filter fun i : Fin N =>
        dist (r : AddCircle L) (center i : AddCircle L) ≤ s) ⊆ S.image fMap := by
      intro i hi
      rw [Finset.mem_filter] at hi
      let m : ℤ := round (L⁻¹ * (r - center i))
      have hdist : dist (r : AddCircle L) (center i : AddCircle L) =
          |r - center i - (m : ℝ) * L| := by
        rw [dist_eq_norm, ← QuotientAddGroup.mk_sub, AddCircle.norm_eq, sub_sub]
      have hle : |r - center i - (m : ℝ) * L| ≤ s := hdist ▸ hi.2
      have hNL : L = (N : ℝ) * s := (mul_div_cancel₀ L (Nat.cast_pos.mpr hNpos).ne').symm
      let n : ℤ := (i : ℤ) + m * (N : ℤ)
      have hns : (n : ℝ) * s = center i + (m : ℝ) * L := by
        dsimp [n, center]
        push_cast
        rw [hNL]
        ring
      have hdiv : |r / s - (n : ℝ)| ≤ 1 := by
        refine le_of_mul_le_mul_right ?_ hs_pos
        calc
          |r / s - (n : ℝ)| * s = |r / s - (n : ℝ)| * |s| := by rw [abs_of_pos hs_pos]
          _ = |(r / s - (n : ℝ)) * s| := (abs_mul _ _).symm
          _ = |r - (n : ℝ) * s| := by rw [sub_mul, div_mul_cancel₀ r hs_pos.ne']
          _ ≤ 1 * s := by rw [one_mul, hns]; simpa only [sub_add_eq_sub_sub] using hle
      have hn_mem : n ∈ S := by
        rw [Finset.mem_Icc]
        have hbd := abs_le.mp hdiv
        have hfl1 : (Int.floor (r / s) : ℝ) ≤ r / s := Int.floor_le _
        have hfl2 : r / s < (Int.floor (r / s) : ℝ) + 1 := Int.lt_floor_add_one _
        have h1 : (n₀ : ℝ) < (n : ℝ) + 1 := by
          dsimp [n₀]; push_cast; linarith
        have h2 : (n : ℝ) < (n₀ + 2 : ℝ) + 1 := by
          dsimp [n₀]; push_cast; linarith
        have h1' : n₀ < n + 1 := by exact_mod_cast h1
        have h2' : n < n₀ + 2 + 1 := by exact_mod_cast h2
        omega
      refine Finset.mem_image.mpr ⟨n, hn_mem, ?_⟩
      ext
      dsimp [fMap, n]
      have hNint : (0 : ℤ) < N := Int.natCast_pos.mpr hNpos
      have hmod : ((i : ℤ) + m * (N : ℤ)) % (N : ℤ) = (i : ℤ) := by
        rw [Int.add_mul_emod_self_right, Int.emod_eq_of_lt (Int.natCast_nonneg i) (by exact_mod_cast i.isLt)]
      rw [hmod, Int.toNat_natCast]
    refine (Finset.card_le_card hSub).trans (Finset.card_image_le.trans ?_)
    have hScard : S.card = 3 := by
      dsimp [S]
      rw [Int.card_Icc]
      omega
    exact hScard.le
  refine ⟨N, hNpos, center, χ, hχ_circle_cd, hχ_nonneg, hχ_sum,
    fun i x hx => (hχ_lt_s i x hx).trans (by linarith [hs_lt]), fun v => ?_⟩
  have : Nonempty (Fin N) := ⟨0, hNpos⟩
  let w : Fin N → LittleHolder L k α := fun i => littleHolderMul hα₀.le hα₁ (χ i) v
  let M : ℝ := ⨆ i : Fin N, ‖w i‖
  have hM_nn : 0 ≤ M := le_ciSup_of_le (Finite.bddAbove_range _) ⟨0, hNpos⟩ (norm_nonneg _)
  have hw_le : ∀ i : Fin N, ‖w i‖ ≤ M := fun i => by
    dsimp [M]; exact le_ciSup (Finite.bddAbove_range (fun i => ‖w i‖)) i
  have hv_sum : v.val.val = ∑ i : Fin N, (w i).val.val := by
    ext x
    rw [Finset.sum_apply]
    have hsum : (∑ i : Fin N, (w i) x) = (∑ i : Fin N, χ i x) * v x := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => rfl
    rw [hsum, hχ_sum x, one_mul]
  have hJet_zero_of_far : ∀ (i : Fin N) (j : ℕ) (hj : j ≤ k) (r : ℝ),
      s < dist (r : AddCircle L) (center i : AddCircle L) →
      circleJet L j (w i).val.val r = 0 := by
    intro i j hj r hdr
    let ε₀ : ℝ := dist (r : AddCircle L) (center i : AddCircle L) - s
    have hε₀ : 0 < ε₀ := sub_pos.mpr hdr
    have hEqZero : ∀ᶠ y in 𝓝 r, liftCircle L (w i).val.val y = 0 := by
      filter_upwards [Metric.ball_mem_nhds r hε₀] with y hy
      have hdy : dist (y : AddCircle L) (r : AddCircle L) < ε₀ :=
        (dist_addCircle_le_abs_sub_zsmul y r 0).trans_lt (by simpa [Real.dist_eq] using Metric.mem_ball.mp hy)
      have hfar : s ≤ dist (y : AddCircle L) (center i : AddCircle L) := by
        have htri := dist_triangle (center i : AddCircle L) (y : AddCircle L) (r : AddCircle L)
        rw [dist_comm (center i : AddCircle L) (r : AddCircle L),
          dist_comm (center i : AddCircle L) (y : AddCircle L),
          dist_comm (y : AddCircle L) (r : AddCircle L)] at htri
        rw [dist_comm (r : AddCircle L) (y : AddCircle L)] at htri
        linarith
      change χ i (y : AddCircle L) * v (y : AddCircle L) = 0
      rw [hχ_zero_of_dist i y hfar, zero_mul]
    have hEqZero' : liftCircle L (w i).val.val =ᶠ[𝓝 r] (0 : ℝ → ℝ) := hEqZero
    have hZ : iteratedDeriv j (fun _ : ℝ => (0 : ℝ)) = 0 := by
      clear hj
      induction j with
      | zero => rfl
      | succ n ih => rw [iteratedDeriv_succ', deriv_const', ih]
    have hIter0 : iteratedDeriv j (liftCircle L (w i).val.val) =ᶠ[𝓝 r] 0 :=
      (hEqZero'.iteratedDeriv j).trans (Filter.EventuallyEq.of_eq hZ)
    exact hIter0.eq_of_nhds
  have hJet_anchor : ∀ (i : Fin N),
      circleJet L k (w i).val.val (center i + s) = 0 := by
    intro i
    have hCont : Continuous (circleJet L k (w i).val.val) :=
      (w i).val.property.1.continuous_iteratedDeriv' k
    have hRight : ∀ r ∈ Ioo (center i + s) (center i + 2 * s),
        circleJet L k (w i).val.val r = 0 := by
      intro r hr
      refine hJet_zero_of_far i k le_rfl r ?_
      have hdr : dist (r : AddCircle L) (center i : AddCircle L) = |r - center i| := by
        rw [dist_eq_norm, ← AddCircle.coe_sub]
        refine (AddCircle.norm_coe_eq_abs_iff L hL.ne').mpr ?_
        rw [abs_of_nonneg (by linarith [hr.1]), abs_of_pos hL]
        linarith [hr.2, h4s_le]
      rw [hdr, abs_of_nonneg (by linarith [hr.1])]
      linarith [hr.1]
    have hTend : Tendsto (circleJet L k (w i).val.val) (𝓝[>] (center i + s))
        (𝓝 (circleJet L k (w i).val.val (center i + s))) :=
      hCont.continuousWithinAt
    have hLim0 : Tendsto (fun _ : ℝ => (0 : ℝ)) (𝓝[>] (center i + s)) (𝓝 0) := tendsto_const_nhds
    have hEv : ∀ᶠ r in 𝓝[>] (center i + s), circleJet L k (w i).val.val r = 0 := by
      filter_upwards [Ioo_mem_nhdsGT (by linarith : center i + s < center i + 2 * s)] with r hr
      exact hRight r hr
    exact tendsto_nhds_unique (hTend.congr' hEv) hLim0
  have hJet_top_bound : ∀ (i : Fin N) (r : ℝ),
      |circleJet L k (w i).val.val r| ≤ 2 * M * s ^ α := by
    intro i r
    by_cases hle : dist (r : AddCircle L) (center i : AddCircle L) ≤ s
    · let m : ℤ := round (L⁻¹ * (r - center i))
      have hdist : dist (r : AddCircle L) (center i : AddCircle L) =
          |r - center i - (m : ℝ) * L| := by
        rw [dist_eq_norm, ← QuotientAddGroup.mk_sub, AddCircle.norm_eq, sub_sub]
      have habs : |r - center i - (m : ℝ) * L| ≤ s := hdist ▸ hle
      have h2s : dist (r : AddCircle L) ((center i + s : ℝ) : AddCircle L) ≤ 2 * s := by
        refine (dist_addCircle_le_abs_sub_zsmul r (center i + s) m).trans ?_
        have htri : |r - (center i + s) - (m : ℝ) * L| ≤
            |r - center i - (m : ℝ) * L| + s := by
          rw [show r - (center i + s) - (m : ℝ) * L = (r - center i - (m : ℝ) * L) - s by ring]
          exact (abs_sub _ _).trans (by rw [abs_of_pos hs_pos])
        linarith
      have hsub := abs_circleJet_sub_le_norm (w i).val r (center i + s)
      rw [hJet_anchor i, sub_zero] at hsub
      have hpow1 : dist (r : AddCircle L) ((center i + s : ℝ) : AddCircle L) ^ α ≤ (2 * s) ^ α :=
        Real.rpow_le_rpow dist_nonneg h2s hα₀.le
      have h2pow : (2 : ℝ) ^ α ≤ 2 := by
        simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (by norm_num) hα₁
      calc
        |circleJet L k (w i).val.val r|
            ≤ ‖w i‖ * dist (r : AddCircle L) ((center i + s : ℝ) : AddCircle L) ^ α := hsub
        _ ≤ M * (2 * s) ^ α := mul_le_mul (hw_le i) hpow1 (Real.rpow_nonneg dist_nonneg _) hM_nn
        _ = M * ((2 : ℝ) ^ α * s ^ α) := by rw [Real.mul_rpow zero_le_two hs_pos.le]
        _ ≤ M * (2 * s ^ α) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2pow (Real.rpow_nonneg hs_pos.le _)) hM_nn
        _ = 2 * M * s ^ α := by ring
    · push Not at hle
      rw [hJet_zero_of_far i k le_rfl r hle, abs_zero]
      exact mul_nonneg (mul_nonneg zero_le_two hM_nn) (Real.rpow_nonneg hs_pos.le _)
  have hJet_pt_bound : ∀ j ≤ k, ∀ z : ℝ, |circleJet L j v.val.val z| ≤ 3 * M := by
    intro j hj z
    rw [hv_sum, circleJet_sum_fin Finset.univ (fun i => (w i).val.val)
      (fun i _ => (w i).val.property.1) hj z]
    let A : Finset (Fin N) := Finset.univ.filter fun i : Fin N =>
      dist (z : AddCircle L) (center i : AddCircle L) ≤ s
    have hSumA : (∑ i : Fin N, circleJet L j (w i).val.val z) =
        ∑ i ∈ A, circleJet L j (w i).val.val z := by
      refine (Finset.sum_subset (Finset.subset_univ A) fun i _ hi => ?_).symm
      rw [Finset.mem_filter, not_and] at hi
      exact hJet_zero_of_far i j hj z (lt_of_not_ge (hi (Finset.mem_univ i)))
    rw [hSumA]
    calc
      |∑ i ∈ A, circleJet L j (w i).val.val z|
          ≤ ∑ i ∈ A, |circleJet L j (w i).val.val z| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i ∈ A, M := Finset.sum_le_sum fun i _ =>
            (abs_circleJet_le_norm (w i).val hj z).trans (hw_le i)
      _ = (A.card : ℝ) * M := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 3 * M := mul_le_mul_of_nonneg_right (by exact_mod_cast hOverlap (z : AddCircle L)) hM_nn
  have hInc_bound : ∀ x y : ℝ, |circleJet L k v.val.val x - circleJet L k v.val.val y| ≤
      (12 * M) * dist (x : AddCircle L) (y : AddCircle L) ^ α := by
    intro x y
    let dx := dist (x : AddCircle L) (y : AddCircle L)
    by_cases hdx : dx < s
    · rw [hv_sum,
        circleJet_sum_fin Finset.univ (fun i => (w i).val.val) (fun i _ => (w i).val.property.1) le_rfl x,
        circleJet_sum_fin Finset.univ (fun i => (w i).val.val) (fun i _ => (w i).val.property.1) le_rfl y,
        ← Finset.sum_sub_distrib]
      let Ax : Finset (Fin N) := Finset.univ.filter fun i : Fin N =>
        dist (x : AddCircle L) (center i : AddCircle L) ≤ s
      let Ay : Finset (Fin N) := Finset.univ.filter fun i : Fin N =>
        dist (y : AddCircle L) (center i : AddCircle L) ≤ s
      let Axy : Finset (Fin N) := Ax ∪ Ay
      have hSumA : (∑ i : Fin N, (circleJet L k (w i).val.val x - circleJet L k (w i).val.val y)) =
          ∑ i ∈ Axy, (circleJet L k (w i).val.val x - circleJet L k (w i).val.val y) := by
        refine (Finset.sum_subset (Finset.subset_univ Axy) fun i _ hi => ?_).symm
        have hix : s < dist (x : AddCircle L) (center i : AddCircle L) := by
          by_contra hle; exact hi (Finset.mem_union_left Ay (Finset.mem_filter.mpr ⟨Finset.mem_univ _, not_lt.mp hle⟩))
        have hiy : s < dist (y : AddCircle L) (center i : AddCircle L) := by
          by_contra hle; exact hi (Finset.mem_union_right Ax (Finset.mem_filter.mpr ⟨Finset.mem_univ _, not_lt.mp hle⟩))
        rw [hJet_zero_of_far i k le_rfl x hix, hJet_zero_of_far i k le_rfl y hiy, sub_zero]
      have hCard : Axy.card ≤ 6 :=
        (Finset.card_union_le Ax Ay).trans
          (add_le_add (hOverlap (x : AddCircle L)) (hOverlap (y : AddCircle L)))
      rw [hSumA]
      calc
        |∑ i ∈ Axy, (circleJet L k (w i).val.val x - circleJet L k (w i).val.val y)|
            ≤ ∑ i ∈ Axy, |circleJet L k (w i).val.val x - circleJet L k (w i).val.val y| :=
              Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _i ∈ Axy, M * dx ^ α := Finset.sum_le_sum fun i _ =>
              (abs_circleJet_sub_le_norm (w i).val x y).trans
                (mul_le_mul_of_nonneg_right (hw_le i) (Real.rpow_nonneg dist_nonneg _))
        _ = (Axy.card : ℝ) * (M * dx ^ α) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ 6 * (M * dx ^ α) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hCard) (mul_nonneg hM_nn (Real.rpow_nonneg dist_nonneg _))
        _ ≤ (12 * M) * dx ^ α := by
            nlinarith [mul_nonneg hM_nn (Real.rpow_nonneg (dist_nonneg (x := (x : AddCircle L)) (y := (y : AddCircle L))) α)]
    · push Not at hdx
      have hs_pow : s ^ α ≤ dx ^ α := Real.rpow_le_rpow hs_pos.le hdx hα₀.le
      have hOne : ∀ r : ℝ, |circleJet L k v.val.val r| ≤ 6 * M * s ^ α := by
        intro r
        rw [hv_sum, circleJet_sum_fin Finset.univ (fun i => (w i).val.val)
          (fun i _ => (w i).val.property.1) le_rfl r]
        let Ar : Finset (Fin N) := Finset.univ.filter fun i : Fin N =>
          dist (r : AddCircle L) (center i : AddCircle L) ≤ s
        have hSumA : (∑ i : Fin N, circleJet L k (w i).val.val r) =
            ∑ i ∈ Ar, circleJet L k (w i).val.val r := by
          refine (Finset.sum_subset (Finset.subset_univ Ar) fun i _ hi => ?_).symm
          rw [Finset.mem_filter, not_and] at hi
          exact hJet_zero_of_far i k le_rfl r (lt_of_not_ge (hi (Finset.mem_univ i)))
        rw [hSumA]
        calc
          |∑ i ∈ Ar, circleJet L k (w i).val.val r|
              ≤ ∑ i ∈ Ar, |circleJet L k (w i).val.val r| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _i ∈ Ar, (2 * M * s ^ α) := Finset.sum_le_sum fun i _ => hJet_top_bound i r
          _ = (Ar.card : ℝ) * (2 * M * s ^ α) := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ 3 * (2 * M * s ^ α) :=
              mul_le_mul_of_nonneg_right (by exact_mod_cast hOverlap (r : AddCircle L))
                (mul_nonneg (mul_nonneg zero_le_two hM_nn) (Real.rpow_nonneg hs_pos.le _))
          _ = 6 * M * s ^ α := by ring
      calc
        |circleJet L k v.val.val x - circleJet L k v.val.val y|
            ≤ |circleJet L k v.val.val x| + |circleJet L k v.val.val y| := abs_sub _ _
        _ ≤ 6 * M * s ^ α + 6 * M * s ^ α := add_le_add (hOne x) (hOne y)
        _ = (12 * M) * s ^ α := by ring
        _ ≤ (12 * M) * dx ^ α := mul_le_mul_of_nonneg_left hs_pow (by positivity)
  have hnorm := holderProfile_norm_le_of_bounds (f := v.val) (M := fun _ => 3 * M) (H := 12 * M)
    (fun _ _ => by positivity) (by positivity) hJet_pt_bound hInc_bound
  have hsum_const : (∑ _j ∈ Finset.range (k + 1), (3 * M)) = (k + 1 : ℝ) * (3 * M) := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
  change ‖v.val‖ ≤ _
  rw [hsum_const] at hnorm
  linarith

private theorem lowerAxialOrder_negAbsDCLM {L ν : ℝ} [Fact (0 < L)]
    (hν₀ : 0 < ν) (hν₁ : ν < 1) (v : LittleHolder L 3 ν) :
    lowerAxialOrder (Fact.out : 0 < L) hν₀.le hν₁.le (negAbsDCLM L 2 hν₀ hν₁ v) =
      negAbsDCLM L 1 hν₀ hν₁ (lowerAxialOrder (Fact.out : 0 < L) hν₀.le hν₁.le v) := by
  refine eq_of_littleHolderFourierCoeffCLM_eq fun j => ?_
  have h1 : littleHolderFourierCoeffCLM j
      (lowerAxialOrder (Fact.out : 0 < L) hν₀.le hν₁.le (negAbsDCLM L 2 hν₀ hν₁ v)) =
      littleHolderFourierCoeffCLM j (negAbsDCLM L 2 hν₀ hν₁ v) := rfl
  have h2 : littleHolderFourierCoeffCLM j (lowerAxialOrder (Fact.out : 0 < L) hν₀.le hν₁.le v) =
      littleHolderFourierCoeffCLM j v := rfl
  rw [h1, littleHolderFourierCoeffCLM_negAbsDCLM, littleHolderFourierCoeffCLM_negAbsDCLM, h2]

private theorem lowerAxialOrder_axialDerivative {L ν : ℝ} [Fact (0 < L)]
    (hν₀ : 0 < ν) (hν₁ : ν < 1) (v : LittleHolder L 3 ν) :
    lowerAxialOrder (Fact.out : 0 < L) hν₀.le hν₁.le (axialDerivative v) =
      axialDerivative (lowerAxialOrder (Fact.out : 0 < L) hν₀.le hν₁.le v) := by
  refine eq_of_littleHolderFourierCoeffCLM_eq fun j => ?_
  have h1 : littleHolderFourierCoeffCLM j
      (lowerAxialOrder (Fact.out : 0 < L) hν₀.le hν₁.le (axialDerivative v)) =
      littleHolderFourierCoeffCLM j (axialDerivative v) := rfl
  have h2 : littleHolderFourierCoeffCLM j (lowerAxialOrder (Fact.out : 0 < L) hν₀.le hν₁.le v) =
      littleHolderFourierCoeffCLM j v := rfl
  rw [h1, littleHolderFourierCoeffCLM_axialDerivative hν₀ hν₁,
    littleHolderFourierCoeffCLM_axialDerivative hν₀ hν₁, h2]

private theorem lowerAxialOrder_mul {L ν : ℝ} [Fact (0 < L)]
    (hν₀ : 0 < ν) (hν₁ : ν < 1) (χ v : LittleHolder L 3 ν) :
    lowerAxialOrder (Fact.out : 0 < L) hν₀.le hν₁.le (littleHolderMul hν₀.le hν₁.le χ v) =
      littleHolderMul hν₀.le hν₁.le (lowerAxialOrder (Fact.out : 0 < L) hν₀.le hν₁.le χ)
        (lowerAxialOrder (Fact.out : 0 < L) hν₀.le hν₁.le v) := by
  apply Subtype.ext
  apply Subtype.ext
  funext z
  rfl

private theorem axialDerivative_mul_sub {L ν : ℝ} [Fact (0 < L)]
    (hν₀ : 0 < ν) (hν₁ : ν < 1) (χ v : LittleHolder L 3 ν) :
    axialDerivative (littleHolderMul hν₀.le hν₁.le χ v) -
      littleHolderMul hν₀.le hν₁.le (lowerAxialOrder (Fact.out : 0 < L) hν₀.le hν₁.le χ)
        (axialDerivative v) =
      littleHolderMul hν₀.le hν₁.le (axialDerivative χ)
        (lowerAxialOrder (Fact.out : 0 < L) hν₀.le hν₁.le v) := by
  apply Subtype.ext
  apply Subtype.ext
  funext z
  refine Quotient.inductionOn z fun r => ?_
  change liftCircle L (axialDerivative (littleHolderMul hν₀.le hν₁.le χ v)) r -
      liftCircle L (lowerAxialOrder (Fact.out : 0 < L) hν₀.le hν₁.le χ) r *
        liftCircle L (axialDerivative v) r =
      liftCircle L (axialDerivative χ) r *
        liftCircle L (lowerAxialOrder (Fact.out : 0 < L) hν₀.le hν₁.le v) r
  rw [liftCircle_axialDerivative, liftCircle_axialDerivative, liftCircle_axialDerivative]
  have hMul : liftCircle L (littleHolderMul hν₀.le hν₁.le χ v).val.val =
      fun t => liftCircle L χ.val.val t * liftCircle L v.val.val t := rfl
  rw [hMul]
  have hd : HasDerivAt (fun t => liftCircle L χ.val.val t * liftCircle L v.val.val t)
      (deriv (liftCircle L χ.val.val) r * liftCircle L v.val.val r +
        liftCircle L χ.val.val r * deriv (liftCircle L v.val.val) r) r :=
    (χ.val.property.1.differentiable (by norm_num) r).hasDerivAt.mul
      (v.val.property.1.differentiable (by norm_num) r).hasDerivAt
  rw [hd.deriv]
  change deriv (liftCircle L χ) r * v (r : AddCircle L) + χ (r : AddCircle L) * deriv (liftCircle L v) r -
      χ (r : AddCircle L) * deriv (liftCircle L v) r =
    deriv (liftCircle L χ) r * v (r : AddCircle L)
  ring

private lemma littleHolder_sub_apply {L α : ℝ} {k : ℕ}
    (f g : LittleHolder L k α) (z : AddCircle L) :
    (f - g) z = f z - g z := by
  rw [sub_eq_add_neg, littleHolder_add_apply, sub_eq_add_neg]; rfl

private theorem frozen_operator_eq {L ν : ℝ} [Fact (0 < L)]
    (hν₀ : 0 < ν) (hν₁ : ν < 1) (a b : ℝ) (A_fr : LittleHolder L 3 ν →L[ℝ] LittleHolder L 2 ν)
    (hA : ∀ u j, littleHolderFourierCoeffCLM j (A_fr u) =
      frozenSymbol L a b j * littleHolderFourierCoeffCLM j u) :
    A_fr = a • negAbsDCLM L 2 hν₀ hν₁ + b • axialDerivative := by
  ext u
  refine eq_of_littleHolderFourierCoeffCLM_eq fun j => ?_
  rw [hA u j]
  symm
  change littleHolderFourierCoeffCLM j (a • negAbsDCLM L 2 hν₀ hν₁ u + b • axialDerivative u) =
    frozenSymbol L a b j * littleHolderFourierCoeffCLM j u
  rw [map_add, map_smul, map_smul, littleHolderFourierCoeffCLM_negAbsDCLM,
    littleHolderFourierCoeffCLM_axialDerivative hν₀ hν₁]
  simp only [frozenSymbol, Complex.real_smul]
  push_cast
  ring

end PartitionAndAlgebra

section ZeroInitPathSpace

variable {L ν : ℝ} [Fact (0 < L)]

private noncomputable def evalZeroCLM (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X]
    {T : ℝ} (hT : 0 ≤ T) : C(Icc (0 : ℝ) T, X) →L[ℝ] X :=
  ContinuousMap.evalCLM ℝ ⟨0, left_mem_Icc.2 hT⟩

private noncomputable def intervalIntegralExtendCLM {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [CompleteSpace X] {T : ℝ} (hT : 0 ≤ T) (t : Icc (0 : ℝ) T) :
    C(Icc (0 : ℝ) T, X) →L[ℝ] X :=
  LinearMap.mkContinuous
    { toFun := fun d => ∫ r in (0 : ℝ)..(t : ℝ), IccExtend hT d r
      map_add' := fun d₁ d₂ => by
        have h1 : IntervalIntegrable (IccExtend hT d₁) volume 0 (t : ℝ) :=
          d₁.continuous.Icc_extend'.intervalIntegrable _ _
        have h2 : IntervalIntegrable (IccExtend hT d₂) volume 0 (t : ℝ) :=
          d₂.continuous.Icc_extend'.intervalIntegrable _ _
        change (∫ r in (0 : ℝ)..(t : ℝ), IccExtend hT d₁ r + IccExtend hT d₂ r) = _
        exact intervalIntegral.integral_add h1 h2
      map_smul' := fun c d => by
        change (∫ r in (0 : ℝ)..(t : ℝ), c • IccExtend hT d r) = _
        exact intervalIntegral.integral_smul c _ }
    T
    (fun d => by
      have hBound : ∀ r ∈ Set.uIoc (0 : ℝ) (t : ℝ), ‖IccExtend hT d r‖ ≤ ‖d‖ := fun r _ => by
        change ‖d (Set.projIcc 0 T hT r)‖ ≤ ‖d‖
        exact d.norm_coe_le_norm _
      have hle := intervalIntegral.norm_integral_le_of_norm_le_const hBound
      rw [sub_zero, abs_of_nonneg t.property.1, mul_comm] at hle
      exact hle.trans (mul_le_mul_of_nonneg_right t.property.2 (norm_nonneg _)))

/-- Closed submodule of zero-initial `C([0, T]; c^{3,ν}) ∩ C¹([0, T]; c^{2,ν})` paths. -/
private noncomputable def zeroInitPathSubmodule {T : ℝ} (hT : 0 ≤ T)
    (hν₀ : 0 < ν) (hν₁ : ν < 1) :
    Submodule ℝ (C(Icc (0 : ℝ) T, LittleHolder L 3 ν) × C(Icc (0 : ℝ) T, LittleHolder L 2 ν)) where
  carrier := {p | p.1 ⟨0, left_mem_Icc.2 hT⟩ = 0 ∧
    ∀ t : Icc (0 : ℝ) T,
      lowerAxialOrder (Fact.out : 0 < L) hν₀.le hν₁.le (p.1 t) =
        ∫ r in (0 : ℝ)..(t : ℝ), IccExtend hT p.2 r}
  zero_mem' := ⟨rfl, fun t => by
    change (0 : LittleHolder L 2 ν) =
      ∫ r in (0 : ℝ)..(t : ℝ), IccExtend hT (0 : C(Icc (0 : ℝ) T, LittleHolder L 2 ν)) r
    rw [show IccExtend hT (0 : C(Icc (0 : ℝ) T, LittleHolder L 2 ν)) = 0 from funext fun _ => rfl]
    simp⟩
  add_mem' {a b} ha hb := by
    refine ⟨by simp [ha.1, hb.1], fun t => ?_⟩
    change lowerAxialOrder (Fact.out : 0 < L) hν₀.le hν₁.le (a.1 t + b.1 t) =
      ∫ r in (0 : ℝ)..(t : ℝ), IccExtend hT (a.2 + b.2) r
    rw [map_add, ha.2 t, hb.2 t]
    exact ((intervalIntegralExtendCLM hT t).map_add a.2 b.2).symm
  smul_mem' r {a} ha := by
    refine ⟨by simp [ha.1], fun t => ?_⟩
    change lowerAxialOrder (Fact.out : 0 < L) hν₀.le hν₁.le (r • a.1 t) =
      ∫ r_1 in (0 : ℝ)..(t : ℝ), IccExtend hT (r • a.2) r_1
    rw [map_smul, ha.2 t]
    exact ((intervalIntegralExtendCLM hT t).map_smul r a.2).symm

private theorem isClosed_zeroInitPathSubmodule {T : ℝ} (hT : 0 ≤ T)
    (hν₀ : 0 < ν) (hν₁ : ν < 1) :
    IsClosed (zeroInitPathSubmodule (L := L) hT hν₀ hν₁ :
      Set (C(Icc (0 : ℝ) T, LittleHolder L 3 ν) × C(Icc (0 : ℝ) T, LittleHolder L 2 ν))) := by
  let J := lowerAxialOrder (k := 2) (Fact.out : 0 < L) hν₀.le hν₁.le
  have h1 : IsClosed {p : C(Icc (0 : ℝ) T, LittleHolder L 3 ν) × C(Icc (0 : ℝ) T, LittleHolder L 2 ν) |
      p.1 ⟨0, left_mem_Icc.2 hT⟩ = 0} :=
    isClosed_eq ((evalZeroCLM (LittleHolder L 3 ν) hT).continuous.comp continuous_fst) continuous_const
  have h2 : ∀ t : Icc (0 : ℝ) T,
      IsClosed {p : C(Icc (0 : ℝ) T, LittleHolder L 3 ν) × C(Icc (0 : ℝ) T, LittleHolder L 2 ν) |
        J (p.1 t) = ∫ r in (0 : ℝ)..(t : ℝ), IccExtend hT p.2 r} := fun t =>
    isClosed_eq (J.continuous.comp ((ContinuousMap.evalCLM ℝ t).continuous.comp continuous_fst))
      ((intervalIntegralExtendCLM hT t).continuous.comp continuous_snd)
  have hEq : {p : C(Icc (0 : ℝ) T, LittleHolder L 3 ν) × C(Icc (0 : ℝ) T, LittleHolder L 2 ν) |
      p.1 ⟨0, left_mem_Icc.2 hT⟩ = 0 ∧
        ∀ t : Icc (0 : ℝ) T, J (p.1 t) = ∫ r in (0 : ℝ)..(t : ℝ), IccExtend hT p.2 r} =
      {p : C(Icc (0 : ℝ) T, LittleHolder L 3 ν) × C(Icc (0 : ℝ) T, LittleHolder L 2 ν) |
        p.1 ⟨0, left_mem_Icc.2 hT⟩ = 0} ∩
        ⋂ t : Icc (0 : ℝ) T, {p | J (p.1 t) = ∫ r in (0 : ℝ)..(t : ℝ), IccExtend hT p.2 r} := by
    ext p
    simp [Set.mem_iInter]
  change IsClosed {p : C(Icc (0 : ℝ) T, LittleHolder L 3 ν) × C(Icc (0 : ℝ) T, LittleHolder L 2 ν) |
      p.1 ⟨0, left_mem_Icc.2 hT⟩ = 0 ∧
        ∀ t : Icc (0 : ℝ) T, J (p.1 t) = ∫ r in (0 : ℝ)..(t : ℝ), IccExtend hT p.2 r}
  rw [hEq]
  exact h1.inter (isClosed_iInter h2)

/-- The zero-initial Banach path space `C([0, T]; c^{3,ν}) ∩ C¹([0, T]; c^{2,ν})`. -/
private abbrev PathDom (L ν T : ℝ) [Fact (0 < L)] (hT : 0 ≤ T) (hν₀ : 0 < ν) (hν₁ : ν < 1) :=
  ↥(zeroInitPathSubmodule (L := L) hT hν₀ hν₁)

private noncomputable instance instCompleteSpacePathDom {T : ℝ} (hT : 0 ≤ T)
    (hν₀ : 0 < ν) (hν₁ : ν < 1) :
    CompleteSpace (PathDom L ν T hT hν₀ hν₁) :=
  (isClosed_zeroInitPathSubmodule hT hν₀ hν₁).completeSpace_coe

private theorem hasDerivWithinAt_of_mem_pathDom {T : ℝ} (hT : 0 ≤ T)
    (hν₀ : 0 < ν) (hν₁ : ν < 1) (p : PathDom L ν T hT hν₀ hν₁) (t : Icc (0 : ℝ) T) :
    HasDerivWithinAt
      (fun r => lowerAxialOrder (Fact.out : 0 < L) hν₀.le hν₁.le (IccExtend hT p.1.1 r))
      (p.1.2 t) (Icc 0 T) (t : ℝ) := by
  let : Fact ((t : ℝ) ∈ Icc 0 T) := ⟨t.property⟩
  have hdExtend : Continuous (IccExtend hT p.1.2) := p.1.2.continuous.Icc_extend'
  have hCont : ContinuousOn (IccExtend hT p.1.2) (Icc 0 T) := hdExtend.continuousOn
  have hInt : IntervalIntegrable (IccExtend hT p.1.2) volume 0 (t : ℝ) :=
    hdExtend.intervalIntegrable 0 (t : ℝ)
  have hPrimitive :
      HasDerivWithinAt (fun s => ∫ r in (0 : ℝ)..s, IccExtend hT p.1.2 r)
        (IccExtend hT p.1.2 (t : ℝ)) (Icc 0 T) (t : ℝ) :=
    intervalIntegral.integral_hasDerivWithinAt_right hInt
      (hCont.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc (t : ℝ))
      (hCont _ t.property)
  rw [IccExtend_val] at hPrimitive
  refine hPrimitive.congr_of_mem (fun s hs => ?_) t.property
  rw [IccExtend_of_mem hT p.1.1 hs]
  have hps := p.property.2 ⟨s, hs⟩
  dsimp only at hps
  exact hps

private theorem eq_intervalIntegral_of_isLinearEvolution_zero {T : ℝ} (hT : 0 ≤ T)
    (hν₀ : 0 < ν) (hν₁ : ν < 1) (Op : LittleHolder L 3 ν →L[ℝ] LittleHolder L 2 ν)
    {f : C(Icc (0 : ℝ) T, LittleHolder L 2 ν)} {v : C(Icc (0 : ℝ) T, LittleHolder L 3 ν)}
    (hv : IsLinearEvolution hT hν₀ hν₁ Op 0 f v) (t : Icc (0 : ℝ) T) :
    lowerAxialOrder (Fact.out : 0 < L) hν₀.le hν₁.le (v t) =
      ∫ r in (0 : ℝ)..(t : ℝ), IccExtend hT (Op.compLeftContinuous ℝ (Icc (0 : ℝ) T) v + f) r := by
  let J := lowerAxialOrder (k := 2) (Fact.out : 0 < L) hν₀.le hν₁.le
  let d := Op.compLeftContinuous ℝ (Icc (0 : ℝ) T) v + f
  have hd : Continuous (IccExtend hT d) := d.continuous.Icc_extend'
  have hvExtend : Continuous (IccExtend hT v) := v.continuous.Icc_extend'
  have hJv : Continuous (fun r => J (IccExtend hT v r)) := J.continuous.comp hvExtend
  have hInterior (r : ℝ) (hr : r ∈ Ioo (0 : ℝ) (t : ℝ)) :
      HasDerivAt (fun s => J (IccExtend hT v s)) (IccExtend hT d r) r := by
    have hrT : r ∈ Icc 0 T := ⟨hr.1.le, hr.2.le.trans t.property.2⟩
    rw [IccExtend_of_mem hT d hrT]
    exact (hv.2 ⟨r, hrT⟩).hasDerivAt (Icc_mem_nhds hr.1 (hr.2.trans_le t.property.2))
  have hInt := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le t.property.1
    hJv.continuousOn hInterior (hd.intervalIntegrable 0 (t : ℝ))
  simp only [IccExtend_val, IccExtend_left, hv.1, map_zero, sub_zero] at hInt
  exact hInt.symm

/-- Linear evolution operator `cauchyOp T Op (v, dv) = dv - Op ∘ v` on `PathDom T`. -/
private noncomputable def cauchyOp {T : ℝ} (hT : 0 ≤ T) (hν₀ : 0 < ν) (hν₁ : ν < 1)
    (Op : LittleHolder L 3 ν →L[ℝ] LittleHolder L 2 ν) :
    PathDom L ν T hT hν₀ hν₁ →L[ℝ] C(Icc (0 : ℝ) T, LittleHolder L 2 ν) :=
  LinearMap.mkContinuous
    { toFun := fun p => p.1.2 - Op.compLeftContinuous ℝ (Icc (0 : ℝ) T) p.1.1
      map_add' := fun p q => by ext t; simp [map_add]; abel
      map_smul' := fun r p => by ext t; simp [map_smul, smul_sub] }
    (1 + ‖Op‖)
    (fun p => by
      apply (ContinuousMap.norm_le _ (mul_nonneg (by positivity) (norm_nonneg p))).mpr
      intro t
      change ‖p.1.2 t - Op (p.1.1 t)‖ ≤ (1 + ‖Op‖) * ‖p‖
      have h1 : ‖p.1.2 t‖ ≤ ‖p‖ := (p.1.2.norm_coe_le_norm t).trans (le_max_right ‖p.1.1‖ ‖p.1.2‖)
      have h2 : ‖Op (p.1.1 t)‖ ≤ ‖Op‖ * ‖p‖ :=
        (Op.le_opNorm _).trans (mul_le_mul_of_nonneg_left
          ((p.1.1.norm_coe_le_norm t).trans (le_max_left ‖p.1.1‖ ‖p.1.2‖)) (norm_nonneg _))
      calc
        ‖p.1.2 t - Op (p.1.1 t)‖ ≤ ‖p.1.2 t‖ + ‖Op (p.1.1 t)‖ := norm_sub_le _ _
        _ ≤ ‖p‖ + ‖Op‖ * ‖p‖ := add_le_add h1 h2
        _ = (1 + ‖Op‖) * ‖p‖ := by ring)

private theorem cauchyOp_affine {T : ℝ} (hT : 0 ≤ T) (hν₀ : 0 < ν) (hν₁ : ν < 1)
    (A₀ A₁ : LittleHolder L 3 ν →L[ℝ] LittleHolder L 2 ν) (s : ℝ) :
    cauchyOp hT hν₀ hν₁ (A₀ + s • (A₁ - A₀)) =
      cauchyOp hT hν₀ hν₁ A₀ + s • (cauchyOp hT hν₀ hν₁ A₁ - cauchyOp hT hν₀ hν₁ A₀) := by
  ext p t
  change p.1.2 t - (A₀ (p.1.1 t) + s • (A₁ (p.1.1 t) - A₀ (p.1.1 t))) =
    (p.1.2 t - A₀ (p.1.1 t)) + s • ((p.1.2 t - A₁ (p.1.1 t)) - (p.1.2 t - A₀ (p.1.1 t)))
  module

private theorem frozen_cauchyOp_equiv {T : ℝ} (hT : 0 ≤ T) (hν₀ : 0 < ν) (hν₁ : ν < 1)
    (a : ℝ) (ha : 0 < a) (Tmax : ℝ) (hTmax : T ≤ Tmax) :
    let A₀ : LittleHolder L 3 ν →L[ℝ] LittleHolder L 2 ν := a • negAbsDCLM L 2 hν₀ hν₁
    ∃ e₀ : PathDom L ν T hT hν₀ hν₁ ≃L[ℝ] C(Icc (0 : ℝ) T, LittleHolder L 2 ν),
      e₀.toContinuousLinearMap = cauchyOp hT hν₀ hν₁ A₀ := by
  intro A₀
  obtain ⟨C₀, hC₀, hFr⟩ := exists_unique_frozenEvolution L 2 hν₀ hν₁ a a 0 Tmax ha ha.le le_rfl
  obtain ⟨A_fr, hA_sym, hEvol⟩ := hFr a 0 le_rfl le_rfl (by simp)
  have hA_eq : A_fr = A₀ := by
    have h := frozen_operator_eq hν₀ hν₁ a 0 A_fr hA_sym
    simpa only [zero_smul, add_zero] using h
  subst hA_eq
  have hSol : ∀ f : C(Icc (0 : ℝ) T, LittleHolder L 2 ν),
      ∃! p : PathDom L ν T hT hν₀ hν₁, cauchyOp hT hν₀ hν₁ A₀ p = f := by
    intro f
    obtain ⟨v, hv, hvUniq, hvBd⟩ := hEvol hT hTmax 0 f
    have hvLin : IsLinearEvolution hT hν₀ hν₁ A₀ 0 f v := ⟨hv.1, hv.2⟩
    let dv := A₀.compLeftContinuous ℝ (Icc (0 : ℝ) T) v + f
    have hpMem : (v, dv) ∈ zeroInitPathSubmodule (L := L) hT hν₀ hν₁ :=
      ⟨hv.1, fun t => eq_intervalIntegral_of_isLinearEvolution_zero hT hν₀ hν₁ A₀ hvLin t⟩
    refine ⟨⟨(v, dv), hpMem⟩, ?_, fun q hq => ?_⟩
    · ext t; change (A₀ (v t) + f t) - A₀ (v t) = f t; abel
    · have hqLin : IsFrozenEvolution hT hν₀ hν₁ A₀ 0 f q.1.1 := by
        refine ⟨q.property.1, fun t => ?_⟩
        have hqt : q.1.2 t = A₀ (q.1.1 t) + f t := by
          have := congrArg (fun g : C(Icc (0 : ℝ) T, LittleHolder L 2 ν) => g t) hq
          change q.1.2 t - A₀ (q.1.1 t) = f t at this
          rw [eq_add_of_sub_eq this, add_comm]
        rw [← hqt]
        exact hasDerivWithinAt_of_mem_pathDom hT hν₀ hν₁ q t
      have hvq : q.1.1 = v := hvUniq q.1.1 hqLin
      ext t
      · exact congrArg (fun g : C(Icc (0 : ℝ) T, LittleHolder L 3 ν) => g t) hvq
      · have hqt : q.1.2 t = A₀ (q.1.1 t) + f t := by
          have := congrArg (fun g : C(Icc (0 : ℝ) T, LittleHolder L 2 ν) => g t) hq
          change q.1.2 t - A₀ (q.1.1 t) = f t at this
          rw [eq_add_of_sub_eq this, add_comm]
        rw [hvq] at hqt
        exact hqt
  let invFun : C(Icc (0 : ℝ) T, LittleHolder L 2 ν) → PathDom L ν T hT hν₀ hν₁ :=
    fun f => (hSol f).choose
  have hInv_spec : ∀ f, cauchyOp hT hν₀ hν₁ A₀ (invFun f) = f := fun f => (hSol f).choose_spec.1
  have hInv_uniq : ∀ p, invFun (cauchyOp hT hν₀ hν₁ A₀ p) = p := fun p =>
    ((hSol (cauchyOp hT hν₀ hν₁ A₀ p)).choose_spec.2 p rfl).symm
  have hInv_bd : ∀ f, ‖invFun f‖ ≤ C₀ * ‖f‖ := by
    intro f
    obtain ⟨v, hv, hvUniq, hvBd⟩ := hEvol hT hTmax 0 f
    have hvLin : IsLinearEvolution hT hν₀ hν₁ A₀ 0 f v := ⟨hv.1, hv.2⟩
    let dv := A₀.compLeftContinuous ℝ (Icc (0 : ℝ) T) v + f
    have hpMem : (v, dv) ∈ zeroInitPathSubmodule (L := L) hT hν₀ hν₁ :=
      ⟨hv.1, fun t => eq_intervalIntegral_of_isLinearEvolution_zero hT hν₀ hν₁ A₀ hvLin t⟩
    have hEqInv : invFun f = ⟨(v, dv), hpMem⟩ := by
      refine (hSol f).choose_spec.2 ⟨(v, dv), hpMem⟩ ?_ |>.symm
      ext t; change (A₀ (v t) + f t) - A₀ (v t) = f t; abel
    rw [hEqInv]
    change max ‖v‖ ‖dv‖ ≤ C₀ * ‖f‖
    have h0 : ‖(0 : LittleHolder L 3 ν)‖ = 0 := norm_zero
    rw [h0, zero_add] at hvBd
    change ‖v‖ + ‖dv‖ ≤ C₀ * ‖f‖ at hvBd
    exact (max_le_add_of_nonneg (norm_nonneg _) (norm_nonneg _)).trans hvBd
  let eLin : PathDom L ν T hT hν₀ hν₁ ≃ₗ[ℝ] C(Icc (0 : ℝ) T, LittleHolder L 2 ν) :=
    { toFun := cauchyOp hT hν₀ hν₁ A₀
      map_add' := (cauchyOp hT hν₀ hν₁ A₀).map_add
      map_smul' := (cauchyOp hT hν₀ hν₁ A₀).map_smul
      invFun := invFun
      left_inv := hInv_uniq
      right_inv := hInv_spec }
  have hContInv : Continuous eLin.symm := by
    let Lsymm : C(Icc (0 : ℝ) T, LittleHolder L 2 ν) →L[ℝ] PathDom L ν T hT hν₀ hν₁ :=
      LinearMap.mkContinuous eLin.symm.toLinearMap C₀ hInv_bd
    exact Lsymm.continuous
  exact ⟨{ eLin with
      continuous_toFun := (cauchyOp hT hν₀ hν₁ A₀).continuous
      continuous_invFun := hContInv },
    by ext p t; rfl⟩

end ZeroInitPathSpace

section ContinuationEstimate

variable {L ν : ℝ} [Fact (0 < L)]

private lemma littleHolderMul_apply_eval {L ν : ℝ} [Fact (0 < L)]
    (hν₀ : 0 ≤ ν) (hν₁ : ν ≤ 1) {k : ℕ} (f g : LittleHolder L k ν) (z : AddCircle L) :
    littleHolderMul hν₀ hν₁ f g z = f z * g z := rfl

private theorem patch_piece_estimate
    {L ν : ℝ} [Fact (0 < L)] (hν₀ : 0 < ν) (hν₁ : ν < 1)
    (a_prof b_prof : LittleHolder L 2 ν)
    (rem : LittleHolder L 3 ν →L[ℝ] LittleHolder L 2 ν)
    {a₀ aMax bMax C_fr C_patch δ M_χ M_coeff ε₁ C_int ε₂ C_rem M_comm M_dχ C_low_piece : ℝ}
    (ha₀ : 0 < a₀) (haMax : 0 ≤ aMax) (hbMax : 0 ≤ bMax)
    (hC_fr : 0 < C_fr) (hC_patch : 0 < C_patch)
    (hδ : 0 < δ) (hM_χ : 0 < M_χ) (hM_coeff : 0 < M_coeff)
    (hε₁ : 0 < ε₁) (hC_int : 0 < C_int) (hε₂ : 0 < ε₂) (hC_rem : 0 ≤ C_rem)
    (hM_comm : 0 ≤ M_comm) (hM_dχ : 0 ≤ M_dχ) (hC_low : 0 ≤ C_low_piece)
    (hFr : ∀ a b : ℝ, a₀ ≤ a → a ≤ aMax → |b| ≤ bMax →
      ∃ A_fr : LittleHolder L 3 ν →L[ℝ] LittleHolder L 2 ν,
        (∀ u j, littleHolderFourierCoeffCLM j (A_fr u) =
          frozenSymbol L a b j * littleHolderFourierCoeffCLM j u) ∧
        ∀ {T : ℝ} (hT : 0 ≤ T), T ≤ 1 →
          ∀ (x : LittleHolder L 3 ν) (f : C(Icc (0 : ℝ) T, LittleHolder L 2 ν)),
            ∃ v : C(Icc (0 : ℝ) T, LittleHolder L 3 ν),
              IsFrozenEvolution hT hν₀ hν₁ A_fr x f v ∧
              (∀ w, IsFrozenEvolution hT hν₀ hν₁ A_fr x f w → w = v) ∧
              ‖v‖ + ‖A_fr.compLeftContinuous ℝ (Icc (0 : ℝ) T) v + f‖ ≤ C_fr * (‖x‖ + ‖f‖))
    (hInt : ∀ (u : LittleHolder L 2 ν) (z : ℝ),
      |circleJet L 2 u.val.val z| ≤
        ε₁ * ‖u‖ + C_int * ‖lowerAxialOrder (Fact.out : 0 < L) hν₀.le hν₁.le u‖)
    (hRem_bd : ∀ u : LittleHolder L 3 ν,
      ‖rem u‖ ≤ ε₂ * ‖u‖ + C_rem * ‖lowerAxialOrder (Fact.out : 0 < L) hν₀.le hν₁.le u‖)
    (hSlope_bd : 2 * (‖a_prof‖ * ‖negAbsDCLM L 2 hν₀ hν₁‖ +
      ‖b_prof‖ * ‖(axialDerivative : LittleHolder L 3 ν →L[ℝ] LittleHolder L 2 ν)‖) * δ ≤
      1 / (8 * C_patch * C_fr))
    (hTopInt_bd : mulBoundConst 2 * M_coeff * (‖negAbsDCLM L 2 hν₀ hν₁‖ +
      ‖(axialDerivative : LittleHolder L 3 ν →L[ℝ] LittleHolder L 2 ν)‖) * ε₁ ≤
      1 / (8 * C_patch * C_fr))
    (hEps2_eq : M_χ * ε₂ = 1 / (8 * C_patch * C_fr))
    (hLow_bd : M_χ * C_rem + 2 * (mulBoundConst 2 * M_coeff *
      (C_int * (‖negAbsDCLM L 1 hν₀ hν₁‖ +
        ‖(axialDerivative : LittleHolder L 2 ν →L[ℝ] LittleHolder L 1 ν)‖) +
      ‖negAbsDCLM L 1 hν₀ hν₁‖ +
        ‖(axialDerivative : LittleHolder L 2 ν →L[ℝ] LittleHolder L 1 ν)‖)) +
      aMax * M_comm + bMax * M_dχ ≤ C_low_piece)
    (center : ℝ) (χ : LittleHolder L 3 ν)
    (hχ_nn : ∀ x : AddCircle L, 0 ≤ χ x) (hχ_le1 : ∀ x : AddCircle L, χ x ≤ 1)
    (hχ_supp : ∀ x : AddCircle L, χ x ≠ 0 → dist x (center : AddCircle L) < δ)
    (hχ₀_le : ‖littleHolderMul hν₀.le hν₁.le
      (lowerAxialOrder (Fact.out : 0 < L) hν₀.le hν₁.le χ)‖ ≤ M_χ)
    (hCoeff_a : ‖littleHolderMul hν₀.le hν₁.le
      (lowerAxialOrder (Fact.out : 0 < L) hν₀.le hν₁.le χ)
      (a_prof - constLittleHolder (Fact.out : 0 < L) hν₀.le hν₁.le 2 (a_prof (center : AddCircle L)))‖ ≤ M_coeff)
    (hCoeff_b : ‖littleHolderMul hν₀.le hν₁.le
      (lowerAxialOrder (Fact.out : 0 < L) hν₀.le hν₁.le χ)
      (b_prof - constLittleHolder (Fact.out : 0 < L) hν₀.le hν₁.le 2 (b_prof (center : AddCircle L)))‖ ≤ M_coeff)
    {C_comm : ℝ} (hC_comm_le : C_comm ≤ M_comm)
    (hComm : ∀ u : LittleHolder L 3 ν,
      ‖negAbsDCLM L 2 hν₀ hν₁ (littleHolderMul hν₀.le hν₁.le χ u) -
        littleHolderMul hν₀.le hν₁.le (lowerAxialOrder (Fact.out : 0 < L) hν₀.le hν₁.le χ)
          (negAbsDCLM L 2 hν₀ hν₁ u)‖ ≤
        C_comm * ‖lowerAxialOrder (Fact.out : 0 < L) hν₀.le hν₁.le u‖)
    (hdχ_le : ‖littleHolderMul hν₀.le hν₁.le (axialDerivative χ)‖ ≤ M_dχ)
    {T : ℝ} (hT : 0 ≤ T) (hT_one : T ≤ 1) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    {A_s : LittleHolder L 3 ν →L[ℝ] LittleHolder L 2 ν}
    {a_s b_s : LittleHolder L 2 ν} {rem_s : LittleHolder L 3 ν →L[ℝ] LittleHolder L 2 ν}
    (p : PathDom L ν T hT hν₀ hν₁) (f : C(Icc (0 : ℝ) T, LittleHolder L 2 ν))
    (hdv_eq : ∀ t : Icc (0 : ℝ) T, p.1.2 t = A_s (p.1.1 t) + f t)
    (ha_s_lo : ∀ z : AddCircle L, a₀ ≤ a_s z) (ha_s_hi : ∀ z : AddCircle L, a_s z ≤ aMax)
    (hb_s_bd : ∀ z : AddCircle L, |b_s z| ≤ bMax)
    (ha_s_pt : ∀ z : AddCircle L, a_s z = (1 - s) * a₀ + s * a_prof z)
    (hb_s_pt : ∀ z : AddCircle L, b_s z = s * b_prof z)
    (hrem_s : ∀ u : LittleHolder L 3 ν, rem_s u = s • rem u)
    (hA_s_decomp : ∀ u : LittleHolder L 3 ν,
      A_s u = littleHolderMul hν₀.le hν₁.le a_s (negAbsDCLM L 2 hν₀ hν₁ u) +
        littleHolderMul hν₀.le hν₁.le b_s (axialDerivative u) + rem_s u) :
    ‖(littleHolderMul hν₀.le hν₁.le χ).compLeftContinuous ℝ (Icc (0 : ℝ) T) p.1.1‖ ≤
      C_fr * (M_χ * ‖f‖ + (1 / (8 * C_patch * C_fr) + 1 / (8 * C_patch * C_fr) +
        1 / (8 * C_patch * C_fr)) * ‖p.1.1‖ +
        C_low_piece * ‖(lowerAxialOrder (Fact.out : 0 < L) hν₀.le hν₁.le).compLeftContinuous
          ℝ (Icc (0 : ℝ) T) p.1.1‖) := by
  have hL : 0 < L := Fact.out
  let J : LittleHolder L 3 ν →L[ℝ] LittleHolder L 2 ν := lowerAxialOrder hL hν₀.le hν₁.le
  let J₁ : LittleHolder L 2 ν →L[ℝ] LittleHolder L 1 ν := lowerAxialOrder hL hν₀.le hν₁.le
  let N_neg2 : ℝ := ‖negAbsDCLM L 2 hν₀ hν₁‖
  let N_neg1 : ℝ := ‖negAbsDCLM L 1 hν₀ hν₁‖
  let N_der2 : ℝ := ‖(axialDerivative : LittleHolder L 3 ν →L[ℝ] LittleHolder L 2 ν)‖
  let N_der1 : ℝ := ‖(axialDerivative : LittleHolder L 2 ν →L[ℝ] LittleHolder L 1 ν)‖
  let v := p.1.1
  let dv := p.1.2
  let χ₀ : LittleHolder L 2 ν := J χ
  let vi := (littleHolderMul hν₀.le hν₁.le χ).compLeftContinuous ℝ (Icc (0 : ℝ) T) v
  let ai : ℝ := a_s (center : AddCircle L)
  let bi : ℝ := b_s (center : AddCircle L)
  have hai_lo : a₀ ≤ ai := ha_s_lo _
  have hai_hi : ai ≤ aMax := ha_s_hi _
  have hbi_bd : |bi| ≤ bMax := hb_s_bd _
  obtain ⟨A_fr, hA_sym, hEvol_i⟩ := hFr ai bi hai_lo hai_hi hbi_bd
  have hA_eq : A_fr = ai • negAbsDCLM L 2 hν₀ hν₁ + bi • axialDerivative :=
    frozen_operator_eq hν₀ hν₁ ai bi A_fr hA_sym
  let diffA : LittleHolder L 3 ν →L[ℝ] LittleHolder L 2 ν :=
    (littleHolderMul hν₀.le hν₁.le χ₀).comp A_s - A_fr.comp (littleHolderMul hν₀.le hν₁.le χ)
  let g_i : C(Icc (0 : ℝ) T, LittleHolder L 2 ν) :=
    (littleHolderMul hν₀.le hν₁.le χ₀).compLeftContinuous ℝ (Icc (0 : ℝ) T) f +
      diffA.compLeftContinuous ℝ (Icc (0 : ℝ) T) v
  have hvi_init : vi ⟨0, left_mem_Icc.2 hT⟩ = 0 := by
    change littleHolderMul hν₀.le hν₁.le χ (v ⟨0, left_mem_Icc.2 hT⟩) = 0
    rw [p.property.1, map_zero]
  have hvi_der : ∀ t : Icc (0 : ℝ) T,
      HasDerivWithinAt (fun r => J (IccExtend hT vi r)) (A_fr (vi t) + g_i t) (Icc 0 T) (t : ℝ) := by
    intro t
    let mulχ₀ := littleHolderMul (L := L) (k := 2) hν₀.le hν₁.le χ₀
    have hExtEq : (fun r => J (IccExtend hT vi r)) = fun r => mulχ₀ (J (IccExtend hT v r)) := by
      funext r
      have hEx : IccExtend hT vi r = littleHolderMul hν₀.le hν₁.le χ (IccExtend hT v r) := rfl
      rw [hEx]
      exact lowerAxialOrder_mul hν₀ hν₁ χ (IccExtend hT v r)
    rw [hExtEq]
    have hD := mulχ₀.hasFDerivAt.comp_hasDerivWithinAt (t : ℝ)
      (hasDerivWithinAt_of_mem_pathDom hT hν₀ hν₁ p t)
    refine hD.congr_deriv ?_
    change mulχ₀ (dv t) = A_fr (vi t) + (mulχ₀ (f t) + (mulχ₀ (A_s (v t)) - A_fr (vi t)))
    rw [hdv_eq t, map_add]
    abel
  obtain ⟨wi, hwi_sol, hwi_uniq, hwi_bd⟩ := hEvol_i hT hT_one 0 g_i
  have hvi_eq : vi = wi := hwi_uniq vi ⟨hvi_init, hvi_der⟩
  have hvi_norm : ‖vi‖ ≤ C_fr * ‖g_i‖ := by
    rw [hvi_eq]
    have h0 : ‖(0 : LittleHolder L 3 ν)‖ = 0 := norm_zero
    rw [h0, zero_add] at hwi_bd
    exact (le_add_of_nonneg_right (norm_nonneg _)).trans hwi_bd
  refine hvi_norm.trans (mul_le_mul_of_nonneg_left ?_ hC_fr.le)
  have hCoef_nn : 0 ≤ 1 / (8 * C_patch * C_fr) + 1 / (8 * C_patch * C_fr) + 1 / (8 * C_patch * C_fr) :=
    add_nonneg (add_nonneg (one_div_nonneg.mpr (mul_nonneg (mul_nonneg (by norm_num) hC_patch.le) hC_fr.le))
      (one_div_nonneg.mpr (mul_nonneg (mul_nonneg (by norm_num) hC_patch.le) hC_fr.le)))
      (one_div_nonneg.mpr (mul_nonneg (mul_nonneg (by norm_num) hC_patch.le) hC_fr.le))
  have hG_nn : 0 ≤ M_χ * ‖f‖ +
      (1 / (8 * C_patch * C_fr) + 1 / (8 * C_patch * C_fr) + 1 / (8 * C_patch * C_fr)) * ‖v‖ +
      C_low_piece * ‖J.compLeftContinuous ℝ (Icc (0 : ℝ) T) v‖ :=
    add_nonneg (add_nonneg (mul_nonneg hM_χ.le (norm_nonneg f)) (mul_nonneg hCoef_nn (norm_nonneg v)))
      (mul_nonneg hC_low (norm_nonneg _))
  refine (ContinuousMap.norm_le _ hG_nn).mpr fun t => ?_
  let u := v t
  have hg_eq : g_i t =
      littleHolderMul hν₀.le hν₁.le χ₀ (f t) +
      littleHolderMul hν₀.le hν₁.le χ₀ (rem_s u) +
      littleHolderMul hν₀.le hν₁.le
        (littleHolderMul hν₀.le hν₁.le χ₀ (a_s - constLittleHolder hL hν₀.le hν₁.le 2 ai))
        (negAbsDCLM L 2 hν₀ hν₁ u) +
      littleHolderMul hν₀.le hν₁.le
        (littleHolderMul hν₀.le hν₁.le χ₀ (b_s - constLittleHolder hL hν₀.le hν₁.le 2 bi))
        (axialDerivative u) -
      ai • (negAbsDCLM L 2 hν₀ hν₁ (littleHolderMul hν₀.le hν₁.le χ u) -
        littleHolderMul hν₀.le hν₁.le χ₀ (negAbsDCLM L 2 hν₀ hν₁ u)) -
      bi • littleHolderMul hν₀.le hν₁.le (axialDerivative χ) (J u) := by
    apply Subtype.ext
    apply Subtype.ext
    funext z
    have hAx := congrArg (fun q : LittleHolder L 2 ν => q z)
      (axialDerivative_mul_sub hν₀ hν₁ χ u)
    dsimp only [χ₀, J] at hAx ⊢
    simp only [littleHolder_sub_apply, littleHolderMul_apply_eval] at hAx
    have hAx' : axialDerivative (littleHolderMul hν₀.le hν₁.le χ u) z =
        lowerAxialOrder hL hν₀.le hν₁.le χ z * axialDerivative u z +
          axialDerivative χ z * lowerAxialOrder hL hν₀.le hν₁.le u z := by
      linarith [hAx]
    change (littleHolderMul hν₀.le hν₁.le (lowerAxialOrder hL hν₀.le hν₁.le χ) (f t) +
        (littleHolderMul hν₀.le hν₁.le (lowerAxialOrder hL hν₀.le hν₁.le χ) (A_s u) -
          A_fr (littleHolderMul hν₀.le hν₁.le χ u))) z = _
    rw [hA_s_decomp u, hA_eq]
    simp only [littleHolder_add_apply, littleHolder_sub_apply, littleHolder_smul_apply,
      add_apply, smul_apply, littleHolderMul_apply_eval, constLittleHolder_apply]
    rw [hAx']
    ring
  have hu_le : ‖u‖ ≤ ‖v‖ := v.norm_coe_le_norm t
  have hJu_le : ‖J u‖ ≤ ‖J.compLeftContinuous ℝ (Icc (0 : ℝ) T) v‖ :=
    (J.compLeftContinuous ℝ (Icc (0 : ℝ) T) v).norm_coe_le_norm t
  have hf_le : ‖f t‖ ≤ ‖f‖ := f.norm_coe_le_norm t
  have hT1 : ‖littleHolderMul hν₀.le hν₁.le χ₀ (f t)‖ ≤ M_χ * ‖f‖ :=
    ((littleHolderMul hν₀.le hν₁.le χ₀).le_opNorm _).trans
      (mul_le_mul hχ₀_le hf_le (norm_nonneg _) hM_χ.le)
  have hRem_s_bd : ‖rem_s u‖ ≤ ε₂ * ‖u‖ + C_rem * ‖J u‖ := by
    have h1 : ‖rem_s u‖ = s * ‖rem u‖ := by
      rw [hrem_s u, norm_smul, Real.norm_eq_abs, abs_of_nonneg hs.1]
    rw [h1]
    exact (mul_le_of_le_one_left (norm_nonneg _) hs.2).trans (hRem_bd u)
  have hT2 : ‖littleHolderMul hν₀.le hν₁.le χ₀ (rem_s u)‖ ≤
      (1 / (8 * C_patch * C_fr)) * ‖v‖ + (M_χ * C_rem) * ‖J.compLeftContinuous ℝ (Icc (0 : ℝ) T) v‖ := by
    have h1 : ‖littleHolderMul hν₀.le hν₁.le χ₀ (rem_s u)‖ ≤ M_χ * (ε₂ * ‖v‖ + C_rem * ‖J u‖) :=
      ((littleHolderMul hν₀.le hν₁.le χ₀).le_opNorm _).trans
        (mul_le_mul hχ₀_le (hRem_s_bd.trans (add_le_add
          (mul_le_mul_of_nonneg_left hu_le hε₂.le) le_rfl)) (norm_nonneg _) hM_χ.le)
    calc
      _ ≤ M_χ * ε₂ * ‖v‖ + (M_χ * C_rem) * ‖J u‖ := by linarith
      _ = (1 / (8 * C_patch * C_fr)) * ‖v‖ + (M_χ * C_rem) * ‖J u‖ := by rw [hEps2_eq]
      _ ≤ _ := add_le_add le_rfl (mul_le_mul_of_nonneg_left hJu_le (mul_nonneg hM_χ.le hC_rem))
  let φ_a := littleHolderMul hν₀.le hν₁.le χ₀ (a_s - constLittleHolder hL hν₀.le hν₁.le 2 ai)
  have hφ_a_sup : ∀ z : ℝ, |liftCircle L φ_a.val.val z| ≤ ‖a_prof‖ * δ := fun z => by
    have hEval : liftCircle L φ_a.val.val z =
        χ (z : AddCircle L) * (a_s (z : AddCircle L) - a_s (center : AddCircle L)) := by
      dsimp only [φ_a]
      rw [show liftCircle L (littleHolderMul hν₀.le hν₁.le χ₀ _).val.val z =
          littleHolderMul hν₀.le hν₁.le χ₀ _ (z : AddCircle L) from rfl]
      rw [littleHolderMul_apply_eval, littleHolder_sub_apply, constLittleHolder_apply]
      rfl
    rw [hEval]
    by_cases hcz : χ (z : AddCircle L) = 0
    · rw [hcz, zero_mul, abs_zero]
      exact mul_nonneg (norm_nonneg _) hδ.le
    · have hdist := hχ_supp (z : AddCircle L) hcz
      have h01 : |χ (z : AddCircle L)| ≤ 1 := by
        rw [abs_of_nonneg (hχ_nn _)]; exact hχ_le1 _
      have ha_diff : |a_s (z : AddCircle L) - a_s (center : AddCircle L)| ≤ ‖a_prof‖ * δ := by
        have heq : a_s (z : AddCircle L) - a_s (center : AddCircle L) =
            s * (a_prof (z : AddCircle L) - a_prof (center : AddCircle L)) := by
          rw [ha_s_pt, ha_s_pt]; ring
        rw [heq, abs_mul, abs_of_nonneg hs.1]
        have hmv := abs_sub_le_norm_mul_dist (by norm_num : 1 ≤ 2) a_prof z center
        calc
          s * |a_prof (z : AddCircle L) - a_prof (center : AddCircle L)|
              ≤ 1 * (‖a_prof‖ * dist (z : AddCircle L) (center : AddCircle L)) :=
                mul_le_mul hs.2 hmv (abs_nonneg _) zero_le_one
          _ ≤ ‖a_prof‖ * δ := by rw [one_mul]; exact mul_le_mul_of_nonneg_left hdist.le (norm_nonneg _)
      rw [abs_mul]
      exact (mul_le_mul h01 ha_diff (abs_nonneg _) zero_le_one).trans (by rw [one_mul])
  have hφ_a_norm : ‖φ_a‖ ≤ M_coeff := by
    have heq : φ_a = s • littleHolderMul hν₀.le hν₁.le χ₀
        (a_prof - constLittleHolder hL hν₀.le hν₁.le 2 (a_prof (center : AddCircle L))) := by
      apply Subtype.ext
      apply Subtype.ext
      funext z
      dsimp only [φ_a, ai]
      simp only [littleHolder_smul_apply, littleHolderMul_apply_eval,
        littleHolder_sub_apply, constLittleHolder_apply]
      rw [ha_s_pt, ha_s_pt]
      ring
    rw [heq, norm_smul, Real.norm_eq_abs, abs_of_nonneg hs.1]
    exact (mul_le_mul hs.2 hCoeff_a (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
  let φ_b := littleHolderMul hν₀.le hν₁.le χ₀ (b_s - constLittleHolder hL hν₀.le hν₁.le 2 bi)
  have hφ_b_sup : ∀ z : ℝ, |liftCircle L φ_b.val.val z| ≤ ‖b_prof‖ * δ := fun z => by
    have hEval : liftCircle L φ_b.val.val z =
        χ (z : AddCircle L) * (b_s (z : AddCircle L) - b_s (center : AddCircle L)) := by
      dsimp only [φ_b]
      rw [show liftCircle L (littleHolderMul hν₀.le hν₁.le χ₀ _).val.val z =
          littleHolderMul hν₀.le hν₁.le χ₀ _ (z : AddCircle L) from rfl]
      rw [littleHolderMul_apply_eval, littleHolder_sub_apply, constLittleHolder_apply]
      rfl
    rw [hEval]
    by_cases hcz : χ (z : AddCircle L) = 0
    · rw [hcz, zero_mul, abs_zero]
      exact mul_nonneg (norm_nonneg _) hδ.le
    · have hdist := hχ_supp (z : AddCircle L) hcz
      have h01 : |χ (z : AddCircle L)| ≤ 1 := by
        rw [abs_of_nonneg (hχ_nn _)]; exact hχ_le1 _
      have hb_diff : |b_s (z : AddCircle L) - b_s (center : AddCircle L)| ≤ ‖b_prof‖ * δ := by
        have heq : b_s (z : AddCircle L) - b_s (center : AddCircle L) =
            s * (b_prof (z : AddCircle L) - b_prof (center : AddCircle L)) := by
          rw [hb_s_pt, hb_s_pt]; ring
        rw [heq, abs_mul, abs_of_nonneg hs.1]
        have hmv := abs_sub_le_norm_mul_dist (by norm_num : 1 ≤ 2) b_prof z center
        calc
          s * |b_prof (z : AddCircle L) - b_prof (center : AddCircle L)|
              ≤ 1 * (‖b_prof‖ * dist (z : AddCircle L) (center : AddCircle L)) :=
                mul_le_mul hs.2 hmv (abs_nonneg _) zero_le_one
          _ ≤ ‖b_prof‖ * δ := by rw [one_mul]; exact mul_le_mul_of_nonneg_left hdist.le (norm_nonneg _)
      rw [abs_mul]
      exact (mul_le_mul h01 hb_diff (abs_nonneg _) zero_le_one).trans (by rw [one_mul])
  have hφ_b_norm : ‖φ_b‖ ≤ M_coeff := by
    have heq : φ_b = s • littleHolderMul hν₀.le hν₁.le χ₀
        (b_prof - constLittleHolder hL hν₀.le hν₁.le 2 (b_prof (center : AddCircle L))) := by
      apply Subtype.ext
      apply Subtype.ext
      funext z
      dsimp only [φ_b, bi]
      simp only [littleHolder_smul_apply, littleHolderMul_apply_eval,
        littleHolder_sub_apply, constLittleHolder_apply]
      rw [hb_s_pt, hb_s_pt]
      ring
    rw [heq, norm_smul, Real.norm_eq_abs, abs_of_nonneg hs.1]
    exact (mul_le_mul hs.2 hCoeff_b (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
  let neg_u := negAbsDCLM L 2 hν₀ hν₁ u
  let der_u := axialDerivative u
  have hLow_neg : ‖J₁ neg_u‖ ≤ N_neg1 * ‖J u‖ := by
    dsimp [neg_u]
    rw [lowerAxialOrder_negAbsDCLM]
    exact (negAbsDCLM L 1 hν₀ hν₁).le_opNorm (J u)
  have hLow_der : ‖J₁ der_u‖ ≤ N_der1 * ‖J u‖ := by
    dsimp [der_u]
    rw [lowerAxialOrder_axialDerivative hν₀ hν₁]
    exact (axialDerivative : LittleHolder L 2 ν →L[ℝ] LittleHolder L 1 ν).le_opNorm (J u)
  have hNeg_bd : ‖neg_u‖ ≤ N_neg2 * ‖v‖ :=
    ((negAbsDCLM L 2 hν₀ hν₁).le_opNorm u).trans (mul_le_mul_of_nonneg_left hu_le (norm_nonneg _))
  have hDer_bd : ‖der_u‖ ≤ N_der2 * ‖v‖ :=
    ((axialDerivative : LittleHolder L 3 ν →L[ℝ] LittleHolder L 2 ν).le_opNorm u).trans
      (mul_le_mul_of_nonneg_left hu_le (norm_nonneg _))
  let Mu_neg : ℝ := ε₁ * (N_neg2 * ‖v‖) + C_int * (N_neg1 * ‖J u‖)
  let Mu_der : ℝ := ε₁ * (N_der2 * ‖v‖) + C_int * (N_der1 * ‖J u‖)
  have hMu_neg : ∀ z : ℝ, |circleJet L 2 neg_u.val.val z| ≤ Mu_neg := fun z => by
    refine (hInt neg_u z).trans (add_le_add
      (mul_le_mul_of_nonneg_left hNeg_bd hε₁.le)
      (mul_le_mul_of_nonneg_left hLow_neg hC_int.le))
  have hMu_der : ∀ z : ℝ, |circleJet L 2 der_u.val.val z| ≤ Mu_der := fun z => by
    refine (hInt der_u z).trans (add_le_add
      (mul_le_mul_of_nonneg_left hDer_bd hε₁.le)
      (mul_le_mul_of_nonneg_left hLow_der hC_int.le))
  have hMu_neg_nn : 0 ≤ Mu_neg :=
    add_nonneg (mul_nonneg hε₁.le (mul_nonneg (norm_nonneg _) (norm_nonneg _)))
      (mul_nonneg hC_int.le (mul_nonneg (norm_nonneg _) (norm_nonneg _)))
  have hMu_der_nn : 0 ≤ Mu_der :=
    add_nonneg (mul_nonneg hε₁.le (mul_nonneg (norm_nonneg _) (norm_nonneg _)))
      (mul_nonneg hC_int.le (mul_nonneg (norm_nonneg _) (norm_nonneg _)))
  have hT3 := norm_littleHolderMul_le_sharp (L := L) (k := 1) hL hν₀.le hν₁.le φ_a neg_u
    (mul_nonneg (norm_nonneg _) hδ.le) hMu_neg_nn hφ_a_sup hMu_neg
  have hT4 := norm_littleHolderMul_le_sharp (L := L) (k := 1) hL hν₀.le hν₁.le φ_b der_u
    (mul_nonneg (norm_nonneg _) hδ.le) hMu_der_nn hφ_b_sup hMu_der
  have hmb := mulBoundConst_nonneg 2
  have hφa_nn : 0 ≤ mulBoundConst 2 * M_coeff := mul_nonneg hmb hM_coeff.le
  have hT3_le : ‖littleHolderMul hν₀.le hν₁.le φ_a neg_u‖ ≤
      2 * (‖a_prof‖ * δ) * (N_neg2 * ‖v‖) +
        mulBoundConst 2 * M_coeff * (ε₁ * (N_neg2 * ‖v‖) + (C_int * N_neg1 + N_neg1) * ‖J u‖) := by
    refine hT3.trans (add_le_add
      (mul_le_mul_of_nonneg_left hNeg_bd (mul_nonneg zero_le_two (mul_nonneg (norm_nonneg _) hδ.le)))
      (mul_le_mul (mul_le_mul_of_nonneg_left hφ_a_norm hmb)
        (by dsimp [Mu_neg]; linarith [hLow_neg]) (add_nonneg hMu_neg_nn (norm_nonneg _)) hφa_nn))
  have hT4_le : ‖littleHolderMul hν₀.le hν₁.le φ_b der_u‖ ≤
      2 * (‖b_prof‖ * δ) * (N_der2 * ‖v‖) +
        mulBoundConst 2 * M_coeff * (ε₁ * (N_der2 * ‖v‖) + (C_int * N_der1 + N_der1) * ‖J u‖) := by
    refine hT4.trans (add_le_add
      (mul_le_mul_of_nonneg_left hDer_bd (mul_nonneg zero_le_two (mul_nonneg (norm_nonneg _) hδ.le)))
      (mul_le_mul (mul_le_mul_of_nonneg_left hφ_b_norm hmb)
        (by dsimp [Mu_der]; linarith [hLow_der]) (add_nonneg hMu_der_nn (norm_nonneg _)) hφa_nn))
  have hT34_sum : ‖littleHolderMul hν₀.le hν₁.le φ_a neg_u‖ +
      ‖littleHolderMul hν₀.le hν₁.le φ_b der_u‖ ≤
      (1 / (8 * C_patch * C_fr) + 1 / (8 * C_patch * C_fr)) * ‖v‖ +
        (mulBoundConst 2 * M_coeff * (C_int * (N_neg1 + N_der1) + N_neg1 + N_der1) * 2) *
          ‖J.compLeftContinuous ℝ (Icc (0 : ℝ) T) v‖ := by
    have hSlope : 2 * (‖a_prof‖ * δ) * (N_neg2 * ‖v‖) + 2 * (‖b_prof‖ * δ) * (N_der2 * ‖v‖) ≤
        (1 / (8 * C_patch * C_fr)) * ‖v‖ := by
      calc
        _ = (2 * (‖a_prof‖ * N_neg2 + ‖b_prof‖ * N_der2) * δ) * ‖v‖ := by ring
        _ ≤ (1 / (8 * C_patch * C_fr)) * ‖v‖ := mul_le_mul_of_nonneg_right hSlope_bd (norm_nonneg _)
    have hTopInt : mulBoundConst 2 * M_coeff * (ε₁ * (N_neg2 * ‖v‖)) +
        mulBoundConst 2 * M_coeff * (ε₁ * (N_der2 * ‖v‖)) ≤
        (1 / (8 * C_patch * C_fr)) * ‖v‖ := by
      calc
        _ = (mulBoundConst 2 * M_coeff * (N_neg2 + N_der2) * ε₁) * ‖v‖ := by ring
        _ ≤ (1 / (8 * C_patch * C_fr)) * ‖v‖ := mul_le_mul_of_nonneg_right hTopInt_bd (norm_nonneg _)
    have hK_nn : 0 ≤ mulBoundConst 2 * M_coeff * (C_int * (N_neg1 + N_der1) + N_neg1 + N_der1) :=
      mul_nonneg hφa_nn (add_nonneg (add_nonneg (mul_nonneg hC_int.le
        (add_nonneg (norm_nonneg _) (norm_nonneg _))) (norm_nonneg _)) (norm_nonneg _))
    have hLow1 : mulBoundConst 2 * M_coeff * ((C_int * N_neg1 + N_neg1) * ‖J u‖) +
        mulBoundConst 2 * M_coeff * ((C_int * N_der1 + N_der1) * ‖J u‖) ≤
        (mulBoundConst 2 * M_coeff * (C_int * (N_neg1 + N_der1) + N_neg1 + N_der1) * 2) *
          ‖J.compLeftContinuous ℝ (Icc (0 : ℝ) T) v‖ := by
      have hsum : mulBoundConst 2 * M_coeff * ((C_int * N_neg1 + N_neg1) * ‖J u‖) +
          mulBoundConst 2 * M_coeff * ((C_int * N_der1 + N_der1) * ‖J u‖) =
          (mulBoundConst 2 * M_coeff * (C_int * (N_neg1 + N_der1) + N_neg1 + N_der1)) * ‖J u‖ := by ring
      rw [hsum]
      calc
        _ ≤ (mulBoundConst 2 * M_coeff * (C_int * (N_neg1 + N_der1) + N_neg1 + N_der1) * 2) * ‖J u‖ :=
            mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hK_nn (by norm_num)) (norm_nonneg _)
        _ ≤ _ := mul_le_mul_of_nonneg_left hJu_le (mul_nonneg hK_nn zero_le_two)
    linarith [hT3_le, hT4_le, hSlope, hTopInt, hLow1]
  have hT5 : ‖ai • (negAbsDCLM L 2 hν₀ hν₁ (littleHolderMul hν₀.le hν₁.le χ u) -
        littleHolderMul hν₀.le hν₁.le χ₀ (negAbsDCLM L 2 hν₀ hν₁ u))‖ ≤
      (aMax * M_comm) * ‖J.compLeftContinuous ℝ (Icc (0 : ℝ) T) v‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (ha₀.trans_le hai_lo)]
    refine (mul_le_mul hai_hi (hComm u) (norm_nonneg _) haMax).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul hC_comm_le hJu_le (norm_nonneg _) hM_comm) haMax
  have hT6 : ‖bi • littleHolderMul hν₀.le hν₁.le (axialDerivative χ) (J u)‖ ≤
      (bMax * M_dχ) * ‖J.compLeftContinuous ℝ (Icc (0 : ℝ) T) v‖ := by
    rw [norm_smul, Real.norm_eq_abs]
    have hOp := (littleHolderMul hν₀.le hν₁.le (axialDerivative χ)).le_opNorm (J u)
    refine (mul_le_mul hbi_bd hOp (norm_nonneg _) hbMax).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul hdχ_le hJu_le (norm_nonneg _) hM_dχ) hbMax
  rw [hg_eq]
  have hTri1 := norm_sub_le
    (littleHolderMul hν₀.le hν₁.le χ₀ (f t) + littleHolderMul hν₀.le hν₁.le χ₀ (rem_s u) +
      littleHolderMul hν₀.le hν₁.le φ_a neg_u + littleHolderMul hν₀.le hν₁.le φ_b der_u -
      ai • (negAbsDCLM L 2 hν₀ hν₁ (littleHolderMul hν₀.le hν₁.le χ u) -
        littleHolderMul hν₀.le hν₁.le χ₀ (negAbsDCLM L 2 hν₀ hν₁ u)))
    (bi • littleHolderMul hν₀.le hν₁.le (axialDerivative χ) (J u))
  have hTri2 := norm_sub_le
    (littleHolderMul hν₀.le hν₁.le χ₀ (f t) + littleHolderMul hν₀.le hν₁.le χ₀ (rem_s u) +
      littleHolderMul hν₀.le hν₁.le φ_a neg_u + littleHolderMul hν₀.le hν₁.le φ_b der_u)
    (ai • (negAbsDCLM L 2 hν₀ hν₁ (littleHolderMul hν₀.le hν₁.le χ u) -
      littleHolderMul hν₀.le hν₁.le χ₀ (negAbsDCLM L 2 hν₀ hν₁ u)))
  have hTri3 := norm_add_le
    (littleHolderMul hν₀.le hν₁.le χ₀ (f t) + littleHolderMul hν₀.le hν₁.le χ₀ (rem_s u) +
      littleHolderMul hν₀.le hν₁.le φ_a neg_u)
    (littleHolderMul hν₀.le hν₁.le φ_b der_u)
  have hTri4 := norm_add_le
    (littleHolderMul hν₀.le hν₁.le χ₀ (f t) + littleHolderMul hν₀.le hν₁.le χ₀ (rem_s u))
    (littleHolderMul hν₀.le hν₁.le φ_a neg_u)
  have hTri5 := norm_add_le
    (littleHolderMul hν₀.le hν₁.le χ₀ (f t))
    (littleHolderMul hν₀.le hν₁.le χ₀ (rem_s u))
  have hLow_mul := mul_le_mul_of_nonneg_right hLow_bd
    (norm_nonneg (J.compLeftContinuous ℝ (Icc (0 : ℝ) T) v))
  linarith [hTri1, hTri2, hTri3, hTri4, hTri5, hT1, hT2, hT34_sum, hT5, hT6, hLow_mul]

set_option maxHeartbeats 600000 in
private theorem segment_apriori_estimate
    (hν₀ : 0 < ν) (hν₁ : ν < 1)
    (A : LittleHolder L 3 ν →L[ℝ] LittleHolder L 2 ν)
    (a_prof b_prof : LittleHolder L 2 ν)
    (ha_pos : ∀ z : AddCircle L, 0 < a_prof z)
    (rem : LittleHolder L 3 ν →L[ℝ] LittleHolder L 2 ν)
    (hDecomp : ∀ v : LittleHolder L 3 ν,
      A v = littleHolderMul hν₀.le hν₁.le a_prof (negAbsDCLM L 2 hν₀ hν₁ v) +
        littleHolderMul hν₀.le hν₁.le b_prof (axialDerivative v) + rem v)
    (hRem : ∀ ε > 0, ∃ Cε ≥ 0, ∀ v : LittleHolder L 3 ν,
      ‖rem v‖ ≤ ε * ‖v‖ + Cε * ‖lowerAxialOrder (Fact.out : 0 < L) hν₀.le hν₁.le v‖) :
    ∃ (a₀ : ℝ) (_ : 0 < a₀) (T₁ : ℝ) (_ : 0 < T₁) (C_seg : ℝ) (_ : 0 < C_seg),
      ∀ {T : ℝ} (hT : 0 ≤ T), T ≤ T₁ →
        ∀ s ∈ Icc (0 : ℝ) 1, ∀ p : PathDom L ν T hT hν₀ hν₁,
          ‖p‖ ≤ C_seg * ‖cauchyOp hT hν₀ hν₁ ((a₀ • negAbsDCLM L 2 hν₀ hν₁) +
            s • (A - a₀ • negAbsDCLM L 2 hν₀ hν₁)) p‖ := by
  have hL : 0 < L := Fact.out
  let J : LittleHolder L 3 ν →L[ℝ] LittleHolder L 2 ν := lowerAxialOrder hL hν₀.le hν₁.le
  have hContA : Continuous (fun z : AddCircle L => a_prof z) :=
    continuous_coinduced_dom.mpr a_prof.val.property.1.continuous
  obtain ⟨zMin, _, hzMin⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hContA.continuousOn
  let a₀ : ℝ := a_prof zMin
  have ha₀ : 0 < a₀ := ha_pos zMin
  have ha_ge : ∀ z : AddCircle L, a₀ ≤ a_prof z := fun z => hzMin (Set.mem_univ z)
  have ha_le : ∀ z : AddCircle L, a_prof z ≤ ‖a_prof‖ := fun z => by
    refine Quotient.inductionOn z fun r => ?_
    have h1 := abs_circleJet_le_norm a_prof.val (Nat.zero_le 2) r
    change |liftCircle L a_prof.val.val r| ≤ ‖a_prof‖ at h1
    exact (le_abs_self _).trans h1
  have hb_le : ∀ z : AddCircle L, |b_prof z| ≤ ‖b_prof‖ := fun z => by
    refine Quotient.inductionOn z fun r => ?_
    have h1 := abs_circleJet_le_norm b_prof.val (Nat.zero_le 2) r
    change |liftCircle L b_prof.val.val r| ≤ ‖b_prof‖ at h1
    exact h1
  let aMax : ℝ := a₀ + ‖a_prof‖
  let bMax : ℝ := ‖b_prof‖
  have haMax : 0 ≤ aMax := add_nonneg ha₀.le (norm_nonneg _)
  have hbMax : 0 ≤ bMax := norm_nonneg _
  obtain ⟨C_fr, hC_fr, hFr⟩ :=
    exists_unique_frozenEvolution L 2 hν₀ hν₁ a₀ aMax bMax 1 ha₀ haMax hbMax
  let C_patch : ℝ := 3 * (3 + 1 : ℝ) + 12
  have hC_patch : 0 < C_patch := by norm_num [C_patch]
  let N_neg2 : ℝ := ‖negAbsDCLM L 2 hν₀ hν₁‖
  let N_neg1 : ℝ := ‖negAbsDCLM L 1 hν₀ hν₁‖
  let N_der2 : ℝ := ‖(axialDerivative : LittleHolder L 3 ν →L[ℝ] LittleHolder L 2 ν)‖
  let N_der1 : ℝ := ‖(axialDerivative : LittleHolder L 2 ν →L[ℝ] LittleHolder L 1 ν)‖
  let D_slope : ℝ := 2 * (‖a_prof‖ * N_neg2 + ‖b_prof‖ * N_der2) + 1
  have hD_slope : 0 < D_slope :=
    add_pos_of_nonneg_of_pos
      (mul_nonneg zero_le_two (add_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))
        (mul_nonneg (norm_nonneg _) (norm_nonneg _)))) zero_lt_one
  let δ : ℝ := 1 / (8 * C_patch * C_fr * D_slope)
  have hδ : 0 < δ :=
    one_div_pos.mpr (mul_pos (mul_pos (mul_pos (by norm_num) hC_patch) hC_fr) hD_slope)
  obtain ⟨N, hNpos, center, χ, hχ_cd, hχ_nn, hχ_sum, hχ_supp, hPatch⟩ :=
    exists_smooth_periodic_partition_overlap hL hν₀ hν₁.le 3 hδ
  have : Nonempty (Fin N) := ⟨0, hNpos⟩
  let χ₀ : Fin N → LittleHolder L 2 ν := fun i => J (χ i)
  let M_χ : ℝ := 1 + ⨆ i : Fin N, ‖littleHolderMul hν₀.le hν₁.le (χ₀ i)‖
  have hM_χ : 0 < M_χ := by
    have : 0 ≤ ⨆ i : Fin N, ‖littleHolderMul hν₀.le hν₁.le (χ₀ i)‖ :=
      le_ciSup_of_le (Finite.bddAbove_range _) ⟨0, hNpos⟩ (norm_nonneg _)
    linarith
  let M_coeff : ℝ := 1 +
    (⨆ i : Fin N, ‖littleHolderMul hν₀.le hν₁.le (χ₀ i)
      (a_prof - constLittleHolder hL hν₀.le hν₁.le 2 (a_prof (center i)))‖) +
    (⨆ i : Fin N, ‖littleHolderMul hν₀.le hν₁.le (χ₀ i)
      (b_prof - constLittleHolder hL hν₀.le hν₁.le 2 (b_prof (center i)))‖)
  have hM_coeff : 0 < M_coeff := by
    have h1 : 0 ≤ ⨆ i : Fin N, ‖littleHolderMul hν₀.le hν₁.le (χ₀ i)
        (a_prof - constLittleHolder hL hν₀.le hν₁.le 2 (a_prof (center i)))‖ :=
      le_ciSup_of_le (Finite.bddAbove_range _) ⟨0, hNpos⟩ (norm_nonneg _)
    have h2 : 0 ≤ ⨆ i : Fin N, ‖littleHolderMul hν₀.le hν₁.le (χ₀ i)
        (b_prof - constLittleHolder hL hν₀.le hν₁.le 2 (b_prof (center i)))‖ :=
      le_ciSup_of_le (Finite.bddAbove_range _) ⟨0, hNpos⟩ (norm_nonneg _)
    linarith
  let ε₁ : ℝ := 1 / (8 * C_patch * C_fr * mulBoundConst 2 * M_coeff * (N_neg2 + N_der2 + 1))
  have hmb_pos : 0 < mulBoundConst 2 := by
    simp only [mulBoundConst, Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  have hε₁ : 0 < ε₁ := by
    dsimp [ε₁]
    refine one_div_pos.mpr ?_
    refine mul_pos (mul_pos (mul_pos (mul_pos (mul_pos (by norm_num) hC_patch) hC_fr) hmb_pos) hM_coeff) ?_
    exact add_pos_of_nonneg_of_pos (add_nonneg (norm_nonneg _) (norm_nonneg _)) zero_lt_one
  obtain ⟨C_int, hC_int, hInt⟩ :=
    exists_interp_top_circleJet_le (L := L) (k := 1) hL hν₀ hν₁.le hε₁
  let ε₂ : ℝ := 1 / (8 * C_patch * C_fr * M_χ)
  have hε₂ : 0 < ε₂ := by
    dsimp [ε₂]
    exact one_div_pos.mpr (mul_pos (mul_pos (mul_pos (by norm_num) hC_patch) hC_fr) hM_χ)
  obtain ⟨C_rem, hC_rem, hRem_bd⟩ := hRem ε₂ hε₂
  have hComm : ∀ i : Fin N, ∃ C_c ≥ 0, ∀ u : LittleHolder L 3 ν,
      ‖negAbsDCLM L 2 hν₀ hν₁ (littleHolderMul hν₀.le hν₁.le (χ i) u) -
        littleHolderMul hν₀.le hν₁.le (χ₀ i) (negAbsDCLM L 2 hν₀ hν₁ u)‖ ≤ C_c * ‖J u‖ :=
    fun i => commutator_negAbsD_mul_le L 2 hν₀ hν₁ (χ i) (hχ_cd i)
  choose C_comm hC_comm_nn hC_comm using hComm
  let M_comm : ℝ := ⨆ i : Fin N, C_comm i
  have hM_comm : 0 ≤ M_comm := le_ciSup_of_le (Finite.bddAbove_range _) ⟨0, hNpos⟩ (hC_comm_nn _)
  let M_dχ : ℝ := ⨆ i : Fin N, ‖littleHolderMul hν₀.le hν₁.le (axialDerivative (χ i))‖
  have hM_dχ : 0 ≤ M_dχ := le_ciSup_of_le (Finite.bddAbove_range _) ⟨0, hNpos⟩ (norm_nonneg _)
  let C_low_piece : ℝ :=
    M_χ * C_rem +
    2 * (mulBoundConst 2 * M_coeff * (C_int * (N_neg1 + N_der1) + N_neg1 + N_der1)) +
    aMax * M_comm + bMax * M_dχ
  have hC_low_piece : 0 ≤ C_low_piece := by
    dsimp [C_low_piece]
    refine add_nonneg (add_nonneg (add_nonneg (mul_nonneg hM_χ.le hC_rem) ?_)
      (mul_nonneg haMax hM_comm)) (mul_nonneg hbMax hM_dχ)
    refine mul_nonneg zero_le_two (mul_nonneg (mul_nonneg hmb_pos.le hM_coeff.le) ?_)
    have hnd : 0 ≤ N_neg1 + N_der1 := add_nonneg (norm_nonneg _) (norm_nonneg _)
    exact add_nonneg (add_nonneg (mul_nonneg hC_int.le hnd) (norm_nonneg _)) (norm_nonneg _)
  let C₃ : ℝ := 2 * C_patch * C_fr * (M_χ + C_low_piece + 1)
  have hC₃ : 0 < C₃ := by
    dsimp [C₃]
    exact mul_pos (mul_pos (mul_pos zero_lt_two hC_patch) hC_fr)
      (add_pos (add_pos_of_pos_of_nonneg hM_χ hC_low_piece) zero_lt_one)
  let A₀ : LittleHolder L 3 ν →L[ℝ] LittleHolder L 2 ν := a₀ • negAbsDCLM L 2 hν₀ hν₁
  let M_A : ℝ := ‖A₀‖ + ‖A‖ + 1
  have hM_A : 0 < M_A := add_pos_of_nonneg_of_pos (add_nonneg (norm_nonneg _) (norm_nonneg _)) zero_lt_one
  let T₁ : ℝ := min 1 (1 / (2 * (C₃ * M_A + 1)))
  have hT₁ : 0 < T₁ := lt_min zero_lt_one
    (one_div_pos.mpr (mul_pos zero_lt_two (add_pos_of_nonneg_of_pos (mul_nonneg hC₃.le hM_A.le) zero_lt_one)))
  let C_seg : ℝ := max (2 * C₃ * (1 + T₁)) (M_A * (2 * C₃ * (1 + T₁)) + 1)
  have hC_seg : 0 < C_seg :=
    lt_of_lt_of_le (mul_pos (mul_pos zero_lt_two hC₃) (add_pos zero_lt_one hT₁)) (le_max_left _ _)
  have hSlope_bd : 2 * (‖a_prof‖ * N_neg2 + ‖b_prof‖ * N_der2) * δ ≤ 1 / (8 * C_patch * C_fr) := by
    calc
      2 * (‖a_prof‖ * N_neg2 + ‖b_prof‖ * N_der2) * δ
          ≤ D_slope * δ := mul_le_mul_of_nonneg_right (by dsimp [D_slope]; linarith) hδ.le
      _ = 1 / (8 * C_patch * C_fr) := by dsimp [δ]; field_simp [hD_slope.ne']
  have hTopInt_bd : mulBoundConst 2 * M_coeff * (N_neg2 + N_der2) * ε₁ ≤ 1 / (8 * C_patch * C_fr) := by
    have hDen : 0 < N_neg2 + N_der2 + 1 :=
      add_pos_of_nonneg_of_pos (add_nonneg (norm_nonneg _) (norm_nonneg _)) zero_lt_one
    calc
      mulBoundConst 2 * M_coeff * (N_neg2 + N_der2) * ε₁
          ≤ mulBoundConst 2 * M_coeff * (N_neg2 + N_der2 + 1) * ε₁ := by
            refine mul_le_mul_of_nonneg_right ?_ hε₁.le
            exact mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hmb_pos.le hM_coeff.le)
      _ = 1 / (8 * C_patch * C_fr) := by
          dsimp [ε₁]; field_simp [hmb_pos.ne', hM_coeff.ne', hDen.ne']
  have hEps2_eq : M_χ * ε₂ = 1 / (8 * C_patch * C_fr) := by
    dsimp [ε₂]; field_simp [hM_χ.ne']
  refine ⟨a₀, ha₀, T₁, hT₁, C_seg, hC_seg, ?_⟩
  intro T hT hT₁_le s hs p
  have hT_one : T ≤ 1 := hT₁_le.trans (min_le_left _ _)
  let A_s : LittleHolder L 3 ν →L[ℝ] LittleHolder L 2 ν := A₀ + s • (A - A₀)
  let f : C(Icc (0 : ℝ) T, LittleHolder L 2 ν) := cauchyOp hT hν₀ hν₁ A_s p
  let v : C(Icc (0 : ℝ) T, LittleHolder L 3 ν) := p.1.1
  let dv : C(Icc (0 : ℝ) T, LittleHolder L 2 ν) := p.1.2
  have hA_s_opNorm : ‖A_s‖ ≤ M_A := by
    have hEq : A_s = (1 - s) • A₀ + s • A := by dsimp [A_s]; module
    rw [hEq]
    have h1 : ‖(1 - s) • A₀ + s • A‖ ≤ ‖(1 - s) • A₀‖ + ‖s • A‖ := norm_add_le _ _
    have h2 : ‖(1 - s) • A₀‖ = (1 - s) * ‖A₀‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hs.2)]
    have h3 : ‖s • A‖ = s * ‖A‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hs.1]
    dsimp [M_A]
    nlinarith [hs.1, hs.2, norm_nonneg A₀, norm_nonneg A]
  have hdv_eq : ∀ t : Icc (0 : ℝ) T, dv t = A_s (v t) + f t := fun t => by
    change p.1.2 t = A_s (p.1.1 t) + (p.1.2 t - A_s (p.1.1 t))
    abel
  let a_s : LittleHolder L 2 ν := (1 - s) • constLittleHolder hL hν₀.le hν₁.le 2 a₀ + s • a_prof
  let b_s : LittleHolder L 2 ν := s • b_prof
  let rem_s : LittleHolder L 3 ν →L[ℝ] LittleHolder L 2 ν := s • rem
  have ha_s_pt : ∀ z : AddCircle L, a_s z = (1 - s) * a₀ + s * a_prof z := fun z => by
    dsimp only [a_s]
    simp only [littleHolder_add_apply, littleHolder_smul_apply, constLittleHolder_apply]
  have hb_s_pt : ∀ z : AddCircle L, b_s z = s * b_prof z := fun z => by
    dsimp only [b_s]
    simp only [littleHolder_smul_apply]
  have hA_s_decomp : ∀ u : LittleHolder L 3 ν,
      A_s u = littleHolderMul hν₀.le hν₁.le a_s (negAbsDCLM L 2 hν₀ hν₁ u) +
        littleHolderMul hν₀.le hν₁.le b_s (axialDerivative u) + rem_s u := by
    intro u
    change a₀ • negAbsDCLM L 2 hν₀ hν₁ u + s • (A u - a₀ • negAbsDCLM L 2 hν₀ hν₁ u) = _
    rw [hDecomp u]
    apply Subtype.ext
    apply Subtype.ext
    funext z
    simp only [rem_s, littleHolder_add_apply, littleHolder_sub_apply, littleHolder_smul_apply,
      smul_apply, littleHolderMul_apply_eval]
    rw [ha_s_pt z, hb_s_pt z]
    ring
  have ha_s_lo : ∀ z : AddCircle L, a₀ ≤ a_s z := fun z => by
    rw [ha_s_pt]; nlinarith [hs.1, hs.2, ha_ge z]
  have ha_s_hi : ∀ z : AddCircle L, a_s z ≤ aMax := fun z => by
    rw [ha_s_pt]; dsimp [aMax]; nlinarith [hs.1, hs.2, ha₀, ha_ge z, ha_le z]
  have hb_s_bd : ∀ z : AddCircle L, |b_s z| ≤ bMax := fun z => by
    rw [hb_s_pt, abs_mul, abs_of_nonneg hs.1]; dsimp [bMax]
    exact (mul_le_mul hs.2 (hb_le z) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  have hv_patch : ‖v‖ ≤ C_patch * ⨆ i : Fin N,
      ‖(littleHolderMul hν₀.le hν₁.le (χ i)).compLeftContinuous ℝ (Icc (0 : ℝ) T) v‖ := by
    have hSup_nn : 0 ≤ ⨆ i : Fin N,
        ‖(littleHolderMul hν₀.le hν₁.le (χ i)).compLeftContinuous ℝ (Icc (0 : ℝ) T) v‖ :=
      le_ciSup_of_le (Finite.bddAbove_range _) ⟨0, hNpos⟩ (norm_nonneg _)
    refine (ContinuousMap.norm_le _ (mul_nonneg hC_patch.le hSup_nn)).mpr fun t => ?_
    refine (hPatch (v t)).trans (mul_le_mul_of_nonneg_left ?_ hC_patch.le)
    refine ciSup_le fun i => ?_
    exact (ContinuousMap.norm_coe_le_norm
      ((littleHolderMul hν₀.le hν₁.le (χ i)).compLeftContinuous ℝ (Icc (0 : ℝ) T) v) t).trans
      (le_ciSup (Finite.bddAbove_range (fun j : Fin N =>
        ‖(littleHolderMul hν₀.le hν₁.le (χ j)).compLeftContinuous ℝ (Icc (0 : ℝ) T) v‖)) i)
  have hPiece : ∀ i : Fin N,
      ‖(littleHolderMul hν₀.le hν₁.le (χ i)).compLeftContinuous ℝ (Icc (0 : ℝ) T) v‖ ≤
        C_fr * (M_χ * ‖f‖ + (1 / (8 * C_patch * C_fr) + 1 / (8 * C_patch * C_fr) +
          1 / (8 * C_patch * C_fr)) * ‖v‖ + C_low_piece * ‖J.compLeftContinuous ℝ (Icc (0 : ℝ) T) v‖) := by
    intro i
    have hχ_le1 : ∀ z : AddCircle L, χ i z ≤ 1 := fun z => by
      rw [← hχ_sum z]
      exact Finset.single_le_sum (fun j _ => hχ_nn j z) (Finset.mem_univ i)
    have hχ₀_le : ‖littleHolderMul hν₀.le hν₁.le (χ₀ i)‖ ≤ M_χ := by
      dsimp only [M_χ]
      exact le_add_of_nonneg_of_le zero_le_one
        (le_ciSup (Finite.bddAbove_range (fun j : Fin N => ‖littleHolderMul hν₀.le hν₁.le (χ₀ j)‖)) i)
    have hCoeff_a : ‖littleHolderMul hν₀.le hν₁.le (χ₀ i)
        (a_prof - constLittleHolder hL hν₀.le hν₁.le 2 (a_prof (center i)))‖ ≤ M_coeff := by
      have h1 : 0 ≤ ⨆ j : Fin N, ‖littleHolderMul hν₀.le hν₁.le (χ₀ j)
          (b_prof - constLittleHolder hL hν₀.le hν₁.le 2 (b_prof (center j)))‖ :=
        le_ciSup_of_le (Finite.bddAbove_range _) ⟨0, hNpos⟩ (norm_nonneg _)
      have h2 := le_ciSup (Finite.bddAbove_range (fun j : Fin N =>
        ‖littleHolderMul hν₀.le hν₁.le (χ₀ j)
          (a_prof - constLittleHolder hL hν₀.le hν₁.le 2 (a_prof (center j)))‖)) i
      dsimp only [M_coeff]
      linarith
    have hCoeff_b : ‖littleHolderMul hν₀.le hν₁.le (χ₀ i)
        (b_prof - constLittleHolder hL hν₀.le hν₁.le 2 (b_prof (center i)))‖ ≤ M_coeff := by
      have h1 : 0 ≤ ⨆ j : Fin N, ‖littleHolderMul hν₀.le hν₁.le (χ₀ j)
          (a_prof - constLittleHolder hL hν₀.le hν₁.le 2 (a_prof (center j)))‖ :=
        le_ciSup_of_le (Finite.bddAbove_range _) ⟨0, hNpos⟩ (norm_nonneg _)
      have h2 := le_ciSup (Finite.bddAbove_range (fun j : Fin N =>
        ‖littleHolderMul hν₀.le hν₁.le (χ₀ j)
          (b_prof - constLittleHolder hL hν₀.le hν₁.le 2 (b_prof (center j)))‖)) i
      dsimp only [M_coeff]
      linarith
    exact patch_piece_estimate hν₀ hν₁ a_prof b_prof rem ha₀ haMax hbMax
      hC_fr hC_patch hδ hM_χ hM_coeff hε₁ hC_int hε₂ hC_rem hM_comm hM_dχ hC_low_piece
      hFr hInt hRem_bd hSlope_bd hTopInt_bd hEps2_eq le_rfl (center i) (χ i) (hχ_nn i)
      hχ_le1 (hχ_supp i) hχ₀_le hCoeff_a hCoeff_b
      (le_ciSup (Finite.bddAbove_range (fun j : Fin N => C_comm j)) i) (hC_comm i)
      (le_ciSup (Finite.bddAbove_range (fun j : Fin N => ‖littleHolderMul hν₀.le hν₁.le (axialDerivative (χ j))‖)) i)
      hT hT_one hs p f hdv_eq ha_s_lo ha_s_hi hb_s_bd ha_s_pt hb_s_pt (fun _ => rfl) hA_s_decomp
  have hv_absorb : ‖v‖ ≤ C₃ * (‖f‖ + ‖J.compLeftContinuous ℝ (Icc (0 : ℝ) T) v‖) := by
    have hSup : (⨆ i : Fin N, ‖(littleHolderMul hν₀.le hν₁.le (χ i)).compLeftContinuous ℝ (Icc (0 : ℝ) T) v‖) ≤
        C_fr * (M_χ * ‖f‖ + (1 / (8 * C_patch * C_fr) + 1 / (8 * C_patch * C_fr) +
          1 / (8 * C_patch * C_fr)) * ‖v‖ + C_low_piece * ‖J.compLeftContinuous ℝ (Icc (0 : ℝ) T) v‖) :=
      ciSup_le hPiece
    have hv_mul : ‖v‖ ≤ (C_patch * C_fr * (M_χ * ‖f‖ + C_low_piece * ‖J.compLeftContinuous ℝ (Icc (0 : ℝ) T) v‖)) +
        (3 / 8 : ℝ) * ‖v‖ := by
      have hCoef : C_patch * C_fr * (1 / (8 * C_patch * C_fr) + 1 / (8 * C_patch * C_fr) +
          1 / (8 * C_patch * C_fr)) = 3 / 8 := by
        field_simp [hC_patch.ne', hC_fr.ne']; ring
      calc
        ‖v‖ ≤ C_patch * (C_fr * (M_χ * ‖f‖ + (1 / (8 * C_patch * C_fr) + 1 / (8 * C_patch * C_fr) +
            1 / (8 * C_patch * C_fr)) * ‖v‖ + C_low_piece * ‖J.compLeftContinuous ℝ (Icc (0 : ℝ) T) v‖)) :=
            hv_patch.trans (mul_le_mul_of_nonneg_left hSup hC_patch.le)
        _ = C_patch * C_fr * (M_χ * ‖f‖ + C_low_piece * ‖J.compLeftContinuous ℝ (Icc (0 : ℝ) T) v‖) +
            (C_patch * C_fr * (1 / (8 * C_patch * C_fr) + 1 / (8 * C_patch * C_fr) +
              1 / (8 * C_patch * C_fr))) * ‖v‖ := by ring
        _ = _ := by rw [hCoef]
    have hv_half : (1 / 2 : ℝ) * ‖v‖ ≤
        C_patch * C_fr * (M_χ + C_low_piece + 1) * (‖f‖ + ‖J.compLeftContinuous ℝ (Icc (0 : ℝ) T) v‖) := by
      have hf_nn : 0 ≤ ‖f‖ := norm_nonneg _
      have hj_nn : 0 ≤ ‖J.compLeftContinuous ℝ (Icc (0 : ℝ) T) v‖ := norm_nonneg _
      have hInner : M_χ * ‖f‖ + C_low_piece * ‖J.compLeftContinuous ℝ (Icc (0 : ℝ) T) v‖ ≤
          (M_χ + C_low_piece + 1) * (‖f‖ + ‖J.compLeftContinuous ℝ (Icc (0 : ℝ) T) v‖) := by
        have hM1 : M_χ ≤ M_χ + C_low_piece + 1 := by linarith [hC_low_piece]
        have hM2 : C_low_piece ≤ M_χ + C_low_piece + 1 := by linarith [hM_χ]
        calc
          M_χ * ‖f‖ + C_low_piece * ‖J.compLeftContinuous ℝ (Icc (0 : ℝ) T) v‖
              ≤ (M_χ + C_low_piece + 1) * ‖f‖ +
                (M_χ + C_low_piece + 1) * ‖J.compLeftContinuous ℝ (Icc (0 : ℝ) T) v‖ :=
              add_le_add (mul_le_mul_of_nonneg_right hM1 hf_nn)
                (mul_le_mul_of_nonneg_right hM2 hj_nn)
          _ = (M_χ + C_low_piece + 1) * (‖f‖ + ‖J.compLeftContinuous ℝ (Icc (0 : ℝ) T) v‖) := by ring
      have h1 : C_patch * C_fr * (M_χ * ‖f‖ + C_low_piece * ‖J.compLeftContinuous ℝ (Icc (0 : ℝ) T) v‖) ≤
          C_patch * C_fr * (M_χ + C_low_piece + 1) * (‖f‖ + ‖J.compLeftContinuous ℝ (Icc (0 : ℝ) T) v‖) := by
        rw [mul_assoc (C_patch * C_fr)]
        exact mul_le_mul_of_nonneg_left hInner (mul_nonneg hC_patch.le hC_fr.le)
      linarith [norm_nonneg v]
    dsimp [C₃]
    linarith
  have hdv_bd : ‖dv‖ ≤ M_A * ‖v‖ + ‖f‖ := by
    refine (ContinuousMap.norm_le _ (add_nonneg (mul_nonneg hM_A.le (norm_nonneg v)) (norm_nonneg f))).mpr fun t => ?_
    rw [hdv_eq t]
    exact (norm_add_le _ _).trans (add_le_add
      ((A_s.le_opNorm (v t)).trans (mul_le_mul hA_s_opNorm (v.norm_coe_le_norm t) (norm_nonneg _) hM_A.le))
      (f.norm_coe_le_norm t))
  have hJv_bd : ‖J.compLeftContinuous ℝ (Icc (0 : ℝ) T) v‖ ≤ T * ‖dv‖ := by
    refine (ContinuousMap.norm_le _ (mul_nonneg hT (norm_nonneg _))).mpr fun t => ?_
    change ‖J (v t)‖ ≤ T * ‖dv‖
    rw [p.property.2 t]
    have hBound : ∀ r ∈ Set.uIoc (0 : ℝ) (t : ℝ), ‖IccExtend hT dv r‖ ≤ ‖dv‖ := fun r _ => by
      change ‖dv (Set.projIcc 0 T hT r)‖ ≤ ‖dv‖
      exact dv.norm_coe_le_norm _
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const hBound
    rw [sub_zero, abs_of_nonneg t.property.1, mul_comm] at hle
    exact hle.trans (mul_le_mul_of_nonneg_right t.property.2 (norm_nonneg _))
  have hv_final : ‖v‖ ≤ (2 * C₃ * (1 + T₁)) * ‖f‖ := by
    have hSmall : C₃ * (M_A * T) ≤ 1 / 2 := by
      have hT_bd : T ≤ 1 / (2 * (C₃ * M_A + 1)) := hT₁_le.trans (min_le_right _ _)
      have hDenPos : 0 < 2 * (C₃ * M_A + 1) :=
        mul_pos zero_lt_two (add_pos_of_nonneg_of_pos (mul_nonneg hC₃.le hM_A.le) zero_lt_one)
      calc
        C₃ * (M_A * T) = (C₃ * M_A) * T := by ring
        _ ≤ (C₃ * M_A) * (1 / (2 * (C₃ * M_A + 1))) :=
            mul_le_mul_of_nonneg_left hT_bd (mul_nonneg hC₃.le hM_A.le)
        _ ≤ (C₃ * M_A + 1) * (1 / (2 * (C₃ * M_A + 1))) :=
            mul_le_mul_of_nonneg_right (by linarith) (one_div_nonneg.mpr hDenPos.le)
        _ = 1 / 2 := by field_simp [hDenPos.ne']
    have h1 : ‖v‖ ≤ C₃ * (1 + T₁) * ‖f‖ + (1 / 2 : ℝ) * ‖v‖ := by
      calc
        ‖v‖ ≤ C₃ * (‖f‖ + T * (M_A * ‖v‖ + ‖f‖)) :=
            hv_absorb.trans (mul_le_mul_of_nonneg_left
              (add_le_add le_rfl (hJv_bd.trans (mul_le_mul_of_nonneg_left hdv_bd hT))) hC₃.le)
        _ = C₃ * (1 + T) * ‖f‖ + (C₃ * (M_A * T)) * ‖v‖ := by ring
        _ ≤ C₃ * (1 + T₁) * ‖f‖ + (1 / 2 : ℝ) * ‖v‖ :=
            add_le_add (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) hC₃.le) (norm_nonneg _))
              (mul_le_mul_of_nonneg_right hSmall (norm_nonneg _))
    linarith
  have hdv_final : ‖dv‖ ≤ (M_A * (2 * C₃ * (1 + T₁)) + 1) * ‖f‖ := by
    calc
      ‖dv‖ ≤ M_A * ((2 * C₃ * (1 + T₁)) * ‖f‖) + ‖f‖ :=
          hdv_bd.trans (add_le_add (mul_le_mul_of_nonneg_left hv_final hM_A.le) le_rfl)
      _ = (M_A * (2 * C₃ * (1 + T₁)) + 1) * ‖f‖ := by ring
  change max ‖v‖ ‖dv‖ ≤ C_seg * ‖f‖
  exact max_le (hv_final.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)))
    (hdv_final.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)))

private lemma small_time_linearEvolution_uniq
    {L ν : ℝ} [Fact (0 < L)] {hν₀ : 0 < ν} {hν₁ : ν < 1}
    (A : LittleHolder L 3 ν →L[ℝ] LittleHolder L 2 ν)
    {T : ℝ} (hT : 0 ≤ T)
    (e₁ : PathDom L ν T hT hν₀ hν₁ ≃L[ℝ] C(Icc (0 : ℝ) T, LittleHolder L 2 ν))
    (he₁ : e₁.toContinuousLinearMap = cauchyOp hT hν₀ hν₁ A)
    (x : LittleHolder L 3 ν) (f : C(Icc (0 : ℝ) T, LittleHolder L 2 ν))
    (q : PathDom L ν T hT hν₀ hν₁)
    (hq_eq : cauchyOp hT hν₀ hν₁ A q = f + ContinuousMap.const _ (A x))
    (v' : C(Icc (0 : ℝ) T, LittleHolder L 3 ν)) (hv' : IsLinearEvolution hT hν₀ hν₁ A x f v') :
    v' = ContinuousMap.const _ x + q.1.1 := by
  let g : C(Icc (0 : ℝ) T, LittleHolder L 2 ν) := f + ContinuousMap.const _ (A x)
  let w' : C(Icc (0 : ℝ) T, LittleHolder L 3 ν) := v' - ContinuousMap.const _ x
  let dw' : C(Icc (0 : ℝ) T, LittleHolder L 2 ν) := A.compLeftContinuous ℝ (Icc (0 : ℝ) T) v' + f
  have hv'0 : IsLinearEvolution hT hν₀ hν₁ A 0 g w' := by
    refine ⟨by change v' ⟨0, left_mem_Icc.2 hT⟩ - x = 0; rw [hv'.1, sub_self], fun t => ?_⟩
    let J := lowerAxialOrder (k := 2) (Fact.out : 0 < L) hν₀.le hν₁.le
    have hExt : (fun r => J (IccExtend hT w' r)) =
        fun r => J (IccExtend hT v' r) - J x := by
      funext r
      have hEx : IccExtend hT w' r = IccExtend hT v' r - x := rfl
      rw [hEx, map_sub]
    rw [hExt]
    have hD := (hv'.2 t).sub (hasDerivWithinAt_const (t : ℝ) (Icc 0 T) (J x))
    refine hD.congr_deriv ?_
    change A (v' t) + f t - 0 = A (v' t - x) + (f t + A x)
    rw [map_sub, sub_zero]; abel
  have hMem' : (w', dw') ∈ zeroInitPathSubmodule (L := L) hT hν₀ hν₁ := by
    refine ⟨hv'0.1, fun t => ?_⟩
    have hEq := eq_intervalIntegral_of_isLinearEvolution_zero hT hν₀ hν₁ A hv'0 t
    have hD_eq : A.compLeftContinuous ℝ (Icc (0 : ℝ) T) w' + g = dw' := by
      ext r; change A (v' r - x) + (f r + A x) = A (v' r) + f r; rw [map_sub]; abel
    rwa [hD_eq] at hEq
  let q' : PathDom L ν T hT hν₀ hν₁ := ⟨(w', dw'), hMem'⟩
  have hq' : cauchyOp hT hν₀ hν₁ A q' = g := by
    ext r; change (A (v' r) + f r) - A (v' r - x) = f r + A x; rw [map_sub]; abel
  have hqq' : q' = q := by
    rw [← he₁] at hq' hq_eq
    exact e₁.injective (hq'.trans hq_eq.symm)
  have hw_eq : w' = q.1.1 := congrArg (fun z : PathDom L ν T hT hν₀ hν₁ => z.1.1) hqq'
  ext r
  change v' r = x + q.1.1 r
  have hwr := congrArg (fun z : C(Icc (0 : ℝ) T, LittleHolder L 3 ν) => z r) hw_eq
  change v' r - x = q.1.1 r at hwr
  rw [eq_add_of_sub_eq hwr, add_comm]

private theorem exists_unique_small_time_linearEvolution
    (hν₀ : 0 < ν) (hν₁ : ν < 1)
    (A : LittleHolder L 3 ν →L[ℝ] LittleHolder L 2 ν)
    (a_prof b_prof : LittleHolder L 2 ν)
    (ha_pos : ∀ z : AddCircle L, 0 < a_prof z)
    (rem : LittleHolder L 3 ν →L[ℝ] LittleHolder L 2 ν)
    (hDecomp : ∀ v : LittleHolder L 3 ν,
      A v = littleHolderMul hν₀.le hν₁.le a_prof (negAbsDCLM L 2 hν₀ hν₁ v) +
        littleHolderMul hν₀.le hν₁.le b_prof (axialDerivative v) + rem v)
    (hRem : ∀ ε > 0, ∃ Cε ≥ 0, ∀ v : LittleHolder L 3 ν,
      ‖rem v‖ ≤ ε * ‖v‖ + Cε * ‖lowerAxialOrder (Fact.out : 0 < L) hν₀.le hν₁.le v‖) :
    ∃ (T₁ : ℝ) (_ : 0 < T₁) (C_step : ℝ) (_ : 0 < C_step),
      ∀ {T : ℝ} (hT : 0 ≤ T), T ≤ T₁ →
        ∀ (x : LittleHolder L 3 ν) (f : C(Icc (0 : ℝ) T, LittleHolder L 2 ν)),
          ∃ v : C(Icc (0 : ℝ) T, LittleHolder L 3 ν),
            IsLinearEvolution hT hν₀ hν₁ A x f v ∧
            (∀ w, IsLinearEvolution hT hν₀ hν₁ A x f w → w = v) ∧
            ‖v‖ + ‖A.compLeftContinuous ℝ (Icc (0 : ℝ) T) v + f‖ ≤ C_step * (‖x‖ + ‖f‖) := by
  obtain ⟨a₀, ha₀, T₁, hT₁, C_seg, hC_seg, hSeg⟩ :=
    segment_apriori_estimate hν₀ hν₁ A a_prof b_prof ha_pos rem hDecomp hRem
  let C_step : ℝ := 1 + 2 * C_seg * (1 + ‖A‖) + ‖A‖
  have hC_step : 0 < C_step :=
    add_pos_of_pos_of_nonneg
      (add_pos_of_pos_of_nonneg zero_lt_one
        (mul_nonneg (mul_nonneg zero_le_two hC_seg.le) (add_nonneg zero_le_one (norm_nonneg A))))
      (norm_nonneg A)
  refine ⟨T₁, hT₁, C_step, hC_step, ?_⟩
  intro T hT hT₁_le x f
  let A₀ : LittleHolder L 3 ν →L[ℝ] LittleHolder L 2 ν := a₀ • negAbsDCLM L 2 hν₀ hν₁
  let P₀ : PathDom L ν T hT hν₀ hν₁ →L[ℝ] C(Icc (0 : ℝ) T, LittleHolder L 2 ν) :=
    cauchyOp hT hν₀ hν₁ A₀
  let P₁ : PathDom L ν T hT hν₀ hν₁ →L[ℝ] C(Icc (0 : ℝ) T, LittleHolder L 2 ν) :=
    cauchyOp hT hν₀ hν₁ A
  obtain ⟨e₀, he₀⟩ := frozen_cauchyOp_equiv (L := L) hT hν₀ hν₁ a₀ ha₀ T le_rfl
  have hEst : ∀ s ∈ Icc (0 : ℝ) 1, ∀ p : PathDom L ν T hT hν₀ hν₁,
      ‖p‖ ≤ C_seg * ‖(P₀ + s • (P₁ - P₀)) p‖ := by
    intro s hs p
    change ‖p‖ ≤ C_seg * ‖(cauchyOp hT hν₀ hν₁ A₀ + s • (cauchyOp hT hν₀ hν₁ A - cauchyOp hT hν₀ hν₁ A₀)) p‖
    rw [← cauchyOp_affine hT hν₀ hν₁ A₀ A s]
    exact hSeg hT hT₁_le s hs p
  have he₀' : e₀.toContinuousLinearMap = P₀ := he₀
  obtain ⟨e₁, he₁, he₁_bd⟩ := @exists_inverse_of_segment_estimate
    (PathDom L ν T hT hν₀ hν₁)
    (C(Icc (0 : ℝ) T, LittleHolder L 2 ν))
    (zeroInitPathSubmodule (L := L) hT hν₀ hν₁).normedAddCommGroup
    (zeroInitPathSubmodule (L := L) hT hν₀ hν₁).normedSpace
    inferInstance
    inferInstance
    (instCompleteSpacePathDom hT hν₀ hν₁)
    P₀ P₁ C_seg hC_seg.le hEst ⟨e₀, he₀'⟩
  let g : C(Icc (0 : ℝ) T, LittleHolder L 2 ν) := f + ContinuousMap.const _ (A x)
  let q : PathDom L ν T hT hν₀ hν₁ := e₁.symm g
  let w : C(Icc (0 : ℝ) T, LittleHolder L 3 ν) := q.1.1
  let dw : C(Icc (0 : ℝ) T, LittleHolder L 2 ν) := q.1.2
  let v : C(Icc (0 : ℝ) T, LittleHolder L 3 ν) := ContinuousMap.const _ x + w
  have he₁' : e₁.toContinuousLinearMap = cauchyOp hT hν₀ hν₁ A := he₁
  have hq_eq : cauchyOp hT hν₀ hν₁ A q = g := by
    rw [← he₁']
    exact e₁.apply_symm_apply g
  have hq_norm : ‖q‖ ≤ C_seg * (‖f‖ + ‖A‖ * ‖x‖) := by
    have h1 : ‖e₁.symm.toContinuousLinearMap g‖ ≤ C_seg * ‖g‖ :=
      (e₁.symm.toContinuousLinearMap.le_opNorm g).trans
        (mul_le_mul_of_nonneg_right he₁_bd (norm_nonneg _))
    have hg_bd : ‖g‖ ≤ ‖f‖ + ‖A‖ * ‖x‖ := by
      refine (ContinuousMap.norm_le _ (add_nonneg (norm_nonneg f) (mul_nonneg (norm_nonneg A) (norm_nonneg x)))).mpr fun t => ?_
      change ‖f t + A x‖ ≤ ‖f‖ + ‖A‖ * ‖x‖
      exact (norm_add_le _ _).trans (add_le_add (f.norm_coe_le_norm t) (A.le_opNorm x))
    exact h1.trans (mul_le_mul_of_nonneg_left hg_bd hC_seg.le)
  have hv_init : v ⟨0, left_mem_Icc.2 hT⟩ = x := by
    change x + w ⟨0, left_mem_Icc.2 hT⟩ = x
    rw [q.property.1, add_zero]
  have hv_der : ∀ t : Icc (0 : ℝ) T,
      HasDerivWithinAt
        (fun r => lowerAxialOrder (Fact.out : 0 < L) hν₀.le hν₁.le (IccExtend hT v r))
        (A (v t) + f t) (Icc 0 T) (t : ℝ) := by
    intro t
    let J := lowerAxialOrder (k := 2) (Fact.out : 0 < L) hν₀.le hν₁.le
    have hExt : (fun r => J (IccExtend hT v r)) =
        fun r => J x + J (IccExtend hT w r) := by
      funext r
      have hEx : IccExtend hT v r = x + IccExtend hT w r := rfl
      rw [hEx, map_add]
    rw [hExt]
    have hD := (hasDerivWithinAt_const (t : ℝ) (Icc 0 T) (J x)).add
      (hasDerivWithinAt_of_mem_pathDom hT hν₀ hν₁ q t)
    refine hD.congr_deriv ?_
    have hqt : dw t - A (w t) = f t + A x :=
      congrArg (fun h : C(Icc (0 : ℝ) T, LittleHolder L 2 ν) => h t) hq_eq
    have hqt' : dw t = A (x + w t) + f t := by
      rw [map_add]
      have := eq_add_of_sub_eq hqt
      rw [this]; abel
    rw [zero_add]
    exact hqt'
  refine ⟨v, ⟨hv_init, hv_der⟩, fun v' hv' =>
      small_time_linearEvolution_uniq A hT e₁ he₁' x f q hq_eq v' hv', ?_⟩
  · have hv_bd : ‖v‖ ≤ ‖x‖ + ‖q‖ := by
      refine (ContinuousMap.norm_le _ (add_nonneg (norm_nonneg _) (norm_nonneg _))).mpr fun t => ?_
      change ‖x + w t‖ ≤ ‖x‖ + ‖q‖
      exact (norm_add_le _ _).trans (add_le_add le_rfl ((w.norm_coe_le_norm t).trans (le_max_left ‖w‖ ‖dw‖)))
    have hRhs_eq : A.compLeftContinuous ℝ (Icc (0 : ℝ) T) v + f = dw := by
      ext t
      have hqt : dw t - A (w t) = f t + A x :=
        congrArg (fun h : C(Icc (0 : ℝ) T, LittleHolder L 2 ν) => h t) hq_eq
      change A (x + w t) + f t = dw t
      rw [map_add]
      have := eq_add_of_sub_eq hqt
      rw [this]; abel
    have hRhs_bd : ‖A.compLeftContinuous ℝ (Icc (0 : ℝ) T) v + f‖ ≤ ‖q‖ := by
      rw [hRhs_eq]
      exact le_max_right ‖w‖ ‖dw‖
    calc
      ‖v‖ + ‖A.compLeftContinuous ℝ (Icc (0 : ℝ) T) v + f‖
          ≤ ‖x‖ + 2 * ‖q‖ := by linarith
      _ ≤ ‖x‖ + 2 * (C_seg * (‖f‖ + ‖A‖ * ‖x‖)) := add_le_add le_rfl (mul_le_mul_of_nonneg_left hq_norm zero_le_two)
      _ ≤ (1 + 2 * C_seg * (1 + ‖A‖) + ‖A‖) * (‖x‖ + ‖f‖) := by
          have hAx : 2 * C_seg * (‖A‖ * ‖x‖) ≤ 2 * C_seg * ‖A‖ * (‖x‖ + ‖f‖) := by
            rw [← mul_assoc]
            exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (norm_nonneg f))
              (mul_nonneg (mul_nonneg zero_le_two hC_seg.le) (norm_nonneg A))
          have hCf : 2 * C_seg * ‖f‖ ≤ 2 * C_seg * (‖x‖ + ‖f‖) :=
            mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (norm_nonneg x))
              (mul_nonneg zero_le_two hC_seg.le)
          have h1x : ‖x‖ ≤ (1 + ‖A‖) * (‖x‖ + ‖f‖) :=
            (one_mul ‖x‖).symm.trans_le (mul_le_mul (le_add_of_nonneg_right (norm_nonneg A))
              (le_add_of_nonneg_right (norm_nonneg f)) (norm_nonneg x)
              (add_nonneg zero_le_one (norm_nonneg A)))
          linarith

end ContinuationEstimate

section GluingAndMainExport

variable {L ν : ℝ} [Fact (0 < L)]

private theorem glue_linearEvolution
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hν₀ : 0 < ν) (hν₁ : ν < 1)
    (A : LittleHolder L 3 ν →L[ℝ] LittleHolder L 2 ν)
    (x : LittleHolder L 3 ν) (f : C(Icc (0 : ℝ) (a + b), LittleHolder L 2 ν))
    {f₁ : C(Icc (0 : ℝ) a, LittleHolder L 2 ν)}
    (hf₁ : ∀ t : Icc (0 : ℝ) a, f₁ t = f ⟨t.1, t.2.1, t.2.2.trans (le_add_of_nonneg_right hb)⟩)
    {f₂ : C(Icc (0 : ℝ) b, LittleHolder L 2 ν)}
    (hf₂ : ∀ t : Icc (0 : ℝ) b, f₂ t = f ⟨a + t.1, add_nonneg ha t.2.1, add_le_add le_rfl t.2.2⟩)
    {v₁ : C(Icc (0 : ℝ) a, LittleHolder L 3 ν)} (hv₁ : IsLinearEvolution ha hν₀ hν₁ A x f₁ v₁)
    (hv₁_uniq : ∀ w, IsLinearEvolution ha hν₀ hν₁ A x f₁ w → w = v₁)
    {v₂ : C(Icc (0 : ℝ) b, LittleHolder L 3 ν)}
    (hv₂ : IsLinearEvolution hb hν₀ hν₁ A (v₁ ⟨a, right_mem_Icc.2 ha⟩) f₂ v₂)
    (hv₂_uniq : ∀ w, IsLinearEvolution hb hν₀ hν₁ A (v₁ ⟨a, right_mem_Icc.2 ha⟩) f₂ w → w = v₂) :
    ∃ v : C(Icc (0 : ℝ) (a + b), LittleHolder L 3 ν),
      IsLinearEvolution (add_nonneg ha hb) hν₀ hν₁ A x f v ∧
      (∀ w, IsLinearEvolution (add_nonneg ha hb) hν₀ hν₁ A x f w → w = v) ∧
      ‖v‖ ≤ max ‖v₁‖ ‖v₂‖ ∧
      ∀ t : Icc (0 : ℝ) b,
        v ⟨a + t.1, add_nonneg ha t.2.1, add_le_add le_rfl t.2.2⟩ = v₂ t := by
  let vFun : ℝ → LittleHolder L 3 ν := fun t =>
    if t ≤ a then IccExtend ha v₁ t else IccExtend hb v₂ (t - a)
  have hCont : Continuous vFun := by
    refine Continuous.if (fun t ht => ?_) v₁.continuous.Icc_extend'
      (v₂.continuous.Icc_extend'.comp (continuous_id.sub continuous_const))
    change t ∈ frontier (Iic a) at ht
    rw [frontier_Iic] at ht
    subst ht
    simp only [IccExtend_right, sub_self, IccExtend_left, hv₂.1]
  let v : C(Icc (0 : ℝ) (a + b), LittleHolder L 3 ν) := ⟨fun t => vFun t.1, hCont.comp continuous_subtype_val⟩
  have hv_left : ∀ t : Icc (0 : ℝ) a,
      v ⟨t.1, t.2.1, t.2.2.trans (le_add_of_nonneg_right hb)⟩ = v₁ t := fun t => by
    change (if t.1 ≤ a then IccExtend ha v₁ t.1 else _) = v₁ t
    simp only [t.2.2, ↓reduceIte, IccExtend_of_mem ha v₁ t.2]
  have hv_right : ∀ t : Icc (0 : ℝ) b,
      v ⟨a + t.1, add_nonneg ha t.2.1, add_le_add le_rfl t.2.2⟩ = v₂ t := fun t => by
    change (if a + t.1 ≤ a then IccExtend ha v₁ (a + t.1) else IccExtend hb v₂ (a + t.1 - a)) = v₂ t
    by_cases ht0 : t.1 = 0
    · have hteq : t = ⟨0, left_mem_Icc.2 hb⟩ := Subtype.ext ht0
      subst hteq
      simp only [add_zero, le_refl, ↓reduceIte, IccExtend_right, hv₂.1]
    · have htpos : 0 < t.1 := lt_of_le_of_ne t.2.1 (Ne.symm ht0)
      simp only [show ¬(a + t.1 ≤ a) by linarith, ↓reduceIte,
        show a + t.1 - a = t.1 by ring, IccExtend_of_mem hb v₂ t.2]
  have hv_init : v ⟨0, left_mem_Icc.2 (add_nonneg ha hb)⟩ = x := by
    have := hv_left ⟨0, left_mem_Icc.2 ha⟩
    rwa [hv₁.1] at this
  have hv_der : ∀ t : Icc (0 : ℝ) (a + b),
      HasDerivWithinAt
        (fun r => lowerAxialOrder (Fact.out : 0 < L) hν₀.le hν₁.le (IccExtend (add_nonneg ha hb) v r))
        (A (v t) + f t) (Icc 0 (a + b)) (t : ℝ) := by
    intro t
    let J := lowerAxialOrder (k := 2) (Fact.out : 0 < L) hν₀.le hν₁.le
    have hAgree_left : Set.EqOn (fun r => J (IccExtend (add_nonneg ha hb) v r))
        (fun r => J (IccExtend ha v₁ r)) (Icc 0 a) := by
      intro r hr
      have hr2 : r ∈ Icc 0 (a + b) := ⟨hr.1, hr.2.trans (le_add_of_nonneg_right hb)⟩
      dsimp only
      rw [IccExtend_of_mem (add_nonneg ha hb) v hr2, IccExtend_of_mem ha v₁ hr]
      exact congrArg J (hv_left ⟨r, hr⟩)
    have hAgree_right : Set.EqOn (fun r => J (IccExtend (add_nonneg ha hb) v r))
        (fun r => J (IccExtend hb v₂ (r - a))) (Icc a (a + b)) := by
      intro r hr
      have hr2 : r ∈ Icc 0 (a + b) := ⟨ha.trans hr.1, hr.2⟩
      have hrb : r - a ∈ Icc 0 b := ⟨sub_nonneg.mpr hr.1, by linarith [hr.2]⟩
      dsimp only
      rw [IccExtend_of_mem (add_nonneg ha hb) v hr2, IccExtend_of_mem hb v₂ hrb]
      have := hv_right ⟨r - a, hrb⟩
      have hreq : (⟨a + (r - a), add_nonneg ha hrb.1, add_le_add le_rfl hrb.2⟩ : Icc 0 (a + b)) =
          ⟨r, hr2⟩ := Subtype.ext (by ring)
      rw [hreq] at this
      exact congrArg J this
    have hUnion : Icc (0 : ℝ) (a + b) = Icc 0 a ∪ Icc a (a + b) := by
      ext r; simp only [mem_Icc, mem_union]
      constructor
      · intro hr; by_cases h : r ≤ a
        · exact Or.inl ⟨hr.1, h⟩
        · exact Or.inr ⟨(not_le.mp h).le, hr.2⟩
      · rintro (hr | hr)
        · exact ⟨hr.1, hr.2.trans (le_add_of_nonneg_right hb)⟩
        · exact ⟨ha.trans hr.1, hr.2⟩
    have hD_left : ∀ ht : t.1 ∈ Icc 0 a,
        HasDerivWithinAt (fun r => J (IccExtend (add_nonneg ha hb) v r))
          (A (v t) + f t) (Icc 0 a) t.1 := fun ht => by
      have ht' := hv₁.2 ⟨t.1, ht⟩
      rw [hf₁ ⟨t.1, ht⟩, ← hv_left ⟨t.1, ht⟩] at ht'
      exact ht'.congr_of_mem hAgree_left ht
    have hD_right : ∀ ht : t.1 ∈ Icc a (a + b),
        HasDerivWithinAt (fun r => J (IccExtend (add_nonneg ha hb) v r))
          (A (v t) + f t) (Icc a (a + b)) t.1 := fun ht => by
      have htb : t.1 - a ∈ Icc 0 b := ⟨sub_nonneg.mpr ht.1, by linarith [ht.2]⟩
      have ht' : HasDerivWithinAt (fun r => J (IccExtend hb v₂ r))
          (A (v₂ ⟨t.1 - a, htb⟩) + f₂ ⟨t.1 - a, htb⟩) (Icc 0 b) (t.1 - a) := hv₂.2 ⟨t.1 - a, htb⟩
      have hSub : HasDerivWithinAt (fun r : ℝ => r - a) 1 (Icc a (a + b)) t.1 :=
        (hasDerivWithinAt_id t.1 (Icc a (a + b))).sub_const a
      have hMaps : Set.MapsTo (fun r : ℝ => r - a) (Icc a (a + b)) (Icc 0 b) := fun r hr =>
        ⟨sub_nonneg.mpr hr.1, by linarith [hr.2]⟩
      have hComp := (ht'.scomp t.1 hSub hMaps).congr_deriv (by rw [one_smul])
      have hEqF : f₂ ⟨t.1 - a, htb⟩ = f t := by
        rw [hf₂ ⟨t.1 - a, htb⟩]
        exact congrArg f (Subtype.ext (by ring))
      have hEqV : v₂ ⟨t.1 - a, htb⟩ = v t := by
        rw [← hv_right ⟨t.1 - a, htb⟩]
        exact congrArg v (Subtype.ext (by ring))
      rw [hEqF, hEqV] at hComp
      exact hComp.congr_of_mem hAgree_right ht
    rcases lt_trichotomy t.1 a with hlt | heq | hgt
    · have ht_mem : t.1 ∈ Icc 0 a := ⟨t.2.1, hlt.le⟩
      have hNhd : Icc (0 : ℝ) a ∈ 𝓝[Icc 0 (a + b)] t.1 :=
        mem_nhdsWithin.mpr ⟨Iio a, isOpen_Iio, hlt, fun r ⟨hrIio, hrIcc⟩ => ⟨hrIcc.1, hrIio.le⟩⟩
      exact (hD_left ht_mem).mono_of_mem_nhdsWithin hNhd
    · exact ((hD_left ⟨t.2.1, heq.le⟩).union (hD_right ⟨heq.ge, t.2.2⟩)).mono hUnion.subset
    · have ht_mem : t.1 ∈ Icc a (a + b) := ⟨hgt.le, t.2.2⟩
      have hNhd : Icc a (a + b) ∈ 𝓝[Icc 0 (a + b)] t.1 :=
        mem_nhdsWithin.mpr ⟨Ioi a, isOpen_Ioi, hgt, fun r ⟨hrIoi, hrIcc⟩ => ⟨hrIoi.le, hrIcc.2⟩⟩
      exact (hD_right ht_mem).mono_of_mem_nhdsWithin hNhd
  refine ⟨v, ⟨hv_init, hv_der⟩, fun w hw => ?_, ?_, hv_right⟩
  · let w₁ : C(Icc (0 : ℝ) a, LittleHolder L 3 ν) :=
      ⟨fun t => w ⟨t.1, t.2.1, t.2.2.trans (le_add_of_nonneg_right hb)⟩,
        w.continuous.comp (Continuous.subtype_mk continuous_subtype_val _)⟩
    have hw₁_sol : IsLinearEvolution ha hν₀ hν₁ A x f₁ w₁ := by
      refine ⟨by change w ⟨0, _⟩ = x; exact hw.1, fun t => ?_⟩
      let J := lowerAxialOrder (k := 2) (Fact.out : 0 < L) hν₀.le hν₁.le
      have hSub : Icc (0 : ℝ) a ⊆ Icc 0 (a + b) := fun r hr => ⟨hr.1, hr.2.trans (le_add_of_nonneg_right hb)⟩
      have hAgree : Set.EqOn (fun r => J (IccExtend ha w₁ r))
          (fun r => J (IccExtend (add_nonneg ha hb) w r)) (Icc 0 a) := fun r hr => by
        dsimp only
        rw [IccExtend_of_mem ha w₁ hr, IccExtend_of_mem (add_nonneg ha hb) w (hSub hr)]; rfl
      have ht' := (hw.2 ⟨t.1, hSub t.2⟩).mono hSub
      rw [← hf₁ t] at ht'
      exact ht'.congr_of_mem hAgree t.2
    have hw₁_eq : w₁ = v₁ := hv₁_uniq w₁ hw₁_sol
    let w₂ : C(Icc (0 : ℝ) b, LittleHolder L 3 ν) :=
      ⟨fun t => w ⟨a + t.1, add_nonneg ha t.2.1, add_le_add le_rfl t.2.2⟩,
        w.continuous.comp (Continuous.subtype_mk (continuous_const.add continuous_subtype_val) _)⟩
    have hw₂_sol : IsLinearEvolution hb hν₀ hν₁ A (v₁ ⟨a, right_mem_Icc.2 ha⟩) f₂ w₂ := by
      refine ⟨?_, fun t => ?_⟩
      · have h0 := congrArg (fun q : C(Icc (0 : ℝ) a, LittleHolder L 3 ν) =>
            q ⟨a, right_mem_Icc.2 ha⟩) hw₁_eq
        change w ⟨a, _⟩ = v₁ ⟨a, _⟩ at h0
        change w ⟨a + 0, _⟩ = v₁ ⟨a, _⟩
        simpa only [add_zero] using h0
      · let J := lowerAxialOrder (k := 2) (Fact.out : 0 < L) hν₀.le hν₁.le
        have hMaps : Set.MapsTo (fun r : ℝ => a + r) (Icc 0 b) (Icc 0 (a + b)) :=
          fun r hr => ⟨add_nonneg ha hr.1, add_le_add le_rfl hr.2⟩
        have hAdd : HasDerivWithinAt (fun r : ℝ => a + r) 1 (Icc 0 b) t.1 :=
          (hasDerivWithinAt_id t.1 (Icc 0 b)).const_add a
        have hwt : HasDerivWithinAt (fun r => J (IccExtend (add_nonneg ha hb) w r))
            (A (w ⟨a + t.1, hMaps t.2⟩) + f ⟨a + t.1, hMaps t.2⟩) (Icc 0 (a + b)) (a + t.1) :=
          hw.2 ⟨a + t.1, hMaps t.2⟩
        have hComp := (hwt.scomp t.1 hAdd hMaps).congr_deriv (by rw [one_smul])
        have hAgree : Set.EqOn (fun r => J (IccExtend hb w₂ r))
            (fun r => J (IccExtend (add_nonneg ha hb) w (a + r))) (Icc 0 b) := fun r hr => by
          dsimp only
          rw [IccExtend_of_mem hb w₂ hr, IccExtend_of_mem (add_nonneg ha hb) w (hMaps hr)]; rfl
        rw [← hf₂ t] at hComp
        exact hComp.congr_of_mem hAgree t.2
    have hw₂_eq : w₂ = v₂ := hv₂_uniq w₂ hw₂_sol
    ext t
    by_cases ht : t.1 ≤ a
    · have := congrArg (fun q : C(Icc (0 : ℝ) a, LittleHolder L 3 ν) => q ⟨t.1, t.2.1, ht⟩) hw₁_eq
      rw [← hv_left ⟨t.1, t.2.1, ht⟩] at this
      exact this
    · have htb : t.1 - a ∈ Icc 0 b := ⟨by linarith, by linarith [t.2.2]⟩
      have := congrArg (fun q : C(Icc (0 : ℝ) b, LittleHolder L 3 ν) => q ⟨t.1 - a, htb⟩) hw₂_eq
      rw [← hv_right ⟨t.1 - a, htb⟩] at this
      change w ⟨a + (t.1 - a), _⟩ = v ⟨a + (t.1 - a), _⟩ at this
      have hteq : (⟨a + (t.1 - a), add_nonneg ha htb.1, add_le_add le_rfl htb.2⟩ : Icc 0 (a + b)) = t :=
        Subtype.ext (by ring)
      rwa [hteq] at this
  · refine (ContinuousMap.norm_le _ (le_trans (norm_nonneg _) (le_max_left _ _))).mpr fun t => ?_
    by_cases ht : t.1 ≤ a
    · have h1 := hv_left ⟨t.1, t.2.1, ht⟩
      have h2 : (⟨t.1, t.2.1, ht.trans (le_add_of_nonneg_right hb)⟩ : Icc 0 (a + b)) = t := Subtype.ext rfl
      rw [h2] at h1
      rw [h1]
      exact (v₁.norm_coe_le_norm _).trans (le_max_left _ _)
    · have htb : t.1 - a ∈ Icc 0 b := ⟨by linarith, by linarith [t.2.2]⟩
      have h1 := hv_right ⟨t.1 - a, htb⟩
      have h2 : (⟨a + (t.1 - a), add_nonneg ha htb.1, add_le_add le_rfl htb.2⟩ : Icc 0 (a + b)) = t :=
        Subtype.ext (by ring)
      rw [h2] at h1
      rw [h1]
      exact (v₂.norm_coe_le_norm _).trans (le_max_right _ _)

private lemma isLinearEvolution_congr
    {L ν : ℝ} [Fact (0 < L)] {hν₀ : 0 < ν} {hν₁ : ν < 1}
    (A : LittleHolder L 3 ν →L[ℝ] LittleHolder L 2 ν)
    {T₁ T₂ : ℝ} (hT₁ : 0 ≤ T₁) (hT₂ : 0 ≤ T₂) (hEq : T₁ = T₂)
    (x : LittleHolder L 3 ν)
    (f₁ : C(Icc (0 : ℝ) T₁, LittleHolder L 2 ν))
    (f₂ : C(Icc (0 : ℝ) T₂, LittleHolder L 2 ν))
    (hf : ∀ t : Icc (0 : ℝ) T₂, f₂ t = f₁ ⟨t.1, hEq ▸ t.2⟩)
    (v₁ : C(Icc (0 : ℝ) T₁, LittleHolder L 3 ν))
    (v₂ : C(Icc (0 : ℝ) T₂, LittleHolder L 3 ν))
    (hv : ∀ t : Icc (0 : ℝ) T₂, v₂ t = v₁ ⟨t.1, hEq ▸ t.2⟩)
    (hv₁ : IsLinearEvolution hT₁ hν₀ hν₁ A x f₁ v₁) :
    IsLinearEvolution hT₂ hν₀ hν₁ A x f₂ v₂ := by
  subst hEq
  have hf' : f₂ = f₁ := ContinuousMap.ext fun t => hf t
  have hv' : v₂ = v₁ := ContinuousMap.ext fun t => hv t
  subst hf' hv'
  exact hv₁

private lemma continuousMap_norm_comp_Icc_le
    {E : Type*} [NormedAddCommGroup E]
    {T₁ T₂ : ℝ} (f : C(Icc (0 : ℝ) T₂, E))
    (φ : Icc (0 : ℝ) T₁ → Icc (0 : ℝ) T₂) (hφ : Continuous φ) :
    ‖(⟨fun t => f (φ t), f.continuous.comp hφ⟩ : C(Icc (0 : ℝ) T₁, E))‖ ≤ ‖f‖ :=
  (ContinuousMap.norm_le _ (norm_nonneg f)).mpr fun t => f.norm_coe_le_norm (φ t)

private lemma iter_linearEvolution
    {L ν : ℝ} [Fact (0 < L)] {hν₀ : 0 < ν} {hν₁ : ν < 1}
    (A : LittleHolder L 3 ν →L[ℝ] LittleHolder L 2 ν)
    {T₁ C_step : ℝ} (hC_step : 0 < C_step)
    (hSmall : ∀ {T : ℝ} (hT : 0 ≤ T), T ≤ T₁ →
      ∀ (x : LittleHolder L 3 ν) (f : C(Icc (0 : ℝ) T, LittleHolder L 2 ν)),
        ∃ v : C(Icc (0 : ℝ) T, LittleHolder L 3 ν),
          IsLinearEvolution hT hν₀ hν₁ A x f v ∧
          (∀ w, IsLinearEvolution hT hν₀ hν₁ A x f w → w = v) ∧
          ‖v‖ + ‖A.compLeftContinuous ℝ (Icc (0 : ℝ) T) v + f‖ ≤ C_step * (‖x‖ + ‖f‖))
    (n : ℕ) (δt : ℝ) (hδ : 0 ≤ δt) (hδT₁ : δt ≤ T₁)
    (x : LittleHolder L 3 ν) (f : C(Icc (0 : ℝ) ((n : ℝ) * δt), LittleHolder L 2 ν)) :
    ∃ v : C(Icc (0 : ℝ) ((n : ℝ) * δt), LittleHolder L 3 ν),
      IsLinearEvolution (mul_nonneg (Nat.cast_nonneg n) hδ) hν₀ hν₁ A x f v ∧
      (∀ w, IsLinearEvolution (mul_nonneg (Nat.cast_nonneg n) hδ) hν₀ hν₁ A x f w → w = v) ∧
      ‖v‖ ≤ (1 + 2 * C_step) ^ n * (‖x‖ + ‖f‖) := by
  let M : ℝ := 1 + 2 * C_step
  have hM : 1 ≤ M := by dsimp [M]; linarith
  have hMnn : 0 ≤ M := zero_le_one.trans hM
  induction n generalizing x with
  | zero =>
    let v : C(Icc (0 : ℝ) (((0 : ℕ) : ℝ) * δt), LittleHolder L 3 ν) := ContinuousMap.const _ x
    have ht_zero : ∀ t : Icc (0 : ℝ) (((0 : ℕ) : ℝ) * δt), (t : ℝ) = 0 := fun t => by
      have ht := t.2
      simp only [Nat.cast_zero, zero_mul, mem_Icc] at ht
      exact le_antisymm ht.2 ht.1
    refine ⟨v, ⟨rfl, fun t => ?_⟩, fun w hw => ?_, ?_⟩
    · rw [hasDerivWithinAt_iff_tendsto_slope]
      have hEmpty : Icc (0 : ℝ) (((0 : ℕ) : ℝ) * δt) \ {(t : ℝ)} = ∅ := by
        ext r
        simp only [Nat.cast_zero, zero_mul, Set.mem_sdiff, Set.mem_Icc, Set.mem_singleton_iff,
          Set.mem_empty_iff_false]
        constructor
        · rintro ⟨⟨hr0, hr1⟩, hne⟩
          exact hne ((le_antisymm hr1 hr0).trans (ht_zero t).symm)
        · exact False.elim
      rw [hEmpty, nhdsWithin_empty]
      exact tendsto_bot
    · ext t
      have hteq : t = ⟨0, left_mem_Icc.2 (mul_nonneg (Nat.cast_nonneg 0) hδ)⟩ :=
        Subtype.ext (ht_zero t)
      rw [hteq, hw.1]; rfl
    · simp only [pow_zero, one_mul]
      refine (ContinuousMap.norm_le _ (add_nonneg (norm_nonneg _) (norm_nonneg _))).mpr fun _ =>
        le_add_of_nonneg_right (norm_nonneg _)
  | succ n ih =>
    have hEqT : ((n + 1 : ℕ) : ℝ) * δt = (n : ℝ) * δt + δt := by push_cast; ring
    have ha : 0 ≤ (n : ℝ) * δt := mul_nonneg (Nat.cast_nonneg n) hδ
    have hna : 0 ≤ ((n + 1 : ℕ) : ℝ) * δt := mul_nonneg (Nat.cast_nonneg (n + 1)) hδ
    let f_glue : C(Icc (0 : ℝ) ((n : ℝ) * δt + δt), LittleHolder L 2 ν) :=
      ⟨fun t => f ⟨t.1, hEqT.symm ▸ t.2⟩,
        f.continuous.comp (Continuous.subtype_mk continuous_subtype_val _)⟩
    let φ₁ : Icc (0 : ℝ) ((n : ℝ) * δt) → Icc (0 : ℝ) (((n + 1 : ℕ) : ℝ) * δt) :=
      fun t => ⟨t.1, t.2.1, t.2.2.trans (by rw [hEqT]; exact le_add_of_nonneg_right hδ)⟩
    let f₁ : C(Icc (0 : ℝ) ((n : ℝ) * δt), LittleHolder L 2 ν) :=
      ⟨fun t => f (φ₁ t), f.continuous.comp (Continuous.subtype_mk continuous_subtype_val _)⟩
    obtain ⟨v₁, hv₁, hv₁_uniq, hv₁_bd⟩ := ih x f₁
    let x₂ : LittleHolder L 3 ν := v₁ ⟨(n : ℝ) * δt, right_mem_Icc.2 ha⟩
    let φ₂ : Icc (0 : ℝ) δt → Icc (0 : ℝ) (((n + 1 : ℕ) : ℝ) * δt) :=
      fun t => ⟨(n : ℝ) * δt + t.1, add_nonneg ha t.2.1,
        by rw [hEqT]; exact add_le_add le_rfl t.2.2⟩
    let f₂ : C(Icc (0 : ℝ) δt, LittleHolder L 2 ν) :=
      ⟨fun t => f (φ₂ t),
        f.continuous.comp (Continuous.subtype_mk (continuous_const.add continuous_subtype_val) _)⟩
    obtain ⟨v₂, hv₂, hv₂_uniq, hv₂_bd⟩ := hSmall hδ hδT₁ x₂ f₂
    obtain ⟨vGlue, hvGlue, hvGlue_uniq, hvGlue_bd, _⟩ :=
      glue_linearEvolution ha hδ hν₀ hν₁ A x f_glue
        (fun _ => rfl) (fun _ => congrArg f (Subtype.ext rfl)) hv₁ hv₁_uniq hv₂ hv₂_uniq
    let v : C(Icc (0 : ℝ) (((n + 1 : ℕ) : ℝ) * δt), LittleHolder L 3 ν) :=
      ⟨fun t => vGlue ⟨t.1, hEqT ▸ t.2⟩,
        vGlue.continuous.comp (Continuous.subtype_mk continuous_subtype_val _)⟩
    refine ⟨v, ?_, fun w hw => ?_, ?_⟩
    · exact isLinearEvolution_congr A (add_nonneg ha hδ) hna hEqT.symm x
        f_glue f (fun _ => rfl) vGlue v (fun _ => rfl) hvGlue
    · let wGlue : C(Icc (0 : ℝ) ((n : ℝ) * δt + δt), LittleHolder L 3 ν) :=
        ⟨fun t => w ⟨t.1, hEqT.symm ▸ t.2⟩,
          w.continuous.comp (Continuous.subtype_mk continuous_subtype_val _)⟩
      have hwGlue : IsLinearEvolution (add_nonneg ha hδ) hν₀ hν₁ A x f_glue wGlue :=
        isLinearEvolution_congr A hna (add_nonneg ha hδ) hEqT x
          f f_glue (fun _ => rfl) w wGlue (fun _ => rfl) hw
      have hw_eq := hvGlue_uniq wGlue hwGlue
      ext t
      exact congrArg (fun g : C(Icc (0 : ℝ) ((n : ℝ) * δt + δt), LittleHolder L 3 ν) =>
        g ⟨t.1, hEqT ▸ t.2⟩) hw_eq
    · have hf₁_le : ‖f₁‖ ≤ ‖f‖ :=
        continuousMap_norm_comp_Icc_le f φ₁ (Continuous.subtype_mk continuous_subtype_val _)
      have hf₂_le : ‖f₂‖ ≤ ‖f‖ :=
        continuousMap_norm_comp_Icc_le f φ₂
          (Continuous.subtype_mk (continuous_const.add continuous_subtype_val) _)
      have hv₁_le : ‖v₁‖ ≤ M ^ n * (‖x‖ + ‖f‖) :=
        hv₁_bd.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl hf₁_le) (pow_nonneg hMnn n))
      have hx₂_le : ‖x₂‖ ≤ M ^ n * (‖x‖ + ‖f‖) :=
        (v₁.norm_coe_le_norm _).trans hv₁_le
      have hv₂_norm : ‖v₂‖ ≤ C_step * (‖x₂‖ + ‖f₂‖) :=
        (le_add_of_nonneg_right (norm_nonneg _)).trans hv₂_bd
      have hMn1 : 1 ≤ M ^ n := one_le_pow₀ hM
      have hv₂_le : ‖v₂‖ ≤ M ^ (n + 1) * (‖x‖ + ‖f‖) := by
        calc
          ‖v₂‖ ≤ C_step * (‖x₂‖ + ‖f₂‖) := hv₂_norm
          _ ≤ C_step * (M ^ n * (‖x‖ + ‖f‖) + ‖f‖) :=
            mul_le_mul_of_nonneg_left (add_le_add hx₂_le hf₂_le) hC_step.le
          _ ≤ C_step * (M ^ n * (‖x‖ + ‖f‖) + (‖x‖ + ‖f‖)) :=
            mul_le_mul_of_nonneg_left (add_le_add le_rfl (le_add_of_nonneg_left (norm_nonneg x))) hC_step.le
          _ = C_step * (M ^ n + 1) * (‖x‖ + ‖f‖) := by ring
          _ ≤ C_step * (2 * M ^ n) * (‖x‖ + ‖f‖) := by
            refine mul_le_mul_of_nonneg_right ?_ (add_nonneg (norm_nonneg _) (norm_nonneg _))
            exact mul_le_mul_of_nonneg_left (by linarith) hC_step.le
          _ ≤ M * M ^ n * (‖x‖ + ‖f‖) := by
            refine mul_le_mul_of_nonneg_right ?_ (add_nonneg (norm_nonneg _) (norm_nonneg _))
            have h2C : 2 * C_step ≤ M := by dsimp [M]; linarith
            calc
              C_step * (2 * M ^ n) = (2 * C_step) * M ^ n := by ring
              _ ≤ M * M ^ n := mul_le_mul_of_nonneg_right h2C (pow_nonneg hMnn n)
          _ = M ^ (n + 1) * (‖x‖ + ‖f‖) := by rw [pow_succ']
      have hv₁_le' : ‖v₁‖ ≤ M ^ (n + 1) * (‖x‖ + ‖f‖) := by
        refine hv₁_le.trans (mul_le_mul_of_nonneg_right ?_ (add_nonneg (norm_nonneg _) (norm_nonneg _)))
        calc
          M ^ n = 1 * M ^ n := (one_mul _).symm
          _ ≤ M * M ^ n := mul_le_mul_of_nonneg_right hM (pow_nonneg hMnn n)
          _ = M ^ (n + 1) := (pow_succ' M n).symm
      have hv_le_glue : ‖v‖ ≤ ‖vGlue‖ :=
        continuousMap_norm_comp_Icc_le vGlue
          (fun t : Icc (0 : ℝ) (((n + 1 : ℕ) : ℝ) * δt) => ⟨t.1, hEqT ▸ t.2⟩)
          (Continuous.subtype_mk continuous_subtype_val _)
      exact hv_le_glue.trans (hvGlue_bd.trans (max_le hv₁_le' hv₂_le))

/-- **Continuation and freezing theorem for Lemma 7.3**:
any bounded linear operator `A : c^{3,ν} → c^{2,ν}` decomposing into
`a_prof * (-|D|) + b_prof * ∂_z + rem` with uniformly positive `a_prof` and small-interpolation
remainder `rem` generates a unique maximal-regularity linear evolution on `[0, T]` for all
`0 ≤ T ≤ Tmax`, with norm constant uniform in `T ≤ Tmax`. -/
theorem exists_unique_linearEvolution_of_principal_decomposition
    {L ν : ℝ} [Fact (0 < L)] (hν₀ : 0 < ν) (hν₁ : ν < 1)
    (A : LittleHolder L 3 ν →L[ℝ] LittleHolder L 2 ν)
    (a_prof b_prof : LittleHolder L 2 ν)
    (ha_pos : ∀ z : AddCircle L, 0 < a_prof z)
    (rem : LittleHolder L 3 ν →L[ℝ] LittleHolder L 2 ν)
    (hDecomp : ∀ v : LittleHolder L 3 ν,
      A v = littleHolderMul hν₀.le hν₁.le a_prof (negAbsDCLM L 2 hν₀ hν₁ v) +
        littleHolderMul hν₀.le hν₁.le b_prof (axialDerivative v) + rem v)
    (hRem : ∀ ε > 0, ∃ Cε ≥ 0, ∀ v : LittleHolder L 3 ν,
      ‖rem v‖ ≤ ε * ‖v‖ + Cε * ‖lowerAxialOrder (Fact.out : 0 < L) hν₀.le hν₁.le v‖)
    (Tmax : ℝ) (hTmax : 0 < Tmax) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {T : ℝ} (hT : 0 ≤ T), T ≤ Tmax →
        ∀ (x : LittleHolder L 3 ν) (f : C(Icc (0 : ℝ) T, LittleHolder L 2 ν)),
          ∃ v : C(Icc (0 : ℝ) T, LittleHolder L 3 ν),
            IsLinearEvolution hT hν₀ hν₁ A x f v ∧
            (∀ w, IsLinearEvolution hT hν₀ hν₁ A x f w → w = v) ∧
            ‖v‖ + ‖A.compLeftContinuous ℝ (Icc (0 : ℝ) T) v + f‖ ≤ C * (‖x‖ + ‖f‖) := by
  have _ := hTmax
  obtain ⟨T₁, hT₁, C_step, hC_step, hSmall⟩ :=
    exists_unique_small_time_linearEvolution hν₀ hν₁ A a_prof b_prof ha_pos rem hDecomp hRem
  let K : ℕ := Nat.ceil (Tmax / T₁) + 1
  have hKpos : 0 < K := Nat.succ_pos _
  have hStep_le : Tmax / (K : ℝ) ≤ T₁ := by
    rw [div_le_iff₀ (Nat.cast_pos.mpr hKpos)]
    have hceil := Nat.le_ceil (Tmax / T₁)
    have h1 : Tmax / T₁ ≤ (K : ℝ) := by
      have : (Nat.ceil (Tmax / T₁) : ℝ) + 1 = K := by push_cast [K]; rfl
      linarith
    rwa [div_le_iff₀ hT₁, mul_comm] at h1
  let M : ℝ := 1 + 2 * C_step
  have hM : 1 ≤ M := by dsimp [M]; linarith
  have hMnn : 0 ≤ M := zero_le_one.trans hM
  have hC_pos : 0 < (1 + ‖A‖) * M ^ K + 1 :=
    add_pos_of_nonneg_of_pos
      (mul_nonneg (add_nonneg zero_le_one (norm_nonneg A)) (pow_nonneg hMnn K)) zero_lt_one
  refine ⟨(1 + ‖A‖) * M ^ K + 1, hC_pos, fun {T} hT hTTmax x f => ?_⟩
  let δt : ℝ := T / (K : ℝ)
  have hK_ne : (K : ℝ) ≠ 0 := (Nat.cast_pos.mpr hKpos).ne'
  have hδ : 0 ≤ δt := div_nonneg hT (Nat.cast_nonneg K)
  have hδT₁ : δt ≤ T₁ := (div_le_div_of_nonneg_right hTTmax (Nat.cast_nonneg K)).trans hStep_le
  have hEqKT : (K : ℝ) * δt = T := mul_div_cancel₀ T hK_ne
  let fK : C(Icc (0 : ℝ) ((K : ℝ) * δt), LittleHolder L 2 ν) :=
    ⟨fun t => f ⟨t.1, hEqKT ▸ t.2⟩,
      f.continuous.comp (Continuous.subtype_mk continuous_subtype_val _)⟩
  obtain ⟨vK, hvK, hvK_uniq, hvK_bd⟩ :=
    iter_linearEvolution A hC_step hSmall K δt hδ hδT₁ x fK
  let v : C(Icc (0 : ℝ) T, LittleHolder L 3 ν) :=
    ⟨fun t => vK ⟨t.1, hEqKT.symm ▸ t.2⟩,
      vK.continuous.comp (Continuous.subtype_mk continuous_subtype_val _)⟩
  refine ⟨v, ?_, fun w hw => ?_, ?_⟩
  · exact isLinearEvolution_congr A (mul_nonneg (Nat.cast_nonneg K) hδ) hT hEqKT x
      fK f (fun _ => rfl) vK v (fun _ => rfl) hvK
  · let wK : C(Icc (0 : ℝ) ((K : ℝ) * δt), LittleHolder L 3 ν) :=
      ⟨fun t => w ⟨t.1, hEqKT ▸ t.2⟩,
        w.continuous.comp (Continuous.subtype_mk continuous_subtype_val _)⟩
    have hwK : IsLinearEvolution (mul_nonneg (Nat.cast_nonneg K) hδ) hν₀ hν₁ A x fK wK :=
      isLinearEvolution_congr A hT (mul_nonneg (Nat.cast_nonneg K) hδ) hEqKT.symm x
        f fK (fun _ => rfl) w wK (fun _ => rfl) hw
    have hw_eq := hvK_uniq wK hwK
    ext t
    exact congrArg (fun g : C(Icc (0 : ℝ) ((K : ℝ) * δt), LittleHolder L 3 ν) =>
      g ⟨t.1, hEqKT.symm ▸ t.2⟩) hw_eq
  · have hfK_le : ‖fK‖ ≤ ‖f‖ :=
      continuousMap_norm_comp_Icc_le f
        (fun t : Icc (0 : ℝ) ((K : ℝ) * δt) => ⟨t.1, hEqKT ▸ t.2⟩)
        (Continuous.subtype_mk continuous_subtype_val _)
    have hv_le_K : ‖v‖ ≤ ‖vK‖ :=
      continuousMap_norm_comp_Icc_le vK
        (fun t : Icc (0 : ℝ) T => ⟨t.1, hEqKT.symm ▸ t.2⟩)
        (Continuous.subtype_mk continuous_subtype_val _)
    have hv_bd : ‖v‖ ≤ M ^ K * (‖x‖ + ‖f‖) :=
      hv_le_K.trans (hvK_bd.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl hfK_le) (pow_nonneg hMnn K)))
    have hD_bd : ‖A.compLeftContinuous ℝ (Icc (0 : ℝ) T) v + f‖ ≤ (‖A‖ * M ^ K + 1) * (‖x‖ + ‖f‖) := by
      have hC_nn : 0 ≤ (‖A‖ * M ^ K + 1) * (‖x‖ + ‖f‖) :=
        mul_nonneg (add_nonneg (mul_nonneg (norm_nonneg A) (pow_nonneg hMnn K)) zero_le_one)
          (add_nonneg (norm_nonneg x) (norm_nonneg f))
      refine (ContinuousMap.norm_le _ hC_nn).mpr fun t => ?_
      change ‖A (v t) + f t‖ ≤ _
      calc
        ‖A (v t) + f t‖ ≤ ‖A (v t)‖ + ‖f t‖ := norm_add_le _ _
        _ ≤ ‖A‖ * ‖v t‖ + ‖f t‖ := add_le_add (A.le_opNorm (v t)) le_rfl
        _ ≤ ‖A‖ * ‖v‖ + ‖f‖ :=
          add_le_add (mul_le_mul_of_nonneg_left (v.norm_coe_le_norm t) (norm_nonneg A)) (f.norm_coe_le_norm t)
        _ ≤ ‖A‖ * (M ^ K * (‖x‖ + ‖f‖)) + (‖x‖ + ‖f‖) :=
          add_le_add (mul_le_mul_of_nonneg_left hv_bd (norm_nonneg A)) (le_add_of_nonneg_left (norm_nonneg x))
        _ = (‖A‖ * M ^ K + 1) * (‖x‖ + ‖f‖) := by ring
    calc
      ‖v‖ + ‖A.compLeftContinuous ℝ (Icc (0 : ℝ) T) v + f‖
        ≤ M ^ K * (‖x‖ + ‖f‖) + (‖A‖ * M ^ K + 1) * (‖x‖ + ‖f‖) := add_le_add hv_bd hD_bd
      _ = ((1 + ‖A‖) * M ^ K + 1) * (‖x‖ + ‖f‖) := by ring

end GluingAndMainExport

end

end DropFormation.Manuscript.S07.Lemma03EvolutionContinuation
