import DropFormation.Manuscript.S07.Lemma03HolderProduct
import DropFormation.Manuscript.S07.Lemma03HilbertCommutator

/-!
# Smooth periodic cutoffs, circle covers, and localized `-|D|` commutator bounds

Provides the cutoff and localization estimates needed for the half-plane parametrix
in Lemma 7.3 (`Lemma03HalfPlaneParametrix`):
1. `exists_smooth_periodic_cutoff`: smooth periodic cutoff `φ : LittleHolder L k ν`
   equal to `1` on `[c - δ, c + δ]` and supported in `ball (c : AddCircle L) (2 * δ)`;
2. `lowerAxialOrder_negAbsDCLM` & `lowerAxialOrder_negAbsDCLM_bound`: `-|D|` commutes with
   `lowerAxialOrder`, giving `‖lowerAxialOrder (negAbsDCLM L 2 v)‖ ≤ C ‖lowerAxialOrder v‖`;
3. `negAbsDCLM_cutoff_diff_local_bound`: local `C^{2,ν}` bound on `Icc (z₀ - r) (z₀ + r)`
   for `negAbsDCLM (φ_cut * v) - negAbsDCLM v` in terms of `‖lowerAxialOrder v‖`;
4. `exists_circle_interval_cover`: finite cover of `AddCircle L` by balls of radius `< r₀`.
-/

open Filter Set
open scoped BigOperators ContDiff ENNReal Topology

namespace DropFormation.Manuscript.S07.Lemma03HalfPlaneCutoff

open Lemma03FrozenCutoffModes Lemma03FrozenOperator Lemma03HolderProduct Lemma03HilbertCommutator Prop01AxialDerivative

noncomputable section

/-! ### Periodic smooth bump between two radii -/

private def bumpInterval (s₁ s₂ x : ℝ) : ℝ :=
  Real.smoothTransition ((s₂ ^ 2 - x ^ 2) / (s₂ ^ 2 - s₁ ^ 2))

private theorem bumpInterval_contDiff (s₁ s₂ : ℝ) :
    ContDiff ℝ (↑(⊤ : ℕ∞)) (bumpInterval s₁ s₂) :=
  Real.smoothTransition.contDiff.comp
    ((contDiff_const.sub (contDiff_id.pow 2)).div_const _)

private theorem bumpInterval_nonneg (s₁ s₂ x : ℝ) : 0 ≤ bumpInterval s₁ s₂ x :=
  Real.smoothTransition.nonneg _

private theorem bumpInterval_le_one (s₁ s₂ x : ℝ) : bumpInterval s₁ s₂ x ≤ 1 :=
  Real.smoothTransition.le_one _

private theorem bumpInterval_one_of_le {s₁ s₂ x : ℝ} (hs₁ : 0 < s₁) (hs : s₁ < s₂)
    (hx : |x| ≤ s₁) : bumpInterval s₁ s₂ x = 1 := by
  refine Real.smoothTransition.one_of_one_le ?_
  have hden : 0 < s₂ ^ 2 - s₁ ^ 2 := by nlinarith
  have hsq : x ^ 2 ≤ s₁ ^ 2 := by
    rw [← sq_abs x]
    exact sq_le_sq' (by linarith [abs_nonneg x]) hx
  exact (one_le_div hden).mpr (by linarith)

private theorem bumpInterval_zero_of_le {s₁ s₂ x : ℝ} (hs₁ : 0 < s₁) (hs : s₁ < s₂)
    (hx : s₂ ≤ |x|) : bumpInterval s₁ s₂ x = 0 := by
  refine Real.smoothTransition.zero_of_nonpos ?_
  have hden : 0 < s₂ ^ 2 - s₁ ^ 2 := by nlinarith
  have hsq : s₂ ^ 2 ≤ x ^ 2 := by
    rw [← sq_abs x]
    exact sq_le_sq' (by linarith) hx
  exact div_nonpos_of_nonpos_of_nonneg (by linarith) hden.le

private def periodicBumpInterval (L s₁ s₂ c x : ℝ) : ℝ :=
  ∑' m : ℤ, bumpInterval s₁ s₂ (x - c - m * L)

private theorem bumpInterval_eq_zero_of_large_int {L s₁ s₂ : ℝ}
    (hL : 0 < L) (hs₁ : 0 < s₁) (hs : s₁ < s₂) (c R x : ℝ) (hx : x ∈ Ioo (-R) R) {m : ℤ}
    (hm : m ∉ Finset.Icc (-(Int.ceil ((|R| + |c| + s₂) / L) + 1))
      (Int.ceil ((|R| + |c| + s₂) / L) + 1)) :
    bumpInterval s₁ s₂ (x - c - m * L) = 0 := by
  let M : ℤ := Int.ceil ((|R| + |c| + s₂) / L) + 1
  have hm_abs : M < |m| := by
    rw [Finset.mem_Icc] at hm
    rcases le_or_gt 0 m with hm0 | hm0
    · rw [abs_of_nonneg hm0]
      by_contra hle; push Not at hle
      exact hm ⟨by linarith, hle⟩
    · rw [abs_of_neg hm0]
      by_contra hle; push Not at hle
      exact hm ⟨by linarith, by linarith⟩
  have hM_real : (|R| + |c| + s₂) / L < (M : ℝ) := by
    have hceil := Int.le_ceil ((|R| + |c| + s₂) / L)
    push_cast [M]
    linarith
  have hm_real : |R| + |c| + s₂ < |(m : ℝ)| * L := by
    have hm1 : (M : ℝ) < |(m : ℝ)| := by exact_mod_cast hm_abs
    exact (div_lt_iff₀ hL).mp (hM_real.trans hm1)
  have hx_abs : |x| < |R| :=
    abs_lt.mpr ⟨by linarith [le_abs_self R, hx.1], hx.2.trans_le (le_abs_self R)⟩
  have hdist : s₂ ≤ |x - c - (m : ℝ) * L| := by
    have h1 : |(m : ℝ) * L| - |x - c| ≤ |(x - c) - (m : ℝ) * L| :=
      (abs_sub_abs_le_abs_sub _ _).trans_eq (by rw [abs_sub_comm])
    have h2 : |x - c| ≤ |x| + |c| := abs_sub _ _
    have h3 : |(m : ℝ) * L| = |(m : ℝ)| * L := by rw [abs_mul, abs_of_pos hL]
    linarith
  exact bumpInterval_zero_of_le hs₁ hs hdist

private theorem periodicBumpInterval_eq_finset {L s₁ s₂ : ℝ}
    (hL : 0 < L) (hs₁ : 0 < s₁) (hs : s₁ < s₂) (c R : ℝ) :
    ∃ M : ℤ, 0 ≤ M ∧ ∀ x ∈ Ioo (-R) R,
      periodicBumpInterval L s₁ s₂ c x =
        ∑ m ∈ Finset.Icc (-M) M, bumpInterval s₁ s₂ (x - c - m * L) := by
  let M : ℤ := Int.ceil ((|R| + |c| + s₂) / L) + 1
  have hMnn : 0 ≤ M := by
    have hs₂ : 0 ≤ s₂ := hs₁.le.trans hs.le
    have h1 : 0 ≤ (|R| + |c| + s₂) / L := div_nonneg (by positivity) hL.le
    have h2 : (0 : ℤ) ≤ Int.ceil ((|R| + |c| + s₂) / L) := Int.ceil_nonneg h1
    omega
  exact ⟨M, hMnn, fun x hx ↦
    tsum_eq_sum fun m hm ↦ bumpInterval_eq_zero_of_large_int hL hs₁ hs c R x hx hm⟩

private theorem periodicBumpInterval_periodic (L s₁ s₂ c : ℝ) :
    Function.Periodic (periodicBumpInterval L s₁ s₂ c) L := by
  intro x
  unfold periodicBumpInterval
  refine ((Equiv.addRight (1 : ℤ)).tsum_eq
    (fun m : ℤ ↦ bumpInterval s₁ s₂ (x + L - c - (m : ℝ) * L))).symm.trans ?_
  refine tsum_congr fun m ↦ ?_
  congr 1
  simp only [Equiv.coe_addRight, Int.cast_add, Int.cast_one]
  ring

private theorem periodicBumpInterval_contDiff {L s₁ s₂ : ℝ}
    (hL : 0 < L) (hs₁ : 0 < s₁) (hs : s₁ < s₂) (c : ℝ) :
    ContDiff ℝ (↑(⊤ : ℕ∞)) (periodicBumpInterval L s₁ s₂ c) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  obtain ⟨M, _, hEq⟩ := periodicBumpInterval_eq_finset hL hs₁ hs c (|x| + 1)
  have hx_mem : x ∈ Ioo (-(|x| + 1)) (|x| + 1) := by
    constructor <;> linarith [neg_abs_le x, le_abs_self x]
  have hEv : periodicBumpInterval L s₁ s₂ c =ᶠ[𝓝 x]
      fun y ↦ ∑ m ∈ Finset.Icc (-M) M, bumpInterval s₁ s₂ (y - c - (m : ℝ) * L) := by
    filter_upwards [isOpen_Ioo.mem_nhds hx_mem] with y hy
    exact hEq y hy
  have hSum : ContDiff ℝ (↑(⊤ : ℕ∞))
      (fun y ↦ ∑ m ∈ Finset.Icc (-M) M, bumpInterval s₁ s₂ (y - c - (m : ℝ) * L)) :=
    ContDiff.sum fun m _ ↦
      (bumpInterval_contDiff s₁ s₂).comp ((contDiff_id.sub contDiff_const).sub contDiff_const)
  exact hSum.contDiffAt.congr_of_eventuallyEq hEv

private theorem periodicBumpInterval_unique_term {L s₂ : ℝ}
    (hL : 0 < L) (hs : s₂ ≤ L / 8) (c x : ℝ) {m₁ m₂ : ℤ}
    (h1 : |x - c - (m₁ : ℝ) * L| < s₂) (h2 : |x - c - (m₂ : ℝ) * L| < s₂) :
    m₁ = m₂ := by
  by_contra hne
  have hdiff_ne : m₂ - m₁ ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
  have h1_int : (1 : ℤ) ≤ |m₂ - m₁| := Int.one_le_abs hdiff_ne
  have h1_real : (1 : ℝ) ≤ |(m₂ - m₁ : ℝ)| := by exact_mod_cast h1_int
  have hL_le : L ≤ |(m₂ - m₁ : ℝ) * L| := by
    rw [abs_mul, abs_of_pos hL]
    nlinarith
  have htri : |(m₂ - m₁ : ℝ) * L| < 2 * s₂ := by
    have heq : (m₂ - m₁ : ℝ) * L = (x - c - (m₁ : ℝ) * L) - (x - c - (m₂ : ℝ) * L) := by ring
    rw [heq]
    linarith [(abs_sub (x - c - (m₁ : ℝ) * L) (x - c - (m₂ : ℝ) * L)).trans_lt (add_lt_add h1 h2)]
  linarith

private theorem periodicBumpInterval_range {L s₁ s₂ : ℝ}
    (hL : 0 < L) (hs₁ : 0 < s₁) (hs : s₁ < s₂) (hsL : s₂ ≤ L / 8) (c x : ℝ) :
    0 ≤ periodicBumpInterval L s₁ s₂ c x ∧ periodicBumpInterval L s₁ s₂ c x ≤ 1 := by
  by_cases hEx : ∃ m₀ : ℤ, |x - c - (m₀ : ℝ) * L| < s₂
  · obtain ⟨m₀, hm₀⟩ := hEx
    have hZero : ∀ m : ℤ, m ≠ m₀ → bumpInterval s₁ s₂ (x - c - (m : ℝ) * L) = 0 := by
      intro m hm
      refine bumpInterval_zero_of_le hs₁ hs ?_
      by_contra hlt; push Not at hlt
      exact hm (periodicBumpInterval_unique_term hL hsL c x hlt hm₀)
    have hEq : periodicBumpInterval L s₁ s₂ c x = bumpInterval s₁ s₂ (x - c - (m₀ : ℝ) * L) :=
      tsum_eq_single m₀ hZero
    rw [hEq]
    exact ⟨bumpInterval_nonneg _ _ _, bumpInterval_le_one _ _ _⟩
  · push Not at hEx
    have hEq : periodicBumpInterval L s₁ s₂ c x = 0 := by
      unfold periodicBumpInterval
      simp only [bumpInterval_zero_of_le hs₁ hs (hEx _), tsum_zero]
    rw [hEq]
    exact ⟨le_rfl, zero_le_one⟩

private theorem periodicBumpInterval_one_of_le {L s₁ s₂ : ℝ}
    (hL : 0 < L) (hs₁ : 0 < s₁) (hs : s₁ < s₂) (hsL : s₂ ≤ L / 8) (c x : ℝ)
    (hx : |x - c| ≤ s₁) :
    periodicBumpInterval L s₁ s₂ c x = 1 := by
  have hm0 : |x - c - ((0 : ℤ) : ℝ) * L| < s₂ := by
    simpa only [Int.cast_zero, zero_mul, sub_zero] using hx.trans_lt hs
  have hZero : ∀ m : ℤ, m ≠ 0 → bumpInterval s₁ s₂ (x - c - (m : ℝ) * L) = 0 := by
    intro m hm
    refine bumpInterval_zero_of_le hs₁ hs ?_
    by_contra hlt; push Not at hlt
    exact hm (periodicBumpInterval_unique_term hL hsL c x hlt hm0)
  rw [periodicBumpInterval, tsum_eq_single (0 : ℤ) hZero]
  simp only [Int.cast_zero, zero_mul, sub_zero]
  exact bumpInterval_one_of_le hs₁ hs hx

private theorem dist_addCircle_le_abs_sub_zsmul (L x y : ℝ) (m : ℤ) :
    dist (x : AddCircle L) (y : AddCircle L) ≤ |x - y - (m : ℝ) * L| := by
  rw [dist_eq_norm, ← QuotientAddGroup.mk_sub, QuotientAddGroup.norm_mk]
  have hmem : (m • L : ℝ) ∈ (AddSubgroup.zmultiples L : Set ℝ) :=
    AddSubgroup.zsmul_mem_zmultiples L m
  refine (Metric.infDist_le_dist_of_mem hmem).trans_eq ?_
  rw [Real.dist_eq, zsmul_eq_mul, sub_sub]

private theorem exists_periodic_cutoff_between {L ν : ℝ} {k : ℕ}
    (hL : 0 < L) (hν₀ : 0 ≤ ν) (hν₁ : ν ≤ 1) (c : ℝ) {s₁ s₂ : ℝ}
    (hs₁ : 0 < s₁) (hs : s₁ < s₂) (hsL : s₂ ≤ L / 8) :
    ∃ φ : LittleHolder L k ν,
      ContDiff ℝ (↑(⊤ : ℕ∞)) (liftCircle L φ.val.val) ∧
      (∀ z : ℝ, |z - c| ≤ s₁ → liftCircle L φ.val.val z = 1) ∧
      (∀ t : AddCircle L, φ t ≠ 0 → dist t (c : AddCircle L) < s₂) ∧
      (∀ t : AddCircle L, 0 ≤ φ t ∧ φ t ≤ 1) := by
  have hPer := periodicBumpInterval_periodic L s₁ s₂ c
  have hCd := periodicBumpInterval_contDiff hL hs₁ hs c
  let φ_circle : AddCircle L → ℝ := hPer.lift
  have hLift : liftCircle L φ_circle = periodicBumpInterval L s₁ s₂ c :=
    funext hPer.lift_coe
  have hCircle_cd : ContDiff ℝ (↑(⊤ : ℕ∞)) (liftCircle L φ_circle) := by
    rw [hLift]; exact hCd
  let H : HolderProfile L k ν :=
    HolderProfile.ofContDiffSucc hL hν₀ hν₁ (hCircle_cd.of_le (by simp))
  let φ : LittleHolder L k ν := ⟨H, subset_closure hCircle_cd⟩
  have hφ_lift : liftCircle L φ.val.val = periodicBumpInterval L s₁ s₂ c := hLift
  refine ⟨φ, ?_, ?_, ?_, ?_⟩
  · rw [hφ_lift]; exact hCd
  · intro z hz
    rw [hφ_lift]
    exact periodicBumpInterval_one_of_le hL hs₁ hs hsL c z hz
  · intro t
    refine Quotient.inductionOn t fun r hr ↦ ?_
    have hr' : periodicBumpInterval L s₁ s₂ c r ≠ 0 := by
      change liftCircle L φ.val.val r ≠ 0 at hr
      rwa [hφ_lift] at hr
    obtain ⟨M, _, hEq⟩ := periodicBumpInterval_eq_finset hL hs₁ hs c (|r| + 1)
    have hr_mem : r ∈ Ioo (-(|r| + 1)) (|r| + 1) := by
      constructor <;> linarith [neg_abs_le r, le_abs_self r]
    have hsum_ne :
        (∑ m ∈ Finset.Icc (-M) M, bumpInterval s₁ s₂ (r - c - (m : ℝ) * L)) ≠ 0 := by
      rwa [← hEq r hr_mem]
    obtain ⟨m, _, hm_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum_ne
    have hm_lt : |r - c - (m : ℝ) * L| < s₂ := by
      by_contra hge; push Not at hge
      exact hm_ne (bumpInterval_zero_of_le hs₁ hs hge)
    exact (dist_addCircle_le_abs_sub_zsmul L r c m).trans_lt hm_lt
  · intro t
    refine Quotient.inductionOn t fun r ↦ ?_
    change 0 ≤ liftCircle L φ.val.val r ∧ liftCircle L φ.val.val r ≤ 1
    rw [hφ_lift]
    exact periodicBumpInterval_range hL hs₁ hs hsL c r

/-! ### Export 1: `exists_smooth_periodic_cutoff` -/

/-- Smooth periodic cutoff `φ : LittleHolder L k ν` equal to `1` on `[c - δ, c + δ]` and
supported inside `ball (c : AddCircle L) (2 * δ)`. -/
theorem exists_smooth_periodic_cutoff {L ν : ℝ} {k : ℕ}
    (hL : 0 < L) (hν₀ : 0 ≤ ν) (hν₁ : ν ≤ 1) (c : ℝ) {δ : ℝ} (hδ : 0 < δ) (hδL : 2 * δ ≤ L / 8) :
    ∃ φ : LittleHolder L k ν,
      ContDiff ℝ (↑(⊤ : ℕ∞)) (liftCircle L φ.val.val) ∧
      (∀ z : ℝ, |z - c| ≤ δ → liftCircle L φ.val.val z = 1) ∧
      (∀ t : AddCircle L, φ t ≠ 0 → dist t (c : AddCircle L) < 2 * δ) ∧
      (∀ t : AddCircle L, 0 ≤ φ t ∧ φ t ≤ 1) :=
  exists_periodic_cutoff_between hL hν₀ hν₁ c hδ (by linarith) hδL

/-! ### Export 2: `lowerAxialOrder` commutation and bound for `negAbsDCLM` -/

/-- `lowerAxialOrder` commutes with `negAbsDCLM`. -/
theorem lowerAxialOrder_negAbsDCLM {L : ℝ} [Fact (0 < L)] {k : ℕ} {α : ℝ}
    (hα : 0 < α) (hα₁ : α < 1) (v : LittleHolder L (k + 2) α) :
    lowerAxialOrder (Fact.out : 0 < L) hα.le hα₁.le (negAbsDCLM L (k + 1) hα hα₁ v) =
      negAbsDCLM L k hα hα₁ (lowerAxialOrder (Fact.out : 0 < L) hα.le hα₁.le v) := by
  refine eq_of_littleHolderFourierCoeffCLM_eq fun j ↦ ?_
  have hL_eq : littleHolderFourierCoeffCLM j
        (lowerAxialOrder (Fact.out : 0 < L) hα.le hα₁.le (negAbsDCLM L (k + 1) hα hα₁ v)) =
      littleHolderFourierCoeffCLM j (negAbsDCLM L (k + 1) hα hα₁ v) := rfl
  have hR_eq : littleHolderFourierCoeffCLM j (lowerAxialOrder (Fact.out : 0 < L) hα.le hα₁.le v) =
      littleHolderFourierCoeffCLM j v := rfl
  rw [hL_eq, littleHolderFourierCoeffCLM_negAbsDCLM, littleHolderFourierCoeffCLM_negAbsDCLM, hR_eq]

/-- Boundedness of `lowerAxialOrder (negAbsDCLM L 2 v)` in terms of `‖lowerAxialOrder v‖`. -/
theorem lowerAxialOrder_negAbsDCLM_bound (L : ℝ) [Fact (0 < L)] {ν : ℝ}
    (hν₀ : 0 < ν) (hν₁ : ν < 1) :
    ∃ C ≥ 0, ∀ v : LittleHolder L 3 ν,
      ‖lowerAxialOrder (Fact.out : 0 < L) hν₀.le hν₁.le (negAbsDCLM L 2 hν₀ hν₁ v)‖ ≤
        C * ‖lowerAxialOrder (Fact.out : 0 < L) hν₀.le hν₁.le v‖ := by
  refine ⟨‖negAbsDCLM L 1 hν₀ hν₁‖, norm_nonneg _, fun v ↦ ?_⟩
  rw [lowerAxialOrder_negAbsDCLM (k := 1) hν₀ hν₁ v]
  exact (negAbsDCLM L 1 hν₀ hν₁).le_opNorm _

/-! ### Export 3: `negAbsDCLM_cutoff_diff_local_bound` -/

/-- Local `C^{2,ν}` estimate on `Icc (z₀ - r) (z₀ + r)` for `negAbsDCLM (φ_cut * v) - negAbsDCLM v`
when `φ_cut = 1` on `Icc (z₀ - 2 * r) (z₀ + 2 * r)`. -/
theorem negAbsDCLM_cutoff_diff_local_bound (L : ℝ) [Fact (0 < L)] {ν : ℝ}
    (hν₀ : 0 < ν) (hν₁ : ν < 1) (z₀ : ℝ) {r : ℝ} (hr : 0 < r) (hrL : 2 * r ≤ L / 8)
    (φ_cut : LittleHolder L 3 ν)
    (_hφ_cd : ContDiff ℝ (↑(⊤ : ℕ∞)) (liftCircle L φ_cut.val.val))
    (hφ_one : ∀ z : ℝ, |z - z₀| ≤ 2 * r → liftCircle L φ_cut.val.val z = 1) :
    ∃ C ≥ 0, ∀ v : LittleHolder L 3 ν,
      (∀ j ≤ 2, ∀ z ∈ Icc (z₀ - r) (z₀ + r),
        |iteratedDeriv j (liftCircle L
          (negAbsDCLM L 2 hν₀ hν₁ (littleHolderMul hν₀.le hν₁.le φ_cut v) -
            negAbsDCLM L 2 hν₀ hν₁ v).val.val) z| ≤
          C * ‖lowerAxialOrder (Fact.out : 0 < L) hν₀.le hν₁.le v‖) ∧
      (∀ z₁ ∈ Icc (z₀ - r) (z₀ + r), ∀ z₂ ∈ Icc (z₀ - r) (z₀ + r),
        |iteratedDeriv 2 (liftCircle L
          (negAbsDCLM L 2 hν₀ hν₁ (littleHolderMul hν₀.le hν₁.le φ_cut v) -
            negAbsDCLM L 2 hν₀ hν₁ v).val.val) z₁ -
          iteratedDeriv 2 (liftCircle L
            (negAbsDCLM L 2 hν₀ hν₁ (littleHolderMul hν₀.le hν₁.le φ_cut v) -
              negAbsDCLM L 2 hν₀ hν₁ v).val.val) z₂| ≤
          C * ‖lowerAxialOrder (Fact.out : 0 < L) hν₀.le hν₁.le v‖ * dist z₁ z₂ ^ ν) := by
  have hL : 0 < L := Fact.out
  obtain ⟨χ_loc, hχ_cd, hχ_one, hχ_supp, _⟩ :=
    exists_periodic_cutoff_between (k := 3) hL hν₀.le hν₁.le z₀
      (show (0 : ℝ) < (3 / 2 : ℝ) * r by linarith) (by linarith) hrL
  let χ₀ : LittleHolder L 2 ν := lowerAxialOrder hL hν₀.le hν₁.le χ_loc
  let φ₀ : LittleHolder L 2 ν := lowerAxialOrder hL hν₀.le hν₁.le φ_cut
  obtain ⟨C_comm, hC_comm, hComm⟩ := commutator_negAbsD_mul_le L 2 hν₀ hν₁ χ_loc hχ_cd
  let C : ℝ := C_comm * (1 + ‖littleHolderMul (L := L) (k := 2) hν₀.le hν₁.le‖ * ‖φ₀‖)
  have hC : 0 ≤ C := mul_nonneg hC_comm (add_nonneg zero_le_one
    (mul_nonneg (ContinuousLinearMap.opNorm_nonneg _) (norm_nonneg _)))
  refine ⟨C, hC, fun v ↦ ?_⟩
  let D : LittleHolder L 2 ν :=
    negAbsDCLM L 2 hν₀ hν₁ (littleHolderMul hν₀.le hν₁.le φ_cut v) -
      negAbsDCLM L 2 hν₀ hν₁ v
  let P : LittleHolder L 2 ν := littleHolderMul hν₀.le hν₁.le χ₀ D
  have hCancel : littleHolderMul hν₀.le hν₁.le χ_loc (littleHolderMul hν₀.le hν₁.le φ_cut v) =
      littleHolderMul hν₀.le hν₁.le χ_loc v := by
    apply Subtype.ext; apply Subtype.ext; funext t
    change χ_loc t * (φ_cut t * v t) = χ_loc t * v t
    by_cases ht : χ_loc t = 0
    · simp [ht]
    · have hdist : dist t (z₀ : AddCircle L) < 2 * r := hχ_supp t ht
      have hφt : φ_cut t = 1 := by
        refine Quotient.inductionOn t (fun x hx ↦ ?_) hdist
        let n : ℤ := round (L⁻¹ * (x - z₀))
        have hdist_eq : dist (x : AddCircle L) (z₀ : AddCircle L) = |x - (n : ℝ) * L - z₀| := by
          rw [dist_eq_norm, ← QuotientAddGroup.mk_sub, AddCircle.norm_eq]
          congr 1
          dsimp [n]
          ring
        have hbd : |(x - (n : ℝ) * L) - z₀| ≤ 2 * r := by
          rw [← hdist_eq]; exact hx.le
        have hper := (liftCircle_periodic φ_cut.val.val).zsmul (-n) x
        have harg : x + (-n) • L = x - (n : ℝ) * L := by
          rw [zsmul_eq_mul]; push_cast; ring
        change liftCircle L φ_cut.val.val x = 1
        rw [← hper, harg]
        exact hφ_one (x - (n : ℝ) * L) hbd
      rw [hφt, one_mul]
  have hP_eq : P =
      -(negAbsDCLM L 2 hν₀ hν₁ (littleHolderMul hν₀.le hν₁.le χ_loc (littleHolderMul hν₀.le hν₁.le φ_cut v)) -
          littleHolderMul hν₀.le hν₁.le χ₀ (negAbsDCLM L 2 hν₀ hν₁ (littleHolderMul hν₀.le hν₁.le φ_cut v))) +
        (negAbsDCLM L 2 hν₀ hν₁ (littleHolderMul hν₀.le hν₁.le χ_loc v) -
          littleHolderMul hν₀.le hν₁.le χ₀ (negAbsDCLM L 2 hν₀ hν₁ v)) := by
    have hD_mul : littleHolderMul hν₀.le hν₁.le χ₀ D =
        littleHolderMul hν₀.le hν₁.le χ₀ (negAbsDCLM L 2 hν₀ hν₁ (littleHolderMul hν₀.le hν₁.le φ_cut v)) -
          littleHolderMul hν₀.le hν₁.le χ₀ (negAbsDCLM L 2 hν₀ hν₁ v) :=
      map_sub (littleHolderMul hν₀.le hν₁.le χ₀) _ _
    change littleHolderMul hν₀.le hν₁.le χ₀ D = _
    rw [hD_mul, hCancel]
    abel
  have hP_norm : ‖P‖ ≤ C * ‖lowerAxialOrder hL hν₀.le hν₁.le v‖ := by
    have h1 := hComm (littleHolderMul hν₀.le hν₁.le φ_cut v)
    have h2 := hComm v
    have hLo_mul : lowerAxialOrder hL hν₀.le hν₁.le (littleHolderMul hν₀.le hν₁.le φ_cut v) =
        littleHolderMul hν₀.le hν₁.le φ₀ (lowerAxialOrder hL hν₀.le hν₁.le v) := by
      apply Subtype.ext; apply Subtype.ext; funext t; rfl
    have hMul_bd : ‖lowerAxialOrder hL hν₀.le hν₁.le (littleHolderMul hν₀.le hν₁.le φ_cut v)‖ ≤
        ‖littleHolderMul (L := L) (k := 2) hν₀.le hν₁.le‖ * ‖φ₀‖ * ‖lowerAxialOrder hL hν₀.le hν₁.le v‖ := by
      rw [hLo_mul]
      exact (littleHolderMul (L := L) (k := 2) hν₀.le hν₁.le).le_opNorm₂ φ₀ _
    calc
      ‖P‖ ≤ ‖-(negAbsDCLM L 2 hν₀ hν₁ (littleHolderMul hν₀.le hν₁.le χ_loc (littleHolderMul hν₀.le hν₁.le φ_cut v)) -
              littleHolderMul hν₀.le hν₁.le χ₀ (negAbsDCLM L 2 hν₀ hν₁ (littleHolderMul hν₀.le hν₁.le φ_cut v)))‖ +
            ‖negAbsDCLM L 2 hν₀ hν₁ (littleHolderMul hν₀.le hν₁.le χ_loc v) -
              littleHolderMul hν₀.le hν₁.le χ₀ (negAbsDCLM L 2 hν₀ hν₁ v)‖ := by
            rw [hP_eq]; exact norm_add_le _ _
      _ = ‖negAbsDCLM L 2 hν₀ hν₁ (littleHolderMul hν₀.le hν₁.le χ_loc (littleHolderMul hν₀.le hν₁.le φ_cut v)) -
              littleHolderMul hν₀.le hν₁.le χ₀ (negAbsDCLM L 2 hν₀ hν₁ (littleHolderMul hν₀.le hν₁.le φ_cut v))‖ +
            ‖negAbsDCLM L 2 hν₀ hν₁ (littleHolderMul hν₀.le hν₁.le χ_loc v) -
              littleHolderMul hν₀.le hν₁.le χ₀ (negAbsDCLM L 2 hν₀ hν₁ v)‖ := by
            rw [norm_neg]
      _ ≤ C_comm * ‖lowerAxialOrder hL hν₀.le hν₁.le (littleHolderMul hν₀.le hν₁.le φ_cut v)‖ +
            C_comm * ‖lowerAxialOrder hL hν₀.le hν₁.le v‖ := add_le_add h1 h2
      _ ≤ C_comm * (‖littleHolderMul (L := L) (k := 2) hν₀.le hν₁.le‖ * ‖φ₀‖ * ‖lowerAxialOrder hL hν₀.le hν₁.le v‖) +
            C_comm * ‖lowerAxialOrder hL hν₀.le hν₁.le v‖ :=
            add_le_add (mul_le_mul_of_nonneg_left hMul_bd hC_comm) le_rfl
      _ = C * ‖lowerAxialOrder hL hν₀.le hν₁.le v‖ := by dsimp [C]; ring
  have hEv_eq : ∀ z ∈ Icc (z₀ - r) (z₀ + r),
      liftCircle L D.val.val =ᶠ[𝓝 z] liftCircle L P.val.val := by
    intro z hz
    have hz_open : z ∈ Ioo (z₀ - (3 / 2 : ℝ) * r) (z₀ + (3 / 2 : ℝ) * r) :=
      ⟨by linarith [hz.1], by linarith [hz.2]⟩
    filter_upwards [isOpen_Ioo.mem_nhds hz_open] with y hy
    have hy_abs : |y - z₀| ≤ (3 / 2 : ℝ) * r := abs_le.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩
    have hχy : liftCircle L χ₀.val.val y = 1 := by
      change liftCircle L χ_loc.val.val y = 1
      exact hχ_one y hy_abs
    change liftCircle L D.val.val y = liftCircle L χ₀.val.val y * liftCircle L D.val.val y
    rw [hχy, one_mul]
  have hJet_eq : ∀ (j : ℕ) {z : ℝ}, z ∈ Icc (z₀ - r) (z₀ + r) →
      iteratedDeriv j (liftCircle L D.val.val) z = circleJet L j P.val.val z := by
    intro j z hz
    exact (hEv_eq z hz).iteratedDeriv_eq j
  refine ⟨fun j hj z hz ↦ ?_, fun z₁ hz₁ z₂ hz₂ ↦ ?_⟩
  · rw [hJet_eq j hz]
    exact (abs_circleJet_le_norm P.val hj z).trans hP_norm
  · rw [hJet_eq 2 hz₁, hJet_eq 2 hz₂]
    have h1 := abs_circleJet_sub_le_norm P.val z₁ z₂
    have hdist : dist (z₁ : AddCircle L) (z₂ : AddCircle L) ≤ dist z₁ z₂ := by
      simpa only [Int.cast_zero, zero_mul, sub_zero, Real.dist_eq] using
        dist_addCircle_le_abs_sub_zsmul L z₁ z₂ 0
    have hpow : dist (z₁ : AddCircle L) (z₂ : AddCircle L) ^ ν ≤ dist z₁ z₂ ^ ν :=
      Real.rpow_le_rpow dist_nonneg hdist hν₀.le
    calc
      |circleJet L 2 P.val.val z₁ - circleJet L 2 P.val.val z₂|
          ≤ ‖P‖ * dist (z₁ : AddCircle L) (z₂ : AddCircle L) ^ ν := h1
      _ ≤ ‖P‖ * dist z₁ z₂ ^ ν := mul_le_mul_of_nonneg_left hpow (norm_nonneg _)
      _ ≤ C * ‖lowerAxialOrder hL hν₀.le hν₁.le v‖ * dist z₁ z₂ ^ ν :=
          mul_le_mul_of_nonneg_right hP_norm (Real.rpow_nonneg dist_nonneg _)

/-! ### Export 4: `exists_circle_interval_cover` -/

/-- Finite cover of `AddCircle L` by balls of radius `< r₀`. -/
theorem exists_circle_interval_cover {L : ℝ} (hL : 0 < L) {r₀ : ℝ} (hr₀ : 0 < r₀) :
    ∃ (N : ℕ) (_ : 0 < N) (center : Fin N → ℝ),
      ∀ x : AddCircle L, ∃ i : Fin N, dist x (center i : AddCircle L) < r₀ := by
  obtain ⟨N, hN, center, χ, _, _, hsum, hsupp⟩ :=
    exists_smooth_periodic_partition (k := 0) (α := 0) hL le_rfl zero_le_one hr₀
  refine ⟨N, hN, center, fun x ↦ ?_⟩
  have hne : (∑ i : Fin N, χ i x) ≠ 0 := by rw [hsum x]; exact one_ne_zero
  obtain ⟨i, _, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  exact ⟨i, hsupp i x hi⟩

end

end DropFormation.Manuscript.S07.Lemma03HalfPlaneCutoff
