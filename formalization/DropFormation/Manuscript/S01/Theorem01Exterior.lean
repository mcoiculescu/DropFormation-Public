import DropFormation.Manuscript.S01.Theorem01ExteriorLocal
import DropFormation.Manuscript.AppG.ExteriorSmoothLimit
import DropFormation.Manuscript.AppG.ExteriorDrift
import DropFormation.Manuscript.AppG.ExteriorDriftCoefficients
import DropFormation.Manuscript.AppG.ExteriorDriftProduct
import DropFormation.Manuscript.AppG.ExteriorDriftProductNorm
import DropFormation.Manuscript.AppG.ExteriorDriftInterpolation
import DropFormation.Manuscript.AppG.ExteriorDriftWindow
import DropFormation.Manuscript.AppG.ExteriorAbsorption
import DropFormation.Manuscript.AppG.ExteriorShift
import DropFormation.Manuscript.AppG.ExteriorShiftPullback
import DropFormation.Manuscript.S08.ExteriorFromBounds
import DropFormation.Manuscript.S08.HolderJetInterpolation

/-!
# Section 1: Exterior Smooth-Limit Bootstrap for Theorem 1.1

Proves `Theorem01.ExteriorBoundsInput` (`exterior_bounds_of_terminal`) and
`HasSmoothExteriorLimit` (`hasSmoothExteriorLimit_of_terminal`) by closing the
localized exterior derivative absorption loop (`proof-exterior.tex` lines 55-179).
-/

noncomputable section

namespace DropFormation.Manuscript.S01.Theorem01Exterior

open scoped Topology BigOperators ENNReal ContDiff Matrix
open Filter MeasureTheory Set AddCircle
open DropFormation
open DropFormation.Manuscript.S01.Theorem01SobolevInputs
open DropFormation.Manuscript.S01.Theorem01Terminal
open DropFormation.Manuscript.S01.Theorem01ExteriorLocal

/-! ## Section 1: Periodic Bump Cutoffs and Little-Hölder Constructors -/

/-- Smooth `L`-periodic bump equal to `1` on `[a₁, b₁]` and supported in `((a₀ + a₁)/2, (b₁ + b₀)/2)`
modulo `L`, when `a₀ < a₁ < b₁ < b₀` and `b₀ - a₀ < L`. -/
private lemma periodic_bump_of_interval {L a₀ a₁ b₁ b₀ : ℝ}
    (hL : 0 < L) (ha : a₀ < a₁) (hab : a₁ < b₁) (hb : b₁ < b₀) (hLen : b₀ - a₀ < L) :
    ∃ χ : ℝ → ℝ,
      ContDiff ℝ (↑(⊤ : ℕ∞)) χ ∧ Function.Periodic χ L ∧
      (∀ z : ℝ, 0 ≤ χ z ∧ χ z ≤ 1) ∧
      (∀ z ∈ Icc a₁ b₁, χ z = 1) ∧
      (∀ z ∈ Icc a₀ (a₀ + L), z ∉ Ioo ((a₀ + a₁) / 2) ((b₁ + b₀) / 2) → χ z = 0) := by
  let a' : ℝ := (a₀ + a₁) / 2
  let b' : ℝ := (b₁ + b₀) / 2
  have ha₀a' : a₀ < a' := by dsimp only [a']; linarith only [ha]
  have ha'a₁ : a' < a₁ := by dsimp only [a']; linarith only [ha]
  have hb₁b' : b₁ < b' := by dsimp only [b']; linarith only [hb]
  have hb'b₀ : b' < b₀ := by dsimp only [b']; linarith only [hb]
  have hSubL : b' < a₀ + L := by linarith only [hb'b₀, hLen]
  let χ₀ : ℝ → ℝ := fun y =>
    Real.smoothTransition ((y - a') / (a₁ - a')) *
      Real.smoothTransition ((b' - y) / (b' - b₁))
  have hχ₀_cd : ContDiff ℝ (↑(⊤ : ℕ∞)) χ₀ :=
    (Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)).mul
      (Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const _))
  have hχ₀_bd : ∀ y : ℝ, 0 ≤ χ₀ y ∧ χ₀ y ≤ 1 := fun y =>
    ⟨mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _),
      mul_le_one₀ (Real.smoothTransition.le_one _) (Real.smoothTransition.nonneg _)
        (Real.smoothTransition.le_one _)⟩
  have hχ₀_one : ∀ y ∈ Icc a₁ b₁, χ₀ y = 1 := fun y hy => by
    have h1 : 1 ≤ (y - a') / (a₁ - a') :=
      (one_le_div (sub_pos.mpr ha'a₁)).2 (by linarith only [hy.1])
    have h2 : 1 ≤ (b' - y) / (b' - b₁) :=
      (one_le_div (sub_pos.mpr hb₁b')).2 (by linarith only [hy.2])
    simp only [χ₀, Real.smoothTransition.one_of_one_le h1,
      Real.smoothTransition.one_of_one_le h2, mul_one]
  have hχ₀_zero : ∀ y : ℝ, y ∉ Ioo a' b' → χ₀ y = 0 := fun y hy => by
    rw [Set.mem_Ioo, not_and_or, not_lt, not_lt] at hy
    rcases hy with hLe | hGe
    · have h0 : (y - a') / (a₁ - a') ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hLe) (sub_pos.mpr ha'a₁).le
      simp only [χ₀, Real.smoothTransition.zero_of_nonpos h0, zero_mul]
    · have h0 : (b' - y) / (b' - b₁) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hGe) (sub_pos.mpr hb₁b').le
      simp only [χ₀, Real.smoothTransition.zero_of_nonpos h0, mul_zero]
  let χ : ℝ → ℝ := fun z => χ₀ (a₀ + toIcoMod hL 0 (z - a₀))
  have hχ_per : Function.Periodic χ L := fun z => by
    dsimp only [χ]
    have hSub : z + L - a₀ = (z - a₀) + L := by ring
    rw [hSub, toIcoMod_add_right]
  have hMod_id : ∀ y ∈ Ico a₀ (a₀ + L), a₀ + toIcoMod hL 0 (y - a₀) = y := fun y hy => by
    have h1 : y - a₀ ∈ Ico 0 (0 + L) := ⟨sub_nonneg.mpr hy.1, by linarith only [hy.2]⟩
    rw [(toIcoMod_eq_self hL).mpr h1]
    ring
  have hχ_eq_Ico : ∀ y ∈ Ico a₀ (a₀ + L), χ y = χ₀ y := fun y hy => by
    dsimp only [χ]; rw [hMod_id y hy]
  have hZeroWin : ∀ k : ℤ, ∀ y ∈ Ioo (b' + k • L) (a' + (k + 1) • L), χ y = 0 := fun k y hy => by
    rcases lt_or_ge y (a₀ + (k + 1) • L) with hLt | hGe
    · have hSub : y - k • L ∈ Ico a₀ (a₀ + L) :=
        ⟨by linarith only [hy.1, ha₀a', ha'a₁, hab, hb₁b'],
         by rw [add_smul, one_smul] at hLt; linarith only [hLt]⟩
      have hOut : y - k • L ∉ Ioo a' b' := fun h => by linarith only [h.2, hy.1]
      have hPerEq : χ y = χ (y - k • L) := by
        simpa only [sub_add_cancel] using hχ_per.zsmul k (y - k • L)
      rw [hPerEq, hχ_eq_Ico _ hSub, hχ₀_zero _ hOut]
    · have hSub : y - (k + 1) • L ∈ Ico a₀ (a₀ + L) :=
        ⟨by linarith only [hGe],
         by linarith only [hy.2, ha₀a', ha'a₁, hab, hb₁b', hSubL]⟩
      have hOut : y - (k + 1) • L ∉ Ioo a' b' := fun h => by linarith only [h.1, hy.2]
      have hPerEq : χ y = χ (y - (k + 1) • L) := by
        simpa only [sub_add_cancel] using hχ_per.zsmul (k + 1) (y - (k + 1) • L)
      rw [hPerEq, hχ_eq_Ico _ hSub, hχ₀_zero _ hOut]
  have hχ_cd : ContDiff ℝ (↑(⊤ : ℕ∞)) χ := by
    rw [contDiff_iff_contDiffAt]
    intro z
    let m : ℤ := toIcoDiv hL 0 (z - a₀)
    let r : ℝ := a₀ + toIcoMod hL 0 (z - a₀)
    have hr_mem : r ∈ Ico a₀ (a₀ + L) :=
      ⟨by linarith only [(toIcoMod_mem_Ico' hL (z - a₀)).1],
       by linarith only [(toIcoMod_mem_Ico' hL (z - a₀)).2]⟩
    have hz_eq : r + m • L = z := by
      have h := toIcoMod_add_toIcoDiv_zsmul hL 0 (z - a₀)
      dsimp only [r, m]; linarith only [h]
    by_cases hrOpen : r ∈ Ioo a₀ b₀
    · have hEv : χ =ᶠ[𝓝 z] fun y => χ₀ (y - m • L) := by
        have hz_in : z ∈ Ioo (a₀ + m • L) (b₀ + m • L) :=
          ⟨by linarith only [hrOpen.1, hz_eq], by linarith only [hrOpen.2, hz_eq]⟩
        filter_upwards [isOpen_Ioo.mem_nhds hz_in] with y hy
        have hSub : y - m • L ∈ Ico a₀ (a₀ + L) :=
          ⟨by linarith only [hy.1], by linarith only [hy.2, hLen]⟩
        have hPerEq : χ y = χ (y - m • L) := by
          simpa only [sub_add_cancel] using hχ_per.zsmul m (y - m • L)
        rw [hPerEq, hχ_eq_Ico _ hSub]
      exact (hχ₀_cd.comp (contDiff_id.sub contDiff_const)).contDiffAt.congr_of_eventuallyEq hEv
    · rw [Set.mem_Ioo, not_and_or, not_lt, not_lt] at hrOpen
      rcases hrOpen with hRa | hRb
      · have hz_in : z ∈ Ioo (b' + (m - 1) • L) (a' + m • L) := by
          have hSm : (m - 1) • L = m • L - L := by rw [sub_smul, one_smul]
          exact ⟨by linarith only [hr_mem.1, hz_eq, hSubL, hSm],
                 by linarith only [hRa, ha₀a', hz_eq, hSm]⟩
        have hEv : χ =ᶠ[𝓝 z] fun _ => (0 : ℝ) := by
          filter_upwards [isOpen_Ioo.mem_nhds hz_in] with y hy
          exact hZeroWin (m - 1) y ⟨hy.1, by simpa only [sub_add_cancel] using hy.2⟩
        exact contDiffAt_const.congr_of_eventuallyEq hEv
      · have hz_in : z ∈ Ioo (b' + m • L) (a' + (m + 1) • L) := by
          have hSp : (m + 1) • L = m • L + L := by rw [add_smul, one_smul]
          exact ⟨by linarith only [hb'b₀, hRb, hz_eq, hSp],
                 by linarith only [hr_mem.2, ha₀a', hz_eq, hSp]⟩
        have hEv : χ =ᶠ[𝓝 z] fun _ => (0 : ℝ) := by
          filter_upwards [isOpen_Ioo.mem_nhds hz_in] with y hy
          exact hZeroWin m y hy
        exact contDiffAt_const.congr_of_eventuallyEq hEv
  refine ⟨χ, hχ_cd, hχ_per, fun z => ?_, fun z hz => ?_, fun z hz hzOut => ?_⟩
  · have hM := hχ₀_bd (a₀ + toIcoMod hL 0 (z - a₀))
    exact hM
  · have hz_ico : z ∈ Ico a₀ (a₀ + L) :=
      ⟨by linarith only [ha, hz.1], by linarith only [hz.2, hb, hLen]⟩
    rw [hχ_eq_Ico z hz_ico]
    exact hχ₀_one z hz
  · rcases eq_or_lt_of_le hz.2 with rfl | hzLt
    · rw [hχ_per a₀, hχ_eq_Ico a₀ (left_mem_Ico.mpr (by linarith only [hL]))]
      exact hχ₀_zero a₀ (fun h => by linarith only [h.1, ha₀a'])
    · rw [hχ_eq_Ico z ⟨hz.1, hzLt⟩]
      exact hχ₀_zero z hzOut

/-- Periodic extension of `χ * φ` from `Ico a₀ (a₀ + L)` to `ℝ`. -/
private def cutoffPeriodicFun (a₀ L : ℝ) (hL : 0 < L) (χ φ : ℝ → ℝ) : ℝ → ℝ :=
  fun z => χ z * φ (a₀ + toIcoMod hL 0 (z - a₀))

private lemma cutoffPeriodicFun_periodic (a₀ L : ℝ) (hL : 0 < L)
    {χ : ℝ → ℝ} (hχ_per : Function.Periodic χ L) (φ : ℝ → ℝ) :
    Function.Periodic (cutoffPeriodicFun a₀ L hL χ φ) L := fun z => by
  dsimp only [cutoffPeriodicFun]
  have hSub : z + L - a₀ = (z - a₀) + L := by ring
  rw [hχ_per z, hSub, toIcoMod_add_right]

private lemma cutoffPeriodicFun_eq_on_Ico {a₀ L : ℝ} (hL : 0 < L)
    (χ φ : ℝ → ℝ) {y : ℝ} (hy : y ∈ Ico a₀ (a₀ + L)) :
    cutoffPeriodicFun a₀ L hL χ φ y = χ y * φ y := by
  dsimp only [cutoffPeriodicFun]
  have h1 : y - a₀ ∈ Ico 0 (0 + L) := ⟨sub_nonneg.mpr hy.1, by linarith only [hy.2]⟩
  rw [(toIcoMod_eq_self hL).mpr h1]
  ring_nf

private lemma cutoffPeriodicFun_eq_on_Ioo {a₀ b₀ L : ℝ} (hL : 0 < L)
    (hbL : b₀ ≤ a₀ + L) (χ φ : ℝ → ℝ) {y : ℝ} (hy : y ∈ Ioo a₀ b₀) :
    cutoffPeriodicFun a₀ L hL χ φ y = χ y * φ y :=
  cutoffPeriodicFun_eq_on_Ico hL χ φ ⟨hy.1.le, hy.2.trans_le hbL⟩

private lemma cutoffPeriodicFun_zero_outside {a₀ a_supp b_supp b₀ L : ℝ}
    (hL : 0 < L) (hLen : b₀ - a₀ < L)
    {χ : ℝ → ℝ} (_hχ_per : Function.Periodic χ L)
    (hχ_zero : ∀ z ∈ Icc a₀ (a₀ + L), z ∉ Ioo a_supp b_supp → χ z = 0)
    (φ : ℝ → ℝ) {y : ℝ} (hy : y ∈ Icc a₀ (a₀ + L)) (hyOut : y ∉ Ioo a_supp b_supp) :
    cutoffPeriodicFun a₀ L hL χ φ y = 0 := by
  have _ := hLen
  dsimp only [cutoffPeriodicFun]
  rw [hχ_zero y hy hyOut, zero_mul]

private lemma cutoffPeriodicFun_contDiff {a₀ a_supp b_supp b₀ L : ℝ} (hL : 0 < L)
    (ha : a₀ < a_supp) (hab : a_supp < b_supp) (hb : b_supp < b₀) (hLen : b₀ - a₀ < L)
    {χ φ : ℝ → ℝ} {n : ℕ}
    (hχ_cd : ContDiff ℝ (↑(⊤ : ℕ∞)) χ) (hχ_per : Function.Periodic χ L)
    (hχ_zero : ∀ z ∈ Icc a₀ (a₀ + L), z ∉ Ioo a_supp b_supp → χ z = 0)
    (hφ_cd : ContDiffOn ℝ n φ (Ioo a₀ b₀)) :
    ContDiff ℝ n (cutoffPeriodicFun a₀ L hL χ φ) := by
  let g := cutoffPeriodicFun a₀ L hL χ φ
  have hg_per : Function.Periodic g L := cutoffPeriodicFun_periodic a₀ L hL hχ_per φ
  have hbL : b_supp < a₀ + L := by linarith only [hb, hLen]
  have hZeroWin : ∀ k : ℤ, ∀ y ∈ Ioo (b_supp + k • L) (a_supp + (k + 1) • L), g y = 0 := by
    intro k y hy
    rcases lt_or_ge y (a₀ + (k + 1) • L) with hLt | hGe
    · have hSub : y - k • L ∈ Icc a₀ (a₀ + L) :=
        ⟨by linarith only [hy.1, ha, hab], by rw [add_smul, one_smul] at hLt; linarith only [hLt]⟩
      have hOut : y - k • L ∉ Ioo a_supp b_supp := fun h => by linarith only [h.2, hy.1]
      have hPerEq : g y = g (y - k • L) := by
        simpa only [sub_add_cancel] using hg_per.zsmul k (y - k • L)
      rw [hPerEq]
      exact cutoffPeriodicFun_zero_outside hL hLen hχ_per hχ_zero φ hSub hOut
    · have hSub : y - (k + 1) • L ∈ Icc a₀ (a₀ + L) :=
        ⟨by linarith only [hGe], by linarith only [hy.2, ha, hab, hbL]⟩
      have hOut : y - (k + 1) • L ∉ Ioo a_supp b_supp := fun h => by linarith only [h.1, hy.2]
      have hPerEq : g y = g (y - (k + 1) • L) := by
        simpa only [sub_add_cancel] using hg_per.zsmul (k + 1) (y - (k + 1) • L)
      rw [hPerEq]
      exact cutoffPeriodicFun_zero_outside hL hLen hχ_per hχ_zero φ hSub hOut
  rw [contDiff_iff_contDiffAt]
  intro z
  let m : ℤ := toIcoDiv hL 0 (z - a₀)
  let r : ℝ := a₀ + toIcoMod hL 0 (z - a₀)
  have hr_mem : r ∈ Ico a₀ (a₀ + L) :=
    ⟨by linarith only [(toIcoMod_mem_Ico' hL (z - a₀)).1],
     by linarith only [(toIcoMod_mem_Ico' hL (z - a₀)).2]⟩
  have hz_eq : r + m • L = z := by
    have h := toIcoMod_add_toIcoDiv_zsmul hL 0 (z - a₀)
    dsimp only [r, m]; linarith only [h]
  by_cases hrOpen : r ∈ Ioo a₀ b₀
  · have hz_in : z ∈ Ioo (a₀ + m • L) (b₀ + m • L) :=
      ⟨by linarith only [hrOpen.1, hz_eq], by linarith only [hrOpen.2, hz_eq]⟩
    have hEv : g =ᶠ[𝓝 z] fun y => χ y * φ (y - m • L) := by
      filter_upwards [isOpen_Ioo.mem_nhds hz_in] with y hy
      have hSub : y - m • L ∈ Ioo a₀ b₀ := ⟨by linarith only [hy.1], by linarith only [hy.2]⟩
      have hPerEq : g y = g (y - m • L) := by
        simpa only [sub_add_cancel] using hg_per.zsmul m (y - m • L)
      rw [hPerEq]
      dsimp only [g]
      rw [cutoffPeriodicFun_eq_on_Ioo hL (by linarith only [hLen]) χ φ hSub]
      have hPerChi : χ (y - m • L) = χ y := by
        simpa only [sub_add_cancel] using (hχ_per.zsmul m (y - m • L)).symm
      rw [hPerChi]
    have hφ_shift : ContDiffAt ℝ n (fun y => φ (y - m • L)) z := by
      have hOn : ContDiffOn ℝ n (fun y => φ (y - m • L)) (Ioo (a₀ + m • L) (b₀ + m • L)) :=
        hφ_cd.comp (contDiff_id.sub contDiff_const).contDiffOn fun y hy =>
          ⟨by linarith only [hy.1], by linarith only [hy.2]⟩
      exact hOn.contDiffAt (isOpen_Ioo.mem_nhds hz_in)
    have hχ_at : ContDiffAt ℝ n χ z := (hχ_cd.of_le (by simp)).contDiffAt
    exact (hχ_at.mul hφ_shift).congr_of_eventuallyEq hEv
  · rw [Set.mem_Ioo, not_and_or, not_lt, not_lt] at hrOpen
    rcases hrOpen with hRa | hRb
    · have hz_in : z ∈ Ioo (b_supp + (m - 1) • L) (a_supp + m • L) := by
        have hSm : (m - 1) • L = m • L - L := by rw [sub_smul, one_smul]
        exact ⟨by linarith only [hr_mem.1, hz_eq, hbL, hSm],
               by linarith only [hRa, ha, hz_eq, hSm]⟩
      have hEv : g =ᶠ[𝓝 z] fun _ => (0 : ℝ) := by
        filter_upwards [isOpen_Ioo.mem_nhds hz_in] with y hy
        exact hZeroWin (m - 1) y ⟨hy.1, by simpa only [sub_add_cancel] using hy.2⟩
      exact contDiffAt_const.congr_of_eventuallyEq hEv
    · have hz_in : z ∈ Ioo (b_supp + m • L) (a_supp + (m + 1) • L) := by
        have hSp : (m + 1) • L = m • L + L := by rw [add_smul, one_smul]
        exact ⟨by linarith only [hb, hRb, hz_eq, hSp],
               by linarith only [hr_mem.2, ha, hz_eq, hSp]⟩
      have hEv : g =ᶠ[𝓝 z] fun _ => (0 : ℝ) := by
        filter_upwards [isOpen_Ioo.mem_nhds hz_in] with y hy
        exact hZeroWin m y hy
      exact contDiffAt_const.congr_of_eventuallyEq hEv

/-- Construct an element of `LittleHolder L m (1 / 2)` from any `L`-periodic `ContDiff ℝ (m + 1)`
function on `ℝ`. -/
private lemma littleHolderOfPeriodicContDiffSucc {L : ℝ} [Fact (0 < L)] {m : ℕ}
    {g : ℝ → ℝ} (hg : ContDiff ℝ (m + 1 : ℕ) g) (hPer : Function.Periodic g L) :
    ∃ p : LittleHolder L m (1 / 2), liftCircle L p.val = g := by
  have hL : 0 < L := Fact.out
  let hCircle : AddCircle L → ℝ := Quotient.lift g fun a b hab => by
    obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp (QuotientAddGroup.leftRel_apply.mp hab)
    have hEq : a + k • L = b := by
      have : k • L = -a + b := hk
      linarith only [this]
    rw [← hEq, hPer.zsmul]
  have hLift : liftCircle L hCircle = g := rfl
  have hg_cd : ContDiff ℝ (m : ℕ) g := hg.of_le (by exact_mod_cast Nat.le_succ m)
  have hEach : ∀ j : Fin (m + 2), ∃ Mj ≥ 0, ∀ z : ℝ, |iteratedDeriv j.1 g z| ≤ Mj := fun j => by
    have hCont : Continuous (iteratedDeriv j.1 g) :=
      hg.continuous_iteratedDeriv j.1 (by exact_mod_cast Nat.lt_succ_iff.mp j.2)
    obtain ⟨Mj, hMj⟩ := isCompact_Icc.exists_bound_of_continuousOn (hCont.continuousOn (s := Icc 0 L))
    refine ⟨max Mj 0, le_max_right _ _, fun z => ?_⟩
    let r : ℝ := toIcoMod hL 0 z
    have hr : r ∈ Icc 0 L := Ico_subset_Icc_self (toIcoMod_mem_Ico' hL z)
    have hz_eq : r + toIcoDiv hL 0 z • L = z := toIcoMod_add_toIcoDiv_zsmul hL 0 z
    have hPerJ : Function.Periodic (iteratedDeriv j.1 g) L := fun w => by
      have hEq : (fun x => g (x + L)) = g := funext hPer
      change iteratedDeriv j.1 g (w + L) = iteratedDeriv j.1 g w
      rw [← congrFun (iteratedDeriv_comp_add_const j.1 g L) w, hEq]
    rw [← hz_eq, hPerJ.zsmul]
    have h1 := hMj r hr
    rw [Real.norm_eq_abs] at h1
    exact h1.trans (le_max_left _ _)
  choose Mj hMj0 hMj_le using hEach
  let M : ℝ := (Finset.univ.image Mj).max' (Finset.univ_nonempty.image _)
  have hM : 0 ≤ M := (hMj0 0).trans (Finset.le_max' _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ 0)))
  have hBd : ∀ j ≤ m + 1, ∀ z : ℝ, |iteratedDeriv j g z| ≤ M := fun j hj z => by
    let jF : Fin (m + 2) := ⟨j, by omega⟩
    exact (hMj_le jF z).trans (Finset.le_max' _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ jF)))
  let J : ClosedPatchJets Set.univ (liftCircle L hCircle) m :=
    { isOpen := isOpen_univ
      contDiffOn := hg_cd.contDiffOn
      jet := fun j => iteratedFDeriv ℝ j g
      agree := fun j _ x _ => congrFun iteratedFDerivWithin_univ.symm x
      continuous := fun j hj => (hg_cd.continuous_iteratedFDeriv (by exact_mod_cast hj)).continuousOn }
  have hJetLe : ∀ j ≤ m, ∀ z : ℝ, ‖J.jet j z‖ ≤ M := fun j hj z => by
    change ‖iteratedFDeriv ℝ j g z‖ ≤ M
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs]
    exact hBd j (by omega) z
  have hLipM : LipschitzWith (Real.toNNReal M) (iteratedDeriv m g) := by
    refine lipschitzWith_of_nnnorm_deriv_le
      (ContDiff.differentiable_iteratedDeriv m hg (by exact_mod_cast Nat.lt_succ_self m)) fun y => ?_
    rw [← NNReal.coe_le_coe, coe_nnnorm, Real.norm_eq_abs, Real.coe_toNNReal M hM,
      ← iteratedDeriv_succ]
    exact hBd (m + 1) le_rfl y
  have hNormF : ∀ x y : ℝ, ‖J.jet m x - J.jet m y‖ ≤ |iteratedDeriv m g x - iteratedDeriv m g y| :=
    fun x y => by
      change ‖iteratedFDeriv ℝ m g x - iteratedFDeriv ℝ m g y‖ ≤ |iteratedDeriv m g x - iteratedDeriv m g y|
      refine ContinuousMultilinearMap.opNorm_le_bound (abs_nonneg _) fun v => ?_
      change ‖iteratedFDeriv ℝ m g x v - iteratedFDeriv ℝ m g y v‖ ≤
        |iteratedDeriv m g x - iteratedDeriv m g y| * ∏ i : Fin m, ‖v i‖
      rw [iteratedFDeriv_apply_eq_iteratedDeriv_mul_prod,
        iteratedFDeriv_apply_eq_iteratedDeriv_mul_prod, smul_eq_mul, smul_eq_mul,
        ← mul_sub, Real.norm_eq_abs, abs_mul, mul_comm, Finset.abs_prod]
      simp only [Real.norm_eq_abs, le_rfl]
  have hInc : ∀ z ∈ closure (Set.univ : Set ℝ), ∀ w ∈ closure (Set.univ : Set ℝ), z ≠ w →
      ‖J.jet m z - J.jet m w‖ ≤ (2 * M) * dist z w ^ (1 / 2 : ℝ) := fun z _ w _ _ => by
    have hDiffAbs : |iteratedDeriv m g z - iteratedDeriv m g w| ≤ (2 * M) * dist z w ^ (1 / 2 : ℝ) := by
      rcases le_or_gt (1 : ℝ) (dist z w) with hBig | hSmall
      · have hRpow : (1 : ℝ) ≤ dist z w ^ (1 / 2 : ℝ) := Real.one_le_rpow hBig (by norm_num)
        have hTri : |iteratedDeriv m g z - iteratedDeriv m g w| ≤ 2 * M :=
          (abs_sub _ _).trans (by linarith only [hBd m (by omega) z, hBd m (by omega) w])
        nlinarith only [hTri, hRpow, hM]
      · have hD := hLipM.dist_le_mul z w
        rw [Real.dist_eq, Real.coe_toNNReal M hM] at hD
        have hSqrtLe : Real.sqrt (dist z w) ≤ 1 := Real.sqrt_le_one.mpr hSmall.le
        have hDistLe : dist z w ≤ dist z w ^ (1 / 2 : ℝ) := by
          rw [← Real.sqrt_eq_rpow]
          calc
            dist z w = Real.sqrt (dist z w) * Real.sqrt (dist z w) :=
              (Real.mul_self_sqrt dist_nonneg).symm
            _ ≤ 1 * Real.sqrt (dist z w) :=
              mul_le_mul_of_nonneg_right hSqrtLe (Real.sqrt_nonneg _)
            _ = Real.sqrt (dist z w) := one_mul _
        have hRpow_nn : 0 ≤ dist z w ^ (1 / 2 : ℝ) := Real.rpow_nonneg dist_nonneg _
        nlinarith only [hD, hDistLe, hM, hRpow_nn]
    exact (hNormF z w).trans hDiffAbs
  have hJ : AppA.Lemma05Statement.HolderBudget J (1 / 2) (((m : ℝ) + 1) * M + 2 * M) := by
    refine ⟨fun _ => M, 2 * M, ⟨fun _ _ => hM, by positivity, fun j hj z _ => hJetLe j hj z, hInc⟩, ?_⟩
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one, le_rfl]
  have hLittle : AppA.Lemma05Statement.LittleTop J (1 / 2) := by
    intro ε hε
    let δ : ℝ := (ε / (M + 1)) ^ 2
    have hδ : 0 < δ := sq_pos_of_pos (div_pos hε (by linarith only [hM]))
    refine ⟨δ, hδ, fun x _ y _ hxy => ?_⟩
    have hD : |iteratedDeriv m g x - iteratedDeriv m g y| ≤ M * dist x y := by
      simpa only [Real.dist_eq, Real.coe_toNNReal M hM] using hLipM.dist_le_mul x y
    have hSqrtLt : Real.sqrt (dist x y) < ε / (M + 1) := by
      have hSq : dist x y < (ε / (M + 1)) ^ 2 := hxy
      rw [← Real.sqrt_lt' (div_pos hε (by linarith only [hM]))] at hSq
      exact hSq
    have hProd : M * dist x y ≤ ε * dist x y ^ (1 / 2 : ℝ) := by
      rw [← Real.sqrt_eq_rpow]
      calc
        M * dist x y = (M * Real.sqrt (dist x y)) * Real.sqrt (dist x y) := by
          rw [mul_assoc, Real.mul_self_sqrt dist_nonneg]
        _ ≤ (M * (ε / (M + 1))) * Real.sqrt (dist x y) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hSqrtLt.le hM) (Real.sqrt_nonneg _)
        _ ≤ ε * Real.sqrt (dist x y) := by
          refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
          have h1 : M * (ε / (M + 1)) = (M / (M + 1)) * ε := by ring
          rw [h1]
          exact mul_le_of_le_one_left hε.le ((div_le_one (by linarith only [hM])).2 (by linarith only))
    exact (hNormF x y).trans (hD.trans hProd)
  exact ⟨⟨AppA.Lemma05LittleHolderBridge.holderProfileOfClosedPatchJets (by norm_num) J hJ,
    AppA.Lemma05LittleHolderBridge.littleHolder_of_littleTop (by norm_num) (by norm_num) J hJ hLittle⟩,
    hLift⟩

/-! ## Section 2: Quantitative Space-Time Interpolation into Little-Hölder Continuity -/

/-- Uniform time-continuity on compact `Icc s_lo s_hi × Icc a b` from pointwise time-continuity
and uniform spatial Lipschitzness. -/
private lemma uniform_continuousOn_of_pointwise_and_lipschitz {s_lo s_hi a b M : ℝ}
    (hab : a ≤ b) (hM : 0 ≤ M) {u : ℝ → ℝ → ℝ}
    (hCont : ∀ z ∈ Icc a b, ContinuousOn (fun s => u s z) (Icc s_lo s_hi))
    (hLip : ∀ s ∈ Icc s_lo s_hi, ∀ z ∈ Icc a b, ∀ w ∈ Icc a b,
      |u s z - u s w| ≤ M * |z - w|) :
    ∀ s ∈ Icc s_lo s_hi, ∀ ε > 0, ∃ δ > 0,
      ∀ r ∈ Icc s_lo s_hi, |r - s| < δ → ∀ z ∈ Icc a b, |u r z - u s z| < ε := by
  intro s hs ε hε
  let η : ℝ := ε / (3 * (M + 1))
  have hη : 0 < η := div_pos hε (by positivity)
  let N : ℕ := Nat.ceil ((b - a) / η) + 1
  have hN : 0 < N := Nat.succ_pos _
  let x : Fin N → ℝ := fun i => min b (a + (i.1 : ℝ) * η)
  have hx_mem : ∀ i : Fin N, x i ∈ Icc a b := fun i =>
    ⟨le_min hab (by have : (0 : ℝ) ≤ (i.1 : ℝ) * η := mul_nonneg (Nat.cast_nonneg _) hη.le; linarith only [this]),
     min_le_left _ _⟩
  have hMod_i : ∀ i : Fin N, ∃ δi > 0, ∀ r ∈ Icc s_lo s_hi, |r - s| < δi →
      |u r (x i) - u s (x i)| < ε / 3 := fun i => by
    have hC := Metric.continuousWithinAt_iff.mp ((hCont (x i) (hx_mem i)) s hs) (ε / 3) (by positivity)
    obtain ⟨δi, hδi, hUse⟩ := hC
    refine ⟨δi, hδi, fun r hr hrs => ?_⟩
    simpa only [Real.dist_eq] using hUse hr hrs
  choose δi hδi_pos hδi_le using hMod_i
  let δ : ℝ := (Finset.univ.image δi).min' (Finset.univ_nonempty.image _)
  have hδ : 0 < δ := by
    have hMem : δ ∈ Finset.univ.image δi := Finset.min'_mem _ _
    obtain ⟨i₀, _, hi₀⟩ := Finset.mem_image.mp hMem
    rw [← hi₀]
    exact hδi_pos i₀
  refine ⟨δ, hδ, fun r hr hrs z hz => ?_⟩
  let q : ℕ := Nat.floor ((z - a) / η)
  have hq_nn : 0 ≤ (z - a) / η := div_nonneg (sub_nonneg.mpr hz.1) hη.le
  have hq_lt : q < N := by
    have h1 : (q : ℝ) ≤ (z - a) / η := Nat.floor_le hq_nn
    have h2 : (z - a) / η ≤ (b - a) / η := div_le_div_of_nonneg_right (sub_le_sub_right hz.2 a) hη.le
    have h3 : (b - a) / η ≤ (Nat.ceil ((b - a) / η) : ℝ) := Nat.le_ceil _
    have h4 : (q : ℝ) < (N : ℝ) := by
      have : (N : ℝ) = (Nat.ceil ((b - a) / η) : ℝ) + 1 := by simp [N]
      linarith only [h1, h2, h3, this]
    exact_mod_cast h4
  let i : Fin N := ⟨q, hq_lt⟩
  have hq_le : (i.1 : ℝ) * η ≤ z - a := by
    have := (Nat.floor_le hq_nn)
    exact (le_div_iff₀ hη).mp this
  have hz_lt : z - a < ((i.1 : ℝ) + 1) * η := by
    have := Nat.lt_floor_add_one ((z - a) / η)
    change (z - a) / η < (i.1 : ℝ) + 1 at this
    exact (div_lt_iff₀ hη).mp this
  have hDistXZ : |z - x i| ≤ η := by
    dsimp only [x]
    rcases le_total b (a + (i.1 : ℝ) * η) with hMin | hMin
    · rw [min_eq_left hMin, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hz.2)]
      linarith only [hq_le, hMin, hη]
    · rw [min_eq_right hMin, abs_of_nonneg (by linarith only [hq_le])]
      linarith only [hz_lt]
  have h1 : |u r z - u r (x i)| ≤ M * η :=
    (hLip r hr z hz (x i) (hx_mem i)).trans (mul_le_mul_of_nonneg_left hDistXZ hM)
  have h2 : |u r (x i) - u s (x i)| < ε / 3 := by
    have hLe : δ ≤ δi i := Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
    exact hδi_le i r hr (hrs.trans_le hLe)
  have h3 : |u s (x i) - u s z| ≤ M * η :=
    (hLip s hs (x i) (hx_mem i) z hz).trans (by rw [abs_sub_comm (x i) z]; exact mul_le_mul_of_nonneg_left hDistXZ hM)
  have hMη : M * η < ε / 3 := by
    dsimp only [η]
    rw [mul_div_assoc', div_lt_div_iff₀ (by positivity) (by norm_num)]
    nlinarith only [hε, hM]
  have hEqU : u r z - u s z = (u r z - u r (x i)) + ((u r (x i) - u s (x i)) + (u s (x i) - u s z)) := by ring
  have hTri : |u r z - u s z| ≤ |u r z - u r (x i)| + |u r (x i) - u s (x i)| + |u s (x i) - u s z| := by
    rw [hEqU]
    have hA1 := abs_add_le (u r z - u r (x i)) ((u r (x i) - u s (x i)) + (u s (x i) - u s z))
    have hA2 := abs_add_le (u r (x i) - u s (x i)) (u s (x i) - u s z)
    linarith only [hA1, hA2]
  linarith only [hTri, h1, h2, h3, hMη]

/-- One-step 1D interpolation: small `C^0` norm on `Ioo a b` plus bounded second derivative
yields small `C^1` norm on any interior subinterval `Icc a_sub b_sub ⊆ Ioo a b`. -/
private lemma interval_deriv_small_of_sup_and_succ_bound {a a_sub b_sub b B η : ℝ}
    (ha : a < a_sub) (hab : a_sub ≤ b_sub) (hb : b_sub < b) (hB : 0 ≤ B) (hη : 0 < η) :
    ∃ ε₀ > 0, ∀ {v : ℝ → ℝ},
      ContDiffOn ℝ 2 v (Ioo a b) →
      (∀ z ∈ Ioo a b, |v z| ≤ ε₀) →
      (∀ z ∈ Ioo a b, |iteratedDeriv 2 v z| ≤ B) →
      ∀ z ∈ Icc a_sub b_sub, |deriv v z| < η := by
  let r : ℝ := min ((b - a) / 4) (η / (2 * (B + 1)))
  have hr_pos : 0 < r := lt_min (by linarith only [ha, hab, hb]) (div_pos hη (by positivity))
  have hr_len : r ≤ (b - a) / 4 := min_le_left _ _
  have hr_B : r ≤ η / (2 * (B + 1)) := min_le_right _ _
  let ε₀ : ℝ := η * r / 8
  refine ⟨ε₀, by positivity, fun {v} hv_cd hv_sup hv_d2 z hz => ?_⟩
  have hDiff1 : DifferentiableOn ℝ v (Ioo a b) := hv_cd.differentiableOn (by norm_num)
  have hSlopeD2 : ∀ x ∈ Ioo a b, ‖deriv (deriv v) x‖ ≤ B := fun x hx => by
    rw [← iteratedDeriv_one (f := v), ← iteratedDeriv_succ, Real.norm_eq_abs]
    exact hv_d2 x hx
  have hMVT_d : ∀ x ∈ Ioo a b, ∀ c ∈ Ioo a b, |deriv v x - deriv v c| ≤ B * |x - c| := fun x hx c hc => by
    have hF : ContDiffOn ℝ 1 (fderiv ℝ v) (Ioo a b) := by
      have h := hv_cd.fderivWithin isOpen_Ioo.uniqueDiffOn
        (show ((1 : ℕ∞) : WithTop ℕ∞) + 1 ≤ 2 by norm_num)
      exact h.congr fun w hw => (fderivWithin_of_isOpen isOpen_Ioo hw).symm
    have hDiffD : ∀ y ∈ Ioo a b, DifferentiableAt ℝ (deriv v) y := fun y hy =>
      (((ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).contDiff.comp_contDiffOn hF).differentiableOn
        (by norm_num)).differentiableAt (isOpen_Ioo.mem_nhds hy)
    simpa only [Real.norm_eq_abs, Real.dist_eq] using
      Convex.norm_image_sub_le_of_norm_deriv_le (s := Ioo a b) (f := deriv v)
        hDiffD (fun y hy => by
          simpa only [Real.norm_eq_abs] using hSlopeD2 y hy) (convex_Ioo a b) hc hx
  have hBr : B * r < η / 2 := by
    have h1 : B * r ≤ B * (η / (2 * (B + 1))) := mul_le_mul_of_nonneg_left hr_B hB
    have h2 : B * (η / (2 * (B + 1))) < η / 2 := by
      rw [mul_div_assoc', div_lt_div_iff₀ (by positivity) (by norm_num)]
      nlinarith only [hη, hB]
    exact h1.trans_lt h2
  have hEr : 2 * ε₀ / r = η / 4 := by
    dsimp only [ε₀]
    field_simp [hr_pos.ne']
    ring
  rcases le_total z ((a + b) / 2) with hLeft | hRight
  · have hz_a : a < z := lt_of_lt_of_le ha hz.1
    have hzr_b : z + r < b := by linarith only [hLeft, hr_len, ha, hab, hb]
    have hIcc_sub : Icc z (z + r) ⊆ Ioo a b := fun y hy =>
      ⟨lt_of_lt_of_le hz_a hy.1, lt_of_le_of_lt hy.2 hzr_b⟩
    have hContIcc : ContinuousOn v (Icc z (z + r)) :=
      (hDiff1.continuousOn).mono hIcc_sub
    have hHasD : ∀ y ∈ Ioo z (z + r), HasDerivAt v (deriv v y) y := fun y hy =>
      (hDiff1.differentiableAt (isOpen_Ioo.mem_nhds (hIcc_sub ⟨hy.1.le, hy.2.le⟩))).hasDerivAt
    obtain ⟨c, hc, hc_eq⟩ := exists_hasDerivAt_eq_slope v (deriv v) (by linarith only [hr_pos]) hContIcc hHasD
    have hc_in : c ∈ Ioo a b := hIcc_sub ⟨hc.1.le, hc.2.le⟩
    have hc_bd : |deriv v c| ≤ 2 * ε₀ / r := by
      rw [hc_eq, abs_div, show z + r - z = r by ring, abs_of_pos hr_pos]
      refine div_le_div_of_nonneg_right ?_ hr_pos.le
      have h1 := hv_sup (z + r) ⟨by linarith only [hz_a, hr_pos], hzr_b⟩
      have h2 := hv_sup z ⟨hz_a, by linarith only [hzr_b, hr_pos]⟩
      exact (abs_sub _ _).trans (by linarith only [h1, h2])
    have hz_in : z ∈ Ioo a b := ⟨hz_a, by linarith only [hzr_b, hr_pos]⟩
    have hStep := hMVT_d z hz_in c hc_in
    have hDist : |z - c| ≤ r := by
      rw [abs_sub_comm, abs_of_pos (sub_pos.mpr hc.1)]
      linarith only [hc.2]
    have hTri : |deriv v z| ≤ |deriv v z - deriv v c| + |deriv v c| := by
      simpa only [sub_add_cancel] using abs_add_le (deriv v z - deriv v c) (deriv v c)
    linarith only [hTri, hStep, mul_le_mul_of_nonneg_left hDist hB, hc_bd, hEr, hBr, hη]
  · have hz_b : z < b := lt_of_le_of_lt hz.2 hb
    have hzr_a : a < z - r := by linarith only [hRight, hr_len, ha, hab, hb]
    have hIcc_sub : Icc (z - r) z ⊆ Ioo a b := fun y hy =>
      ⟨lt_of_lt_of_le hzr_a hy.1, lt_of_le_of_lt hy.2 hz_b⟩
    have hContIcc : ContinuousOn v (Icc (z - r) z) :=
      (hDiff1.continuousOn).mono hIcc_sub
    have hHasD : ∀ y ∈ Ioo (z - r) z, HasDerivAt v (deriv v y) y := fun y hy =>
      (hDiff1.differentiableAt (isOpen_Ioo.mem_nhds (hIcc_sub ⟨hy.1.le, hy.2.le⟩))).hasDerivAt
    obtain ⟨c, hc, hc_eq⟩ := exists_hasDerivAt_eq_slope v (deriv v) (by linarith only [hr_pos]) hContIcc hHasD
    have hc_in : c ∈ Ioo a b := hIcc_sub ⟨hc.1.le, hc.2.le⟩
    have hc_bd : |deriv v c| ≤ 2 * ε₀ / r := by
      rw [hc_eq, abs_div, show z - (z - r) = r by ring, abs_of_pos hr_pos]
      refine div_le_div_of_nonneg_right ?_ hr_pos.le
      have h1 := hv_sup z ⟨by linarith only [hzr_a, hr_pos], hz_b⟩
      have h2 := hv_sup (z - r) ⟨hzr_a, by linarith only [hz_b, hr_pos]⟩
      exact (abs_sub _ _).trans (by linarith only [h1, h2])
    have hz_in : z ∈ Ioo a b := ⟨by linarith only [hzr_a, hr_pos], hz_b⟩
    have hStep := hMVT_d z hz_in c hc_in
    have hDist : |z - c| ≤ r := by
      rw [abs_of_pos (sub_pos.mpr hc.2)]
      linarith only [hc.1]
    have hTri : |deriv v z| ≤ |deriv v z - deriv v c| + |deriv v c| := by
      simpa only [sub_add_cancel] using abs_add_le (deriv v z - deriv v c) (deriv v c)
    linarith only [hTri, hStep, mul_le_mul_of_nonneg_left hDist hB, hc_bd, hEr, hBr, hη]

/-- Iterated 1D time-continuity for `iteratedDeriv j (φ s)` on interior subintervals from
pointwise `C^0` time-continuity and uniform `C^{m + 1}` spatial bounds on `Icc a_in b_in`. -/
private lemma interval_iteratedDeriv_uniform_continuousOn {s_lo s_hi a_in b_in M_hi : ℝ}
    {m : ℕ} {φ : ℝ → ℝ → ℝ}
    (_ha_in : a_in < b_in) (hM : 0 ≤ M_hi)
    (hCont : ∀ z ∈ Icc a_in b_in, ContinuousOn (fun s => φ s z) (Icc s_lo s_hi))
    (hCd : ∀ s ∈ Icc s_lo s_hi, ContDiffOn ℝ (m + 1 : ℕ) (φ s) (Ioo a_in b_in))
    (hBd : ∀ s ∈ Icc s_lo s_hi, ∀ i ≤ m + 1, ∀ z ∈ Icc a_in b_in,
      |iteratedDeriv i (φ s) z| ≤ M_hi) :
    ∀ j ≤ m, ∀ {a_sub b_sub : ℝ}, a_in < a_sub → a_sub ≤ b_sub → b_sub < b_in →
      ∀ s ∈ Icc s_lo s_hi, ∀ ε > 0, ∃ δ > 0, ∀ r ∈ Icc s_lo s_hi, |r - s| < δ →
        ∀ z ∈ Icc a_sub b_sub, |iteratedDeriv j (φ r) z - iteratedDeriv j (φ s) z| < ε := by
  intro j
  induction j with
  | zero =>
    intro _ a_sub b_sub ha_s hab_s hb_s s hs ε hε
    have hSub : Icc a_sub b_sub ⊆ Ioo a_in b_in := fun y hy =>
      ⟨lt_of_lt_of_le ha_s hy.1, lt_of_le_of_lt hy.2 hb_s⟩
    have hSubIcc : Icc a_sub b_sub ⊆ Icc a_in b_in := fun y hy => ⟨(hSub hy).1.le, (hSub hy).2.le⟩
    refine uniform_continuousOn_of_pointwise_and_lipschitz hab_s hM
      (fun z hz => hCont z (hSubIcc hz)) (fun t ht z hz w hw => ?_) s hs ε hε
    have hDiff : ∀ y ∈ Icc a_sub b_sub, DifferentiableAt ℝ (φ t) y :=
      fun y hy =>
        ((hCd t ht).differentiableOn (by simp : ((m + 1 : ℕ) : WithTop ℕ∞) ≠ 0)).differentiableAt
          (isOpen_Ioo.mem_nhds (hSub hy))
    have hSlope : ∀ y ∈ Icc a_sub b_sub, ‖deriv (φ t) y‖ ≤ M_hi := fun y hy => by
      rw [Real.norm_eq_abs, ← iteratedDeriv_one]
      exact hBd t ht 1 (by omega) y (hSubIcc hy)
    simpa only [Real.norm_eq_abs] using
      Convex.norm_image_sub_le_of_norm_deriv_le (s := Icc a_sub b_sub) (f := φ t)
        hDiff hSlope (convex_Icc a_sub b_sub) hw hz
  | succ j ih =>
    intro hj_le a_sub b_sub ha_s hab_s hb_s s hs ε hε
    let a' : ℝ := (a_in + a_sub) / 2
    let b' : ℝ := (b_sub + b_in) / 2
    have ha_in_a' : a_in < a' := by dsimp only [a']; linarith only [ha_s]
    have ha'_sub : a' < a_sub := by dsimp only [a']; linarith only [ha_s]
    have hb_sub_b' : b_sub < b' := by dsimp only [b']; linarith only [hb_s]
    have hb'_in : b' < b_in := by dsimp only [b']; linarith only [hb_s]
    have hSubOpen : Ioo a' b' ⊆ Ioo a_in b_in := fun y hy =>
      ⟨lt_trans ha_in_a' hy.1, lt_trans hy.2 hb'_in⟩
    have hSubCl : Ioo a' b' ⊆ Icc a_in b_in := fun y hy =>
      ⟨(hSubOpen hy).1.le, (hSubOpen hy).2.le⟩
    obtain ⟨ε₀, hε₀, hStep⟩ := interval_deriv_small_of_sup_and_succ_bound
      ha'_sub hab_s hb_sub_b' (by positivity : 0 ≤ 2 * M_hi) hε
    obtain ⟨δ, hδ, hIH⟩ := ih (by omega) ha_in_a' (by linarith only [ha'_sub, hab_s, hb_sub_b'])
      hb'_in s hs ε₀ hε₀
    refine ⟨δ, hδ, fun r hr hrs z hz => ?_⟩
    let v : ℝ → ℝ := fun y => iteratedDeriv j (φ r) y - iteratedDeriv j (φ s) y
    have hDiff_j : ∀ t ∈ Icc s_lo s_hi, ContDiffOn ℝ 2 (iteratedDeriv j (φ t)) (Ioo a' b') := by
      intro t ht
      have hCd_sub : ContDiffOn ℝ ((j + 2 : ℕ) : WithTop ℕ∞) (φ t) (Ioo a' b') :=
        ((hCd t ht).mono hSubOpen).of_le (by exact_mod_cast (by omega : j + 2 ≤ m + 1))
      have hStepCd : ∀ (l : ℕ) (g : ℝ → ℝ),
          ContDiffOn ℝ ((l + 2 : ℕ) : WithTop ℕ∞) g (Ioo a' b') →
          ContDiffOn ℝ 2 (iteratedDeriv l g) (Ioo a' b') := by
        intro l
        induction l with
        | zero =>
          intro g hg
          simpa only [iteratedDeriv_zero] using hg.of_le (by norm_num)
        | succ l ihl =>
          intro g hg
          have hDg : ContDiffOn ℝ ((l + 2 : ℕ) : WithTop ℕ∞) (deriv g) (Ioo a' b') := by
            have hF := (hg.fderivWithin isOpen_Ioo.uniqueDiffOn
              (show ((l + 2 : ℕ) : WithTop ℕ∞) + 1 ≤ ↑(l + 1 + 2) by
                exact_mod_cast (by omega : l + 2 + 1 ≤ l + 1 + 2))).congr
              fun w hw => (fderivWithin_of_isOpen isOpen_Ioo hw).symm
            exact (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).contDiff.comp_contDiffOn hF
          have hEq : iteratedDeriv (l + 1) g = iteratedDeriv l (deriv g) := by
            ext w; rw [iteratedDeriv_succ']
          rw [hEq]
          exact ihl (deriv g) hDg
      exact hStepCd j (φ t) hCd_sub
    have hv_cd : ContDiffOn ℝ 2 v (Ioo a' b') := (hDiff_j r hr).sub (hDiff_j s hs)
    have hv_sup : ∀ y ∈ Ioo a' b', |v y| ≤ ε₀ := fun y hy =>
      (hIH r hr hrs y ⟨hy.1.le, hy.2.le⟩).le
    have hv_d2 : ∀ y ∈ Ioo a' b', |iteratedDeriv 2 v y| ≤ 2 * M_hi := fun y hy => by
      have hAt_r : ContDiffAt ℝ 2 (iteratedDeriv j (φ r)) y :=
        ((hDiff_j r hr).contDiffAt (isOpen_Ioo.mem_nhds hy))
      have hAt_s : ContDiffAt ℝ 2 (iteratedDeriv j (φ s)) y :=
        ((hDiff_j s hs).contDiffAt (isOpen_Ioo.mem_nhds hy))
      have hSub : iteratedDeriv 2 v y =
          iteratedDeriv 2 (iteratedDeriv j (φ r)) y -
            iteratedDeriv 2 (iteratedDeriv j (φ s)) y :=
        iteratedDeriv_sub hAt_r hAt_s
      have hIt2 : ∀ g : ℝ → ℝ, iteratedDeriv 2 (iteratedDeriv j g) y = iteratedDeriv (j + 2) g y := fun g => by
        rw [iteratedDeriv_succ, iteratedDeriv_one, ← iteratedDeriv_succ (n := j), ← iteratedDeriv_succ (n := j + 1)]
      rw [hSub, hIt2, hIt2]
      have hr_bd := hBd r hr (j + 2) (by omega) y (hSubCl hy)
      have hs_bd := hBd s hs (j + 2) (by omega) y (hSubCl hy)
      exact (abs_sub _ _).trans (by linarith only [hr_bd, hs_bd])
    have hD1 := hStep hv_cd hv_sup hv_d2 z hz
    have hz_in : z ∈ Ioo a' b' := ⟨lt_of_lt_of_le ha'_sub hz.1, lt_of_le_of_lt hz.2 hb_sub_b'⟩
    have hDiff1_r : DifferentiableAt ℝ (iteratedDeriv j (φ r)) z :=
      ((hDiff_j r hr).differentiableOn (by norm_num)).differentiableAt (isOpen_Ioo.mem_nhds hz_in)
    have hDiff1_s : DifferentiableAt ℝ (iteratedDeriv j (φ s)) z :=
      ((hDiff_j s hs).differentiableOn (by norm_num)).differentiableAt (isOpen_Ioo.mem_nhds hz_in)
    have hDv : deriv v z = iteratedDeriv (j + 1) (φ r) z - iteratedDeriv (j + 1) (φ s) z := by
      dsimp only [v]
      rw [deriv_fun_sub hDiff1_r hDiff1_s, ← iteratedDeriv_succ, ← iteratedDeriv_succ]
    rwa [hDv] at hD1

/-- Continuity on `Icc s_lo s_hi` into `LittleHolder L m (1 / 2)` for localized derivatives/forcing
from pointwise `C^0` continuity and uniform `C^{m + 1}` spatial bounds on `Icc a_in b_in`. -/
private lemma cutoff_littleHolder_continuousOn {L : ℝ} [Fact (0 < L)]
    {s_lo s_hi a_in a_supp b_supp b_in M_hi : ℝ} {m : ℕ}
    (ha : a_in < a_supp) (hab : a_supp < b_supp) (hb : b_supp < b_in) (hLen : b_in - a_in < L)
    (hM : 0 ≤ M_hi)
    {χ : ℝ → ℝ} (hχ_cd : ContDiff ℝ (↑(⊤ : ℕ∞)) χ) (hχ_per : Function.Periodic χ L)
    (hχ_zero : ∀ z ∈ Icc a_in (a_in + L), z ∉ Ioo a_supp b_supp → χ z = 0)
    {φ : ℝ → ℝ → ℝ}
    (hCont : ∀ z ∈ Icc a_in b_in, ContinuousOn (fun s => φ s z) (Icc s_lo s_hi))
    (hCd : ∀ s ∈ Icc s_lo s_hi, ContDiffOn ℝ (m + 1 : ℕ) (φ s) (Ioo a_in b_in))
    (hBd : ∀ s ∈ Icc s_lo s_hi, ∀ i ≤ m + 1, ∀ z ∈ Icc a_in b_in,
      |iteratedDeriv i (φ s) z| ≤ M_hi)
    {u : ℝ → LittleHolder L m (1 / 2)}
    (hu : ∀ s ∈ Icc s_lo s_hi, liftCircle L (u s).val = cutoffPeriodicFun a_in L Fact.out χ (φ s)) :
    ContinuousOn u (Icc s_lo s_hi) := by
  have hL : 0 < L := Fact.out
  have hχ_per_deriv : ∀ i : ℕ, Function.Periodic (iteratedDeriv i χ) L := fun i z => by
    have hEq : (fun w => χ (w + L)) = χ := funext hχ_per
    change iteratedDeriv i χ (z + L) = iteratedDeriv i χ z
    rw [← congrFun (iteratedDeriv_comp_add_const i χ L) z, hEq]
  have hχ_bd_each : ∀ i : Fin (m + 2), ∃ Bi ≥ 0, ∀ z : ℝ, |iteratedDeriv i.1 χ z| ≤ Bi := fun i => by
    have hC : Continuous (iteratedDeriv i.1 χ) := hχ_cd.continuous_iteratedDeriv i.1 (by simp)
    obtain ⟨Bi, hBi⟩ := isCompact_Icc.exists_bound_of_continuousOn (hC.continuousOn (s := Icc 0 L))
    refine ⟨max Bi 0, le_max_right _ _, fun z => ?_⟩
    let r : ℝ := toIcoMod hL 0 z
    have hr : r ∈ Icc 0 L := Ico_subset_Icc_self (toIcoMod_mem_Ico' hL z)
    have hz_eq : r + toIcoDiv hL 0 z • L = z := toIcoMod_add_toIcoDiv_zsmul hL 0 z
    rw [← hz_eq, (hχ_per_deriv i.1).zsmul]
    have h1 := hBi r hr
    rw [Real.norm_eq_abs] at h1
    exact h1.trans (le_max_left _ _)
  choose Bi hBi0 hBi_le using hχ_bd_each
  let B_χ : ℝ := (Finset.univ.image Bi).max' (Finset.univ_nonempty.image _)
  have hBχ0 : 0 ≤ B_χ := (hBi0 0).trans (Finset.le_max' _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ 0)))
  have hBχ_le : ∀ i ≤ m + 1, ∀ z : ℝ, |iteratedDeriv i χ z| ≤ B_χ := fun i hi z => by
    let iF : Fin (m + 2) := ⟨i, by omega⟩
    exact (hBi_le iF z).trans (Finset.le_max' _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ iF)))
  let C_leib : ℝ := ∑ i ∈ Finset.range (m + 2), (((m + 1).choose i : ℝ) * B_χ + 1)
  have hCleib0 : 0 ≤ C_leib := Finset.sum_nonneg fun _ _ => by positivity
  let B_g : ℝ := C_leib * (2 * M_hi) + 1
  have hBg0 : 0 ≤ B_g := by positivity
  have hSuccCd : ∀ s ∈ Icc s_lo s_hi, ContDiff ℝ (m + 1 : ℕ) (liftCircle L (u s).val) := fun s hs => by
    rw [hu s hs]
    exact cutoffPeriodicFun_contDiff hL ha hab hb hLen hχ_cd hχ_per hχ_zero (hCd s hs)
  have hLeib_sub : ∀ (r s : ℝ) (hr : r ∈ Icc s_lo s_hi) (hs : s ∈ Icc s_lo s_hi)
      (j : ℕ) (hj : j ≤ m + 1) (z : ℝ) (E : ℝ) (hE : 0 ≤ E)
      (hφ_sub : ∀ l ≤ j, ∀ y ∈ Icc a_supp b_supp, |iteratedDeriv l (φ r) y - iteratedDeriv l (φ s) y| ≤ E),
      |circleJet L j (u r).val z - circleJet L j (u s).val z| ≤
        (∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * B_χ) * E := by
    intro r s hr hs j hj z E hE hφ_sub
    let y : ℝ := a_in + toIcoMod hL 0 (z - a_in)
    have hy_ico : y ∈ Ico a_in (a_in + L) :=
      ⟨by linarith only [(toIcoMod_mem_Ico' hL (z - a_in)).1],
       by linarith only [(toIcoMod_mem_Ico' hL (z - a_in)).2]⟩
    have hz_eq : y + toIcoDiv hL 0 (z - a_in) • L = z := by
      have h := toIcoMod_add_toIcoDiv_zsmul hL 0 (z - a_in)
      dsimp only [y]; linarith only [h]
    have hPerU : ∀ t ∈ Icc s_lo s_hi,
        circleJet L j (u t).val z = circleJet L j (u t).val y := fun t _ => by
      rw [← hz_eq, (circleJet_periodic L j (u t).val).zsmul]
    rw [hPerU r hr, hPerU s hs]
    by_cases hyIn : y ∈ Icc a_supp b_supp
    · have hyOpen : y ∈ Ioo a_in b_in := ⟨lt_of_lt_of_le ha hyIn.1, lt_of_le_of_lt hyIn.2 hb⟩
      have hEq_t : ∀ t ∈ Icc s_lo s_hi, liftCircle L (u t).val =ᶠ[𝓝 y] fun x => χ x * φ t x := by
        intro t ht
        rw [hu t ht]
        filter_upwards [isOpen_Ioo.mem_nhds hyOpen] with x hx
        exact cutoffPeriodicFun_eq_on_Ioo hL (by linarith only [hLen]) χ (φ t) hx
      have hIter_t : ∀ t ∈ Icc s_lo s_hi,
          circleJet L j (u t).val y =
            ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * iteratedDeriv i χ y * iteratedDeriv (j - i) (φ t) y := by
        intro t ht
        change iteratedDeriv j (liftCircle L (u t).val) y = _
        rw [(hEq_t t ht).iteratedDeriv_eq j]
        have hχ_at : ContDiffAt ℝ j χ y := (hχ_cd.of_le (by simp)).contDiffAt
        have hφ_at : ContDiffAt ℝ j (φ t) y :=
          (((hCd t ht).contDiffAt (isOpen_Ioo.mem_nhds hyOpen)).of_le (by exact_mod_cast hj))
        exact iteratedDeriv_fun_mul hχ_at hφ_at
      rw [hIter_t r hr, hIter_t s hs, ← Finset.sum_sub_distrib]
      calc
        |∑ i ∈ Finset.range (j + 1),
            ((j.choose i : ℝ) * iteratedDeriv i χ y * iteratedDeriv (j - i) (φ r) y -
              (j.choose i : ℝ) * iteratedDeriv i χ y * iteratedDeriv (j - i) (φ s) y)|
            ≤ ∑ i ∈ Finset.range (j + 1),
                |(j.choose i : ℝ) * iteratedDeriv i χ y *
                  (iteratedDeriv (j - i) (φ r) y - iteratedDeriv (j - i) (φ s) y)| := by
              refine (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun i _ => ?_)
              ring_nf
        _ ≤ ∑ i ∈ Finset.range (j + 1), ((j.choose i : ℝ) * B_χ) * E := by
              refine Finset.sum_le_sum fun i hi => ?_
              have hi_le : i ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
              rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
              exact mul_le_mul (mul_le_mul_of_nonneg_left (hBχ_le i (by omega) y) (Nat.cast_nonneg _))
                (hφ_sub (j - i) (Nat.sub_le j i) y hyIn) (abs_nonneg _)
                (mul_nonneg (Nat.cast_nonneg _) hBχ0)
        _ = (∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * B_χ) * E := by rw [← Finset.sum_mul]
    · have hZero_t : ∀ t ∈ Icc s_lo s_hi, circleJet L j (u t).val y = 0 := fun t ht => by
        have hbL : b_supp < a_in + L := by linarith only [hb, hLen]
        have hEv : liftCircle L (u t).val =ᶠ[𝓝 y] fun _ => (0 : ℝ) := by
          rw [hu t ht]
          rw [Set.mem_Icc, not_and_or, not_le, not_le] at hyIn
          rcases hyIn with hyA | hyB
          · have hy_win : y ∈ Ioo (b_supp + (-1 : ℤ) • L) (a_supp + (0 : ℤ) • L) := by
              rw [neg_one_zsmul, zero_zsmul, add_zero]
              exact ⟨by linarith only [hy_ico.1, hbL], hyA⟩
            filter_upwards [isOpen_Ioo.mem_nhds hy_win] with x hx
            rw [neg_one_zsmul, zero_zsmul, add_zero] at hx
            rcases lt_or_ge x a_in with hxLt | hxGe
            · have hx_sub : x + L ∈ Icc a_in (a_in + L) :=
                ⟨by linarith only [hx.1, ha, hab], by linarith only [hxLt]⟩
              have hx_out : x + L ∉ Ioo a_supp b_supp := fun h => by linarith only [h.2, hx.1]
              have hP : cutoffPeriodicFun a_in L hL χ (φ t) x =
                  cutoffPeriodicFun a_in L hL χ (φ t) (x + L) :=
                (cutoffPeriodicFun_periodic a_in L hL hχ_per (φ t) x).symm
              rw [hP]
              exact cutoffPeriodicFun_zero_outside hL hLen hχ_per hχ_zero (φ t) hx_sub hx_out
            · exact cutoffPeriodicFun_zero_outside hL hLen hχ_per hχ_zero (φ t)
                ⟨hxGe, by linarith only [hx.2, ha, hab, hbL]⟩ (fun h => by linarith only [h.1, hx.2])
          · have hy_win : y ∈ Ioo b_supp (a_supp + L) := ⟨hyB, by linarith only [hy_ico.2, ha]⟩
            filter_upwards [isOpen_Ioo.mem_nhds hy_win] with x hx
            rcases lt_or_ge x (a_in + L) with hxLt | hxGe
            · exact cutoffPeriodicFun_zero_outside hL hLen hχ_per hχ_zero (φ t)
                ⟨by linarith only [hx.1, ha, hab], hxLt.le⟩ (fun h => by linarith only [h.2, hx.1])
            · have hx_sub : x - L ∈ Icc a_in (a_in + L) :=
                ⟨by linarith only [hxGe], by linarith only [hx.2, ha, hab, hbL]⟩
              have hx_out : x - L ∉ Ioo a_supp b_supp := fun h => by linarith only [h.1, hx.2]
              have hP : cutoffPeriodicFun a_in L hL χ (φ t) x =
                  cutoffPeriodicFun a_in L hL χ (φ t) (x - L) := by
                simpa only [sub_add_cancel] using cutoffPeriodicFun_periodic a_in L hL hχ_per (φ t) (x - L)
              rw [hP]
              exact cutoffPeriodicFun_zero_outside hL hLen hχ_per hχ_zero (φ t) hx_sub hx_out
        change iteratedDeriv j (liftCircle L (u t).val) y = 0
        rw [hEv.iteratedDeriv_eq j, iteratedDeriv_const]
        split_ifs <;> rfl
      rw [hZero_t r hr, hZero_t s hs, sub_self, abs_zero]
      exact mul_nonneg (Finset.sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _) hBχ0) hE
  rw [Metric.continuousOn_iff]
  intro s hs ε hε
  let ρ : ℝ := min 1 ((ε / (4 * (B_g + 1))) ^ 2)
  have hρ_pos : 0 < ρ := lt_min zero_lt_one (sq_pos_of_pos (div_pos hε (by positivity)))
  have hρ_le1 : ρ ≤ 1 := min_le_left _ _
  let C_mult : ℝ := (m : ℝ) + 1 + 2 / ρ ^ (1 / 2 : ℝ)
  have hCmult_nn : 0 ≤ C_mult := by positivity
  let η_jet : ℝ := (ε / 2) / (C_mult + 1)
  have hηjet_pos : 0 < η_jet := div_pos (half_pos hε) (by positivity)
  let C_comb : ℝ :=
    (∑ j : Fin (m + 1), ∑ i ∈ Finset.range (j.1 + 1), (j.1.choose i : ℝ) * B_χ) + 1
  have hCcomb_ge1 : 1 ≤ C_comb := by
    have hSum0 : 0 ≤ ∑ j : Fin (m + 1), ∑ i ∈ Finset.range (j.1 + 1), (j.1.choose i : ℝ) * B_χ :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _) hBχ0
    linarith only [hSum0]
  let η_φ : ℝ := η_jet / C_comb
  have hηφ_pos : 0 < η_φ := div_pos hηjet_pos (by positivity)
  have hMod_l : ∀ l : Fin (m + 1), ∃ δl > 0, ∀ r ∈ Icc s_lo s_hi, |r - s| < δl →
      ∀ y ∈ Icc a_supp b_supp, |iteratedDeriv l.1 (φ r) y - iteratedDeriv l.1 (φ s) y| < η_φ :=
    fun l => interval_iteratedDeriv_uniform_continuousOn (_ha_in := lt_trans ha (lt_trans hab hb))
      hM hCont hCd hBd l.1 (Nat.lt_succ_iff.mp l.2) ha hab.le hb s hs η_φ hηφ_pos
  choose δl hδl_pos hδl_le using hMod_l
  let δ : ℝ := (Finset.univ.image δl).min' (Finset.univ_nonempty.image _)
  have hδ_pos : 0 < δ := by
    have hMem : δ ∈ Finset.univ.image δl := Finset.min'_mem _ _
    obtain ⟨l₀, _, hl₀⟩ := Finset.mem_image.mp hMem
    rw [← hl₀]
    exact hδl_pos l₀
  refine ⟨δ, hδ_pos, fun r hr hrs => ?_⟩
  rw [Real.dist_eq] at hrs
  have hφ_sub : ∀ l ≤ m, ∀ y ∈ Icc a_supp b_supp,
      |iteratedDeriv l (φ r) y - iteratedDeriv l (φ s) y| ≤ η_φ := fun l hl y hy => by
    let lF : Fin (m + 1) := ⟨l, by omega⟩
    have hLe : δ ≤ δl lF := Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ lF))
    exact (hδl_le lF r hr (hrs.trans_le hLe) y hy).le
  have hJet_u : ∀ j ≤ m, ∀ z : ℝ,
      |circleJet L j (u r).val z - circleJet L j (u s).val z| ≤ η_jet := fun j hj z => by
    have h1 := hLeib_sub r s hr hs j (by omega) z η_φ hηφ_pos.le (fun l hl => hφ_sub l (by omega))
    have hSumLe : (∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * B_χ) ≤ C_comb := by
      let jF : Fin (m + 1) := ⟨j, by omega⟩
      have hSingle : (∑ i ∈ Finset.range (jF.1 + 1), (jF.1.choose i : ℝ) * B_χ) ≤
          ∑ k : Fin (m + 1), ∑ i ∈ Finset.range (k.1 + 1), (k.1.choose i : ℝ) * B_χ :=
        Finset.single_le_sum (f := fun k : Fin (m + 1) =>
          ∑ i ∈ Finset.range (k.1 + 1), (k.1.choose i : ℝ) * B_χ)
          (fun _ _ => Finset.sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _) hBχ0) (Finset.mem_univ jF)
      dsimp only [C_comb]
      linarith only [hSingle]
    calc
      |circleJet L j (u r).val z - circleJet L j (u s).val z|
          ≤ (∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * B_χ) * η_φ := h1
      _ ≤ C_comb * η_φ := mul_le_mul_of_nonneg_right hSumLe hηφ_pos.le
      _ = η_jet := by dsimp only [η_φ]; field_simp [(by positivity : C_comb ≠ 0)]
  have hNext_u : ∀ z : ℝ,
      |circleJet L (m + 1) (u r).val z - circleJet L (m + 1) (u s).val z| ≤ B_g := fun z => by
    have hφ_2M : ∀ l ≤ m + 1, ∀ y ∈ Icc a_supp b_supp,
        |iteratedDeriv l (φ r) y - iteratedDeriv l (φ s) y| ≤ 2 * M_hi := fun l hl y hy => by
      have hyIn : y ∈ Icc a_in b_in := ⟨(lt_of_lt_of_le ha hy.1).le, (lt_of_le_of_lt hy.2 hb).le⟩
      exact (abs_sub _ _).trans (by linarith only [hBd r hr l hl y hyIn, hBd s hs l hl y hyIn])
    have h1 := hLeib_sub r s hr hs (m + 1) le_rfl z (2 * M_hi) (by positivity) hφ_2M
    have hSumLe : (∑ i ∈ Finset.range (m + 2), ((m + 1).choose i : ℝ) * B_χ) ≤ C_leib := by
      dsimp only [C_leib]
      refine Finset.sum_le_sum fun i _ => by linarith only
    have h2 : (∑ i ∈ Finset.range (m + 2), ((m + 1).choose i : ℝ) * B_χ) * (2 * M_hi) ≤ C_leib * (2 * M_hi) :=
      mul_le_mul_of_nonneg_right hSumLe (by positivity)
    dsimp only [B_g]
    linarith only [h1, h2]
  have hInterp := S08.HolderJetInterpolation.dist_le_of_jet_interpolation
    (f := u r) (g := u s) (α := 1 / 2) (by norm_num) (by norm_num)
    hηjet_pos.le hBg0 hρ_pos (hSuccCd r hr) (hSuccCd s hs) hJet_u hNext_u
  have hPart1 : ((m : ℝ) + 1) * η_jet + 2 * η_jet / ρ ^ (1 / 2 : ℝ) < ε / 2 := by
    have hEq : ((m : ℝ) + 1) * η_jet + 2 * η_jet / ρ ^ (1 / 2 : ℝ) = C_mult * η_jet := by
      dsimp only [C_mult]; ring
    rw [hEq]
    dsimp only [η_jet]
    rw [mul_div_assoc', div_lt_div_iff₀ (by positivity) (by norm_num)]
    nlinarith only [hε, hCmult_nn]
  have hPart2 : B_g * ρ ^ (1 - (1 / 2 : ℝ)) < ε / 2 := by
    have hExp : (1 - (1 / 2 : ℝ)) = 1 / 2 := by norm_num
    rw [hExp, ← Real.sqrt_eq_rpow]
    have hSqLt : Real.sqrt ρ ≤ ε / (4 * (B_g + 1)) := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ ε / (4 * (B_g + 1)))]
      exact Real.sqrt_le_sqrt (min_le_right _ _)
    have hB_lt : B_g * (ε / (4 * (B_g + 1))) < ε / 4 := by
      rw [mul_div_assoc', div_lt_div_iff₀ (by positivity) (by norm_num)]
      nlinarith only [hε, hBg0]
    have h1 := mul_le_mul_of_nonneg_left hSqLt hBg0
    linarith only [h1, hB_lt, hε]
  linarith only [hInterp, hPart1, hPart2]

/-- Explicit `LittleHolder L m (1 / 2)` norm bound for a periodic cutoff `χ * φ` from local
`C^{m, 1/2}` bounds of `φ` on `Icc a_supp b_supp`. -/
private lemma cutoff_littleHolder_norm_le {L : ℝ} [Fact (0 < L)]
    {a_in a_supp b_supp b_in B_χ M_φ H_φ : ℝ} {m : ℕ}
    (ha : a_in < a_supp) (hab : a_supp < b_supp) (hb : b_supp < b_in) (hLen : b_in - a_in < L / 2)
    (hBχ : 0 ≤ B_χ) (hM : 0 ≤ M_φ) (hH : 0 ≤ H_φ)
    {χ : ℝ → ℝ} (hχ_cd : ContDiff ℝ (↑(⊤ : ℕ∞)) χ) (hχ_per : Function.Periodic χ L)
    (hχ_zero : ∀ z ∈ Icc a_in (a_in + L), z ∉ Ioo a_supp b_supp → χ z = 0)
    (hχ_bd : ∀ i ≤ m + 1, ∀ z : ℝ, |iteratedDeriv i χ z| ≤ B_χ)
    {φ : ℝ → ℝ} (hφ_cd : ContDiffOn ℝ m φ (Ioo a_in b_in))
    (hφ_bd : ∀ i ≤ m, ∀ z ∈ Icc a_supp b_supp, |iteratedDeriv i φ z| ≤ M_φ)
    (hφ_hol : ∀ z ∈ Icc a_supp b_supp, ∀ w ∈ Icc a_supp b_supp,
      |iteratedDeriv m φ z - iteratedDeriv m φ w| ≤ H_φ * dist z w ^ (1 / 2 : ℝ))
    {u : LittleHolder L m (1 / 2)}
    (hu : liftCircle L u.val = cutoffPeriodicFun a_in L Fact.out χ φ) :
    ‖u‖ ≤ ((m : ℝ) + 1) * ((∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ)) * B_χ * M_φ) +
      (∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ)) *
        (2 * B_χ * M_φ + B_χ * (2 * M_φ + H_φ)) := by
  have hL : 0 < L := Fact.out
  have hLenL : b_in - a_in < L := by linarith only [hLen, hL]
  let C_sum : ℝ := ∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ)
  have hCsum0 : 0 ≤ C_sum := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  let B_jet : ℝ := C_sum * B_χ * M_φ
  have hBjet0 : 0 ≤ B_jet := mul_nonneg (mul_nonneg hCsum0 hBχ) hM
  let B_top : ℝ := C_sum * (2 * B_χ * M_φ + B_χ * (2 * M_φ + H_φ))
  have hBtop0 : 0 ≤ B_top := by positivity
  have hZeroPt : ∀ (j : ℕ) (y : ℝ), y ∈ Ico a_in (a_in + L) → y ∉ Icc a_supp b_supp →
      circleJet L j u.val y = 0 ∧ (j ≤ m → iteratedDeriv j χ y = 0) := by
    intro j y hy_ico hyOut
    have hbL : b_supp < a_in + L := by linarith only [hb, hLenL]
    have hWin : ∃ a_w b_w : ℝ, y ∈ Ioo a_w b_w ∧
        ∀ x ∈ Ioo a_w b_w, liftCircle L u.val x = 0 ∧ χ x = 0 := by
      rw [Set.mem_Icc, not_and_or, not_le, not_le] at hyOut
      rcases hyOut with hyA | hyB
      · refine ⟨b_supp + (-1 : ℤ) • L, a_supp, ?_, fun x hx => ?_⟩
        · rw [neg_one_zsmul]; exact ⟨by linarith only [hy_ico.1, hbL], hyA⟩
        · rw [neg_one_zsmul] at hx
          rcases lt_or_ge x a_in with hxLt | hxGe
          · have hx_sub : x + L ∈ Icc a_in (a_in + L) :=
              ⟨by linarith only [hx.1, ha, hab], by linarith only [hxLt]⟩
            have hx_out : x + L ∉ Ioo a_supp b_supp := fun h => by linarith only [h.2, hx.1]
            have hChi : χ x = 0 := by rw [← hχ_per x]; exact hχ_zero (x + L) hx_sub hx_out
            have hU : liftCircle L u.val x = 0 := by
              rw [hu, ← cutoffPeriodicFun_periodic a_in L hL hχ_per φ x]
              exact cutoffPeriodicFun_zero_outside hL hLenL hχ_per hχ_zero φ hx_sub hx_out
            exact ⟨hU, hChi⟩
          · have hx_sub : x ∈ Icc a_in (a_in + L) := ⟨hxGe, by linarith only [hx.2, ha, hab, hbL]⟩
            have hx_out : x ∉ Ioo a_supp b_supp := fun h => by linarith only [h.1, hx.2]
            have hChi : χ x = 0 := hχ_zero x hx_sub hx_out
            have hU : liftCircle L u.val x = 0 := by
              rw [hu]; exact cutoffPeriodicFun_zero_outside hL hLenL hχ_per hχ_zero φ hx_sub hx_out
            exact ⟨hU, hChi⟩
      · refine ⟨b_supp, a_supp + L, ⟨hyB, by linarith only [hy_ico.2, ha]⟩, fun x hx => ?_⟩
        rcases lt_or_ge x (a_in + L) with hxLt | hxGe
        · have hx_sub : x ∈ Icc a_in (a_in + L) := ⟨by linarith only [hx.1, ha, hab], hxLt.le⟩
          have hx_out : x ∉ Ioo a_supp b_supp := fun h => by linarith only [h.2, hx.1]
          exact ⟨by rw [hu]; exact cutoffPeriodicFun_zero_outside hL hLenL hχ_per hχ_zero φ hx_sub hx_out,
            hχ_zero x hx_sub hx_out⟩
        · have hx_sub : x - L ∈ Icc a_in (a_in + L) :=
            ⟨by linarith only [hxGe], by linarith only [hx.2, ha, hab, hbL]⟩
          have hx_out : x - L ∉ Ioo a_supp b_supp := fun h => by linarith only [h.1, hx.2]
          have hChi : χ x = 0 := by
            have hP := hχ_per (x - L); rw [sub_add_cancel] at hP; rw [hP]
            exact hχ_zero (x - L) hx_sub hx_out
          have hU : liftCircle L u.val x = 0 := by
            rw [hu]
            have hP := cutoffPeriodicFun_periodic a_in L hL hχ_per φ (x - L)
            rw [sub_add_cancel] at hP; rw [hP]
            exact cutoffPeriodicFun_zero_outside hL hLenL hχ_per hχ_zero φ hx_sub hx_out
          exact ⟨hU, hChi⟩
    obtain ⟨a_w, b_w, hy_w, hZeroW⟩ := hWin
    have hEvU : liftCircle L u.val =ᶠ[𝓝 y] fun _ => (0 : ℝ) := by
      filter_upwards [isOpen_Ioo.mem_nhds hy_w] with x hx; exact (hZeroW x hx).1
    have hEvC : χ =ᶠ[𝓝 y] fun _ => (0 : ℝ) := by
      filter_upwards [isOpen_Ioo.mem_nhds hy_w] with x hx; exact (hZeroW x hx).2
    refine ⟨?_, fun _ => ?_⟩
    · change iteratedDeriv j (liftCircle L u.val) y = 0
      rw [hEvU.iteratedDeriv_eq j, iteratedDeriv_const]; split_ifs <;> rfl
    · rw [hEvC.iteratedDeriv_eq j, iteratedDeriv_const]; split_ifs <;> rfl
  have hJetForm : ∀ (j : ℕ) (hj : j ≤ m) {y : ℝ}, y ∈ Icc a_supp b_supp →
      circleJet L j u.val y =
        ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * iteratedDeriv i χ y * iteratedDeriv (j - i) φ y := by
    intro j hj y hy
    have hyOpen : y ∈ Ioo a_in b_in := ⟨lt_of_lt_of_le ha hy.1, lt_of_le_of_lt hy.2 hb⟩
    have hEv : liftCircle L u.val =ᶠ[𝓝 y] fun x => χ x * φ x := by
      rw [hu]
      filter_upwards [isOpen_Ioo.mem_nhds hyOpen] with x hx
      exact cutoffPeriodicFun_eq_on_Ioo hL (by linarith only [hLenL]) χ φ hx
    change iteratedDeriv j (liftCircle L u.val) y = _
    rw [hEv.iteratedDeriv_eq j]
    exact iteratedDeriv_fun_mul ((hχ_cd.of_le (by simp)).contDiffAt)
      (((hφ_cd.contDiffAt (isOpen_Ioo.mem_nhds hyOpen)).of_le (by exact_mod_cast hj)))
  have hJetBd : ∀ j ≤ m, ∀ x : ℝ, |circleJet L j u.val x| ≤ B_jet := by
    intro j hj x
    let y : ℝ := a_in + toIcoMod hL 0 (x - a_in)
    have hy_ico : y ∈ Ico a_in (a_in + L) :=
      ⟨by linarith only [(toIcoMod_mem_Ico' hL (x - a_in)).1],
       by linarith only [(toIcoMod_mem_Ico' hL (x - a_in)).2]⟩
    have hx_eq : y + toIcoDiv hL 0 (x - a_in) • L = x := by
      have h := toIcoMod_add_toIcoDiv_zsmul hL 0 (x - a_in)
      dsimp only [y]; linarith only [h]
    rw [← hx_eq, (circleJet_periodic L j u.val).zsmul]
    by_cases hyIn : y ∈ Icc a_supp b_supp
    · rw [hJetForm j hj hyIn]
      calc
        |∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * iteratedDeriv i χ y * iteratedDeriv (j - i) φ y|
            ≤ ∑ i ∈ Finset.range (j + 1),
                |(j.choose i : ℝ) * iteratedDeriv i χ y * iteratedDeriv (j - i) φ y| :=
              Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * B_χ * M_φ := by
              refine Finset.sum_le_sum fun i hi => ?_
              have hi_le : i ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
              rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
              exact mul_le_mul (mul_le_mul_of_nonneg_left (hχ_bd i (by omega) y) (Nat.cast_nonneg _))
                (hφ_bd (j - i) (by omega) y hyIn) (abs_nonneg _)
                (mul_nonneg (Nat.cast_nonneg _) hBχ)
        _ = (∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ)) * (B_χ * M_φ) := by
              simp_rw [mul_assoc, ← Finset.sum_mul]
        _ ≤ C_sum * (B_χ * M_φ) := by
              refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg hBχ hM)
              have hMono : ∀ k ≤ m,
                  (∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ)) ≤ C_sum := fun k hk => by
                have hPow : ∀ n : ℕ, (∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ)) = (2 : ℝ) ^ n := fun n => by
                  exact_mod_cast Nat.sum_range_choose n
                rw [hPow k]
                change (2 : ℝ) ^ k ≤ ∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ)
                rw [hPow m]
                exact pow_le_pow_right₀ (by norm_num) hk
              exact hMono j hj
        _ = B_jet := by dsimp only [B_jet]; ring
    · rw [(hZeroPt j y hy_ico hyIn).1, abs_zero]
      exact hBjet0
  have hIncCase : ∀ {x y : ℝ},
      a_in + toIcoMod hL 0 (x - a_in) ∈ Icc a_supp b_supp →
      |circleJet L m u.val x - circleJet L m u.val y| ≤
        B_top * dist (x : AddCircle L) (y : AddCircle L) ^ (1 / 2 : ℝ) := by
    intro x y hxIn
    let x₀ : ℝ := a_in + toIcoMod hL 0 (x - a_in)
    have hx_eq : x₀ + toIcoDiv hL 0 (x - a_in) • L = x := by
      have h := toIcoMod_add_toIcoDiv_zsmul hL 0 (x - a_in)
      dsimp only [x₀]; linarith only [h]
    let n : ℤ := round (L⁻¹ * (x₀ - y))
    let y₀ : ℝ := y + n • L
    have hx₀_per : circleJet L m u.val x = circleJet L m u.val x₀ := by
      rw [← hx_eq, (circleJet_periodic L m u.val).zsmul]
    have hy₀_per : circleJet L m u.val y = circleJet L m u.val y₀ :=
      ((circleJet_periodic L m u.val).zsmul n y).symm
    have hx_mk : (x₀ : AddCircle L) = (x : AddCircle L) := by
      rw [← hx_eq, QuotientAddGroup.eq]
      refine AddSubgroup.mem_zmultiples_iff.mpr ⟨toIcoDiv hL 0 (x - a_in), ?_⟩
      rw [zsmul_eq_mul]; ring
    have hDistEq : dist (x : AddCircle L) (y : AddCircle L) = |x₀ - y₀| := by
      rw [← hx_mk, dist_eq_norm, ← QuotientAddGroup.mk_sub, AddCircle.norm_eq]
      congr 1
      dsimp only [y₀, n]
      rw [zsmul_eq_mul]
      ring
    have hHalf : |x₀ - y₀| ≤ L / 2 := by
      have hRnd : |L⁻¹ * (x₀ - y) - (n : ℝ)| ≤ 1 / 2 := by
        simpa only [n] using abs_sub_round (L⁻¹ * (x₀ - y))
      have hMul : L * |L⁻¹ * (x₀ - y) - (n : ℝ)| ≤ L * (1 / 2) :=
        mul_le_mul_of_nonneg_left hRnd hL.le
      have hEqAbs : L * |L⁻¹ * (x₀ - y) - (n : ℝ)| = |x₀ - y₀| := by
        rw [← abs_of_pos hL, ← abs_mul, abs_of_pos hL]
        congr 1
        dsimp only [y₀]
        rw [zsmul_eq_mul]
        field_simp [hL.ne']
        ring
      linarith only [hMul, hEqAbs]
    have hPow_sub_le : ∀ {z w : ℝ} {f_b : ℝ → ℝ} {B_f : ℝ},
        0 ≤ B_f → ContDiff ℝ 1 f_b → Function.Periodic f_b L →
        (∀ t : ℝ, |f_b t| ≤ B_f) → (∀ t : ℝ, |deriv f_b t| ≤ B_f) →
        |f_b z - f_b w| ≤ 2 * B_f * |z - w| ^ (1 / 2 : ℝ) := by
      intro z w f_b B_f hBf hf1 hPerF hFbd hFd
      rcases le_or_gt (1 : ℝ) |z - w| with hBig | hSmall
      · have hRpow : (1 : ℝ) ≤ |z - w| ^ (1 / 2 : ℝ) := Real.one_le_rpow hBig (by norm_num)
        have hTri : |f_b z - f_b w| ≤ 2 * B_f :=
          (abs_sub _ _).trans (by linarith only [hFbd z, hFbd w])
        nlinarith only [hTri, hRpow, hBf]
      · have hLip : LipschitzWith (Real.toNNReal B_f) f_b := by
          refine lipschitzWith_of_nnnorm_deriv_le (hf1.differentiable (by norm_num)) fun t => ?_
          rw [← NNReal.coe_le_coe, coe_nnnorm, Real.norm_eq_abs, Real.coe_toNNReal B_f hBf]
          exact hFd t
        have hD := hLip.dist_le_mul z w
        rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal B_f hBf] at hD
        have hSqrtLe : Real.sqrt |z - w| ≤ 1 := Real.sqrt_le_one.mpr hSmall.le
        have hDistLe : |z - w| ≤ |z - w| ^ (1 / 2 : ℝ) := by
          rw [← Real.sqrt_eq_rpow]
          calc
            |z - w| = Real.sqrt |z - w| * Real.sqrt |z - w| :=
              (Real.mul_self_sqrt (abs_nonneg _)).symm
            _ ≤ 1 * Real.sqrt |z - w| := mul_le_mul_of_nonneg_right hSqrtLe (Real.sqrt_nonneg _)
            _ = Real.sqrt |z - w| := one_mul _
        have hRpow_nn : 0 ≤ |z - w| ^ (1 / 2 : ℝ) := Real.rpow_nonneg (abs_nonneg _) _
        nlinarith only [hD, hDistLe, hBf, hRpow_nn]
    have hChi_inc : ∀ i ≤ m, ∀ z w : ℝ,
        |iteratedDeriv i χ z - iteratedDeriv i χ w| ≤ 2 * B_χ * |z - w| ^ (1 / 2 : ℝ) := by
      intro i hi z w
      have hPerC : Function.Periodic (iteratedDeriv i χ) L := fun t => by
        have hEq : (fun s => χ (s + L)) = χ := funext hχ_per
        change iteratedDeriv i χ (t + L) = iteratedDeriv i χ t
        rw [← congrFun (iteratedDeriv_comp_add_const i χ L) t, hEq]
      have hC_step : ∀ (l : ℕ) (f_c : ℝ → ℝ), ContDiff ℝ (↑(⊤ : ℕ∞)) f_c →
          ContDiff ℝ (↑(⊤ : ℕ∞)) (iteratedDeriv l f_c) := by
        intro l
        induction l with
        | zero => intro f_c hf; simpa only [iteratedDeriv_zero] using hf
        | succ l ihl =>
          intro f_c hf
          have hEq : iteratedDeriv (l + 1) f_c = iteratedDeriv l (deriv f_c) := by
            ext t; rw [iteratedDeriv_succ']
          rw [hEq]
          refine ihl (deriv f_c) ?_
          have hF : ContDiffOn ℝ (↑(⊤ : ℕ∞)) (fderiv ℝ f_c) Set.univ :=
            (hf.contDiffOn.fderivWithin uniqueDiffOn_univ (by simp)).congr
              fun t _ => (congrFun fderivWithin_univ t).symm
          exact contDiffOn_univ.mp ((ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).contDiff.comp_contDiffOn hF)
      have hC1 : ContDiff ℝ 1 (iteratedDeriv i χ) := (hC_step i χ hχ_cd).of_le (by simp)
      refine hPow_sub_le hBχ hC1 hPerC (fun t => hχ_bd i (by omega) t) (fun t => ?_)
      rw [← iteratedDeriv_succ]
      exact hχ_bd (i + 1) (by omega) t
    have hPhi_inc : ∀ l ≤ m, ∀ z ∈ Icc a_supp b_supp, ∀ w ∈ Icc a_supp b_supp,
        |iteratedDeriv l φ z - iteratedDeriv l φ w| ≤ (2 * M_φ + H_φ) * |z - w| ^ (1 / 2 : ℝ) := by
      intro l hl z hz w hw
      by_cases hlm : l = m
      · subst hlm
        have h1 := hφ_hol z hz w hw
        rw [Real.dist_eq] at h1
        exact h1.trans (mul_le_mul_of_nonneg_right (by linarith only [hM]) (Real.rpow_nonneg (abs_nonneg _) _))
      · have hlt : l < m := Nat.lt_of_le_of_ne hl hlm
        have hSubIcc : Icc a_supp b_supp ⊆ Ioo a_in b_in := fun t ht =>
          ⟨lt_of_lt_of_le ha ht.1, lt_of_le_of_lt ht.2 hb⟩
        have hDiffL : ∀ t ∈ Icc a_supp b_supp, DifferentiableAt ℝ (iteratedDeriv l φ) t := fun t ht => by
          have hStepCd : ∀ (r : ℕ) (g : ℝ → ℝ),
              ContDiffOn ℝ ((r + 1 : ℕ) : WithTop ℕ∞) g (Ioo a_in b_in) →
              ContDiffOn ℝ 1 (iteratedDeriv r g) (Ioo a_in b_in) := by
            intro r
            induction r with
            | zero => intro g hg; simpa only [iteratedDeriv_zero] using hg.of_le (by norm_num)
            | succ r ihr =>
              intro g hg
              have hDg : ContDiffOn ℝ ((r + 1 : ℕ) : WithTop ℕ∞) (deriv g) (Ioo a_in b_in) := by
                have hF := (hg.fderivWithin isOpen_Ioo.uniqueDiffOn
                  (show ((r + 1 : ℕ) : WithTop ℕ∞) + 1 ≤ ↑(r + 1 + 1) by
                    exact_mod_cast (by omega : r + 1 + 1 ≤ r + 1 + 1))).congr
                  fun s hs => (fderivWithin_of_isOpen isOpen_Ioo hs).symm
                exact (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).contDiff.comp_contDiffOn hF
              have hEq : iteratedDeriv (r + 1) g = iteratedDeriv r (deriv g) := by
                ext s; rw [iteratedDeriv_succ']
              rw [hEq]
              exact ihr (deriv g) hDg
          have hCd1 := hStepCd l φ (hφ_cd.of_le (by exact_mod_cast Nat.succ_le_of_lt hlt))
          exact (hCd1.differentiableOn (by norm_num)).differentiableAt (isOpen_Ioo.mem_nhds (hSubIcc ht))
        have hSlopeL : ∀ t ∈ Icc a_supp b_supp, ‖deriv (iteratedDeriv l φ) t‖ ≤ M_φ := fun t ht => by
          rw [← iteratedDeriv_succ, Real.norm_eq_abs]
          exact hφ_bd (l + 1) (by omega) t ht
        have hMVT : |iteratedDeriv l φ z - iteratedDeriv l φ w| ≤ M_φ * |z - w| := by
          simpa only [Real.norm_eq_abs] using
            Convex.norm_image_sub_le_of_norm_deriv_le (s := Icc a_supp b_supp)
              (f := iteratedDeriv l φ) hDiffL hSlopeL (convex_Icc a_supp b_supp) hw hz
        rcases le_or_gt (1 : ℝ) |z - w| with hBig | hSmall
        · have hRpow : (1 : ℝ) ≤ |z - w| ^ (1 / 2 : ℝ) := Real.one_le_rpow hBig (by norm_num)
          have hTri : |iteratedDeriv l φ z - iteratedDeriv l φ w| ≤ 2 * M_φ :=
            (abs_sub _ _).trans (by linarith only [hφ_bd l hl z hz, hφ_bd l hl w hw])
          have hNonneg : 0 ≤ |z - w| ^ (1 / 2 : ℝ) := Real.rpow_nonneg (abs_nonneg _) _
          nlinarith only [hTri, hRpow, hM, hH, hNonneg]
        · have hSqrtLe : Real.sqrt |z - w| ≤ 1 := Real.sqrt_le_one.mpr hSmall.le
          have hDistLe : |z - w| ≤ |z - w| ^ (1 / 2 : ℝ) := by
            rw [← Real.sqrt_eq_rpow]
            calc
              |z - w| = Real.sqrt |z - w| * Real.sqrt |z - w| :=
                (Real.mul_self_sqrt (abs_nonneg _)).symm
              _ ≤ 1 * Real.sqrt |z - w| := mul_le_mul_of_nonneg_right hSqrtLe (Real.sqrt_nonneg _)
              _ = Real.sqrt |z - w| := one_mul _
          have hNonneg : 0 ≤ |z - w| ^ (1 / 2 : ℝ) := Real.rpow_nonneg (abs_nonneg _) _
          nlinarith only [hMVT, hDistLe, hM, hH, hNonneg]
    rw [hx₀_per, hy₀_per, hDistEq]
    by_cases hyIn : y₀ ∈ Icc a_supp b_supp
    · rw [hJetForm m le_rfl hxIn, hJetForm m le_rfl hyIn, ← Finset.sum_sub_distrib]
      calc
        |∑ i ∈ Finset.range (m + 1),
            ((m.choose i : ℝ) * iteratedDeriv i χ x₀ * iteratedDeriv (m - i) φ x₀ -
              (m.choose i : ℝ) * iteratedDeriv i χ y₀ * iteratedDeriv (m - i) φ y₀)|
            ≤ ∑ i ∈ Finset.range (m + 1),
                |(m.choose i : ℝ) * iteratedDeriv i χ x₀ * iteratedDeriv (m - i) φ x₀ -
                  (m.choose i : ℝ) * iteratedDeriv i χ y₀ * iteratedDeriv (m - i) φ y₀| :=
              Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i ∈ Finset.range (m + 1),
                (m.choose i : ℝ) * (2 * B_χ * M_φ + B_χ * (2 * M_φ + H_φ)) * |x₀ - y₀| ^ (1 / 2 : ℝ) := by
              refine Finset.sum_le_sum fun i hi => ?_
              have hi_le : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
              have hSplit :
                  (m.choose i : ℝ) * iteratedDeriv i χ x₀ * iteratedDeriv (m - i) φ x₀ -
                    (m.choose i : ℝ) * iteratedDeriv i χ y₀ * iteratedDeriv (m - i) φ y₀ =
                  (m.choose i : ℝ) *
                    ((iteratedDeriv i χ x₀ - iteratedDeriv i χ y₀) * iteratedDeriv (m - i) φ x₀ +
                      iteratedDeriv i χ y₀ * (iteratedDeriv (m - i) φ x₀ - iteratedDeriv (m - i) φ y₀)) := by
                ring
              rw [hSplit, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
              have hT1 : |(iteratedDeriv i χ x₀ - iteratedDeriv i χ y₀) * iteratedDeriv (m - i) φ x₀| ≤
                  (2 * B_χ * M_φ) * |x₀ - y₀| ^ (1 / 2 : ℝ) := by
                rw [abs_mul]
                have h1 := mul_le_mul (hChi_inc i hi_le x₀ y₀) (hφ_bd (m - i) (by omega) x₀ hxIn)
                  (abs_nonneg _) (by positivity)
                linarith only [h1, hL]
              have hT2 : |iteratedDeriv i χ y₀ * (iteratedDeriv (m - i) φ x₀ - iteratedDeriv (m - i) φ y₀)| ≤
                  (B_χ * (2 * M_φ + H_φ)) * |x₀ - y₀| ^ (1 / 2 : ℝ) := by
                rw [abs_mul]
                have h2 := mul_le_mul (hχ_bd i (by omega) y₀)
                  (hPhi_inc (m - i) (by omega) x₀ hxIn y₀ hyIn) (abs_nonneg _) hBχ
                linarith only [h2]
              have hT := (abs_add_le _ _).trans (add_le_add hT1 hT2)
              have hProd := mul_le_mul_of_nonneg_left hT (Nat.cast_nonneg (m.choose i))
              linarith only [hProd]
        _ = B_top * |x₀ - y₀| ^ (1 / 2 : ℝ) := by
              dsimp only [B_top, C_sum]
              simp_rw [mul_assoc, ← Finset.sum_mul]
    · let m_y : ℤ := toIcoDiv hL a_in y₀
      let y₁ : ℝ := toIcoMod hL a_in y₀
      have hy₁_ico : y₁ ∈ Ico a_in (a_in + L) := toIcoMod_mem_Ico hL a_in y₀
      have hy₁_eq : y₁ + m_y • L = y₀ := toIcoMod_add_toIcoDiv_zsmul hL a_in y₀
      have hy₁_out : y₁ ∉ Icc a_supp b_supp := by
        intro hy₁_in
        have hDiffX : |y₁ - x₀| < L / 2 := by
          have h1 : |y₁ - x₀| ≤ b_supp - a_supp :=
            abs_le.mpr ⟨by linarith only [hy₁_in.1, hxIn.2], by linarith only [hy₁_in.2, hxIn.1]⟩
          linarith only [h1, ha, hb, hLen]
        have hm_lt : |((m_y : ℝ) * L)| < L := by
          have hEq : (m_y : ℝ) * L = (y₀ - x₀) - (y₁ - x₀) := by
            rw [← zsmul_eq_mul]; linarith only [hy₁_eq]
          rw [hEq]
          have hTri := abs_sub (y₀ - x₀) (y₁ - x₀)
          rw [abs_sub_comm y₀ x₀] at hTri
          linarith only [hTri, hHalf, hDiffX]
        have hm_zero : m_y = 0 := by
          by_contra hm_ne
          have hGe1 : (1 : ℝ) ≤ |(m_y : ℝ)| := by exact_mod_cast Int.one_le_abs hm_ne
          have hGeL : L ≤ |(m_y : ℝ) * L| := by
            rw [abs_mul, abs_of_pos hL]
            nlinarith only [hGe1, hL]
          linarith only [hm_lt, hGeL]
        rw [hm_zero, zero_zsmul, add_zero] at hy₁_eq
        exact hyIn (hy₁_eq ▸ hy₁_in)
      have hZeroY := hZeroPt m y₁ hy₁_ico hy₁_out
      have hPerC_m : Function.Periodic (iteratedDeriv m χ) L := fun t => by
        have hEq : (fun s => χ (s + L)) = χ := funext hχ_per
        change iteratedDeriv m χ (t + L) = iteratedDeriv m χ t
        rw [← congrFun (iteratedDeriv_comp_add_const m χ L) t, hEq]
      have hPerC_i : ∀ i ≤ m, iteratedDeriv i χ y₀ = 0 := fun i hi => by
        have hZ := (hZeroPt i y₁ hy₁_ico hy₁_out).2 hi
        have hPerCi : Function.Periodic (iteratedDeriv i χ) L := fun t => by
          have hEq : (fun s => χ (s + L)) = χ := funext hχ_per
          change iteratedDeriv i χ (t + L) = iteratedDeriv i χ t
          rw [← congrFun (iteratedDeriv_comp_add_const i χ L) t, hEq]
        rw [← hy₁_eq, hPerCi.zsmul, hZ]
      have hU0 : circleJet L m u.val y₀ = 0 := by
        rw [← hy₁_eq, (circleJet_periodic L m u.val).zsmul, hZeroY.1]
      rw [hU0, sub_zero, hJetForm m le_rfl hxIn]
      calc
        |∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) * iteratedDeriv i χ x₀ * iteratedDeriv (m - i) φ x₀|
            ≤ ∑ i ∈ Finset.range (m + 1),
                |(m.choose i : ℝ) * iteratedDeriv i χ x₀ * iteratedDeriv (m - i) φ x₀| :=
              Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i ∈ Finset.range (m + 1),
                (m.choose i : ℝ) * (2 * B_χ * M_φ + B_χ * (2 * M_φ + H_φ)) * |x₀ - y₀| ^ (1 / 2 : ℝ) := by
              refine Finset.sum_le_sum fun i hi => ?_
              have hi_le : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
              have hC := hChi_inc i hi_le x₀ y₀
              rw [hPerC_i i hi_le, sub_zero] at hC
              rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
              have hProd := mul_le_mul hC (hφ_bd (m - i) (by omega) x₀ hxIn) (abs_nonneg _) (by positivity)
              have hNN : 0 ≤ |x₀ - y₀| ^ (1 / 2 : ℝ) := Real.rpow_nonneg (abs_nonneg _) _
              have hLe1 : |iteratedDeriv i χ x₀| * |iteratedDeriv (m - i) φ x₀| ≤
                  (2 * B_χ * M_φ + B_χ * (2 * M_φ + H_φ)) * |x₀ - y₀| ^ (1 / 2 : ℝ) := by
                have hAdd : 0 ≤ B_χ * (2 * M_φ + H_φ) * |x₀ - y₀| ^ (1 / 2 : ℝ) := by positivity
                linarith only [hProd, hAdd]
              have hProd2 := mul_le_mul_of_nonneg_left hLe1 (Nat.cast_nonneg (m.choose i))
              linarith only [hProd2]
        _ = B_top * |x₀ - y₀| ^ (1 / 2 : ℝ) := by
              dsimp only [B_top, C_sum]
              simp_rw [mul_assoc, ← Finset.sum_mul]
  refine AppG.ExteriorDriftProductNorm.littleHolder_norm_le_of_circleJet_bounds u hBjet0 hBtop0 hJetBd ?_
  intro x y
  by_cases hxIn : a_in + toIcoMod hL 0 (x - a_in) ∈ Icc a_supp b_supp
  · exact hIncCase hxIn
  · by_cases hyIn : a_in + toIcoMod hL 0 (y - a_in) ∈ Icc a_supp b_supp
    · rw [abs_sub_comm, dist_comm (x : AddCircle L) (y : AddCircle L)]
      exact hIncCase hyIn
    · let x₀ := a_in + toIcoMod hL 0 (x - a_in)
      let y₀ := a_in + toIcoMod hL 0 (y - a_in)
      have hx₀_ico : x₀ ∈ Ico a_in (a_in + L) :=
        ⟨by linarith only [(toIcoMod_mem_Ico' hL (x - a_in)).1],
         by linarith only [(toIcoMod_mem_Ico' hL (x - a_in)).2]⟩
      have hy₀_ico : y₀ ∈ Ico a_in (a_in + L) :=
        ⟨by linarith only [(toIcoMod_mem_Ico' hL (y - a_in)).1],
         by linarith only [(toIcoMod_mem_Ico' hL (y - a_in)).2]⟩
      have hx_eq : x₀ + toIcoDiv hL 0 (x - a_in) • L = x := by
        have h := toIcoMod_add_toIcoDiv_zsmul hL 0 (x - a_in); dsimp only [x₀]; linarith only [h]
      have hy_eq : y₀ + toIcoDiv hL 0 (y - a_in) • L = y := by
        have h := toIcoMod_add_toIcoDiv_zsmul hL 0 (y - a_in); dsimp only [y₀]; linarith only [h]
      have hUx : circleJet L m u.val x = 0 := by
        rw [← hx_eq, (circleJet_periodic L m u.val).zsmul]
        exact (hZeroPt m x₀ hx₀_ico hxIn).1
      have hUy : circleJet L m u.val y = 0 := by
        rw [← hy_eq, (circleJet_periodic L m u.val).zsmul]
        exact (hZeroPt m y₀ hy₀_ico hyIn).1
      rw [hUx, hUy, sub_self, abs_zero]
      exact mul_nonneg hBtop0 (Real.rpow_nonneg dist_nonneg _)

/-! ## Section 3: Local Window Absorption Helpers -/

/-- Uniform bound on derivatives up to order `m_max` for a smooth `L`-periodic bump. -/
private lemma exterior_bump_uniform_bounds {L : ℝ} (hL : 0 < L)
    {χ : ℝ → ℝ} (hχ_cd : ContDiff ℝ (↑(⊤ : ℕ∞)) χ) (hχ_per : Function.Periodic χ L)
    (m_max : ℕ) :
    ∃ B_χ ≥ 0, ∀ i ≤ m_max, ∀ z : ℝ, |iteratedDeriv i χ z| ≤ B_χ := by
  have hχ_per_deriv : ∀ i : ℕ, Function.Periodic (iteratedDeriv i χ) L := fun i z => by
    have hEq : (fun w => χ (w + L)) = χ := funext hχ_per
    change iteratedDeriv i χ (z + L) = iteratedDeriv i χ z
    rw [← congrFun (iteratedDeriv_comp_add_const i χ L) z, hEq]
  have hEach : ∀ i : Fin (m_max + 1), ∃ Bi ≥ 0, ∀ z : ℝ, |iteratedDeriv i.1 χ z| ≤ Bi := fun i => by
    have hC : Continuous (iteratedDeriv i.1 χ) := hχ_cd.continuous_iteratedDeriv i.1 (by simp)
    obtain ⟨Bi, hBi⟩ := isCompact_Icc.exists_bound_of_continuousOn (hC.continuousOn (s := Icc 0 L))
    refine ⟨max Bi 0, le_max_right _ _, fun z => ?_⟩
    let r : ℝ := toIcoMod hL 0 z
    have hr : r ∈ Icc 0 L := Ico_subset_Icc_self (toIcoMod_mem_Ico' hL z)
    have hz_eq : r + toIcoDiv hL 0 z • L = z := toIcoMod_add_toIcoDiv_zsmul hL 0 z
    rw [← hz_eq, (hχ_per_deriv i.1).zsmul]
    have h1 := hBi r hr
    rw [Real.norm_eq_abs] at h1
    exact h1.trans (le_max_left _ _)
  choose Bi hBi0 hBi_le using hEach
  let B_χ : ℝ := (Finset.univ.image Bi).max' (Finset.univ_nonempty.image _)
  refine ⟨B_χ, (hBi0 0).trans (Finset.le_max' _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ 0))),
    fun i hi z => ?_⟩
  let iF : Fin (m_max + 1) := ⟨i, by omega⟩
  exact (hBi_le iF z).trans (Finset.le_max' _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ iF)))

/-- Upgrade pointwise `HasDerivAt` of `liftCircle` over an open time interval `Ioo t_lo t_hi`
into `HasDerivAt` in `LittleHolder L k (1 / 2)` when the RHS curve `p` is continuous on `Ioo`. -/
private lemma hasDerivAt_of_liftEval_Icc {L : ℝ} [Fact (0 < L)] {k : ℕ} {t_lo t_hi : ℝ}
    {q p : ℝ → LittleHolder L k (1 / 2)}
    (hp : ContinuousOn p (Ioo t_lo t_hi))
    (hPt : ∀ r ∈ Ioo t_lo t_hi, ∀ z : ℝ,
      HasDerivAt (fun τ => liftCircle L (q τ) z) (liftCircle L (p r) z) r) :
    ∀ s ∈ Ioo t_lo t_hi, HasDerivAt q (p s) s := by
  intro s hs
  let a : ℝ := (t_lo + s) / 2
  let b : ℝ := (s + t_hi) / 2
  have ha_lo : t_lo < a := by dsimp only [a]; linarith only [hs.1]
  have has : a < s := by dsimp only [a]; linarith only [hs.1]
  have hsb : s < b := by dsimp only [b]; linarith only [hs.2]
  have hb_hi : b < t_hi := by dsimp only [b]; linarith only [hs.2]
  have hSubIcc : Icc a b ⊆ Ioo t_lo t_hi := fun r hr =>
    ⟨lt_of_lt_of_le ha_lo hr.1, lt_of_le_of_lt hr.2 hb_hi⟩
  let clamp : ℝ → ℝ := fun r => max a (min r b)
  have hClamp_cont : Continuous clamp :=
    continuous_const.max (continuous_id.min continuous_const)
  have hClamp_mem : ∀ r : ℝ, clamp r ∈ Icc a b := fun r =>
    ⟨le_max_left _ _, max_le (by linarith only [has, hsb]) (min_le_right _ _)⟩
  have hClamp_eq : ∀ r ∈ Icc a b, clamp r = r := fun r hr => by
    dsimp only [clamp]
    rw [min_eq_left hr.2, max_eq_right hr.1]
  let p_ext : ℝ → LittleHolder L k (1 / 2) := fun r => p (clamp r)
  have hp_ext_cont : Continuous p_ext := by
    have hp_icc : ContinuousOn p (Icc a b) := hp.mono hSubIcc
    exact hp_icc.comp_continuous hClamp_cont hClamp_mem
  let q_ext : ℝ → LittleHolder L k (1 / 2) := fun r => q a + ∫ τ in a..r, p_ext τ
  have hDeriv_ext : HasDerivAt q_ext (p_ext s) s := by
    have hInt : HasDerivAt (fun r => ∫ τ in a..r, p_ext τ) (p_ext s) s :=
      intervalIntegral.integral_hasDerivAt_right
        (hp_ext_cont.intervalIntegrable _ _)
        (hp_ext_cont.stronglyMeasurableAtFilter _ _)
        hp_ext_cont.continuousAt
    simpa only [q_ext] using hInt.const_add (q a)
  have hEq_ext : q_ext =ᶠ[𝓝 s] q := by
    filter_upwards [isOpen_Ioo.mem_nhds ⟨has, hsb⟩] with r hr
    have hr_icc : r ∈ Icc a b := ⟨hr.1.le, hr.2.le⟩
    apply Subtype.ext
    apply Subtype.ext
    funext z
    obtain ⟨x, rfl⟩ := Quotient.exists_rep z
    let ev := AppG.ExteriorShift.liftEval L k (1 / 2) x
    change ev (q a + ∫ τ in a..r, p_ext τ) = ev (q r)
    rw [map_add, ← ev.intervalIntegral_comp_comm (hp_ext_cont.intervalIntegrable a r)]
    have hIntegrand : EqOn (fun τ => ev (p_ext τ)) (fun τ => ev (p τ)) (uIcc a r) := by
      intro τ hτ
      have hτ_icc : τ ∈ Icc a b := by
        rw [Set.uIcc_of_le hr.1.le] at hτ
        exact ⟨hτ.1, hτ.2.trans hr.2.le⟩
      dsimp only [p_ext]
      rw [hClamp_eq τ hτ_icc]
    rw [intervalIntegral.integral_congr hIntegrand]
    have hDiffOn : ∀ τ ∈ uIcc a r, HasDerivAt (fun t => ev (q t)) (ev (p τ)) τ := by
      intro τ hτ
      rw [Set.uIcc_of_le hr.1.le] at hτ
      exact hPt τ (hSubIcc ⟨hτ.1, hτ.2.trans hr.2.le⟩) x
    have hIntOn : IntervalIntegrable (fun τ => ev (p τ)) volume a r :=
      ((ev.continuous.comp_continuousOn (hp.mono hSubIcc)).mono
        (by rw [Set.uIcc_of_le hr.1.le]; exact fun τ hτ => ⟨hτ.1, hτ.2.trans hr.2.le⟩)).intervalIntegrable
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hDiffOn hIntOn]
    ring
  have hDs : HasDerivAt q (p_ext s) s := hDeriv_ext.congr_of_eventuallyEq hEq_ext.symm
  simpa only [p_ext, hClamp_eq s ⟨has.le, hsb.le⟩] using hDs

/-- Commutation of a continuous linear map with `iteratedDeriv` on `ℝ`. -/
private lemma clm_iteratedDeriv_comp {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (T : E →L[ℝ] F) :
    ∀ (m : ℕ) {g : ℝ → E}, ContDiff ℝ (↑(⊤ : ℕ∞)) g →
      ∀ a : ℝ, T (iteratedDeriv m g a) = iteratedDeriv m (fun t => T (g t)) a := by
  intro m
  induction m with
  | zero => intro g _ a; simp only [iteratedDeriv_zero]
  | succ m ih =>
    intro g hg a
    have hEq : (fun t => T (iteratedDeriv m g t)) = fun t => iteratedDeriv m (fun s => T (g s)) t :=
      funext (ih hg)
    have hg' : ContDiff ℝ (m + 1 : ℕ) g := hg.of_le (by exact_mod_cast le_top)
    have hDiffM : DifferentiableAt ℝ (iteratedDeriv m g) a :=
      hg'.differentiable_iteratedDeriv m (by exact_mod_cast Nat.lt_succ_self m) a
    rw [iteratedDeriv_succ, iteratedDeriv_succ]
    change T (deriv (iteratedDeriv m g) a) = deriv (iteratedDeriv m (fun s => T (g s))) a
    rw [← congrArg (fun f => deriv f a) hEq]
    exact (T.hasFDerivAt.comp_hasDerivAt a hDiffM.hasDerivAt).deriv.symm

/-- Linearization remainder for localized shift differentiation along `f_cut ∈ K_prof`. -/
private lemma exterior_window_shift_remainder {L c_min R_max M_k B_pow : ℝ} [Fact (0 < L)]
    (hc_min : 0 < c_min) (hMk : 0 ≤ M_k) (hBpow : 0 ≤ B_pow)
    {G : LittleHolder L 3 (1 / 2) → LittleHolder L 2 (1 / 2)}
    (hG_rep : S07.Lemma03Statement.RepresentsStokesGraphVelocity 1 1 (1 / 2) G)
    {a_loc a_supp b_supp b_loc : ℝ}
    (ha_loc : a_loc < a_supp) (hab_supp : a_supp < b_supp) (hb_loc : b_supp < b_loc)
    (hLen_loc : b_loc - a_loc < L / 2)
    {ψ : ℝ → ℝ} (hψ_cd : ContDiff ℝ (↑(⊤ : ℕ∞)) ψ) (hψ_per : Function.Periodic ψ L)
    (hψ_zero : ∀ z ∈ Icc a_loc (a_loc + L), z ∉ Ioo a_supp b_supp → ψ z = 0)
    (ψ_lh : LittleHolder L 3 (1 / 2)) (hψ_lh : liftCircle L ψ_lh.val = ψ)
    {j : ℕ} (hj : 3 ≤ j)
    (hPow_bd : ∀ m ≤ j, ∀ i ≤ 4, ∀ z : ℝ, |iteratedDeriv i (fun x => ψ x ^ m) z| ≤ B_pow)
    {K_prof : Set (LittleHolder L 3 (1 / 2))}
    (hK_band : ∀ v ∈ K_prof, ∀ z : AddCircle L, c_min ≤ v z ∧ v z ≤ R_max)
    {A_shift : ℝ} (hA_nn : 0 ≤ A_shift)
    (hA_pack : ∀ v ∈ K_prof,
      ∃ (F : ℝ × LittleHolder L 3 (1 / 2) → LittleHolder L 2 (1 / 2)),
        AnalyticAt ℝ F ((0 : ℝ), v) ∧
        (∀ᶠ y in 𝓝 v, F (0, y) = G y) ∧
        (∀ᶠ p in 𝓝 ((0 : ℝ), v),
          ∃ (hp : ∀ z : ℝ, 0 < 1 + p.1 * deriv (liftCircle L ψ_lh.val) z)
            (u : Velocity L) (π : Pressure L),
            ClassicalStokes 1 1 (Theorem01ExteriorShift.shiftProfileFun (Fact.out : 0 < L)
              (p.1, p.2, ψ_lh) hp) u π ∧
            ∀ z : ℝ, liftCircle L (F p).val z =
              kinematicVelocity (Theorem01ExteriorShift.shiftProfileFun (Fact.out : 0 < L)
                (p.1, p.2, ψ_lh) hp) u (z + p.1 * liftCircle L ψ_lh.val z)) ∧
        ∀ m ≤ j, ‖iteratedFDeriv ℝ m F ((0 : ℝ), v)‖ ≤ A_shift) :
    ∃ C_rem ≥ 0, ∀ (f_cut : LittleHolder L 3 (1 / 2)),
      f_cut ∈ K_prof →
      ContDiff ℝ (↑(⊤ : ℕ∞)) (liftCircle L f_cut.val) →
      ContDiff ℝ (j : ℕ) (liftCircle L (G f_cut).val) →
      (∀ i ≤ j + 2, ∀ z ∈ Icc a_supp b_supp, |iteratedDeriv i (liftCircle L f_cut.val) z| ≤ M_k) →
      (∀ z ∈ Icc a_supp b_supp, ∀ w ∈ Icc a_supp b_supp,
        |iteratedDeriv (j + 2) (liftCircle L f_cut.val) z -
          iteratedDeriv (j + 2) (liftCircle L f_cut.val) w| ≤ M_k * dist z w ^ (1 / 2 : ℝ)) →
      ∀ (y_f : LittleHolder L 3 (1 / 2)),
        (∀ z : ℝ, liftCircle L y_f.val z = ψ z ^ j * iteratedDeriv j (liftCircle L f_cut.val) z) →
        ∃ R : LittleHolder L 2 (1 / 2),
          ‖R‖ ≤ C_rem ∧
          ∀ z : ℝ, ψ z ^ j * iteratedDeriv j (liftCircle L (G f_cut).val) z =
            liftCircle L (fderiv ℝ G f_cut y_f).val z + liftCircle L R z := by
  have hL : 0 < L := Fact.out
  let C3_sum : ℝ := ∑ i ∈ Finset.range 4, ((3 : ℕ).choose i : ℝ)
  let B_shift : ℝ := max 1 ((((3 : ℕ) : ℝ) + 1) * (C3_sum * B_pow * M_k) +
    C3_sum * (2 * B_pow * M_k + B_pow * (2 * M_k + 2 * M_k)))
  have hB_ge1 : 1 ≤ B_shift := le_max_left _ _
  let C_rem : ℝ :=
    ((Finset.univ.erase (AppG.ExteriorShiftPartitions.singleBlock j (by omega))).card : ℝ) *
      (A_shift * B_shift ^ j)
  refine ⟨C_rem, by positivity, fun f_cut hf_mem hf_cd hG_cd hf_bd hf_hol y_f hy_f => ?_⟩
  obtain ⟨F, hF_ana, hF_zero, hF_stokes, hF_bd⟩ := hA_pack f_cut hf_mem
  obtain ⟨g, hg_cd, hg_lift⟩ :=
    AppG.ExteriorShift.exists_contDiff_littleHolder_cutoffShift (k := 3) (α := 1 / 2)
      hL (by norm_num) (by norm_num) hf_cd hψ_cd (liftCircle_periodic _) hψ_per
  have hg₀ : g 0 = f_cut := by
    apply Subtype.ext; apply Subtype.ext; funext z
    obtain ⟨x, rfl⟩ := Quotient.exists_rep z
    change liftCircle L (g 0).val x = liftCircle L f_cut.val x
    rw [hg_lift, zero_mul, add_zero]
  let v : ℝ → LittleHolder L 2 (1 / 2) := fun a => F (a, g a)
  have hG_rep_f : ∃ u₀ π₀, ClassicalStokes 1 1 (fun z => f_cut z) u₀ π₀ ∧
      ∀ z : ℝ, liftCircle L (G f_cut).val z = kinematicVelocity (fun z => f_cut z) u₀ z :=
    hG_rep f_cut (fun z => lt_of_lt_of_le hc_min (hK_band f_cut hf_mem z).1)
  obtain ⟨u₀, π₀, hStokes₀, hKin₀⟩ := hG_rep_f
  have hp_f : ∀ z : AddCircle L, 0 < f_cut z := fun z =>
    lt_of_lt_of_le hc_min (hK_band f_cut hf_mem z).1
  have hShiftY : ∀ z : ℝ, (fun a => liftCircle L (v a) z) =ᶠ[𝓝 (0 : ℝ)]
      (fun a => liftCircle L (G f_cut).val (z + a * ψ z)) := by
    have hPair_cont : ContinuousAt (fun a : ℝ => (a, g a)) 0 :=
      continuousAt_id.prodMk hg_cd.continuous.continuousAt
    have hEv0 : ∀ᶠ a in 𝓝 (0 : ℝ), (a, g a) ∈
        {p : ℝ × LittleHolder L 3 (1 / 2) |
          ∃ (hp : ∀ x : ℝ, 0 < 1 + p.1 * deriv (liftCircle L ψ_lh.val) x)
            (u : Velocity L) (π : Pressure L),
            ClassicalStokes 1 1 (Theorem01ExteriorShift.shiftProfileFun hL (p.1, p.2, ψ_lh) hp) u π ∧
            ∀ x : ℝ, liftCircle L (F p).val x =
              kinematicVelocity (Theorem01ExteriorShift.shiftProfileFun hL (p.1, p.2, ψ_lh) hp) u
                (x + p.1 * liftCircle L ψ_lh.val x)} :=
      hPair_cont.tendsto.eventually (by rwa [hg₀])
    intro z
    filter_upwards [hEv0] with a ha
    obtain ⟨hp_a, u_a, π_a, hStokes_a, hKin_a⟩ := ha
    have hProfEq : Theorem01ExteriorShift.shiftProfileFun hL (a, g a, ψ_lh) hp_a =
        fun x => f_cut x := by
      funext w
      obtain ⟨ζ, rfl⟩ := Quotient.exists_rep w
      change liftCircle L (Theorem01ExteriorShift.shiftProfileFun hL (a, g a, ψ_lh) hp_a) ζ =
        liftCircle L f_cut.val ζ
      rw [Theorem01ExteriorShift.liftCircle_shiftProfileFun hL (a, g a, ψ_lh) hp_a ζ, hg_lift]
      have hAxEq : Theorem01ExteriorShift.shiftAxInv hL (a, g a, ψ_lh) hp_a ζ +
          a * ψ (Theorem01ExteriorShift.shiftAxInv hL (a, g a, ψ_lh) hp_a ζ) = ζ := by
        rw [← hψ_lh]
        exact Theorem01ExteriorShift.shiftAx_shiftAxInv hL (a, g a, ψ_lh) hp_a ζ
      rw [hAxEq]
    rw [hProfEq] at hStokes_a hKin_a
    have hSame := S07.Lemma02ClassicalWeak.sameStokesFields_of_classicalStokes_eq
      (hf_cd.of_le (by norm_num)) hp_f (by norm_num) hStokes_a hStokes₀
    let x' : ℝ := z + a * liftCircle L ψ_lh.val z
    have hWall := S07.Prop01LinearOperators.wall_mem_closure_tube hp_f x'
    have hUeq : u_a (!₂[liftCircle L f_cut.val x', 0], (x' : AddCircle L)) =
        u₀ (!₂[liftCircle L f_cut.val x', 0], (x' : AddCircle L)) := hSame.1 hWall
    have hKinEq : kinematicVelocity (fun y => f_cut y) u_a x' =
        kinematicVelocity (fun y => f_cut y) u₀ x' := by
      dsimp only [kinematicVelocity, radialVelocity, axialVelocity]
      rw [hUeq]
    change liftCircle L (F (a, g a)).val z = liftCircle L (G f_cut).val (z + a * ψ z)
    dsimp only [x'] at hKinEq
    rw [hKin_a z, hKinEq, ← hKin₀ (z + a * liftCircle L ψ_lh.val z), hψ_lh]
  have hShiftX : ∀ z : ℝ, (fun a => liftCircle L (g a) z) =ᶠ[𝓝 (0 : ℝ)]
      (fun a => liftCircle L f_cut.val (z + a * ψ z)) := fun z =>
    Filter.EventuallyEq.of_eq (funext fun a => hg_lift a z)
  have hLow : ∀ m : ℕ, 0 < m → m < j → ‖iteratedDeriv m g 0‖ ≤ B_shift := by
    intro m hm0 hmj
    let ψm : ℝ → ℝ := fun x => ψ x ^ m
    have hψm_cd : ContDiff ℝ (↑(⊤ : ℕ∞)) ψm := hψ_cd.pow m
    have hψm_per : Function.Periodic ψm L := fun x => by dsimp only [ψm]; rw [hψ_per x]
    have hψm_zero : ∀ z ∈ Icc a_loc (a_loc + L), z ∉ Ioo a_supp b_supp → ψm z = 0 := fun z hz hzOut => by
      dsimp only [ψm]; rw [hψ_zero z hz hzOut, zero_pow hm0.ne']
    have hLiftM : liftCircle L (iteratedDeriv m g 0).val =
        cutoffPeriodicFun a_loc L hL ψm (iteratedDeriv m (liftCircle L f_cut.val)) := by
      ext z
      have hEv : liftCircle L (iteratedDeriv m g 0).val z =
          ψ z ^ m * iteratedDeriv m (liftCircle L f_cut.val) z := by
        change (AppG.ExteriorShift.liftEval L 3 (1 / 2) z) (iteratedDeriv m g 0) = _
        rw [clm_iteratedDeriv_comp (AppG.ExteriorShift.liftEval L 3 (1 / 2) z) m hg_cd 0]
        have hEqG : (fun a => (AppG.ExteriorShift.liftEval L 3 (1 / 2) z) (g a)) =
            fun a => (fun y => liftCircle L f_cut.val (z + y)) (ψ z * a) := by
          ext a
          change liftCircle L (g a) z = _
          rw [hg_lift, mul_comm a (ψ z)]
        have hShiftCd : ContDiff ℝ (m : ℕ) (fun y => liftCircle L f_cut.val (z + y)) :=
          (hf_cd.comp (contDiff_const.add contDiff_id)).of_le (by exact_mod_cast (le_top : (m : ℕ∞) ≤ ⊤))
        rw [hEqG, congrFun (iteratedDeriv_comp_const_mul (n := m) hShiftCd (ψ z)) 0]
        have hAddC : (fun y => liftCircle L f_cut.val (z + y)) = fun y => liftCircle L f_cut.val (y + z) := by
          ext y; ring_nf
        rw [hAddC, mul_zero, congrFun (iteratedDeriv_comp_add_const m (liftCircle L f_cut.val) z) 0,
          zero_add]
      rw [hEv]
      let y₀ : ℝ := a_loc + toIcoMod hL 0 (z - a_loc)
      have hy₀_ico : y₀ ∈ Ico a_loc (a_loc + L) :=
        ⟨by linarith only [(toIcoMod_mem_Ico' hL (z - a_loc)).1],
         by linarith only [(toIcoMod_mem_Ico' hL (z - a_loc)).2]⟩
      have hz_eq : y₀ + toIcoDiv hL 0 (z - a_loc) • L = z := by
        have h := toIcoMod_add_toIcoDiv_zsmul hL 0 (z - a_loc); dsimp only [y₀]; linarith only [h]
      have hPerF : Function.Periodic (iteratedDeriv m (liftCircle L f_cut.val)) L := fun w => by
        have hEq : (fun s => liftCircle L f_cut.val (s + L)) = liftCircle L f_cut.val :=
          funext (liftCircle_periodic _)
        change iteratedDeriv m (liftCircle L f_cut.val) (w + L) =
          iteratedDeriv m (liftCircle L f_cut.val) w
        rw [← congrFun (iteratedDeriv_comp_add_const m (liftCircle L f_cut.val) L) w, hEq]
      have hPerC : Function.Periodic (cutoffPeriodicFun a_loc L hL ψm (iteratedDeriv m (liftCircle L f_cut.val))) L :=
        cutoffPeriodicFun_periodic a_loc L hL hψm_per _
      rw [← hz_eq, hψ_per.zsmul, hPerF.zsmul, hPerC.zsmul,
        cutoffPeriodicFun_eq_on_Ico hL ψm _ hy₀_ico]
    have hPhi_cd : ContDiffOn ℝ 3 (iteratedDeriv m (liftCircle L f_cut.val)) (Ioo a_loc b_loc) := by
      refine ((contDiff_nat_iff_iteratedDeriv (𝕜 := ℝ) (n := 3)).mpr ⟨fun i _ => ?_, fun i _ => ?_⟩).contDiffOn
      · have hEq : iteratedDeriv i (iteratedDeriv m (liftCircle L f_cut.val)) =
            iteratedDeriv (i + m) (liftCircle L f_cut.val) := by
          ext x
          simp only [iteratedDeriv_eq_iterate, Function.iterate_add_apply]
        rw [hEq]
        exact hf_cd.continuous_iteratedDeriv (i + m) (WithTop.coe_le_coe.mpr le_top)
      · have hEq : iteratedDeriv i (iteratedDeriv m (liftCircle L f_cut.val)) =
            iteratedDeriv (i + m) (liftCircle L f_cut.val) := by
          ext x
          simp only [iteratedDeriv_eq_iterate, Function.iterate_add_apply]
        rw [hEq]
        have hf_im1 : ContDiff ℝ (i + m + 1 : ℕ) (liftCircle L f_cut.val) :=
          hf_cd.of_le (WithTop.coe_le_coe.mpr le_top)
        exact hf_im1.differentiable_iteratedDeriv (i + m) (by exact_mod_cast Nat.lt_succ_self (i + m))
    have hPhi_bd : ∀ i ≤ 3, ∀ z ∈ Icc a_supp b_supp,
        |iteratedDeriv i (iteratedDeriv m (liftCircle L f_cut.val)) z| ≤ M_k := by
      intro i hi z hz
      have hIt : iteratedDeriv i (iteratedDeriv m (liftCircle L f_cut.val)) z =
          iteratedDeriv (m + i) (liftCircle L f_cut.val) z := by
        rw [add_comm m i]
        simp only [iteratedDeriv_eq_iterate, Function.iterate_add_apply]
      rw [hIt]
      exact hf_bd (m + i) (by omega) z hz
    have hPhi_hol : ∀ z ∈ Icc a_supp b_supp, ∀ w ∈ Icc a_supp b_supp,
        |iteratedDeriv 3 (iteratedDeriv m (liftCircle L f_cut.val)) z -
          iteratedDeriv 3 (iteratedDeriv m (liftCircle L f_cut.val)) w| ≤
          (2 * M_k) * dist z w ^ (1 / 2 : ℝ) := by
      intro z hz w hw
      have hIt : ∀ x, iteratedDeriv 3 (iteratedDeriv m (liftCircle L f_cut.val)) x =
          iteratedDeriv (m + 3) (liftCircle L f_cut.val) x := fun x => by
        rw [add_comm m 3]
        simp only [iteratedDeriv_eq_iterate, Function.iterate_add_apply]
      rw [hIt z, hIt w]
      by_cases hEq : m + 3 = j + 2
      · rw [hEq]
        exact (hf_hol z hz w hw).trans (mul_le_mul_of_nonneg_right (by linarith only [hMk])
          (Real.rpow_nonneg dist_nonneg _))
      · have hf_m4 : ContDiff ℝ (m + 4 : ℕ) (liftCircle L f_cut.val) :=
          hf_cd.of_le (WithTop.coe_le_coe.mpr le_top)
        have hDiffM3 : ∀ x ∈ Icc a_supp b_supp, DifferentiableAt ℝ
            (iteratedDeriv (m + 3) (liftCircle L f_cut.val)) x := fun x _ =>
          (hf_m4.differentiable_iteratedDeriv (m + 3) (by exact_mod_cast Nat.lt_succ_self (m + 3))) x
        have hSlopeM3 : ∀ x ∈ Icc a_supp b_supp,
            ‖deriv (iteratedDeriv (m + 3) (liftCircle L f_cut.val)) x‖ ≤ M_k := fun x hx => by
          rw [← iteratedDeriv_succ, Real.norm_eq_abs]
          exact hf_bd (m + 4) (by omega) x hx
        have hMVT : |iteratedDeriv (m + 3) (liftCircle L f_cut.val) z -
            iteratedDeriv (m + 3) (liftCircle L f_cut.val) w| ≤ M_k * |z - w| := by
          simpa only [Real.norm_eq_abs] using
            Convex.norm_image_sub_le_of_norm_deriv_le (s := Icc a_supp b_supp)
              (f := iteratedDeriv (m + 3) (liftCircle L f_cut.val))
              hDiffM3 hSlopeM3 (convex_Icc a_supp b_supp) hw hz
        rw [Real.dist_eq]
        rcases le_or_gt (1 : ℝ) |z - w| with hBig | hSmall
        · have hRpow : (1 : ℝ) ≤ |z - w| ^ (1 / 2 : ℝ) := Real.one_le_rpow hBig (by norm_num)
          have hTri : |iteratedDeriv (m + 3) (liftCircle L f_cut.val) z -
              iteratedDeriv (m + 3) (liftCircle L f_cut.val) w| ≤ 2 * M_k :=
            (abs_sub _ _).trans (by linarith only [hf_bd (m + 3) (by omega) z hz, hf_bd (m + 3) (by omega) w hw])
          nlinarith only [hTri, hRpow, hMk]
        · have hSqrtLe : Real.sqrt |z - w| ≤ 1 := Real.sqrt_le_one.mpr hSmall.le
          have hDistLe : |z - w| ≤ |z - w| ^ (1 / 2 : ℝ) := by
            rw [← Real.sqrt_eq_rpow]
            calc
              |z - w| = Real.sqrt |z - w| * Real.sqrt |z - w| :=
                (Real.mul_self_sqrt (abs_nonneg _)).symm
              _ ≤ 1 * Real.sqrt |z - w| := mul_le_mul_of_nonneg_right hSqrtLe (Real.sqrt_nonneg _)
              _ = Real.sqrt |z - w| := one_mul _
          have hNN : 0 ≤ |z - w| ^ (1 / 2 : ℝ) := Real.rpow_nonneg (abs_nonneg _) _
          nlinarith only [hMVT, hDistLe, hMk, hNN]
    have hNorm := cutoff_littleHolder_norm_le (m := 3) ha_loc hab_supp hb_loc hLen_loc
      hBpow hMk (by positivity) hψm_cd hψm_per hψm_zero (hPow_bd m (by omega))
      hPhi_cd hPhi_bd hPhi_hol hLiftM
    exact hNorm.trans (le_max_right _ _)
  have hSmoothX : ContDiff ℝ (j : ℕ∞ω) (liftCircle L f_cut) :=
    (hf_cd.of_le (by simp))
  have hSmoothY : ContDiff ℝ (j : ℕ∞ω) (liftCircle L (G f_cut)) :=
    hG_cd.of_le (by exact_mod_cast le_rfl)
  obtain ⟨R, hR_bd, hJg, hLin⟩ :=
    AppG.ExteriorShift.analytic_littleHolder_shift_linearization (j := j) (by omega) ψ hg₀ hF_ana
      ((hg_cd.of_le (by simp)).contDiffAt) hF_zero Filter.EventuallyEq.rfl
      hSmoothX hSmoothY hShiftX hShiftY hB_ge1 hF_bd hLow
  have hEqY : iteratedDeriv j g 0 = y_f := by
    apply Subtype.ext; apply Subtype.ext; funext z
    obtain ⟨x, rfl⟩ := Quotient.exists_rep z
    change liftCircle L (iteratedDeriv j g 0).val x = liftCircle L y_f.val x
    rw [hJg x, hy_f x]
  rw [hEqY] at hLin
  exact ⟨R, hR_bd, hLin⟩

/-! ### Stage B2: Localized window bounds and drift absorption -/

private lemma littleHolder_mul_exists {L : ℝ} [Fact (0 < L)]
    {F v : LittleHolder L 2 (1 / 2)}
    (hF : ContDiff ℝ (3 : ℕ) (liftCircle L F.val))
    (hv : ContDiff ℝ (3 : ℕ) (liftCircle L v.val)) :
    ∃ p : LittleHolder L 2 (1 / 2), ∀ z : AddCircle L, p z = F z * v z := by
  have hCd : ContDiff ℝ (2 + 1 : ℕ) (fun x => liftCircle L F.val x * liftCircle L v.val x) :=
    hF.mul hv
  have hPer : Function.Periodic (fun x => liftCircle L F.val x * liftCircle L v.val x) L :=
    fun x => by
      dsimp only
      rw [liftCircle_periodic F.val x, liftCircle_periodic v.val x]
  obtain ⟨p, hp⟩ := littleHolderOfPeriodicContDiffSucc hCd hPer
  refine ⟨p, fun z => ?_⟩
  obtain ⟨x, rfl⟩ := Quotient.exists_rep z
  change liftCircle L p.val x = liftCircle L F.val x * liftCircle L v.val x
  rw [hp]

private lemma littleHolder_mul_norm_le {L : ℝ} [Fact (0 < L)]
    {F v p : LittleHolder L 2 (1 / 2)}
    (hMul : ∀ z : AddCircle L, p z = F z * v z) :
    ‖p‖ ≤ 26 * ‖F‖ * ‖v‖ := by
  have hF0 : ∀ z : ℝ, |circleJet L 0 F.val.val z| ≤ ‖F‖ := fun z =>
    AppG.ExteriorDriftInterpolation.abs_circleJet_le_littleHolder_norm F (by omega) z
  have hv2 : ∀ j ≤ 2, ∀ z : ℝ, |circleJet L j v.val.val z| ≤ ‖v‖ := fun j hj z =>
    AppG.ExteriorDriftInterpolation.abs_circleJet_le_littleHolder_norm v hj z
  have hB := AppG.ExteriorDriftProduct.norm_mul_orderTwo_le (α := 1 / 2)
    (by norm_num) (by norm_num) (norm_nonneg F) (norm_nonneg v) hF0 hv2 hMul
  linarith only [hB]

private lemma littleHolder_mul_continuousOn {L : ℝ} [Fact (0 < L)]
    {s_lo s_hi : ℝ} {F v p : ℝ → LittleHolder L 2 (1 / 2)}
    (hF_cont : ContinuousOn F (Icc s_lo s_hi))
    (hv_cont : ContinuousOn v (Icc s_lo s_hi))
    (hF_cd : ∀ s ∈ Icc s_lo s_hi, ContDiff ℝ (3 : ℕ) (liftCircle L (F s).val))
    (hv_cd : ∀ s ∈ Icc s_lo s_hi, ContDiff ℝ (3 : ℕ) (liftCircle L (v s).val))
    (hMul : ∀ s ∈ Icc s_lo s_hi, ∀ z : AddCircle L, p s z = F s z * v s z) :
    ContinuousOn p (Icc s_lo s_hi) := by
  rw [Metric.continuousOn_iff]
  intro s₀ hs₀ ε hε
  obtain ⟨BF, hBF⟩ := isCompact_Icc.exists_bound_of_continuousOn hF_cont.norm
  obtain ⟨Bv, hBv⟩ := isCompact_Icc.exists_bound_of_continuousOn hv_cont.norm
  let M : ℝ := max (max BF Bv) 1
  have hM : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hF_bd : ∀ s ∈ Icc s_lo s_hi, ‖F s‖ ≤ M := fun s hs => by
    have h1 := hBF s hs
    rw [Real.norm_eq_abs, abs_norm] at h1
    exact h1.trans ((le_max_left _ _).trans (le_max_left _ _))
  have hv_bd : ∀ s ∈ Icc s_lo s_hi, ‖v s‖ ≤ M := fun s hs => by
    have h1 := hBv s hs
    rw [Real.norm_eq_abs, abs_norm] at h1
    exact h1.trans ((le_max_right _ _).trans (le_max_left _ _))
  obtain ⟨δ₁, hδ₁, hF_mod⟩ :=
    Metric.continuousOn_iff.mp hF_cont s₀ hs₀ (ε / (52 * M)) (by positivity)
  obtain ⟨δ₂, hδ₂, hv_mod⟩ :=
    Metric.continuousOn_iff.mp hv_cont s₀ hs₀ (ε / (52 * M)) (by positivity)
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun s hs hDist => ?_⟩
  obtain ⟨q, hq⟩ := littleHolder_mul_exists (hF_cd s₀ hs₀) (hv_cd s hs)
  have hMul1 : ∀ z : AddCircle L, (p s - q) z = (F s - F s₀) z * v s z := fun z => by
    change p s z - q z = (F s z - F s₀ z) * v s z
    rw [hMul s hs z, hq z]
    ring
  have hMul2 : ∀ z : AddCircle L, (q - p s₀) z = F s₀ z * (v s - v s₀) z := fun z => by
    change q z - p s₀ z = F s₀ z * (v s z - v s₀ z)
    rw [hq z, hMul s₀ hs₀ z]
    ring
  have hN1 := littleHolder_mul_norm_le hMul1
  have hN2 := littleHolder_mul_norm_le hMul2
  have h1 : ‖F s - F s₀‖ < ε / (52 * M) := by
    simpa only [dist_eq_norm] using hF_mod s hs (hDist.trans_le (min_le_left _ _))
  have h2 : ‖v s - v s₀‖ < ε / (52 * M) := by
    simpa only [dist_eq_norm] using hv_mod s hs (hDist.trans_le (min_le_right _ _))
  have hT1 : 26 * ‖F s - F s₀‖ * ‖v s‖ < ε / 2 := by
    calc
      26 * ‖F s - F s₀‖ * ‖v s‖ ≤ 26 * ‖F s - F s₀‖ * M :=
        mul_le_mul_of_nonneg_left (hv_bd s hs) (by positivity)
      _ < 26 * (ε / (52 * M)) * M := by
        nlinarith only [h1, hM]
      _ = ε / 2 := by field_simp [hM.ne']; ring
  have hT2 : 26 * ‖F s₀‖ * ‖v s - v s₀‖ < ε / 2 := by
    calc
      26 * ‖F s₀‖ * ‖v s - v s₀‖ ≤ 26 * M * ‖v s - v s₀‖ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hF_bd s₀ hs₀) (by norm_num))
          (norm_nonneg _)
      _ < 26 * M * (ε / (52 * M)) := by
        nlinarith only [h2, hM]
      _ = ε / 2 := by field_simp [hM.ne']; ring
  rw [dist_eq_norm]
  calc
    ‖p s - p s₀‖ = ‖(p s - q) + (q - p s₀)‖ := by rw [sub_add_sub_cancel]
    _ ≤ ‖p s - q‖ + ‖q - p s₀‖ := norm_add_le _ _
    _ ≤ 26 * ‖F s - F s₀‖ * ‖v s‖ + 26 * ‖F s₀‖ * ‖v s - v s₀‖ := add_le_add hN1 hN2
    _ < ε / 2 + ε / 2 := add_lt_add hT1 hT2
    _ = ε := by ring

private lemma iteratedDeriv_deriv_time_comm {T : ℝ} (hT : 0 < T) {H : ℝ × ℝ → ℝ}
    (hH : ContDiffOn ℝ (↑(⊤ : ℕ∞)) H (Ioo 0 T ×ˢ Set.univ)) :
    ∀ m : ℕ,
      (∀ n : ℕ, ContDiffOn ℝ n
        (fun p : ℝ × ℝ => iteratedDeriv m (fun x => H (p.1, x)) p.2) (Ioo 0 T ×ˢ Set.univ)) ∧
      (∀ t ∈ Ioo 0 T, ∀ z : ℝ,
        HasDerivAt (fun τ => iteratedDeriv m (fun x => H (τ, x)) z)
          (iteratedDeriv m (fun x => deriv (fun τ => H (τ, x)) t) z) t) := by
  have _ := hT
  let U : Set (ℝ × ℝ) := Ioo 0 T ×ˢ Set.univ
  have hU_open : IsOpen U := isOpen_Ioo.prod isOpen_univ
  intro m
  induction m with
  | zero =>
    constructor
    · intro n
      have hSub : ContDiffOn ℝ n H U := hH.of_le (WithTop.coe_le_coe.mpr le_top)
      simpa only [iteratedDeriv_zero] using hSub
    · intro t ht z
      have hAt : DifferentiableAt ℝ (fun τ => H (τ, z)) t := by
        have hC : ContDiffOn ℝ 1 H U := hH.of_le (WithTop.coe_le_coe.mpr le_top)
        exact ((hC.differentiableOn one_ne_zero).differentiableAt
          (hU_open.mem_nhds ⟨ht, trivial⟩)).comp t
          (differentiableAt_id.prodMk (differentiableAt_const z))
      simpa only [iteratedDeriv_zero] using hAt.hasDerivAt
  | succ m ih =>
    let Fm : ℝ × ℝ → ℝ := fun p => iteratedDeriv m (fun x => H (p.1, x)) p.2
    have hFm_cd : ∀ n : ℕ, ContDiffOn ℝ n Fm U := ih.1
    have hFm_next : ∀ p : ℝ × ℝ, p ∈ U →
        iteratedDeriv (m + 1) (fun x => H (p.1, x)) p.2 = fderivWithin ℝ Fm U p (0, 1) := by
      intro p hp
      have hDiff : DifferentiableAt ℝ Fm p :=
        ((hFm_cd 1).differentiableOn one_ne_zero).differentiableAt (hU_open.mem_nhds hp)
      have hSlice : HasDerivAt (fun x => Fm (p.1, x)) (fderiv ℝ Fm p (0, 1)) p.2 := by
        have hP : HasDerivAt (fun x => (p.1, x)) (0, 1) p.2 := by
          simpa using (hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2)
        exact hDiff.hasFDerivAt.comp_hasDerivAt p.2 hP
      rw [iteratedDeriv_succ]
      change deriv (fun x => Fm (p.1, x)) p.2 = _
      rw [hSlice.deriv, fderivWithin_eq_fderiv (hU_open.uniqueDiffWithinAt hp) hDiff]
    have hCd : ∀ n : ℕ, ContDiffOn ℝ n
        (fun p : ℝ × ℝ => iteratedDeriv (m + 1) (fun x => H (p.1, x)) p.2) U := by
      intro n
      have hFd : ContDiffOn ℝ n (fderivWithin ℝ Fm U) U :=
        (hFm_cd (n + 1)).fderivWithin hU_open.uniqueDiffOn (le_rfl)
      have hApp : ContDiffOn ℝ n (fun p => fderivWithin ℝ Fm U p (0, 1)) U :=
        hFd.clm_apply contDiffOn_const
      exact hApp.congr (fun p hp => hFm_next p hp)
    refine ⟨hCd, fun t ht z => ?_⟩
    have hpU : (t, z) ∈ U := ⟨ht, trivial⟩
    have hFd1 : ContDiffOn ℝ 1 (fderivWithin ℝ Fm U) U :=
      (hFm_cd 2).fderivWithin hU_open.uniqueDiffOn le_rfl
    have hFd_eq : fderivWithin ℝ Fm U =ᶠ[𝓝 (t, z)] fderiv ℝ Fm := by
      filter_upwards [hU_open.mem_nhds hpU] with q hq
      exact fderivWithin_eq_fderiv (hU_open.uniqueDiffWithinAt hq)
        (((hFm_cd 1).differentiableOn one_ne_zero).differentiableAt (hU_open.mem_nhds hq))
    have hDiffAt_fd : DifferentiableAt ℝ (fderiv ℝ Fm) (t, z) :=
      ((hFd1.differentiableOn one_ne_zero).differentiableAt
        (hU_open.mem_nhds hpU)).congr_of_eventuallyEq hFd_eq.symm
    have hEq_tau : (fun τ => iteratedDeriv (m + 1) (fun x => H (τ, x)) z) =ᶠ[𝓝 t]
        fun τ => fderiv ℝ Fm (τ, z) (0, 1) := by
      have hMem : {τ : ℝ | τ ∈ Ioo 0 T} ∈ 𝓝 t := isOpen_Ioo.mem_nhds ht
      filter_upwards [hMem] with τ hτ
      have hDiffτ : DifferentiableAt ℝ Fm (τ, z) :=
        ((hFm_cd 1).differentiableOn one_ne_zero).differentiableAt
          (hU_open.mem_nhds ⟨hτ, trivial⟩)
      rw [hFm_next (τ, z) ⟨hτ, trivial⟩,
        fderivWithin_eq_fderiv (hU_open.uniqueDiffWithinAt ⟨hτ, trivial⟩) hDiffτ]
    have hDeriv_tau : HasDerivAt (fun τ => fderiv ℝ Fm (τ, z) (0, 1))
        (fderiv ℝ (fderiv ℝ Fm) (t, z) (1, 0) (0, 1)) t := by
      have hP : HasDerivAt (fun τ => (τ, z)) (1, 0) t := by
        simpa using (hasDerivAt_id t).prodMk (hasDerivAt_const t z)
      have hFdApp : HasFDerivAt (fun q => fderiv ℝ Fm q (0, 1))
          ((fderiv ℝ (fderiv ℝ Fm) (t, z)).flip (0, 1)) (t, z) := by
        simpa using hDiffAt_fd.hasFDerivAt.clm_apply (hasFDerivAt_const ((0 : ℝ), (1 : ℝ)) (t, z))
      simpa only [Function.comp_def, ContinuousLinearMap.flip_apply] using hFdApp.comp_hasDerivAt t hP
    have hAt2 : ContDiffAt ℝ 2 Fm (t, z) := (hFm_cd 2).contDiffAt (hU_open.mem_nhds hpU)
    have hSymm : fderiv ℝ (fderiv ℝ Fm) (t, z) (1, 0) (0, 1) =
        fderiv ℝ (fderiv ℝ Fm) (t, z) (0, 1) (1, 0) :=
      hAt2.isSymmSndFDerivAt (by norm_num) (1, 0) (0, 1)
    have hDeriv_x : HasDerivAt (fun x => fderiv ℝ Fm (t, x) (1, 0))
        (fderiv ℝ (fderiv ℝ Fm) (t, z) (0, 1) (1, 0)) z := by
      have hP : HasDerivAt (fun x => (t, x)) (0, 1) z := by
        simpa using (hasDerivAt_const z t).prodMk (hasDerivAt_id z)
      have hFdApp : HasFDerivAt (fun q => fderiv ℝ Fm q (1, 0))
          ((fderiv ℝ (fderiv ℝ Fm) (t, z)).flip (1, 0)) (t, z) := by
        simpa using hDiffAt_fd.hasFDerivAt.clm_apply (hasFDerivAt_const ((1 : ℝ), (0 : ℝ)) (t, z))
      simpa only [Function.comp_def, ContinuousLinearMap.flip_apply] using hFdApp.comp_hasDerivAt z hP
    have hEq_x : (fun x => fderiv ℝ Fm (t, x) (1, 0)) =
        fun x => iteratedDeriv m (fun u => deriv (fun τ => H (τ, u)) t) x := by
      ext x
      have hDiff_tx : DifferentiableAt ℝ Fm (t, x) :=
        ((hFm_cd 1).differentiableOn one_ne_zero).differentiableAt
          (hU_open.mem_nhds ⟨ht, trivial⟩)
      have hP : HasDerivAt (fun τ => (τ, x)) (1, 0) t := by
        simpa using (hasDerivAt_id t).prodMk (hasDerivAt_const t x)
      have hD := (hDiff_tx.hasFDerivAt.comp_hasDerivAt t hP).deriv
      change deriv (fun τ => iteratedDeriv m (fun u => H (τ, u)) x) t = _ at hD
      rw [← hD, (ih.2 t ht x).deriv]
    have hRhs : fderiv ℝ (fderiv ℝ Fm) (t, z) (0, 1) (1, 0) =
        iteratedDeriv (m + 1) (fun u => deriv (fun τ => H (τ, u)) t) z := by
      rw [iteratedDeriv_succ]
      change _ = deriv (fun x => iteratedDeriv m (fun u => deriv (fun τ => H (τ, u)) t) x) z
      rw [← hEq_x]
      exact hDeriv_x.deriv.symm
    rw [← hRhs, ← hSymm]
    exact hDeriv_tau.congr_of_eventuallyEq hEq_tau

private lemma periodic_bump_window_pair {L z_c ell : ℝ} (hL : 0 < L)
    (hell : 0 < ell) (hLen : 2 * ell < L / 2) :
    ∃ (ψ χ_loc : ℝ → ℝ) (ψ_lh : LittleHolder L 3 (1 / 2)),
      ContDiff ℝ (↑(⊤ : ℕ∞)) ψ ∧ Function.Periodic ψ L ∧
      (∀ z : ℝ, 0 ≤ ψ z ∧ ψ z ≤ 1) ∧
      (∀ z ∈ Icc (z_c - 5 * ell / 8) (z_c + 5 * ell / 8), ψ z = 1) ∧
      (∀ z ∈ Icc (z_c - ell) (z_c - ell + L),
        z ∉ Ioo (z_c - 3 * ell / 4) (z_c + 3 * ell / 4) → ψ z = 0) ∧
      liftCircle L ψ_lh.val = ψ ∧
      ContDiff ℝ (↑(⊤ : ℕ∞)) χ_loc ∧ Function.Periodic χ_loc L ∧
      (∀ z : ℝ, 0 ≤ χ_loc z ∧ χ_loc z ≤ 1) ∧
      (∀ z ∈ Icc (z_c - 3 * ell / 4) (z_c + 3 * ell / 4), χ_loc z = 1) ∧
      (∀ z ∈ Icc (z_c - ell) (z_c - ell + L),
        z ∉ Ioo (z_c - 15 * ell / 16) (z_c + 15 * ell / 16) → χ_loc z = 0) := by
  let _ : Fact (0 < L) := ⟨hL⟩
  obtain ⟨ψ, hψ_cd, hψ_per, hψ_bd, hψ_one, hψ_zero0⟩ :=
    periodic_bump_of_interval (L := L) (a₀ := z_c - 7 * ell / 8) (a₁ := z_c - 5 * ell / 8)
      (b₁ := z_c + 5 * ell / 8) (b₀ := z_c + 7 * ell / 8)
      hL (by linarith only [hell]) (by linarith only [hell]) (by linarith only [hell])
      (by linarith only [hLen, hL])
  have hψ_zero : ∀ z ∈ Icc (z_c - ell) (z_c - ell + L),
      z ∉ Ioo (z_c - 3 * ell / 4) (z_c + 3 * ell / 4) → ψ z = 0 := by
    intro z hz hzOut
    have hMidL : (z_c - 7 * ell / 8 + (z_c - 5 * ell / 8)) / 2 = z_c - 3 * ell / 4 := by ring
    have hMidR : (z_c + 5 * ell / 8 + (z_c + 7 * ell / 8)) / 2 = z_c + 3 * ell / 4 := by ring
    rcases le_or_gt (z_c - 7 * ell / 8) z with hGe | hLt
    · have hz' : z ∈ Icc (z_c - 7 * ell / 8) (z_c - 7 * ell / 8 + L) :=
        ⟨hGe, by linarith only [hz.2, hell]⟩
      rw [hMidL, hMidR] at hψ_zero0
      exact hψ_zero0 z hz' hzOut
    · have hzL : z + L ∈ Icc (z_c - 7 * ell / 8) (z_c - 7 * ell / 8 + L) :=
        ⟨by linarith only [hz.1, hLen, hell], by linarith only [hLt]⟩
      have hzL_out : z + L ∉ Ioo (z_c - 3 * ell / 4) (z_c + 3 * ell / 4) := fun h => by
        linarith only [h.2, hz.1, hLen, hell]
      rw [hMidL, hMidR] at hψ_zero0
      rw [← hψ_per z]
      exact hψ_zero0 (z + L) hzL hzL_out
  obtain ⟨ψ_lh, hψ_lh⟩ :=
    littleHolderOfPeriodicContDiffSucc (m := 3)
      (hψ_cd.of_le (WithTop.coe_le_coe.mpr le_top)) hψ_per
  obtain ⟨χ_loc, hχ_cd, hχ_per, hχ_bd, hχ_one0, hχ_zero0⟩ :=
    periodic_bump_of_interval (L := L) (a₀ := z_c - ell) (a₁ := z_c - 7 * ell / 8)
      (b₁ := z_c + 7 * ell / 8) (b₀ := z_c + ell)
      hL (by linarith only [hell]) (by linarith only [hell]) (by linarith only [hell])
      (by linarith only [hLen, hL])
  have hχ_one : ∀ z ∈ Icc (z_c - 3 * ell / 4) (z_c + 3 * ell / 4), χ_loc z = 1 :=
    fun z hz => hχ_one0 z ⟨by linarith only [hz.1, hell], by linarith only [hz.2, hell]⟩
  have hχ_zero : ∀ z ∈ Icc (z_c - ell) (z_c - ell + L),
      z ∉ Ioo (z_c - 15 * ell / 16) (z_c + 15 * ell / 16) → χ_loc z = 0 := by
    have hMidL : (z_c - ell + (z_c - 7 * ell / 8)) / 2 = z_c - 15 * ell / 16 := by ring
    have hMidR : (z_c + 7 * ell / 8 + (z_c + ell)) / 2 = z_c + 15 * ell / 16 := by ring
    rw [hMidL, hMidR] at hχ_zero0
    exact hχ_zero0
  exact ⟨ψ, χ_loc, ψ_lh, hψ_cd, hψ_per, hψ_bd, hψ_one, hψ_zero, hψ_lh,
    hχ_cd, hχ_per, hχ_bd, hχ_one, hχ_zero⟩

private lemma holder_half_of_deriv_bound {a b M : ℝ} (hM : 0 ≤ M) {φ : ℝ → ℝ}
    (hDiff : ∀ x ∈ Icc a b, DifferentiableAt ℝ φ x)
    (hBd0 : ∀ x ∈ Icc a b, |φ x| ≤ M)
    (hBd1 : ∀ x ∈ Icc a b, |deriv φ x| ≤ M) :
    ∀ z ∈ Icc a b, ∀ w ∈ Icc a b, |φ z - φ w| ≤ (2 * M) * dist z w ^ (1 / 2 : ℝ) := by
  intro z hz w hw
  have hSlope : ∀ x ∈ Icc a b, ‖deriv φ x‖ ≤ M := fun x hx => by
    simpa only [Real.norm_eq_abs] using hBd1 x hx
  have hMVT : |φ z - φ w| ≤ M * |z - w| := by
    simpa only [Real.norm_eq_abs] using
      Convex.norm_image_sub_le_of_norm_deriv_le (s := Icc a b) (f := φ)
        hDiff hSlope (convex_Icc a b) hw hz
  rw [Real.dist_eq]
  rcases le_or_gt (1 : ℝ) |z - w| with hBig | hSmall
  · have hRpow : (1 : ℝ) ≤ |z - w| ^ (1 / 2 : ℝ) := Real.one_le_rpow hBig (by norm_num)
    have hTri : |φ z - φ w| ≤ 2 * M := (abs_sub _ _).trans (by linarith only [hBd0 z hz, hBd0 w hw])
    nlinarith only [hTri, hRpow, hM]
  · have hSqrtLe : Real.sqrt |z - w| ≤ 1 := Real.sqrt_le_one.mpr hSmall.le
    have hDistLe : |z - w| ≤ |z - w| ^ (1 / 2 : ℝ) := by
      rw [← Real.sqrt_eq_rpow]
      calc
        |z - w| = Real.sqrt |z - w| * Real.sqrt |z - w| :=
          (Real.mul_self_sqrt (abs_nonneg _)).symm
        _ ≤ 1 * Real.sqrt |z - w| := mul_le_mul_of_nonneg_right hSqrtLe (Real.sqrt_nonneg _)
        _ = Real.sqrt |z - w| := one_mul _
    have hNN : 0 ≤ |z - w| ^ (1 / 2 : ℝ) := Real.rpow_nonneg (abs_nonneg _) _
    nlinarith only [hMVT, hDistLe, hM, hNN]

/-- Uniform window constants independent of `ν`, `d`, `t`, and `M_loc`. -/
private lemma exterior_window_cutoff_bound {L : ℝ} [Fact (0 < L)]
    (hS07_2 : S07.Lemma02Statement.statement)
    {G : LittleHolder L 3 (1 / 2) → LittleHolder L 2 (1 / 2)}
    (hG_rep : S07.Lemma03Statement.RepresentsStokesGraphVelocity 1 1 (1 / 2) G)
    {K_prof : Set (LittleHolder L 3 (1 / 2))} (hK_comp : IsCompact K_prof)
    {c_min R_max M_k M_w : ℝ} (hc_min : 0 < c_min) (hMk : 0 ≤ M_k) (hMw : 0 ≤ M_w)
    (hK_band : ∀ v ∈ K_prof, ∀ z : AddCircle L, c_min ≤ v z ∧ v z ≤ R_max)
    {k : ℕ} (hk5 : 5 ≤ k)
    {z_c ell : ℝ} (hell : 0 < ell) (hLen : 2 * ell < L / 2) :
    ∃ (ψ χ_loc : ℝ → ℝ) (ψ_lh : LittleHolder L 3 (1 / 2)) (C_block : ℝ),
      0 ≤ C_block ∧
      ContDiff ℝ (↑(⊤ : ℕ∞)) ψ ∧ Function.Periodic ψ L ∧
      (∀ z : ℝ, 0 ≤ ψ z ∧ ψ z ≤ 1) ∧
      (∀ z ∈ Icc (z_c - 5 * ell / 8) (z_c + 5 * ell / 8), ψ z = 1) ∧
      (∀ z ∈ Icc (z_c - ell) (z_c - ell + L),
        z ∉ Ioo (z_c - 3 * ell / 4) (z_c + 3 * ell / 4) → ψ z = 0) ∧
      liftCircle L ψ_lh.val = ψ ∧
      ContDiff ℝ (↑(⊤ : ℕ∞)) χ_loc ∧ Function.Periodic χ_loc L ∧
      (∀ z : ℝ, 0 ≤ χ_loc z ∧ χ_loc z ≤ 1) ∧
      (∀ z ∈ Icc (z_c - 3 * ell / 4) (z_c + 3 * ell / 4), χ_loc z = 1) ∧
      (∀ z ∈ Icc (z_c - ell) (z_c - ell + L),
        z ∉ Ioo (z_c - 15 * ell / 16) (z_c + 15 * ell / 16) → χ_loc z = 0) ∧
      (∀ (f_s : LittleHolder L 3 (1 / 2)) (w_r_s w_z_s : ℝ → ℝ),
        f_s ∈ K_prof →
        ContDiff ℝ (↑(⊤ : ℕ∞)) (liftCircle L f_s.val) →
        ContDiff ℝ (k - 1 : ℕ) (liftCircle L (G f_s).val) →
        (∀ i ≤ k, ∀ z ∈ Icc (z_c - ell) (z_c + ell),
          |iteratedDeriv i (liftCircle L f_s.val) z| ≤ M_k) →
        (∀ z ∈ Icc (z_c - ell) (z_c + ell), ∀ w ∈ Icc (z_c - ell) (z_c + ell),
          |iteratedDeriv k (liftCircle L f_s.val) z -
            iteratedDeriv k (liftCircle L f_s.val) w| ≤ M_k * dist z w ^ (1 / 2 : ℝ)) →
        ContDiffOn ℝ k w_r_s (Ioo (z_c - ell) (z_c + ell)) →
        ContDiffOn ℝ k w_z_s (Ioo (z_c - ell) (z_c + ell)) →
        (∀ i ≤ k, ∀ z ∈ Icc (z_c - ell) (z_c + ell),
          |iteratedDeriv i w_r_s z| ≤ M_w ∧ |iteratedDeriv i w_z_s z| ≤ M_w) →
        (∀ z ∈ Icc (z_c - ell) (z_c + ell), ∀ w ∈ Icc (z_c - ell) (z_c + ell),
          |iteratedDeriv k w_r_s z - iteratedDeriv k w_r_s w| ≤ M_w * dist z w ^ (1 / 2 : ℝ) ∧
          |iteratedDeriv k w_z_s z - iteratedDeriv k w_z_s w| ≤ M_w * dist z w ^ (1 / 2 : ℝ)) →
        (∀ F_loc : LittleHolder L 2 (1 / 2),
          liftCircle L F_loc.val =
            cutoffPeriodicFun (z_c - ell) L Fact.out χ_loc (fun x => w_z_s x - w_z_s z_c) →
          ‖F_loc‖ ≤ C_block ∧ ∀ z : ℝ, |liftCircle L F_loc.val z| ≤ M_w * ell) ∧
        (∀ y_s : LittleHolder L 3 (1 / 2),
          liftCircle L y_s.val =
            cutoffPeriodicFun (z_c - ell) L Fact.out (fun x => ψ x ^ (k - 2))
              (iteratedDeriv (k - 2) (liftCircle L f_s.val)) →
          ‖S07.Prop01AxialDerivative.lowerAxialOrder (Fact.out : 0 < L)
              (by norm_num) (by norm_num) y_s‖ ≤ C_block ∧
          ∃ R_shift : LittleHolder L 2 (1 / 2),
            ‖R_shift‖ ≤ C_block ∧
            ∀ z : ℝ, ψ z ^ (k - 2) * iteratedDeriv (k - 2) (liftCircle L (G f_s).val) z =
              liftCircle L (fderiv ℝ G f_s y_s).val z + liftCircle L R_shift.val z) ∧
        (∀ G_wr : LittleHolder L 2 (1 / 2),
          liftCircle L G_wr.val =
            cutoffPeriodicFun (z_c - ell) L Fact.out (fun x => ψ x ^ (k - 2))
              (iteratedDeriv (k - 2) w_r_s) →
          ‖G_wr‖ ≤ C_block) ∧
        (∀ q ≤ k - 2, ∀ u : LittleHolder L 2 (1 / 2),
          liftCircle L u.val = cutoffPeriodicFun (z_c - ell) L Fact.out χ_loc (iteratedDeriv q w_z_s) →
          ‖u‖ ≤ C_block) ∧
        (∀ q ≤ k - 2, ∀ v : LittleHolder L 2 (1 / 2),
          liftCircle L v.val =
            cutoffPeriodicFun (z_c - ell) L Fact.out (fun x => ψ x ^ (k - 2))
              (iteratedDeriv q (liftCircle L f_s.val)) →
          ‖v‖ ≤ C_block) ∧
        (∀ v_d : LittleHolder L 2 (1 / 2),
          liftCircle L v_d.val =
            cutoffPeriodicFun (z_c - ell) L Fact.out (fun x => deriv (fun y => ψ y ^ (k - 2)) x)
              (iteratedDeriv (k - 2) (liftCircle L f_s.val)) →
          ‖v_d‖ ≤ C_block)) := by
  have hL : 0 < L := Fact.out
  let a_loc : ℝ := z_c - ell
  let b_loc : ℝ := z_c + ell
  let a_supp : ℝ := z_c - 3 * ell / 4
  let b_supp : ℝ := z_c + 3 * ell / 4
  let a_supp_chi : ℝ := z_c - 15 * ell / 16
  let b_supp_chi : ℝ := z_c + 15 * ell / 16
  have ha_loc_chi : a_loc < a_supp_chi := by dsimp only [a_loc, a_supp_chi]; linarith only [hell]
  have ha_chi_supp : a_supp_chi < a_supp := by dsimp only [a_supp_chi, a_supp]; linarith only [hell]
  have hab_supp : a_supp < b_supp := by dsimp only [a_supp, b_supp]; linarith only [hell]
  have hb_supp_chi : b_supp < b_supp_chi := by dsimp only [b_supp, b_supp_chi]; linarith only [hell]
  have hb_chi_loc : b_supp_chi < b_loc := by dsimp only [b_supp_chi, b_loc]; linarith only [hell]
  have ha_loc_supp : a_loc < a_supp := ha_loc_chi.trans ha_chi_supp
  have hb_supp_loc : b_supp < b_loc := hb_supp_chi.trans hb_chi_loc
  have hLen_loc : b_loc - a_loc < L / 2 := by
    dsimp only [a_loc, b_loc]; linarith only [hLen]
  let j : ℕ := k - 2
  have hj3 : 3 ≤ j := by omega
  have hj_add : j + 2 = k := by omega
  obtain ⟨ψ, χ_loc, ψ_lh, hψ_cd, hψ_per, hψ_bd, hψ_one, hψ_zero, hψ_lh,
      hχ_cd, hχ_per, hχ_bd, hχ_one, hχ_zero⟩ :=
    periodic_bump_window_pair hL hell hLen
  have hPow_each : ∀ m : Fin (j + 1), ∃ Bm ≥ 0, ∀ i ≤ 4, ∀ z : ℝ,
      |iteratedDeriv i (fun x => ψ x ^ m.1) z| ≤ Bm := fun m => by
    have hCd : ContDiff ℝ (↑(⊤ : ℕ∞)) (fun x => ψ x ^ m.1) := hψ_cd.pow m.1
    have hPer : Function.Periodic (fun x => ψ x ^ m.1) L := fun x => by
      dsimp only; rw [hψ_per x]
    exact exterior_bump_uniform_bounds hL hCd hPer 4
  choose Bm hBm0 hBm_le using hPow_each
  let B_pow0 : ℝ := (Finset.univ.image Bm).max' (Finset.univ_nonempty.image _)
  have hBpow0_nn : 0 ≤ B_pow0 :=
    (hBm0 0).trans (Finset.le_max' _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ 0)))
  obtain ⟨B_chi, hBchi_nn, hBchi_le⟩ := exterior_bump_uniform_bounds hL hχ_cd hχ_per 4
  let ψd : ℝ → ℝ := fun x => deriv (fun y => ψ y ^ j) x
  have hψd_cd : ContDiff ℝ (↑(⊤ : ℕ∞)) ψd := by
    have hPow_cd : ContDiff ℝ (↑(⊤ : ℕ∞)) (fun y => ψ y ^ j) := hψ_cd.pow j
    have hPer_pow : ∀ n : ℕ, ContDiff ℝ n ψd := fun n => by
      have h : ContDiff ℝ (n + 1 : ℕ) (fun y => ψ y ^ j) :=
        hPow_cd.of_le (WithTop.coe_le_coe.mpr le_top)
      exact (contDiff_nat_iff_iteratedDeriv (n := n)).mpr
        ⟨fun i hi => by
          have hEq : iteratedDeriv i ψd = iteratedDeriv (i + 1) (fun y => ψ y ^ j) := by
            ext x; simp only [ψd, iteratedDeriv_eq_iterate, Function.iterate_succ_apply]
          rw [hEq]
          exact h.continuous_iteratedDeriv (i + 1) (by exact_mod_cast Nat.succ_le_succ hi),
        fun i hi => by
          have hEq : iteratedDeriv i ψd = iteratedDeriv (i + 1) (fun y => ψ y ^ j) := by
            ext x; simp only [ψd, iteratedDeriv_eq_iterate, Function.iterate_succ_apply]
          rw [hEq]
          exact h.differentiable_iteratedDeriv (i + 1) (by exact_mod_cast Nat.succ_lt_succ hi)⟩
    exact contDiff_iff_contDiffAt.mpr fun x =>
      contDiffAt_infty.mpr fun n => (hPer_pow n).contDiffAt
  have hψd_per : Function.Periodic ψd L := fun x => by
    have hEq : (fun y => ψ (y + L) ^ j) = fun y => ψ y ^ j := funext fun y => by rw [hψ_per y]
    change deriv (fun y => ψ y ^ j) (x + L) = deriv (fun y => ψ y ^ j) x
    rw [← deriv_comp_add_const (fun y => ψ y ^ j) L x, hEq]
  have hψd_zero : ∀ z ∈ Icc a_loc (a_loc + L), z ∉ Ioo a_supp b_supp → ψd z = 0 := by
    intro z hz hzOut
    have hDiffψ : DifferentiableAt ℝ ψ z :=
      (hψ_cd.of_le (WithTop.coe_le_coe.mpr le_top : (1 : ℕ∞ω) ≤ (⊤ : ℕ∞))).differentiable
        one_ne_zero z
    have hEq : ψd z = (j : ℝ) * ψ z ^ (j - 1) * deriv ψ z := by
      have hPow : deriv (fun y => ψ y ^ j) z = (j : ℝ) * ψ z ^ (j - 1) * deriv ψ z :=
        (hDiffψ.hasDerivAt.pow j).deriv
      exact hPow
    rw [hEq, hψ_zero z hz hzOut, zero_pow (by omega : j - 1 ≠ 0), mul_zero, zero_mul]
  obtain ⟨B_d, hBd_nn, hBd_le⟩ := exterior_bump_uniform_bounds hL hψd_cd hψd_per 4
  let B_pow : ℝ := max B_pow0 (max B_chi B_d)
  have hBpow_nn : 0 ≤ B_pow := hBpow0_nn.trans (le_max_left _ _)
  have hPow_bd : ∀ m ≤ j, ∀ i ≤ 4, ∀ z : ℝ, |iteratedDeriv i (fun x => ψ x ^ m) z| ≤ B_pow := by
    intro m hm i hi z
    let mF : Fin (j + 1) := ⟨m, by omega⟩
    exact (hBm_le mF i hi z).trans
      ((Finset.le_max' _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ mF))).trans (le_max_left _ _))
  have hChi_bd : ∀ i ≤ 4, ∀ z : ℝ, |iteratedDeriv i χ_loc z| ≤ B_pow := fun i hi z =>
    (hBchi_le i hi z).trans ((le_max_left _ _).trans (le_max_right _ _))
  have hPsid_bd : ∀ i ≤ 4, ∀ z : ℝ, |iteratedDeriv i ψd z| ≤ B_pow := fun i hi z =>
    (hBd_le i hi z).trans ((le_max_right _ _).trans (le_max_right _ _))
  obtain ⟨A_shift, hA_nn, hA_pack⟩ :=
    Theorem01ExteriorLocal.compact_shift_analytic_package (L := L) hS07_2 hG_rep hK_comp
      hc_min (fun v hv z => (hK_band v hv z).1) ψ_lh j
  obtain ⟨C_rem, hCrem_nn, hRem_spec⟩ :=
    exterior_window_shift_remainder hc_min hMk hBpow_nn hG_rep ha_loc_supp hab_supp hb_supp_loc
      hLen_loc hψ_cd hψ_per hψ_zero ψ_lh hψ_lh hj3 hPow_bd hK_band hA_nn hA_pack
  let C2_sum : ℝ := ∑ i ∈ Finset.range 3, ((2 : ℕ).choose i : ℝ)
  let M_all : ℝ := max (2 * M_k) (2 * M_w)
  have hMall_nn : 0 ≤ M_all := by positivity
  let C_norm : ℝ := 3 * (C2_sum * B_pow * M_all) + C2_sum * (2 * B_pow * M_all + B_pow * (2 * M_all + M_all))
  let C_block : ℝ := max C_rem C_norm
  refine ⟨ψ, χ_loc, ψ_lh, C_block, hCrem_nn.trans (le_max_left _ _),
    hψ_cd, hψ_per, hψ_bd, hψ_one, hψ_zero, hψ_lh,
    hχ_cd, hχ_per, hχ_bd, hχ_one, hχ_zero, ?_⟩
  intro f_s w_r_s w_z_s hf_mem hf_cd hG_cd hf_bd hf_hol hwr_cd hwz_cd hwrz_bd hwrz_hol
  have hψj_cd : ContDiff ℝ (↑(⊤ : ℕ∞)) (fun x => ψ x ^ j) := hψ_cd.pow j
  have hψj_per : Function.Periodic (fun x => ψ x ^ j) L := fun x => by
    dsimp only; rw [hψ_per x]
  have hψj_zero : ∀ z ∈ Icc a_loc (a_loc + L), z ∉ Ioo a_supp b_supp → ψ z ^ j = 0 :=
    fun z hz hzOut => by rw [hψ_zero z hz hzOut, zero_pow (by omega : j ≠ 0)]
  have hψj_bd : ∀ i ≤ 3, ∀ z : ℝ, |iteratedDeriv i (fun x => ψ x ^ j) z| ≤ B_pow :=
    fun i hi => hPow_bd j le_rfl i (by omega)
  have hMk_all : M_k ≤ M_all := by
    dsimp only [M_all]; linarith only [le_max_left (2 * M_k) (2 * M_w), hMk]
  have h2Mk_all : 2 * M_k ≤ M_all := le_max_left _ _
  have hMw_all : M_w ≤ M_all := by
    dsimp only [M_all]; linarith only [le_max_right (2 * M_k) (2 * M_w), hMw]
  have h2Mw_all : 2 * M_w ≤ M_all := le_max_right _ _
  have hBlock_le : ∀ {φ : ℝ → ℝ} {χ' : ℝ → ℝ} {a_s b_s : ℝ}
      (ha' : a_loc < a_s) (hab' : a_s < b_s) (hb' : b_s < b_loc)
      (hχ'_cd : ContDiff ℝ (↑(⊤ : ℕ∞)) χ') (hχ'_per : Function.Periodic χ' L)
      (hχ'_zero : ∀ z ∈ Icc a_loc (a_loc + L), z ∉ Ioo a_s b_s → χ' z = 0)
      (hχ'_bd : ∀ i ≤ 3, ∀ z : ℝ, |iteratedDeriv i χ' z| ≤ B_pow)
      (hφ_cd : ContDiffOn ℝ 2 φ (Ioo a_loc b_loc))
      (hφ_bd : ∀ i ≤ 2, ∀ z ∈ Icc a_s b_s, |iteratedDeriv i φ z| ≤ M_all)
      (hφ_hol : ∀ z ∈ Icc a_s b_s, ∀ w ∈ Icc a_s b_s,
        |iteratedDeriv 2 φ z - iteratedDeriv 2 φ w| ≤ M_all * dist z w ^ (1 / 2 : ℝ))
      {u : LittleHolder L 2 (1 / 2)}
      (hu : liftCircle L u.val = cutoffPeriodicFun a_loc L Fact.out χ' φ),
      ‖u‖ ≤ C_block := by
    intro φ χ' a_s b_s ha' hab' hb' hχ'_cd hχ'_per hχ'_zero hχ'_bd hφ_cd hφ_bd hφ_hol u hu
    have hNorm := cutoff_littleHolder_norm_le (m := 2) ha' hab' hb' hLen_loc
      hBpow_nn hMall_nn hMall_nn hχ'_cd hχ'_per hχ'_zero hχ'_bd hφ_cd hφ_bd hφ_hol hu
    calc
      ‖u‖ ≤ 3 * (C2_sum * B_pow * M_all) + C2_sum * (2 * B_pow * M_all + B_pow * (2 * M_all + M_all)) := by
        simpa only [C2_sum, Nat.reduceAdd, show ((2 : ℕ) : ℝ) + 1 = 3 by norm_num] using hNorm
      _ ≤ C_block := le_max_right _ _
  have hSub_chi_loc : Icc a_supp_chi b_supp_chi ⊆ Ioo a_loc b_loc := fun x hx =>
    ⟨ha_loc_chi.trans_le hx.1, hx.2.trans_lt hb_chi_loc⟩
  have hSub_chi_icc : Icc a_supp_chi b_supp_chi ⊆ Icc a_loc b_loc := fun x hx =>
    ⟨(hSub_chi_loc hx).1.le, (hSub_chi_loc hx).2.le⟩
  have hSub_supp_icc : Icc a_supp b_supp ⊆ Icc a_loc b_loc := fun x hx =>
    ⟨ha_loc_supp.trans_le hx.1 |>.le, (hx.2.trans_lt hb_supp_loc).le⟩
  have hContDiffOn_iter : ∀ {φ : ℝ → ℝ} {q : ℕ},
      ContDiffOn ℝ (q + 2 : ℕ) φ (Ioo a_loc b_loc) →
      ContDiffOn ℝ 2 (iteratedDeriv q φ) (Ioo a_loc b_loc) := by
    intro φ q hCd
    have hEqQ : EqOn (iteratedDeriv q φ) (iteratedDerivWithin q φ (Ioo a_loc b_loc)) (Ioo a_loc b_loc) :=
      fun x hx => (iteratedDerivWithin_eq_iteratedDeriv isOpen_Ioo.uniqueDiffOn
        ((hCd.of_le (by exact_mod_cast (by omega : q ≤ q + 2))).contDiffAt
          (isOpen_Ioo.mem_nhds hx)) hx).symm
    have hSub : ∀ m : ℕ, EqOn (iteratedDerivWithin m (iteratedDeriv q φ) (Ioo a_loc b_loc))
        (iteratedDerivWithin (m + q) φ (Ioo a_loc b_loc)) (Ioo a_loc b_loc) := by
      intro m
      induction m with
      | zero => simpa only [iteratedDerivWithin_zero, zero_add] using hEqQ
      | succ m ih =>
        intro x hx
        rw [show m + 1 + q = (m + q) + 1 by omega]
        exact (congrFun iteratedDerivWithin_succ x).trans
          ((derivWithin_congr ih (ih hx)).trans (congrFun iteratedDerivWithin_succ x).symm)
    obtain ⟨hC, hD⟩ := (contDiffOn_nat_iff_continuousOn_differentiableOn_deriv (n := q + 2)
      isOpen_Ioo.uniqueDiffOn).mp hCd
    refine (contDiffOn_nat_iff_continuousOn_differentiableOn_deriv (n := 2)
      isOpen_Ioo.uniqueDiffOn).mpr ⟨fun m hm => ?_, fun m hm => ?_⟩
    · exact (hC (m + q) (by omega)).congr fun x hx => hSub m hx
    · exact (hD (m + q) (by omega)).congr fun x hx => hSub m hx
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- (a) F_loc
    intro F_loc hF_loc
    have hPhi_cd : ContDiffOn ℝ 2 (fun x => w_z_s x - w_z_s z_c) (Ioo a_loc b_loc) :=
      (hwz_cd.of_le (by exact_mod_cast (by omega : 2 ≤ k))).sub contDiffOn_const
    have hPhi_bd : ∀ i ≤ 2, ∀ z ∈ Icc a_supp_chi b_supp_chi,
        |iteratedDeriv i (fun x => w_z_s x - w_z_s z_c) z| ≤ M_all := by
      intro i hi z hz
      rcases i with _ | i
      · simp only [iteratedDeriv_zero]
        have hz_c : z_c ∈ Icc a_loc b_loc :=
          ⟨by dsimp only [a_loc]; linarith only [hell], by dsimp only [b_loc]; linarith only [hell]⟩
        calc
          |w_z_s z - w_z_s z_c| ≤ |w_z_s z| + |w_z_s z_c| := abs_sub _ _
          _ ≤ M_w + M_w := add_le_add (hwrz_bd 0 (by omega) z (hSub_chi_icc hz)).2
              (hwrz_bd 0 (by omega) z_c hz_c).2
          _ ≤ M_all := by linarith only [h2Mw_all]
      · have hEq : iteratedDeriv (i + 1) (fun x => w_z_s x - w_z_s z_c) z =
            iteratedDeriv (i + 1) w_z_s z := by
          have hSub : (fun x => w_z_s x - w_z_s z_c) = fun x => w_z_s x + (- w_z_s z_c) := by
            ext x; ring
          rw [hSub, iteratedDeriv_eq_iterate, iteratedDeriv_eq_iterate]
          simp only [Function.iterate_succ_apply, deriv_add_const']
        rw [hEq]
        exact (hwrz_bd (i + 1) (by omega) z (hSub_chi_icc hz)).2.trans hMw_all
    have hPhi_hol : ∀ z ∈ Icc a_supp_chi b_supp_chi, ∀ w ∈ Icc a_supp_chi b_supp_chi,
        |iteratedDeriv 2 (fun x => w_z_s x - w_z_s z_c) z -
          iteratedDeriv 2 (fun x => w_z_s x - w_z_s z_c) w| ≤ M_all * dist z w ^ (1 / 2 : ℝ) := by
      have hEq2 : ∀ x, iteratedDeriv 2 (fun y => w_z_s y - w_z_s z_c) x = iteratedDeriv 2 w_z_s x :=
        fun x => by
          have hSub : (fun y => w_z_s y - w_z_s z_c) = fun y => w_z_s y + (- w_z_s z_c) := by
            ext y; ring
          rw [hSub, iteratedDeriv_eq_iterate, iteratedDeriv_eq_iterate]
          simp only [Function.iterate_succ_apply, Function.iterate_zero_apply, deriv_add_const']
      intro z hz w hw
      rw [hEq2 z, hEq2 w]
      have hDiff2 : ∀ x ∈ Icc a_supp_chi b_supp_chi,
          DifferentiableAt ℝ (iteratedDeriv 2 w_z_s) x := fun x hx =>
        ((hContDiffOn_iter (q := 2)
          (hwz_cd.of_le (by exact_mod_cast (by omega : 4 ≤ k)))).differentiableOn
          (by norm_num)).differentiableAt (isOpen_Ioo.mem_nhds (hSub_chi_loc hx))
      have hBd20 : ∀ x ∈ Icc a_supp_chi b_supp_chi, |iteratedDeriv 2 w_z_s x| ≤ M_w := fun x hx =>
        (hwrz_bd 2 (by omega) x (hSub_chi_icc hx)).2
      have hBd21 : ∀ x ∈ Icc a_supp_chi b_supp_chi, |deriv (iteratedDeriv 2 w_z_s) x| ≤ M_w :=
        fun x hx => by
          rw [← iteratedDeriv_succ]
          exact (hwrz_bd 3 (by omega) x (hSub_chi_icc hx)).2
      exact (holder_half_of_deriv_bound hMw hDiff2 hBd20 hBd21 z hz w hw).trans
        (mul_le_mul_of_nonneg_right h2Mw_all (Real.rpow_nonneg dist_nonneg _))
    refine ⟨hBlock_le ha_loc_chi (ha_chi_supp.trans (hab_supp.trans hb_supp_chi)) hb_chi_loc
      hχ_cd hχ_per hχ_zero (fun i hi => hChi_bd i (by omega)) hPhi_cd hPhi_bd hPhi_hol hF_loc,
      fun z => ?_⟩
    let y₀ : ℝ := a_loc + toIcoMod hL 0 (z - a_loc)
    have hy₀_ico : y₀ ∈ Ico a_loc (a_loc + L) :=
      ⟨by linarith only [(toIcoMod_mem_Ico' hL (z - a_loc)).1],
       by linarith only [(toIcoMod_mem_Ico' hL (z - a_loc)).2]⟩
    have hz_eq : y₀ + toIcoDiv hL 0 (z - a_loc) • L = z := by
      have h := toIcoMod_add_toIcoDiv_zsmul hL 0 (z - a_loc); dsimp only [y₀]; linarith only [h]
    have hPerF : Function.Periodic (liftCircle L F_loc.val) L := liftCircle_periodic F_loc.val
    rw [← hz_eq, hPerF.zsmul, hF_loc, cutoffPeriodicFun_eq_on_Ico hL _ _ hy₀_ico]
    by_cases hyIn : y₀ ∈ Ioo a_supp_chi b_supp_chi
    · have hyIcc : y₀ ∈ Icc a_supp_chi b_supp_chi := ⟨hyIn.1.le, hyIn.2.le⟩
      have hz_c_mem : z_c ∈ Icc a_supp_chi b_supp_chi :=
        ⟨by dsimp only [a_supp_chi]; linarith only [hell],
         by dsimp only [b_supp_chi]; linarith only [hell]⟩
      have hDiffW : ∀ x ∈ Icc a_supp_chi b_supp_chi, DifferentiableAt ℝ w_z_s x := fun x hx =>
        (hwz_cd.differentiableOn (by exact_mod_cast (by omega : k ≠ 0))).differentiableAt
          (isOpen_Ioo.mem_nhds (hSub_chi_loc hx))
      have hSlopeW : ∀ x ∈ Icc a_supp_chi b_supp_chi, ‖deriv w_z_s x‖ ≤ M_w := fun x hx => by
        rw [Real.norm_eq_abs, ← iteratedDeriv_one]
        exact (hwrz_bd 1 (by omega) x (hSub_chi_icc hx)).2
      have hMVT : |w_z_s y₀ - w_z_s z_c| ≤ M_w * |y₀ - z_c| := by
        simpa only [Real.norm_eq_abs] using
          Convex.norm_image_sub_le_of_norm_deriv_le (s := Icc a_supp_chi b_supp_chi)
            (f := w_z_s) hDiffW hSlopeW (convex_Icc _ _) hz_c_mem hyIcc
      have hDistEll : |y₀ - z_c| ≤ ell := abs_le.mpr
        ⟨by dsimp only [a_supp_chi] at hyIn; linarith only [hyIn.1, hell],
         by dsimp only [b_supp_chi] at hyIn; linarith only [hyIn.2, hell]⟩
      have hProd : |χ_loc y₀ * (w_z_s y₀ - w_z_s z_c)| ≤ 1 * (M_w * ell) := by
        rw [abs_mul]
        exact mul_le_mul (abs_le.mpr ⟨by linarith only [(hχ_bd y₀).1], (hχ_bd y₀).2⟩)
          (hMVT.trans (mul_le_mul_of_nonneg_left hDistEll hMw)) (abs_nonneg _) zero_le_one
      simpa only [one_mul] using hProd
    · rw [hχ_zero y₀ (Ico_subset_Icc_self hy₀_ico) hyIn, zero_mul, abs_zero]
      exact mul_nonneg hMw hell.le
  · -- (b) & (c): y_s and R_shift
    intro y_s hy_s
    have hj_eq : j = k - 2 := rfl
    have hy_low_lift : liftCircle L (S07.Prop01AxialDerivative.lowerAxialOrder (Fact.out : 0 < L)
          (by norm_num) (by norm_num) y_s).val =
        cutoffPeriodicFun a_loc L Fact.out (fun x => ψ x ^ j) (iteratedDeriv j (liftCircle L f_s.val)) :=
      hy_s
    have hPhi_cd : ContDiffOn ℝ 2 (iteratedDeriv j (liftCircle L f_s.val)) (Ioo a_loc b_loc) := by
      refine ((contDiff_nat_iff_iteratedDeriv (𝕜 := ℝ) (n := 2)).mpr ⟨fun i _ => ?_, fun i _ => ?_⟩).contDiffOn
      · have hEq : iteratedDeriv i (iteratedDeriv j (liftCircle L f_s.val)) =
            iteratedDeriv (i + j) (liftCircle L f_s.val) := by
          ext x; simp only [iteratedDeriv_eq_iterate, Function.iterate_add_apply]
        rw [hEq]
        exact hf_cd.continuous_iteratedDeriv (i + j) (WithTop.coe_le_coe.mpr le_top)
      · have hEq : iteratedDeriv i (iteratedDeriv j (liftCircle L f_s.val)) =
            iteratedDeriv (i + j) (liftCircle L f_s.val) := by
          ext x; simp only [iteratedDeriv_eq_iterate, Function.iterate_add_apply]
        rw [hEq]
        have hf_ij1 : ContDiff ℝ (i + j + 1 : ℕ) (liftCircle L f_s.val) :=
          hf_cd.of_le (WithTop.coe_le_coe.mpr le_top)
        exact hf_ij1.differentiable_iteratedDeriv (i + j) (by exact_mod_cast Nat.lt_succ_self (i + j))
    have hPhi_bd : ∀ i ≤ 2, ∀ z ∈ Icc a_supp b_supp,
        |iteratedDeriv i (iteratedDeriv j (liftCircle L f_s.val)) z| ≤ M_all := by
      intro i hi z hz
      have hIt : iteratedDeriv i (iteratedDeriv j (liftCircle L f_s.val)) z =
          iteratedDeriv (j + i) (liftCircle L f_s.val) z := by
        rw [add_comm j i]; simp only [iteratedDeriv_eq_iterate, Function.iterate_add_apply]
      rw [hIt]
      exact (hf_bd (j + i) (by omega) z (hSub_supp_icc hz)).trans hMk_all
    have hPhi_hol : ∀ z ∈ Icc a_supp b_supp, ∀ w ∈ Icc a_supp b_supp,
        |iteratedDeriv 2 (iteratedDeriv j (liftCircle L f_s.val)) z -
          iteratedDeriv 2 (iteratedDeriv j (liftCircle L f_s.val)) w| ≤ M_all * dist z w ^ (1 / 2 : ℝ) := by
      intro z hz w hw
      have hIt : ∀ x, iteratedDeriv 2 (iteratedDeriv j (liftCircle L f_s.val)) x =
          iteratedDeriv k (liftCircle L f_s.val) x := fun x => by
        rw [← hj_add, add_comm j 2]; simp only [iteratedDeriv_eq_iterate, Function.iterate_add_apply]
      rw [hIt z, hIt w]
      exact (hf_hol z (hSub_supp_icc hz) w (hSub_supp_icc hw)).trans
        (mul_le_mul_of_nonneg_right hMk_all (Real.rpow_nonneg dist_nonneg _))
    have hY_bd : ‖S07.Prop01AxialDerivative.lowerAxialOrder (Fact.out : 0 < L)
        (by norm_num) (by norm_num) y_s‖ ≤ C_block :=
      hBlock_le ha_loc_supp hab_supp hb_supp_loc hψj_cd hψj_per hψj_zero hψj_bd
        hPhi_cd hPhi_bd hPhi_hol hy_low_lift
    have hf_supp_bd : ∀ i ≤ j + 2, ∀ z ∈ Icc a_supp b_supp,
        |iteratedDeriv i (liftCircle L f_s.val) z| ≤ M_k := fun i hi z hz =>
      hf_bd i (by omega) z (hSub_supp_icc hz)
    have hf_supp_hol : ∀ z ∈ Icc a_supp b_supp, ∀ w ∈ Icc a_supp b_supp,
        |iteratedDeriv (j + 2) (liftCircle L f_s.val) z -
          iteratedDeriv (j + 2) (liftCircle L f_s.val) w| ≤ M_k * dist z w ^ (1 / 2 : ℝ) := by
      rw [hj_add]
      exact fun z hz w hw => hf_hol z (hSub_supp_icc hz) w (hSub_supp_icc hw)
    have hy_pt : ∀ z : ℝ, liftCircle L y_s.val z =
        ψ z ^ j * iteratedDeriv j (liftCircle L f_s.val) z := by
      intro z
      let y₀ : ℝ := a_loc + toIcoMod hL 0 (z - a_loc)
      have hy₀_ico : y₀ ∈ Ico a_loc (a_loc + L) :=
        ⟨by linarith only [(toIcoMod_mem_Ico' hL (z - a_loc)).1],
         by linarith only [(toIcoMod_mem_Ico' hL (z - a_loc)).2]⟩
      have hz_eq : y₀ + toIcoDiv hL 0 (z - a_loc) • L = z := by
        have h := toIcoMod_add_toIcoDiv_zsmul hL 0 (z - a_loc); dsimp only [y₀]; linarith only [h]
      have hPerF : Function.Periodic (iteratedDeriv j (liftCircle L f_s.val)) L := fun w => by
        have hEq : (fun x => liftCircle L f_s.val (x + L)) = liftCircle L f_s.val :=
          funext (liftCircle_periodic f_s.val)
        change iteratedDeriv j (liftCircle L f_s.val) (w + L) =
          iteratedDeriv j (liftCircle L f_s.val) w
        rw [← congrFun (iteratedDeriv_comp_add_const j (liftCircle L f_s.val) L) w, hEq]
      have hPerY : Function.Periodic (liftCircle L y_s.val) L := liftCircle_periodic y_s.val
      rw [← hz_eq, hPerY.zsmul, hψ_per.zsmul, hPerF.zsmul, hy_s,
        cutoffPeriodicFun_eq_on_Ico hL _ _ hy₀_ico]
    obtain ⟨R, hR_bd, hLin⟩ := hRem_spec f_s hf_mem hf_cd
      (hG_cd.of_le (by exact_mod_cast (by omega : j ≤ k - 1))) hf_supp_bd hf_supp_hol y_s hy_pt
    exact ⟨hY_bd, R, hR_bd.trans (le_max_left _ _), hLin⟩
  · -- (d) G_wr
    intro G_wr hG_wr
    have hPhi_cd : ContDiffOn ℝ 2 (iteratedDeriv j w_r_s) (Ioo a_loc b_loc) :=
      hContDiffOn_iter (q := j) (hwr_cd.of_le (by exact_mod_cast (by omega : j + 2 ≤ k)))
    have hPhi_bd : ∀ i ≤ 2, ∀ z ∈ Icc a_supp b_supp,
        |iteratedDeriv i (iteratedDeriv j w_r_s) z| ≤ M_all := by
      intro i hi z hz
      have hIt : iteratedDeriv i (iteratedDeriv j w_r_s) z = iteratedDeriv (j + i) w_r_s z := by
        rw [add_comm j i]; simp only [iteratedDeriv_eq_iterate, Function.iterate_add_apply]
      rw [hIt]
      exact (hwrz_bd (j + i) (by omega) z (hSub_supp_icc hz)).1.trans hMw_all
    have hPhi_hol : ∀ z ∈ Icc a_supp b_supp, ∀ w ∈ Icc a_supp b_supp,
        |iteratedDeriv 2 (iteratedDeriv j w_r_s) z -
          iteratedDeriv 2 (iteratedDeriv j w_r_s) w| ≤ M_all * dist z w ^ (1 / 2 : ℝ) := by
      intro z hz w hw
      have hIt : ∀ x, iteratedDeriv 2 (iteratedDeriv j w_r_s) x = iteratedDeriv k w_r_s x := fun x => by
        rw [← hj_add, add_comm j 2]; simp only [iteratedDeriv_eq_iterate, Function.iterate_add_apply]
      rw [hIt z, hIt w]
      exact (hwrz_hol z (hSub_supp_icc hz) w (hSub_supp_icc hw)).1.trans
        (mul_le_mul_of_nonneg_right hMw_all (Real.rpow_nonneg dist_nonneg _))
    exact hBlock_le ha_loc_supp hab_supp hb_supp_loc hψj_cd hψj_per hψj_zero hψj_bd
      hPhi_cd hPhi_bd hPhi_hol hG_wr
  · -- (e1) u : w_z_s^(q) with χ_loc
    intro q hq u hu
    have hPhi_cd : ContDiffOn ℝ 2 (iteratedDeriv q w_z_s) (Ioo a_loc b_loc) :=
      hContDiffOn_iter (q := q) (hwz_cd.of_le (by exact_mod_cast (by omega : q + 2 ≤ k)))
    have hPhi_bd : ∀ i ≤ 2, ∀ z ∈ Icc a_supp_chi b_supp_chi,
        |iteratedDeriv i (iteratedDeriv q w_z_s) z| ≤ M_all := by
      intro i hi z hz
      have hIt : iteratedDeriv i (iteratedDeriv q w_z_s) z = iteratedDeriv (q + i) w_z_s z := by
        rw [add_comm q i]; simp only [iteratedDeriv_eq_iterate, Function.iterate_add_apply]
      rw [hIt]
      exact (hwrz_bd (q + i) (by omega) z (hSub_chi_icc hz)).2.trans hMw_all
    have hPhi_hol : ∀ z ∈ Icc a_supp_chi b_supp_chi, ∀ w ∈ Icc a_supp_chi b_supp_chi,
        |iteratedDeriv 2 (iteratedDeriv q w_z_s) z -
          iteratedDeriv 2 (iteratedDeriv q w_z_s) w| ≤ M_all * dist z w ^ (1 / 2 : ℝ) := by
      intro z hz w hw
      have hIt : ∀ x, iteratedDeriv 2 (iteratedDeriv q w_z_s) x =
          iteratedDeriv (q + 2) w_z_s x := fun x => by
        rw [add_comm q 2]; simp only [iteratedDeriv_eq_iterate, Function.iterate_add_apply]
      rw [hIt z, hIt w]
      by_cases hEqK : q + 2 = k
      · rw [hEqK]
        exact (hwrz_hol z (hSub_chi_icc hz) w (hSub_chi_icc hw)).2.trans
          (mul_le_mul_of_nonneg_right hMw_all (Real.rpow_nonneg dist_nonneg _))
      · have hDiff : ∀ x ∈ Icc a_supp_chi b_supp_chi,
            DifferentiableAt ℝ (iteratedDeriv (q + 2) w_z_s) x := fun x hx => by
          have hCd3 : ContDiffOn ℝ (q + 3 : ℕ) w_z_s (Ioo a_loc b_loc) :=
            hwz_cd.of_le (by exact_mod_cast (by omega : q + 3 ≤ k))
          have hD := ((contDiffOn_nat_iff_continuousOn_differentiableOn_deriv (n := q + 3)
            isOpen_Ioo.uniqueDiffOn).mp hCd3).2 (q + 2) (by omega)
          have hEqW : EqOn (iteratedDeriv (q + 2) w_z_s)
              (iteratedDerivWithin (q + 2) w_z_s (Ioo a_loc b_loc)) (Ioo a_loc b_loc) :=
            fun y hy => (iteratedDerivWithin_eq_iteratedDeriv isOpen_Ioo.uniqueDiffOn
              ((hCd3.of_le (by exact_mod_cast (by omega : q + 2 ≤ q + 3))).contDiffAt
                (isOpen_Ioo.mem_nhds hy)) hy).symm
          exact ((hD.differentiableAt (isOpen_Ioo.mem_nhds (hSub_chi_loc hx))).congr_of_eventuallyEq
            (hEqW.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds (hSub_chi_loc hx))))
        have hBd0 : ∀ x ∈ Icc a_supp_chi b_supp_chi, |iteratedDeriv (q + 2) w_z_s x| ≤ M_w :=
          fun x hx => (hwrz_bd (q + 2) (by omega) x (hSub_chi_icc hx)).2
        have hBd1 : ∀ x ∈ Icc a_supp_chi b_supp_chi,
            |deriv (iteratedDeriv (q + 2) w_z_s) x| ≤ M_w := fun x hx => by
          rw [← iteratedDeriv_succ]
          exact (hwrz_bd (q + 3) (by omega) x (hSub_chi_icc hx)).2
        exact (holder_half_of_deriv_bound hMw hDiff hBd0 hBd1 z hz w hw).trans
          (mul_le_mul_of_nonneg_right h2Mw_all (Real.rpow_nonneg dist_nonneg _))
    exact hBlock_le ha_loc_chi (ha_chi_supp.trans (hab_supp.trans hb_supp_chi)) hb_chi_loc
      hχ_cd hχ_per hχ_zero (fun i hi => hChi_bd i (by omega)) hPhi_cd hPhi_bd hPhi_hol hu
  · -- (e2) v : f_s^(q) with ψ^j
    intro q hq v hv
    have hPhi_cd : ContDiffOn ℝ 2 (iteratedDeriv q (liftCircle L f_s.val)) (Ioo a_loc b_loc) :=
      hContDiffOn_iter (q := q) (hf_cd.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffOn
    have hPhi_bd : ∀ i ≤ 2, ∀ z ∈ Icc a_supp b_supp,
        |iteratedDeriv i (iteratedDeriv q (liftCircle L f_s.val)) z| ≤ M_all := by
      intro i hi z hz
      have hIt : iteratedDeriv i (iteratedDeriv q (liftCircle L f_s.val)) z =
          iteratedDeriv (q + i) (liftCircle L f_s.val) z := by
        rw [add_comm q i]; simp only [iteratedDeriv_eq_iterate, Function.iterate_add_apply]
      rw [hIt]
      exact (hf_bd (q + i) (by omega) z (hSub_supp_icc hz)).trans hMk_all
    have hPhi_hol : ∀ z ∈ Icc a_supp b_supp, ∀ w ∈ Icc a_supp b_supp,
        |iteratedDeriv 2 (iteratedDeriv q (liftCircle L f_s.val)) z -
          iteratedDeriv 2 (iteratedDeriv q (liftCircle L f_s.val)) w| ≤ M_all * dist z w ^ (1 / 2 : ℝ) := by
      intro z hz w hw
      have hIt : ∀ x, iteratedDeriv 2 (iteratedDeriv q (liftCircle L f_s.val)) x =
          iteratedDeriv (q + 2) (liftCircle L f_s.val) x := fun x => by
        rw [add_comm q 2]; simp only [iteratedDeriv_eq_iterate, Function.iterate_add_apply]
      rw [hIt z, hIt w]
      by_cases hEqK : q + 2 = k
      · rw [hEqK]
        exact (hf_hol z (hSub_supp_icc hz) w (hSub_supp_icc hw)).trans
          (mul_le_mul_of_nonneg_right hMk_all (Real.rpow_nonneg dist_nonneg _))
      · have hf_cd4 : ContDiff ℝ (q + 4 : ℕ) (liftCircle L f_s.val) :=
          hf_cd.of_le (WithTop.coe_le_coe.mpr le_top)
        have hDiff : ∀ x ∈ Icc a_supp b_supp,
            DifferentiableAt ℝ (iteratedDeriv (q + 2) (liftCircle L f_s.val)) x := fun x _ =>
          hf_cd4.differentiable_iteratedDeriv (q + 2) (by exact_mod_cast (by omega : q + 2 < q + 4)) x
        have hBd0 : ∀ x ∈ Icc a_supp b_supp, |iteratedDeriv (q + 2) (liftCircle L f_s.val) x| ≤ M_k :=
          fun x hx => hf_bd (q + 2) (by omega) x (hSub_supp_icc hx)
        have hBd1 : ∀ x ∈ Icc a_supp b_supp,
            |deriv (iteratedDeriv (q + 2) (liftCircle L f_s.val)) x| ≤ M_k := fun x hx => by
          rw [← iteratedDeriv_succ]
          exact hf_bd (q + 3) (by omega) x (hSub_supp_icc hx)
        exact (holder_half_of_deriv_bound hMk hDiff hBd0 hBd1 z hz w hw).trans
          (mul_le_mul_of_nonneg_right h2Mk_all (Real.rpow_nonneg dist_nonneg _))
    exact hBlock_le ha_loc_supp hab_supp hb_supp_loc hψj_cd hψj_per hψj_zero hψj_bd
      hPhi_cd hPhi_bd hPhi_hol hv
  · -- (e3) v_d : f_s^(j) with ψd
    intro v_d hv_d
    have hPhi_cd : ContDiffOn ℝ 2 (iteratedDeriv j (liftCircle L f_s.val)) (Ioo a_loc b_loc) :=
      hContDiffOn_iter (q := j) (hf_cd.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffOn
    have hPhi_bd : ∀ i ≤ 2, ∀ z ∈ Icc a_supp b_supp,
        |iteratedDeriv i (iteratedDeriv j (liftCircle L f_s.val)) z| ≤ M_all := by
      intro i hi z hz
      have hIt : iteratedDeriv i (iteratedDeriv j (liftCircle L f_s.val)) z =
          iteratedDeriv (j + i) (liftCircle L f_s.val) z := by
        rw [add_comm j i]; simp only [iteratedDeriv_eq_iterate, Function.iterate_add_apply]
      rw [hIt]
      exact (hf_bd (j + i) (by omega) z (hSub_supp_icc hz)).trans hMk_all
    have hPhi_hol : ∀ z ∈ Icc a_supp b_supp, ∀ w ∈ Icc a_supp b_supp,
        |iteratedDeriv 2 (iteratedDeriv j (liftCircle L f_s.val)) z -
          iteratedDeriv 2 (iteratedDeriv j (liftCircle L f_s.val)) w| ≤ M_all * dist z w ^ (1 / 2 : ℝ) := by
      intro z hz w hw
      have hIt : ∀ x, iteratedDeriv 2 (iteratedDeriv j (liftCircle L f_s.val)) x =
          iteratedDeriv k (liftCircle L f_s.val) x := fun x => by
        rw [← hj_add, add_comm j 2]; simp only [iteratedDeriv_eq_iterate, Function.iterate_add_apply]
      rw [hIt z, hIt w]
      exact (hf_hol z (hSub_supp_icc hz) w (hSub_supp_icc hw)).trans
        (mul_le_mul_of_nonneg_right hMk_all (Real.rpow_nonneg dist_nonneg _))
    exact hBlock_le ha_loc_supp hab_supp hb_supp_loc hψd_cd hψd_per hψd_zero
      (fun i hi => hPsid_bd i (by omega)) hPhi_cd hPhi_bd hPhi_hol hv_d

private lemma contDiffOn_iteratedDeriv_open {U : Set ℝ} (hU : IsOpen U) {φ : ℝ → ℝ} {q m : ℕ}
    (hCd : ContDiffOn ℝ (q + m : ℕ) φ U) :
    ContDiffOn ℝ m (iteratedDeriv q φ) U := by
  have hEqQ : EqOn (iteratedDeriv q φ) (iteratedDerivWithin q φ U) U := fun x hx =>
    (iteratedDerivWithin_eq_iteratedDeriv hU.uniqueDiffOn
      ((hCd.of_le (by exact_mod_cast (by omega : q ≤ q + m))).contDiffAt (hU.mem_nhds hx)) hx).symm
  have hSub : ∀ i : ℕ, EqOn (iteratedDerivWithin i (iteratedDeriv q φ) U)
      (iteratedDerivWithin (i + q) φ U) U := by
    intro i
    induction i with
    | zero => simpa only [iteratedDerivWithin_zero, zero_add] using hEqQ
    | succ i ih =>
      intro x hx
      rw [show i + 1 + q = (i + q) + 1 by omega]
      exact (congrFun iteratedDerivWithin_succ x).trans
        ((derivWithin_congr ih (ih hx)).trans (congrFun iteratedDerivWithin_succ x).symm)
  obtain ⟨hC, hD⟩ := (contDiffOn_nat_iff_continuousOn_differentiableOn_deriv (n := q + m)
    hU.uniqueDiffOn).mp hCd
  refine (contDiffOn_nat_iff_continuousOn_differentiableOn_deriv (n := m) hU.uniqueDiffOn).mpr
    ⟨fun i hi => (hC (i + q) (by omega)).congr fun x hx => hSub i hx,
     fun i hi => (hD (i + q) (by omega)).congr fun x hx => hSub i hx⟩

private lemma cutoffPeriodicFun_congr_on_Ioo {a_loc a_supp b_supp b_loc L : ℝ} (hL : 0 < L)
    (ha : a_loc < a_supp) (hb : b_supp < b_loc) (_hLen : b_loc - a_loc < L)
    {χ : ℝ → ℝ} (hχ_per : Function.Periodic χ L)
    (hχ_zero : ∀ z ∈ Icc a_loc (a_loc + L), z ∉ Ioo a_supp b_supp → χ z = 0)
    {φ₁ φ₂ : ℝ → ℝ} (hEq : EqOn φ₁ φ₂ (Ioo a_loc b_loc)) :
    cutoffPeriodicFun a_loc L hL χ φ₁ = cutoffPeriodicFun a_loc L hL χ φ₂ := by
  ext z
  let y₀ : ℝ := a_loc + toIcoMod hL 0 (z - a_loc)
  have hy₀_ico : y₀ ∈ Ico a_loc (a_loc + L) :=
    ⟨by linarith only [(toIcoMod_mem_Ico' hL (z - a_loc)).1],
     by linarith only [(toIcoMod_mem_Ico' hL (z - a_loc)).2]⟩
  have hz_eq : y₀ + toIcoDiv hL 0 (z - a_loc) • L = z := by
    have h := toIcoMod_add_toIcoDiv_zsmul hL 0 (z - a_loc); dsimp only [y₀]; linarith only [h]
  have hChiEq : χ z = χ y₀ := by
    conv_lhs => rw [← hz_eq]
    exact hχ_per.zsmul _ _
  dsimp only [cutoffPeriodicFun]
  change χ z * φ₁ y₀ = χ z * φ₂ y₀
  rw [hChiEq]
  by_cases hyIn : y₀ ∈ Ioo a_supp b_supp
  · rw [hEq ⟨ha.trans hyIn.1, hyIn.2.trans hb⟩]
  · rw [hχ_zero y₀ (Ico_subset_Icc_self hy₀_ico) hyIn, zero_mul, zero_mul]

/-- Windowed exterior absorption estimate for `t ∈ Ico (t₀ + 2 * d) b.T₁`. -/
private lemma exterior_window_absorption {s : ℝ}
    (setup : Theorem01SobolevInputs.BootstrapSetup s) [Fact (0 < 1 / setup.ε)]
    {f : PeriodicSobolev (1 / setup.ε) s}
    (b : Theorem01Terminal.TerminalBundle setup f)
    {G : LittleHolder (1 / setup.ε) 3 (1 / 2) → LittleHolder (1 / setup.ε) 2 (1 / 2)}
    (hG_rep : S07.Lemma03Statement.RepresentsStokesGraphVelocity 1 1 (1 / 2) G)
    (hG_ana : ∀ v : LittleHolder (1 / setup.ε) 3 (1 / 2),
      (∀ z : AddCircle (1 / setup.ε), 0 < v z) → AnalyticAt ℝ G v)
    (hG_trans : ∀ v u π, (∀ z : AddCircle (1 / setup.ε), 0 < v z) →
      ClassicalStokes 1 1 (fun z => v z) u π → ∀ s z,
        liftCircle (1 / setup.ε) (G (S07.Prop01AxialTranslation.translateLittleHolder s v)).val z =
          kinematicVelocity (fun x => v x) u (z + s))
    {a_in b_in c_min R_max M_k B_f M_w C_f δ t₀ : ℝ}
    (_ha_in : a_in < b_in) (ht₀ : t₀ ∈ Ioo 0 b.T₁)
    (hc_min : 0 < c_min) (hδ : 0 < δ)
    (_hMk : 0 ≤ M_k) (hBf : 0 ≤ B_f) (hMw : 0 ≤ M_w) (hCf : 0 ≤ C_f)
    {k : ℕ} (hk5 : 5 ≤ k)
    {K_prof : Set (LittleHolder (1 / setup.ε) 3 (1 / 2))}
    (hK_band : ∀ v ∈ K_prof, ∀ z : AddCircle (1 / setup.ε), c_min ≤ v z ∧ v z ≤ R_max)
    {f_cut : ℝ → LittleHolder (1 / setup.ε) 3 (1 / 2)} {w_r w_z : ℝ → ℝ → ℝ}
    (hLip_f : ∀ s ∈ Ico t₀ b.T₁, ∀ t ∈ Ico t₀ b.T₁, ‖f_cut s - f_cut t‖ ≤ C_f * |s - t|)
    (_hCont_wr : ∀ z ∈ Icc a_in b_in, ContinuousOn (fun t => w_r t z) (Ico t₀ b.T₁))
    (hCont_wz : ∀ z ∈ Icc a_in b_in, ContinuousOn (fun t => w_z t z) (Ico t₀ b.T₁))
    (hLoc_succ : ∀ t₁ t₂ : ℝ, t₀ ≤ t₁ → t₁ ≤ t₂ → t₂ < b.T₁ →
      ∃ M_loc ≥ 0, ∀ s ∈ Icc t₁ t₂,
        ContDiffOn ℝ (k + 1 : ℕ) (w_r s) (Ioo a_in b_in) ∧
        ContDiffOn ℝ (k + 1 : ℕ) (w_z s) (Ioo a_in b_in) ∧
        ∀ z ∈ Icc a_in b_in, |iteratedDeriv (k + 1) (w_r s) z| ≤ M_loc ∧
          |iteratedDeriv (k + 1) (w_z s) z| ≤ M_loc)
    (hSpec : ∀ t ∈ Ico t₀ b.T₁,
      f_cut t ∈ K_prof ∧
      ContDiff ℝ (↑(⊤ : ℕ∞)) (liftCircle (1 / setup.ε) (f_cut t).val) ∧
      ContDiff ℝ (k - 1 : ℕ) (liftCircle (1 / setup.ε) (G (f_cut t)).val) ∧
      (∃ J_f : ClosedPatchJets Set.univ (liftCircle (1 / setup.ε) (f_cut t).val) k,
        AppA.Lemma05Statement.HolderBudget J_f (1 / 2) B_f) ∧
      (∀ z ∈ Icc (a_in - δ) (b_in + δ),
        liftCircle (1 / setup.ε) (f_cut t).val z = liftCircle (1 / setup.ε) (b.h t) z) ∧
      (∀ j ≤ 4, ∀ z : ℝ, |circleJet (1 / setup.ε) j (f_cut t).val z| ≤ B_f) ∧
      ContDiffOn ℝ k (w_r t) (Ioo a_in b_in) ∧
      ContDiffOn ℝ k (w_z t) (Ioo a_in b_in) ∧
      (∀ i ≤ k, ∀ z ∈ Icc a_in b_in, |iteratedDeriv i (w_r t) z| ≤ M_w) ∧
      (∀ i ≤ k, ∀ z ∈ Icc a_in b_in, |iteratedDeriv i (w_z t) z| ≤ M_w) ∧
      (∀ z ∈ Icc a_in b_in, ∀ w ∈ Icc a_in b_in,
        |iteratedDeriv k (w_r t) z - iteratedDeriv k (w_r t) w| ≤ M_w * dist z w ^ (1 / 2 : ℝ)) ∧
      (∀ z ∈ Icc a_in b_in, ∀ w ∈ Icc a_in b_in,
        |iteratedDeriv k (w_z t) z - iteratedDeriv k (w_z t) w| ≤ M_w * dist z w ^ (1 / 2 : ℝ)) ∧
      (∀ z ∈ Icc a_in b_in,
        HasDerivWithinAt (fun τ => liftCircle (1 / setup.ε) (b.h τ) z)
          (liftCircle (1 / setup.ε) (G (f_cut t)).val z + w_r t z -
            w_z t z * deriv (liftCircle (1 / setup.ε) (b.h t)) z) (Ico t₀ b.T₁) t))
    (hh_bd : ∀ t ∈ Ico t₀ b.T₁, ∀ i ≤ k, ∀ z ∈ Icc a_in b_in,
      |iteratedDeriv i (liftCircle (1 / setup.ε) (b.h t)) z| ≤ M_k)
    (hh_hol : ∀ t ∈ Ico t₀ b.T₁, ∀ z ∈ Icc a_in b_in, ∀ w ∈ Icc a_in b_in,
      |iteratedDeriv k (liftCircle (1 / setup.ε) (b.h t)) z -
        iteratedDeriv k (liftCircle (1 / setup.ε) (b.h t)) w| ≤ M_k * dist z w ^ (1 / 2 : ℝ))
    {K_lip : NNReal} {C₀ : ℝ} (hC₀ : 0 ≤ C₀)
    (hLip_G : LipschitzOnWith K_lip (fderiv ℝ G)
      ((fun p : ℝ × LittleHolder (1 / setup.ε) 3 (1 / 2) =>
        S07.Prop01AxialTranslation.translateLittleHolder p.1 p.2) ''
        (Icc (-(1 / setup.ε)) (1 / setup.ε) ×ˢ K_prof)))
    (hFrozen_G : ∀ v ∈ K_prof, ∀ {t d : ℝ}, 0 < d → d < 1 →
      ∀ {Z : ℝ → LittleHolder (1 / setup.ε) 3 (1 / 2)}
        {R : ℝ → LittleHolder (1 / setup.ε) 2 (1 / 2)}
        (hZ : ContinuousOn Z (Icc (t - d) t)) (hR : ContinuousOn R (Icc (t - d) t)),
        Z (t - d) = 0 →
        (∀ s ∈ Icc (t - d) t,
          HasDerivWithinAt
            (fun r => S07.Prop01AxialDerivative.lowerAxialOrder (Fact.out : 0 < 1 / setup.ε)
              (by norm_num) (by norm_num) (Z r))
            (fderiv ℝ G v (Z s) + R s) (Icc (t - d) t) s) →
        ‖AppG.ExteriorAbsorption.restrictTimePath hZ‖ ≤
          C₀ * ‖AppG.ExteriorAbsorption.restrictTimePath hR‖)
    {z_c ell C_block ν Cν Cℓ Cℓν d : ℝ}
    (hell : 0 < ell) (hLen : 2 * ell < (1 / setup.ε) / 2)
    (hSub_in : Icc (z_c - ell) (z_c + ell) ⊆ Ioo a_in b_in)
    {ψ χ_loc : ℝ → ℝ} (hCblock : 0 ≤ C_block)
    (hψ_cd : ContDiff ℝ (↑(⊤ : ℕ∞)) ψ) (hψ_per : Function.Periodic ψ (1 / setup.ε))
    (hψ_zero : ∀ z ∈ Icc (z_c - ell) (z_c - ell + 1 / setup.ε),
      z ∉ Ioo (z_c - 3 * ell / 4) (z_c + 3 * ell / 4) → ψ z = 0)
    (hχ_cd : ContDiff ℝ (↑(⊤ : ℕ∞)) χ_loc) (hχ_per : Function.Periodic χ_loc (1 / setup.ε))
    (hχ_one : ∀ z ∈ Icc (z_c - 3 * ell / 4) (z_c + 3 * ell / 4), χ_loc z = 1)
    (hχ_zero : ∀ z ∈ Icc (z_c - ell) (z_c - ell + 1 / setup.ε),
      z ∉ Ioo (z_c - 15 * ell / 16) (z_c + 15 * ell / 16) → χ_loc z = 0)
    (hWin_spec : ∀ (f_s : LittleHolder (1 / setup.ε) 3 (1 / 2)) (w_r_s w_z_s : ℝ → ℝ),
      f_s ∈ K_prof →
      ContDiff ℝ (↑(⊤ : ℕ∞)) (liftCircle (1 / setup.ε) f_s.val) →
      ContDiff ℝ (k - 1 : ℕ) (liftCircle (1 / setup.ε) (G f_s).val) →
      (∀ i ≤ k, ∀ z ∈ Icc (z_c - ell) (z_c + ell), |iteratedDeriv i (liftCircle (1 / setup.ε) f_s.val) z| ≤ M_k) →
      (∀ z ∈ Icc (z_c - ell) (z_c + ell), ∀ w ∈ Icc (z_c - ell) (z_c + ell),
        |iteratedDeriv k (liftCircle (1 / setup.ε) f_s.val) z -
          iteratedDeriv k (liftCircle (1 / setup.ε) f_s.val) w| ≤ M_k * dist z w ^ (1 / 2 : ℝ)) →
      ContDiffOn ℝ k w_r_s (Ioo (z_c - ell) (z_c + ell)) →
      ContDiffOn ℝ k w_z_s (Ioo (z_c - ell) (z_c + ell)) →
      (∀ i ≤ k, ∀ z ∈ Icc (z_c - ell) (z_c + ell), |iteratedDeriv i w_r_s z| ≤ M_w ∧ |iteratedDeriv i w_z_s z| ≤ M_w) →
      (∀ z ∈ Icc (z_c - ell) (z_c + ell), ∀ w ∈ Icc (z_c - ell) (z_c + ell),
        |iteratedDeriv k w_r_s z - iteratedDeriv k w_r_s w| ≤ M_w * dist z w ^ (1 / 2 : ℝ) ∧
        |iteratedDeriv k w_z_s z - iteratedDeriv k w_z_s w| ≤ M_w * dist z w ^ (1 / 2 : ℝ)) →
      (∀ F_loc : LittleHolder (1 / setup.ε) 2 (1 / 2),
        liftCircle (1 / setup.ε) F_loc.val =
          cutoffPeriodicFun (z_c - ell) (1 / setup.ε) Fact.out χ_loc (fun x => w_z_s x - w_z_s z_c) →
        ‖F_loc‖ ≤ C_block ∧ ∀ z : ℝ, |liftCircle (1 / setup.ε) F_loc.val z| ≤ M_w * ell) ∧
      (∀ y_s : LittleHolder (1 / setup.ε) 3 (1 / 2),
        liftCircle (1 / setup.ε) y_s.val =
          cutoffPeriodicFun (z_c - ell) (1 / setup.ε) Fact.out (fun x => ψ x ^ (k - 2))
            (iteratedDeriv (k - 2) (liftCircle (1 / setup.ε) f_s.val)) →
        ‖S07.Prop01AxialDerivative.lowerAxialOrder (Fact.out : 0 < 1 / setup.ε)
            (by norm_num) (by norm_num) y_s‖ ≤ C_block ∧
        ∃ R_shift : LittleHolder (1 / setup.ε) 2 (1 / 2),
          ‖R_shift‖ ≤ C_block ∧
          ∀ z : ℝ, ψ z ^ (k - 2) * iteratedDeriv (k - 2) (liftCircle (1 / setup.ε) (G f_s).val) z =
            liftCircle (1 / setup.ε) (fderiv ℝ G f_s y_s).val z + liftCircle (1 / setup.ε) R_shift.val z) ∧
      (∀ G_wr : LittleHolder (1 / setup.ε) 2 (1 / 2),
        liftCircle (1 / setup.ε) G_wr.val =
          cutoffPeriodicFun (z_c - ell) (1 / setup.ε) Fact.out (fun x => ψ x ^ (k - 2))
            (iteratedDeriv (k - 2) w_r_s) →
        ‖G_wr‖ ≤ C_block) ∧
      (∀ q ≤ k - 2, ∀ u : LittleHolder (1 / setup.ε) 2 (1 / 2),
        liftCircle (1 / setup.ε) u.val = cutoffPeriodicFun (z_c - ell) (1 / setup.ε) Fact.out χ_loc (iteratedDeriv q w_z_s) →
        ‖u‖ ≤ C_block) ∧
      (∀ q ≤ k - 2, ∀ v : LittleHolder (1 / setup.ε) 2 (1 / 2),
        liftCircle (1 / setup.ε) v.val =
          cutoffPeriodicFun (z_c - ell) (1 / setup.ε) Fact.out (fun x => ψ x ^ (k - 2))
            (iteratedDeriv q (liftCircle (1 / setup.ε) f_s.val)) →
        ‖v‖ ≤ C_block) ∧
      (∀ v_d : LittleHolder (1 / setup.ε) 2 (1 / 2),
        liftCircle (1 / setup.ε) v_d.val =
          cutoffPeriodicFun (z_c - ell) (1 / setup.ε) Fact.out (fun x => deriv (fun y => ψ y ^ (k - 2)) x)
            (iteratedDeriv (k - 2) (liftCircle (1 / setup.ε) f_s.val)) →
        ‖v_d‖ ≤ C_block))
    (hν : 0 < ν) (hCν : 0 < Cν)
    (hCν_spec : ∀ {U : ℝ}, 0 ≤ U →
      ∀ (F p : LittleHolder (1 / setup.ε) 2 (1 / 2)) (Y : LittleHolder (1 / setup.ε) 3 (1 / 2)),
        (∀ x : ℝ, |circleJet (1 / setup.ε) 0 F.val.val x| ≤ U) →
        (∀ z : AddCircle (1 / setup.ε), p z = F z * S07.Prop01AxialDerivative.axialDerivative Y z) →
        ‖p‖ ≤ (4 * U + ν * ‖F‖) * ‖Y‖ +
          (Cν * ‖F‖) * ‖S07.Prop01AxialDerivative.lowerAxialOrder (Fact.out : 0 < 1 / setup.ε)
            (by norm_num) (by norm_num) Y‖)
    (hCℓ_block : C_block ≤ Cℓ)
    (hCℓ_data : C_block + (C_block + C_block + (2 : ℝ) ^ (k - 2) * (26 * C_block * C_block) +
      26 * C_block * C_block) + C_block ≤ Cℓ)
    (hCℓν : Cν * Cℓ ≤ Cℓν)
    (hd_pos : 0 < d) (hd1 : d < 1) (hd_shift : M_w * d ≤ 1 / setup.ε)
    {t : ℝ} (ht : t ∈ Ico (t₀ + 2 * d) b.T₁)
    (hSmall : C₀ * (max ((K_lip : ℝ) * (C_f + M_w * (6 * B_f))) (4 * M_w) * ell + ν * Cℓ +
      max ((K_lip : ℝ) * (C_f + M_w * (6 * B_f))) (4 * M_w) * d) ≤ 1 / 2) :
    ∃ y_t : LittleHolder (1 / setup.ε) 3 (1 / 2),
      liftCircle (1 / setup.ε) y_t.val =
        cutoffPeriodicFun (z_c - ell) (1 / setup.ε) Fact.out (fun x => ψ x ^ (k - 2))
          (iteratedDeriv (k - 2) (liftCircle (1 / setup.ε) (f_cut t).val)) ∧
      ‖y_t‖ ≤ 2 * C₀ * (Cℓν * Cℓ + Cℓ * (1 + 2 / d)) := by
  let L : ℝ := 1 / setup.ε
  have hL : 0 < L := Fact.out
  let a_loc : ℝ := z_c - ell
  let b_loc : ℝ := z_c + ell
  let a_supp : ℝ := z_c - 3 * ell / 4
  let b_supp : ℝ := z_c + 3 * ell / 4
  let a_supp_chi : ℝ := z_c - 15 * ell / 16
  let b_supp_chi : ℝ := z_c + 15 * ell / 16
  have ha_loc_chi : a_loc < a_supp_chi := by dsimp only [a_loc, a_supp_chi]; linarith only [hell]
  have ha_chi_supp : a_supp_chi < a_supp := by dsimp only [a_supp_chi, a_supp]; linarith only [hell]
  have hab_supp : a_supp < b_supp := by dsimp only [a_supp, b_supp]; linarith only [hell]
  have hb_supp_chi : b_supp < b_supp_chi := by dsimp only [b_supp, b_supp_chi]; linarith only [hell]
  have hb_chi_loc : b_supp_chi < b_loc := by dsimp only [b_supp_chi, b_loc]; linarith only [hell]
  have ha_loc_supp : a_loc < a_supp := ha_loc_chi.trans ha_chi_supp
  have hb_supp_loc : b_supp < b_loc := hb_supp_chi.trans hb_chi_loc
  have ha_loc_b : a_loc < b_loc := ha_loc_supp.trans (hab_supp.trans hb_supp_loc)
  have hLen_loc : b_loc - a_loc < L / 2 := by dsimp only [a_loc, b_loc]; linarith only [hLen]
  have hLenL : b_loc - a_loc < L := by linarith only [hLen_loc, hL]
  have hSub_icc_in : Icc a_loc b_loc ⊆ Icc a_in b_in := fun x hx =>
    ⟨(hSub_in hx).1.le, (hSub_in hx).2.le⟩
  have hSub_icc_delta : Icc a_loc b_loc ⊆ Icc (a_in - δ) (b_in + δ) := fun x hx =>
    ⟨by linarith only [(hSub_icc_in hx).1, hδ], by linarith only [(hSub_icc_in hx).2, hδ]⟩
  have hSub_oo_in : Ioo a_loc b_loc ⊆ Ioo a_in b_in := fun x hx =>
    hSub_in ⟨hx.1.le, hx.2.le⟩
  let j : ℕ := k - 2
  have hj3 : 3 ≤ j := by omega
  have hj_add : j + 2 = k := by omega
  let t_lo : ℝ := (t₀ + (t - d)) / 2
  let t_hi : ℝ := (t + b.T₁) / 2
  have ht₀_lo : t₀ < t_lo := by dsimp only [t_lo]; linarith only [ht.1, hd_pos]
  have ht_lo_td : t_lo < t - d := by dsimp only [t_lo]; linarith only [ht.1, hd_pos]
  have htd_t : t - d ≤ t := by linarith only [hd_pos]
  have ht_hi : t < t_hi := by dsimp only [t_hi]; linarith only [ht.2]
  have ht_hi_T1 : t_hi < b.T₁ := by dsimp only [t_hi]; linarith only [ht.2]
  have ht_win_sub : Icc (t - d) t ⊆ Ioo t_lo t_hi := fun s hs =>
    ⟨ht_lo_td.trans_le hs.1, hs.2.trans_lt ht_hi⟩
  have ht_oo_sub : Ioo t_lo t_hi ⊆ Icc t_lo t_hi := Ioo_subset_Icc_self
  have ht_icc_ico : Icc t_lo t_hi ⊆ Ico t₀ b.T₁ := fun s hs =>
    ⟨(ht₀_lo.trans_le hs.1).le, hs.2.trans_lt ht_hi_T1⟩
  have ht_icc_oo : Icc t_lo t_hi ⊆ Ioo 0 b.T₁ := fun s hs =>
    ⟨lt_of_lt_of_le ht₀.1 (ht_icc_ico hs).1, (ht_icc_ico hs).2⟩
  have hz_c_in : z_c ∈ Icc a_in b_in :=
    hSub_icc_in ⟨by dsimp only [a_loc]; linarith only [hell], by dsimp only [b_loc]; linarith only [hell]⟩
  have hz_c_loc : z_c ∈ Icc a_loc b_loc :=
    ⟨by dsimp only [a_loc]; linarith only [hell], by dsimp only [b_loc]; linarith only [hell]⟩
  let clamp : ℝ → ℝ := fun r => max (t - d) (min r t)
  have hClamp_cont : Continuous clamp := continuous_const.max (continuous_id.min continuous_const)
  have hClamp_mem : ∀ r : ℝ, clamp r ∈ Icc (t - d) t := fun r =>
    ⟨le_max_left _ _, max_le htd_t (min_le_right _ _)⟩
  have hClamp_eq : ∀ r ∈ Icc (t - d) t, clamp r = r := fun r hr => by
    dsimp only [clamp]; rw [min_eq_left hr.2, max_eq_right hr.1]
  let d₀ : ℝ → ℝ := fun r => w_z (clamp r) z_c
  have hDrift : Continuous d₀ :=
    (hCont_wz z_c hz_c_in).mono (ht_win_sub.trans (ht_oo_sub.trans ht_icc_ico)) |>.comp_continuous
      hClamp_cont hClamp_mem
  have hd₀_eq : ∀ s ∈ Icc (t - d) t, d₀ s = w_z s z_c := fun s hs => by
    dsimp only [d₀]; rw [hClamp_eq s hs]
  have hd₀_bd : ∀ s ∈ Icc (t - d) t, |d₀ s| ≤ M_w := fun s hs => by
    rw [hd₀_eq s hs]
    exact (hSpec s (ht_icc_ico (ht_oo_sub (ht_win_sub hs)))).2.2.2.2.2.2.2.2.2.1 0 (by omega) z_c hz_c_in
  let ψj : ℝ → ℝ := fun x => ψ x ^ j
  have hψj_cd : ContDiff ℝ (↑(⊤ : ℕ∞)) ψj := hψ_cd.pow j
  have hψj_per : Function.Periodic ψj L := fun x => by dsimp only [ψj]; rw [hψ_per x]
  have hψj_zero : ∀ z ∈ Icc a_loc (a_loc + L), z ∉ Ioo a_supp b_supp → ψj z = 0 :=
    fun z hz hzOut => by dsimp only [ψj]; rw [hψ_zero z hz hzOut, zero_pow (by omega : j ≠ 0)]
  have hLift_y_ex : ∀ r ∈ Icc t_lo t_hi, ∃ y_r : LittleHolder L 3 (1 / 2),
      liftCircle L y_r.val =
        cutoffPeriodicFun a_loc L hL ψj (iteratedDeriv j (liftCircle L (f_cut r).val)) := by
    intro r hr
    have hr_ico := ht_icc_ico hr
    have hfr_cd := (hSpec r hr_ico).2.1
    have hPhi_cd : ContDiffOn ℝ (3 + 1 : ℕ) (iteratedDeriv j (liftCircle L (f_cut r).val))
        (Ioo a_loc b_loc) := by
      refine ((contDiff_nat_iff_iteratedDeriv (𝕜 := ℝ) (n := 4)).mpr
        ⟨fun i _ => ?_, fun i _ => ?_⟩).contDiffOn
      · have hEq : iteratedDeriv i (iteratedDeriv j (liftCircle L (f_cut r).val)) =
            iteratedDeriv (i + j) (liftCircle L (f_cut r).val) := by
          ext x; simp only [iteratedDeriv_eq_iterate, Function.iterate_add_apply]
        rw [hEq]
        exact hfr_cd.continuous_iteratedDeriv (i + j) (WithTop.coe_le_coe.mpr le_top)
      · have hEq : iteratedDeriv i (iteratedDeriv j (liftCircle L (f_cut r).val)) =
            iteratedDeriv (i + j) (liftCircle L (f_cut r).val) := by
          ext x; simp only [iteratedDeriv_eq_iterate, Function.iterate_add_apply]
        rw [hEq]
        exact (hfr_cd.of_le (WithTop.coe_le_coe.mpr le_top :
          ((i + j + 1 : ℕ) : ℕ∞ω) ≤ (⊤ : ℕ∞))).differentiable_iteratedDeriv (i + j)
          (by exact_mod_cast Nat.lt_succ_self (i + j))
    have hCutCd := cutoffPeriodicFun_contDiff hL ha_loc_supp hab_supp hb_supp_loc hLenL
      hψj_cd hψj_per hψj_zero hPhi_cd
    exact littleHolderOfPeriodicContDiffSucc hCutCd (cutoffPeriodicFun_periodic a_loc L hL hψj_per _)
  let y : ℝ → LittleHolder L 3 (1 / 2) := fun r =>
    if hr : r ∈ Icc t_lo t_hi then Classical.choose (hLift_y_ex r hr) else 0
  have hy_lift : ∀ r ∈ Icc t_lo t_hi, liftCircle L (y r).val =
      cutoffPeriodicFun a_loc L hL ψj (iteratedDeriv j (liftCircle L (f_cut r).val)) := fun r hr => by
    dsimp only [y]; split_ifs; exact Classical.choose_spec (hLift_y_ex r hr)
  have hLift_F_ex : ∀ r ∈ Icc t_lo t_hi, ∃ F_r : LittleHolder L 2 (1 / 2),
      liftCircle L F_r.val = cutoffPeriodicFun a_loc L hL χ_loc (fun x => w_z r x - w_z r z_c) := by
    intro r hr
    have hwz_cd := (hSpec r (ht_icc_ico hr)).2.2.2.2.2.2.2.1
    have hPhi_cd : ContDiffOn ℝ (2 + 1 : ℕ) (fun x => w_z r x - w_z r z_c) (Ioo a_loc b_loc) :=
      ((hwz_cd.mono hSub_oo_in).of_le (by exact_mod_cast (by omega : 3 ≤ k))).sub contDiffOn_const
    have hCutCd := cutoffPeriodicFun_contDiff hL ha_loc_chi
      (ha_chi_supp.trans (hab_supp.trans hb_supp_chi)) hb_chi_loc hLenL
      hχ_cd hχ_per hχ_zero hPhi_cd
    exact littleHolderOfPeriodicContDiffSucc hCutCd (cutoffPeriodicFun_periodic a_loc L hL hχ_per _)
  let F_loc : ℝ → LittleHolder L 2 (1 / 2) := fun r =>
    if hr : r ∈ Icc t_lo t_hi then Classical.choose (hLift_F_ex r hr) else 0
  have hF_lift : ∀ r ∈ Icc t_lo t_hi, liftCircle L (F_loc r).val =
      cutoffPeriodicFun a_loc L hL χ_loc (fun x => w_z r x - w_z r z_c) := fun r hr => by
    dsimp only [F_loc]; split_ifs; exact Classical.choose_spec (hLift_F_ex r hr)
  have hy_cd3 : ∀ r ∈ Icc t_lo t_hi, ContDiff ℝ (3 : ℕ) (liftCircle L (y r).val) := by
    intro r hr
    rw [hy_lift r hr]
    have hfr_cd := (hSpec r (ht_icc_ico hr)).2.1
    have hPhi_cd : ContDiffOn ℝ (3 : ℕ) (iteratedDeriv j (liftCircle L (f_cut r).val))
        (Ioo a_loc b_loc) := by
      refine ((contDiff_nat_iff_iteratedDeriv (𝕜 := ℝ) (n := 3)).mpr
        ⟨fun i _ => ?_, fun i _ => ?_⟩).contDiffOn
      · have hEq : iteratedDeriv i (iteratedDeriv j (liftCircle L (f_cut r).val)) =
            iteratedDeriv (i + j) (liftCircle L (f_cut r).val) := by
          ext x; simp only [iteratedDeriv_eq_iterate, Function.iterate_add_apply]
        rw [hEq]; exact hfr_cd.continuous_iteratedDeriv (i + j) (WithTop.coe_le_coe.mpr le_top)
      · have hEq : iteratedDeriv i (iteratedDeriv j (liftCircle L (f_cut r).val)) =
            iteratedDeriv (i + j) (liftCircle L (f_cut r).val) := by
          ext x; simp only [iteratedDeriv_eq_iterate, Function.iterate_add_apply]
        rw [hEq]
        exact (hfr_cd.of_le (WithTop.coe_le_coe.mpr le_top :
          ((i + j + 1 : ℕ) : ℕ∞ω) ≤ (⊤ : ℕ∞))).differentiable_iteratedDeriv (i + j)
          (by exact_mod_cast Nat.lt_succ_self (i + j))
    exact cutoffPeriodicFun_contDiff hL ha_loc_supp hab_supp hb_supp_loc hLenL
      hψj_cd hψj_per hψj_zero hPhi_cd
  have hF_cd3 : ∀ r ∈ Icc t_lo t_hi, ContDiff ℝ (3 : ℕ) (liftCircle L (F_loc r).val) := by
    intro r hr
    rw [hF_lift r hr]
    have hwz_cd := (hSpec r (ht_icc_ico hr)).2.2.2.2.2.2.2.1
    exact cutoffPeriodicFun_contDiff hL ha_loc_chi
      (ha_chi_supp.trans (hab_supp.trans hb_supp_chi)) hb_chi_loc hLenL
      hχ_cd hχ_per hχ_zero
      (((hwz_cd.mono hSub_oo_in).of_le (by exact_mod_cast (by omega : 3 ≤ k))).sub contDiffOn_const)
  have hAx_cd3 : ∀ r ∈ Icc t_lo t_hi,
      ContDiff ℝ (3 : ℕ) (liftCircle L (S07.Prop01AxialDerivative.axialDerivative (y r)).val) := by
    intro r hr
    have hLiftAx : liftCircle L (S07.Prop01AxialDerivative.axialDerivative (y r)).val =
        deriv (liftCircle L (y r).val) :=
      S07.Prop01AxialDerivative.liftCircle_axialDerivative (y r)
    rw [hLiftAx]
    have h4 : ContDiff ℝ (3 + 1 : ℕ) (liftCircle L (y r).val) := by
      rw [hy_lift r hr]
      have hfr_cd := (hSpec r (ht_icc_ico hr)).2.1
      have hPhi_cd : ContDiffOn ℝ (4 : ℕ) (iteratedDeriv j (liftCircle L (f_cut r).val))
          (Ioo a_loc b_loc) := by
        refine ((contDiff_nat_iff_iteratedDeriv (𝕜 := ℝ) (n := 4)).mpr
          ⟨fun i _ => ?_, fun i _ => ?_⟩).contDiffOn
        · have hEq : iteratedDeriv i (iteratedDeriv j (liftCircle L (f_cut r).val)) =
              iteratedDeriv (i + j) (liftCircle L (f_cut r).val) := by
            ext x; simp only [iteratedDeriv_eq_iterate, Function.iterate_add_apply]
          rw [hEq]; exact hfr_cd.continuous_iteratedDeriv (i + j) (WithTop.coe_le_coe.mpr le_top)
        · have hEq : iteratedDeriv i (iteratedDeriv j (liftCircle L (f_cut r).val)) =
              iteratedDeriv (i + j) (liftCircle L (f_cut r).val) := by
            ext x; simp only [iteratedDeriv_eq_iterate, Function.iterate_add_apply]
          rw [hEq]
          exact (hfr_cd.of_le (WithTop.coe_le_coe.mpr le_top :
            ((i + j + 1 : ℕ) : ℕ∞ω) ≤ (⊤ : ℕ∞))).differentiable_iteratedDeriv (i + j)
            (by exact_mod_cast Nat.lt_succ_self (i + j))
      exact cutoffPeriodicFun_contDiff hL ha_loc_supp hab_supp hb_supp_loc hLenL
        hψj_cd hψj_per hψj_zero hPhi_cd
    exact h4.deriv'
  have hP_ex : ∀ r ∈ Icc t_lo t_hi, ∃ P_r : LittleHolder L 2 (1 / 2),
      ∀ z : AddCircle L, P_r z = F_loc r z * S07.Prop01AxialDerivative.axialDerivative (y r) z :=
    fun r hr => littleHolder_mul_exists (hF_cd3 r hr) (hAx_cd3 r hr)
  let P : ℝ → LittleHolder L 2 (1 / 2) := fun r =>
    if hr : r ∈ Icc t_lo t_hi then Classical.choose (hP_ex r hr) else 0
  have hP_mul : ∀ r ∈ Icc t_lo t_hi,
      ∀ z : AddCircle L, P r z = F_loc r z * S07.Prop01AxialDerivative.axialDerivative (y r) z :=
    fun r hr => by dsimp only [P]; split_ifs; exact Classical.choose_spec (hP_ex r hr)
  let H : ℝ × ℝ → ℝ := fun p => liftCircle L (b.h p.1) p.2
  have hH_smooth : ContDiffOn ℝ (↑(⊤ : ℕ∞)) H (Ioo 0 b.T₁ ×ˢ Set.univ) :=
    b.hSmooth.mono fun p hp => ⟨hp.1.1, hp.1.2⟩
  have hComm := iteratedDeriv_deriv_time_comm (ht₀.1.trans ht₀.2) hH_smooth
  have hYdot_ex : ∀ r ∈ Icc t_lo t_hi, ∃ Yd_r : LittleHolder L 2 (1 / 2),
      liftCircle L Yd_r.val = cutoffPeriodicFun a_loc L hL ψj
        (fun x => deriv (fun τ => iteratedDeriv j (fun u => H (τ, u)) x) r) := by
    intro r hr
    have hr_oo := ht_icc_oo hr
    have hFm_cd : ∀ n : ℕ, ContDiffOn ℝ n
        (fun p : ℝ × ℝ => iteratedDeriv j (fun u => H (p.1, u)) p.2) (Ioo 0 b.T₁ ×ˢ Set.univ) :=
      (hComm j).1
    let Fm : ℝ × ℝ → ℝ := fun p => iteratedDeriv j (fun u => H (p.1, u)) p.2
    have hU_open : IsOpen (Ioo 0 b.T₁ ×ˢ (Set.univ : Set ℝ)) := isOpen_Ioo.prod isOpen_univ
    have hFd3 : ContDiffOn ℝ (3 : ℕ) (fderivWithin ℝ Fm (Ioo 0 b.T₁ ×ˢ (Set.univ : Set ℝ)))
        (Ioo 0 b.T₁ ×ˢ (Set.univ : Set ℝ)) :=
      (hFm_cd 4).fderivWithin hU_open.uniqueDiffOn le_rfl
    have hSlice3 : ContDiff ℝ (3 : ℕ)
        (fun x => deriv (fun τ => iteratedDeriv j (fun u => H (τ, u)) x) r) := by
      have hLine : ContDiff ℝ (3 : ℕ) (fun x : ℝ => (r, x)) := contDiff_const.prodMk contDiff_id
      have hApp : ContDiff ℝ (3 : ℕ) (fun x : ℝ =>
          fderivWithin ℝ Fm (Ioo 0 b.T₁ ×ˢ (Set.univ : Set ℝ)) (r, x) (1, 0)) :=
        (hFd3.comp_contDiff hLine fun x => ⟨hr_oo, trivial⟩).clm_apply contDiff_const
      refine contDiffOn_univ.mp (hApp.contDiffOn.congr fun x _ => ?_)
      have hDiff : DifferentiableAt ℝ Fm (r, x) :=
        ((hFm_cd 1).differentiableOn one_ne_zero).differentiableAt (hU_open.mem_nhds ⟨hr_oo, trivial⟩)
      have hP : HasDerivAt (fun τ => (τ, x)) (1, 0) r := by
        simpa using (hasDerivAt_id r).prodMk (hasDerivAt_const r x)
      rw [fderivWithin_eq_fderiv (hU_open.uniqueDiffWithinAt ⟨hr_oo, trivial⟩) hDiff]
      exact (hDiff.hasFDerivAt.comp_hasDerivAt r hP).deriv
    have hCutCd := cutoffPeriodicFun_contDiff hL ha_loc_supp hab_supp hb_supp_loc hLenL
      hψj_cd hψj_per hψj_zero hSlice3.contDiffOn
    exact littleHolderOfPeriodicContDiffSucc hCutCd (cutoffPeriodicFun_periodic a_loc L hL hψj_per _)
  let Y_dot : ℝ → LittleHolder L 2 (1 / 2) := fun r =>
    if hr : r ∈ Icc t_lo t_hi then Classical.choose (hYdot_ex r hr) else 0
  have hYdot_lift : ∀ r ∈ Icc t_lo t_hi, liftCircle L (Y_dot r).val =
      cutoffPeriodicFun a_loc L hL ψj
        (fun x => deriv (fun τ => iteratedDeriv j (fun u => H (τ, u)) x) r) :=
    fun r hr => by dsimp only [Y_dot]; split_ifs; exact Classical.choose_spec (hYdot_ex r hr)
  let g : ℝ → LittleHolder L 2 (1 / 2) := fun r =>
    Y_dot r - fderiv ℝ G (f_cut r) (y r) + d₀ r • S07.Prop01AxialDerivative.axialDerivative (y r) + P r
  have hCut_agree : ∀ r ∈ Icc t_lo t_hi,
      EqOn (iteratedDeriv j (liftCircle L (f_cut r).val)) (iteratedDeriv j (fun u => H (r, u)))
        (Ioo a_loc b_loc) := by
    intro r hr x hx
    have hEqN : liftCircle L (f_cut r).val =ᶠ[𝓝 x] fun u => H (r, u) := by
      have hMem' : {y | y ∈ Ioo a_loc b_loc} ∈ 𝓝 x := isOpen_Ioo.mem_nhds hx
      filter_upwards [hMem'] with u hu
      exact (hSpec r (ht_icc_ico hr)).2.2.2.2.1 u (hSub_icc_delta ⟨hu.1.le, hu.2.le⟩)
    exact hEqN.iteratedDeriv_eq j
  have hy_cont_tlo : ContinuousOn y (Icc t_lo t_hi) := by
    let φ_y : ℝ → ℝ → ℝ := fun r x => iteratedDeriv j (fun u => H (r, u)) x
    have hy_eq : ∀ r ∈ Icc t_lo t_hi, liftCircle L (y r).val =
        cutoffPeriodicFun a_loc L hL ψj (φ_y r) := fun r hr => by
      rw [hy_lift r hr]
      exact cutoffPeriodicFun_congr_on_Ioo hL ha_loc_supp hb_supp_loc hLenL hψj_per hψj_zero
        (hCut_agree r hr)
    have hFm_cont : ContinuousOn (fun p : ℝ × ℝ => φ_y p.1 p.2) (Icc t_lo t_hi ×ˢ Icc a_loc b_loc) :=
      ((hComm j).1 0).continuousOn.mono fun p hp => ⟨ht_icc_oo hp.1, trivial⟩
    have hEachB : ∀ i : Fin 5, ∃ Bi ≥ 0, ∀ r ∈ Icc t_lo t_hi, ∀ x ∈ Icc a_loc b_loc,
        |iteratedDeriv i.1 (φ_y r) x| ≤ Bi := fun i => by
      have hC : ContinuousOn (fun p : ℝ × ℝ => iteratedDeriv (i.1 + j) (fun u => H (p.1, u)) p.2)
          (Icc t_lo t_hi ×ˢ Icc a_loc b_loc) :=
        ((hComm (i.1 + j)).1 0).continuousOn.mono fun p hp => ⟨ht_icc_oo hp.1, trivial⟩
      obtain ⟨Bi, hBi⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hC
      refine ⟨max Bi 0, le_max_right _ _, fun r hr x hx => ?_⟩
      have hIt : iteratedDeriv i.1 (φ_y r) x = iteratedDeriv (i.1 + j) (fun u => H (r, u)) x := by
        dsimp only [φ_y]; simp only [iteratedDeriv_eq_iterate, Function.iterate_add_apply]
      rw [hIt]
      simpa only [Real.norm_eq_abs] using (hBi (r, x) ⟨hr, hx⟩).trans (le_max_left _ _)
    choose By hBy0 hBy_le using hEachB
    let M_hi : ℝ := (Finset.univ.image By).max' (Finset.univ_nonempty.image _)
    have hMhi_nn : 0 ≤ M_hi :=
      (hBy0 0).trans (Finset.le_max' _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ 0)))
    have hCont_pt : ∀ z ∈ Icc a_loc b_loc, ContinuousOn (fun r => φ_y r z) (Icc t_lo t_hi) :=
      fun z hz => hFm_cont.comp (continuous_id.prodMk continuous_const).continuousOn
        fun r hr => ⟨hr, hz⟩
    have hCd_y : ∀ r ∈ Icc t_lo t_hi, ContDiffOn ℝ (3 + 1 : ℕ) (φ_y r) (Ioo a_loc b_loc) := by
      intro r hr
      have hr_oo := ht_icc_oo hr
      have hSlice : ContDiff ℝ (↑(⊤ : ℕ∞)) (fun u => H (r, u)) :=
        contDiff_iff_contDiffAt.mpr fun u =>
          contDiffAt_infty.mpr fun n =>
            ((hH_smooth.of_le (WithTop.coe_le_coe.mpr le_top :
              (n : ℕ∞ω) ≤ (⊤ : ℕ∞))).contDiffAt
              ((isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨hr_oo, trivial⟩)).comp u
              (contDiffAt_const.prodMk contDiffAt_id)
      refine ((contDiff_nat_iff_iteratedDeriv (𝕜 := ℝ) (n := 4)).mpr
        ⟨fun i _ => ?_, fun i _ => ?_⟩).contDiffOn
      · have hEq : iteratedDeriv i (φ_y r) = iteratedDeriv (i + j) (fun u => H (r, u)) := by
          ext x; dsimp only [φ_y]; simp only [iteratedDeriv_eq_iterate, Function.iterate_add_apply]
        rw [hEq]; exact hSlice.continuous_iteratedDeriv (i + j) (WithTop.coe_le_coe.mpr le_top)
      · have hEq : iteratedDeriv i (φ_y r) = iteratedDeriv (i + j) (fun u => H (r, u)) := by
          ext x; dsimp only [φ_y]; simp only [iteratedDeriv_eq_iterate, Function.iterate_add_apply]
        rw [hEq]
        exact (hSlice.of_le (WithTop.coe_le_coe.mpr le_top :
          ((i + j + 1 : ℕ) : ℕ∞ω) ≤ (⊤ : ℕ∞))).differentiable_iteratedDeriv (i + j)
          (by exact_mod_cast Nat.lt_succ_self (i + j))
    have hBd_y : ∀ r ∈ Icc t_lo t_hi, ∀ i ≤ 3 + 1, ∀ z ∈ Icc a_loc b_loc,
        |iteratedDeriv i (φ_y r) z| ≤ M_hi := fun r hr i hi z hz => by
      let iF : Fin 5 := ⟨i, by omega⟩
      exact (hBy_le iF r hr z hz).trans
        (Finset.le_max' _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ iF)))
    exact cutoff_littleHolder_continuousOn (m := 3) ha_loc_supp hab_supp hb_supp_loc hLenL
      hMhi_nn hψj_cd hψj_per hψj_zero hCont_pt hCd_y hBd_y hy_eq
  have hY : ContinuousOn y (Icc (t - d) t) := hy_cont_tlo.mono (ht_win_sub.trans ht_oo_sub)
  have hF_cont_tlo : ContinuousOn F_loc (Icc t_lo t_hi) := by
    have hCont_pt : ∀ z ∈ Icc a_loc b_loc,
        ContinuousOn (fun r => w_z r z - w_z r z_c) (Icc t_lo t_hi) := fun z hz =>
      ((hCont_wz z (hSub_icc_in hz)).mono ht_icc_ico).sub
        ((hCont_wz z_c hz_c_in).mono ht_icc_ico)
    have hCd_F : ∀ r ∈ Icc t_lo t_hi,
        ContDiffOn ℝ (2 + 1 : ℕ) (fun x => w_z r x - w_z r z_c) (Ioo a_loc b_loc) := fun r hr =>
      (((hSpec r (ht_icc_ico hr)).2.2.2.2.2.2.2.1.mono hSub_oo_in).of_le
        (by exact_mod_cast (by omega : 3 ≤ k))).sub contDiffOn_const
    have hBd_F : ∀ r ∈ Icc t_lo t_hi, ∀ i ≤ 2 + 1, ∀ z ∈ Icc a_loc b_loc,
        |iteratedDeriv i (fun x => w_z r x - w_z r z_c) z| ≤ 2 * M_w := by
      intro r hr i hi z hz
      rcases i with _ | i
      · simp only [iteratedDeriv_zero]
        have hBd := (hSpec r (ht_icc_ico hr)).2.2.2.2.2.2.2.2.2.1 0 (by omega)
        calc
          |w_z r z - w_z r z_c| ≤ |w_z r z| + |w_z r z_c| := abs_sub _ _
          _ ≤ M_w + M_w := add_le_add (hBd z (hSub_icc_in hz)) (hBd z_c hz_c_in)
          _ = 2 * M_w := by ring
      · have hEq : iteratedDeriv (i + 1) (fun x => w_z r x - w_z r z_c) z =
            iteratedDeriv (i + 1) (w_z r) z := by
          have hSub : (fun x => w_z r x - w_z r z_c) = fun x => w_z r x + (- w_z r z_c) := by
            ext x; ring
          rw [hSub, iteratedDeriv_eq_iterate, iteratedDeriv_eq_iterate]
          simp only [Function.iterate_succ_apply, deriv_add_const']
        rw [hEq]
        exact ((hSpec r (ht_icc_ico hr)).2.2.2.2.2.2.2.2.2.1 (i + 1) (by omega) z
          (hSub_icc_in hz)).trans (by linarith only [hMw])
    exact cutoff_littleHolder_continuousOn (m := 2) ha_loc_chi
      (ha_chi_supp.trans (hab_supp.trans hb_supp_chi)) hb_chi_loc hLenL (by positivity)
      hχ_cd hχ_per hχ_zero hCont_pt hCd_F hBd_F hF_lift
  have hP_cont_tlo : ContinuousOn P (Icc t_lo t_hi) :=
    littleHolder_mul_continuousOn hF_cont_tlo
      (S07.Prop01AxialDerivative.axialDerivative.continuous.comp_continuousOn hy_cont_tlo)
      hF_cd3 hAx_cd3 hP_mul
  have hP : ContinuousOn P (Icc (t - d) t) := hP_cont_tlo.mono (ht_win_sub.trans ht_oo_sub)
  have hYdot_cont_tlo : ContinuousOn Y_dot (Icc t_lo t_hi) := by
    let U : Set (ℝ × ℝ) := Ioo 0 b.T₁ ×ˢ Set.univ
    have hU_open : IsOpen U := isOpen_Ioo.prod isOpen_univ
    let φ_d : ℝ → ℝ → ℝ := fun r x => deriv (fun τ => iteratedDeriv j (fun u => H (τ, u)) x) r
    have hEachD : ∀ i : Fin 4, ∃ Bi ≥ 0, ∀ r ∈ Icc t_lo t_hi, ∀ x ∈ Icc a_loc b_loc,
        |iteratedDeriv i.1 (φ_d r) x| ≤ Bi := fun i => by
      let Fm_i : ℝ × ℝ → ℝ := fun p => iteratedDeriv (i.1 + j) (fun u => H (p.1, u)) p.2
      have hFm_i_cd := (hComm (i.1 + j)).1
      have hFd_cont : ContinuousOn (fun p : ℝ × ℝ => fderivWithin ℝ Fm_i U p (1, 0))
          (Icc t_lo t_hi ×ˢ Icc a_loc b_loc) :=
        (((hFm_i_cd 1).fderivWithin hU_open.uniqueDiffOn
          (by norm_num : ((0 : ℕ∞ω) + 1) ≤ (1 : ℕ))).clm_apply
          contDiffOn_const).continuousOn.mono fun p hp => ⟨ht_icc_oo hp.1, trivial⟩
      obtain ⟨Bi, hBi⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hFd_cont
      refine ⟨max Bi 0, le_max_right _ _, fun r hr x hx => ?_⟩
      have hEq1 : iteratedDeriv i.1 (φ_d r) x =
          iteratedDeriv (i.1 + j) (fun u => deriv (fun τ => H (τ, u)) r) x := by
        have hEqPt : φ_d r = fun u => iteratedDeriv j (fun v => deriv (fun τ => H (τ, v)) r) u := by
          ext u; exact ((hComm j).2 r (ht_icc_oo hr) u).deriv
        rw [hEqPt]
        simp only [iteratedDeriv_eq_iterate, Function.iterate_add_apply]
      have hEq2 : iteratedDeriv (i.1 + j) (fun u => deriv (fun τ => H (τ, u)) r) x =
          fderivWithin ℝ Fm_i U (r, x) (1, 0) := by
        have hDiff : DifferentiableAt ℝ Fm_i (r, x) :=
          ((hFm_i_cd 1).differentiableOn one_ne_zero).differentiableAt
            (hU_open.mem_nhds ⟨ht_icc_oo hr, trivial⟩)
        have hP : HasDerivAt (fun τ => (τ, x)) (1, 0) r := by
          simpa using (hasDerivAt_id r).prodMk (hasDerivAt_const r x)
        rw [fderivWithin_eq_fderiv (hU_open.uniqueDiffWithinAt ⟨ht_icc_oo hr, trivial⟩) hDiff,
          ← (hDiff.hasFDerivAt.comp_hasDerivAt r hP).deriv]
        exact ((hComm (i.1 + j)).2 r (ht_icc_oo hr) x).deriv.symm
      rw [hEq1, hEq2]
      simpa only [Real.norm_eq_abs] using (hBi (r, x) ⟨hr, hx⟩).trans (le_max_left _ _)
    choose Bd hBd0 hBd_le using hEachD
    let M_d : ℝ := (Finset.univ.image Bd).max' (Finset.univ_nonempty.image _)
    have hMd_nn : 0 ≤ M_d :=
      (hBd0 0).trans (Finset.le_max' _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ 0)))
    have hCont_pt : ∀ z ∈ Icc a_loc b_loc, ContinuousOn (fun r => φ_d r z) (Icc t_lo t_hi) := by
      intro z hz
      let Fm : ℝ × ℝ → ℝ := fun p => iteratedDeriv j (fun u => H (p.1, u)) p.2
      have hFd_cont : ContinuousOn (fun p : ℝ × ℝ => fderivWithin ℝ Fm U p (1, 0))
          (Icc t_lo t_hi ×ˢ Icc a_loc b_loc) :=
        (((hComm j).1 1).fderivWithin hU_open.uniqueDiffOn
          (by norm_num : ((0 : ℕ∞ω) + 1) ≤ (1 : ℕ))).clm_apply
          contDiffOn_const |>.continuousOn.mono fun p hp => ⟨ht_icc_oo hp.1, trivial⟩
      have hLine : ContinuousOn (fun r => fderivWithin ℝ Fm U (r, z) (1, 0)) (Icc t_lo t_hi) :=
        hFd_cont.comp (continuous_id.prodMk continuous_const).continuousOn fun r hr => ⟨hr, hz⟩
      refine hLine.congr fun r hr => ?_
      have hDiff : DifferentiableAt ℝ Fm (r, z) :=
        ((((hComm j).1 1).differentiableOn one_ne_zero).differentiableAt
          (hU_open.mem_nhds ⟨ht_icc_oo hr, trivial⟩))
      have hP : HasDerivAt (fun τ => (τ, z)) (1, 0) r := by
        simpa using (hasDerivAt_id r).prodMk (hasDerivAt_const r z)
      dsimp only
      rw [fderivWithin_eq_fderiv (hU_open.uniqueDiffWithinAt ⟨ht_icc_oo hr, trivial⟩) hDiff]
      exact (hDiff.hasFDerivAt.comp_hasDerivAt r hP).deriv
    have hCd_d : ∀ r ∈ Icc t_lo t_hi, ContDiffOn ℝ (2 + 1 : ℕ) (φ_d r) (Ioo a_loc b_loc) := by
      intro r hr
      let Fm : ℝ × ℝ → ℝ := fun p => iteratedDeriv j (fun u => H (p.1, u)) p.2
      have hFd3 : ContDiffOn ℝ (3 : ℕ) (fderivWithin ℝ Fm U) U :=
        ((hComm j).1 4).fderivWithin hU_open.uniqueDiffOn le_rfl
      have hSlice : ContDiff ℝ (3 : ℕ) (fun x : ℝ => fderivWithin ℝ Fm U (r, x) (1, 0)) :=
        (hFd3.comp_contDiff (contDiff_const.prodMk contDiff_id) fun x =>
          ⟨ht_icc_oo hr, trivial⟩).clm_apply contDiff_const
      refine hSlice.contDiffOn.congr fun x _ => ?_
      have hDiff : DifferentiableAt ℝ Fm (r, x) :=
        ((((hComm j).1 1).differentiableOn one_ne_zero).differentiableAt
          (hU_open.mem_nhds ⟨ht_icc_oo hr, trivial⟩))
      have hP : HasDerivAt (fun τ => (τ, x)) (1, 0) r := by
        simpa using (hasDerivAt_id r).prodMk (hasDerivAt_const r x)
      rw [fderivWithin_eq_fderiv (hU_open.uniqueDiffWithinAt ⟨ht_icc_oo hr, trivial⟩) hDiff]
      exact (hDiff.hasFDerivAt.comp_hasDerivAt r hP).deriv
    have hBd_d : ∀ r ∈ Icc t_lo t_hi, ∀ i ≤ 2 + 1, ∀ z ∈ Icc a_loc b_loc,
        |iteratedDeriv i (φ_d r) z| ≤ M_d := fun r hr i hi z hz => by
      let iF : Fin 4 := ⟨i, by omega⟩
      exact (hBd_le iF r hr z hz).trans
        (Finset.le_max' _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ iF)))
    exact cutoff_littleHolder_continuousOn (m := 2) ha_loc_supp hab_supp hb_supp_loc hLenL
      hMd_nn hψj_cd hψj_per hψj_zero hCont_pt hCd_d hBd_d hYdot_lift
  have hFcut_cont : ContinuousOn f_cut (Icc t_lo t_hi) := by
    rw [Metric.continuousOn_iff]
    intro s₀ hs₀ ε hε
    refine ⟨ε / (C_f + 1), by positivity, fun r hr hDist => ?_⟩
    rw [dist_eq_norm]
    calc
      ‖f_cut r - f_cut s₀‖ ≤ C_f * |r - s₀| := hLip_f r (ht_icc_ico hr) s₀ (ht_icc_ico hs₀)
      _ ≤ C_f * (ε / (C_f + 1)) := by
        apply mul_le_mul_of_nonneg_left _ hCf
        rw [Real.dist_eq] at hDist
        exact hDist.le
      _ < ε := by
        have hC1 : 0 < C_f + 1 := by linarith only [hCf]
        nlinarith only [hε, hCf, hC1, div_mul_cancel₀ ε hC1.ne']
  have hf_shift_mem : ∀ r ∈ Icc t_lo t_hi,
      f_cut r ∈ (fun p : ℝ × LittleHolder L 3 (1 / 2) =>
        S07.Prop01AxialTranslation.translateLittleHolder p.1 p.2) '' (Icc (-L) L ×ˢ K_prof) := fun r hr =>
    ⟨(0, f_cut r), ⟨⟨by linarith only [hL], hL.le⟩, (hSpec r (ht_icc_ico hr)).1⟩,
      AppG.ExteriorDrift.translateLittleHolder_zero_eq _⟩
  have hFd_cont_tlo : ContinuousOn (fun r => fderiv ℝ G (f_cut r)) (Icc t_lo t_hi) :=
    hLip_G.continuousOn.comp hFcut_cont hf_shift_mem
  have hg_cont_tlo : ContinuousOn g (Icc t_lo t_hi) :=
    ((hYdot_cont_tlo.sub (hFd_cont_tlo.clm_apply hy_cont_tlo)).add
      (hDrift.continuousOn.smul (S07.Prop01AxialDerivative.axialDerivative.continuous.comp_continuousOn hy_cont_tlo))).add
      hP_cont_tlo
  have hg : ContinuousOn g (Icc (t - d) t) := hg_cont_tlo.mono (ht_win_sub.trans ht_oo_sub)
  have hShift_cont : Continuous (AppG.ExteriorDrift.driftShift d₀ t) :=
    continuous_iff_continuousAt.mpr fun r =>
      (AppG.ExteriorDrift.hasDerivAt_driftShift (hDrift.intervalIntegrable r t)
        (hDrift.stronglyMeasurableAtFilter _ _) hDrift.continuousAt).continuousAt
  have hShift_bd : ∀ s ∈ Icc (t - d) t, |AppG.ExteriorDrift.driftShift d₀ t s| ≤ M_w * d := fun s hs =>
    AppG.ExteriorDriftCoefficients.abs_exterior_drift_shift_le hs hMw hd₀_bd
  have hA : ContinuousOn
      (fun s => fderiv ℝ G (S07.Prop01AxialTranslation.translateLittleHolder
        (AppG.ExteriorDrift.driftShift d₀ t s) (f_cut s))) (Icc (t - d) t) := by
    have hMov : ContinuousOn (fun s => S07.Prop01AxialTranslation.translateLittleHolder
        (AppG.ExteriorDrift.driftShift d₀ t s) (f_cut s)) (Icc (t - d) t) :=
      AppG.ExteriorDrift.continuousOn_moving_translate hL (by norm_num) (by norm_num)
        (hFcut_cont.mono (ht_win_sub.trans ht_oo_sub)) hShift_cont.continuousOn
    refine hLip_G.continuousOn.comp hMov fun s hs => ⟨(AppG.ExteriorDrift.driftShift d₀ t s, f_cut s),
      ⟨abs_le.mp ((hShift_bd s hs).trans hd_shift), (hSpec s (ht_icc_ico (ht_oo_sub (ht_win_sub hs)))).1⟩, rfl⟩
  have hEvol : ∀ s ∈ Icc (t - d) t,
      HasDerivAt (fun r => S07.Prop01AxialDerivative.lowerAxialOrder hL (by norm_num) (by norm_num) (y r))
        (fderiv ℝ G (f_cut s) (y s) - d₀ s • S07.Prop01AxialDerivative.axialDerivative (y s) - P s + g s) s := by
    have hLow_deriv : ∀ s ∈ Ioo t_lo t_hi,
        HasDerivAt (fun r => S07.Prop01AxialDerivative.lowerAxialOrder hL (by norm_num) (by norm_num) (y r))
          (Y_dot s) s := by
      refine hasDerivAt_of_liftEval_Icc (hYdot_cont_tlo.mono ht_oo_sub) fun r hr z => ?_
      have hr_icc := ht_oo_sub hr
      let y₀ : ℝ := a_loc + toIcoMod hL 0 (z - a_loc)
      have hy₀_ico : y₀ ∈ Ico a_loc (a_loc + L) :=
        ⟨by linarith only [(toIcoMod_mem_Ico' hL (z - a_loc)).1],
         by linarith only [(toIcoMod_mem_Ico' hL (z - a_loc)).2]⟩
      have hz_eq : y₀ + toIcoDiv hL 0 (z - a_loc) • L = z := by
        have h := toIcoMod_add_toIcoDiv_zsmul hL 0 (z - a_loc); dsimp only [y₀]; linarith only [h]
      have hFun_per : (fun τ => liftCircle L
          (S07.Prop01AxialDerivative.lowerAxialOrder hL (by norm_num) (by norm_num) (y τ)).val z) =
          fun τ => liftCircle L (y τ).val y₀ := by
        ext τ
        have hPerY := liftCircle_periodic (y τ).val
        change liftCircle L (y τ).val z = _
        conv_lhs => rw [← hz_eq]
        exact hPerY.zsmul _ _
      have hRhs_per : liftCircle L (Y_dot r).val z = liftCircle L (Y_dot r).val y₀ := by
        have hPerYd := liftCircle_periodic (Y_dot r).val
        conv_lhs => rw [← hz_eq]
        exact hPerYd.zsmul _ _
      rw [hFun_per, hRhs_per]
      by_cases hyIn : y₀ ∈ Ioo a_supp b_supp
      · have hEq_nhds : (fun τ => liftCircle L (y τ).val y₀) =ᶠ[𝓝 r]
            fun τ => ψ y₀ ^ j * iteratedDeriv j (fun u => H (τ, u)) y₀ := by
          filter_upwards [isOpen_Ioo.mem_nhds hr] with τ hτ
          have hτ_icc := ht_oo_sub hτ
          rw [hy_lift τ hτ_icc, cutoffPeriodicFun_eq_on_Ico hL _ _ hy₀_ico,
            hCut_agree τ hτ_icc ⟨ha_loc_supp.trans hyIn.1, hyIn.2.trans hb_supp_loc⟩]
        have hDt := (hComm j).2 r (ht_icc_oo hr_icc) y₀
        have hDeriv_comm : HasDerivAt (fun τ => ψ y₀ ^ j * iteratedDeriv j (fun u => H (τ, u)) y₀)
            (ψ y₀ ^ j * deriv (fun τ => iteratedDeriv j (fun u => H (τ, u)) y₀) r) r := by
          have hD := (hDt.const_mul (ψ y₀ ^ j))
          rw [hDt.deriv]
          exact hD
        rw [hYdot_lift r hr_icc, cutoffPeriodicFun_eq_on_Ico hL _ _ hy₀_ico]
        exact hDeriv_comm.congr_of_eventuallyEq hEq_nhds
      · have hEq0 : (fun τ => liftCircle L (y τ).val y₀) =ᶠ[𝓝 r] fun _ => (0 : ℝ) := by
          filter_upwards [isOpen_Ioo.mem_nhds hr] with τ hτ
          rw [hy_lift τ (ht_oo_sub hτ), cutoffPeriodicFun_eq_on_Ico hL _ _ hy₀_ico]
          dsimp only [ψj]
          rw [hψ_zero y₀ (Ico_subset_Icc_self hy₀_ico) hyIn, zero_pow (by omega : j ≠ 0), zero_mul]
        rw [hYdot_lift r hr_icc, cutoffPeriodicFun_eq_on_Ico hL _ _ hy₀_ico]
        dsimp only [ψj]
        rw [hψ_zero y₀ (Ico_subset_Icc_self hy₀_ico) hyIn, zero_pow (by omega : j ≠ 0), zero_mul]
        exact (hasDerivAt_const r (0 : ℝ)).congr_of_eventuallyEq hEq0
    intro s hs
    have hSum : fderiv ℝ G (f_cut s) (y s) - d₀ s • S07.Prop01AxialDerivative.axialDerivative (y s) - P s + g s =
        Y_dot s := by dsimp only [g]; abel
    rw [hSum]
    exact hLow_deriv s (ht_win_sub hs)
  have hCov : ∀ s ∈ Icc (t - d) t,
      S07.Prop01AxialTranslation.translateLittleHolder (AppG.ExteriorDrift.driftShift d₀ t s)
          (fderiv ℝ G (f_cut s) (y s)) =
        fderiv ℝ G (S07.Prop01AxialTranslation.translateLittleHolder
          (AppG.ExteriorDrift.driftShift d₀ t s) (f_cut s))
          (S07.Prop01AxialTranslation.translateLittleHolder
            (AppG.ExteriorDrift.driftShift d₀ t s) (y s)) := by
    intro s hs
    have hs_ico := ht_icc_ico (ht_oo_sub (ht_win_sub hs))
    have hf_pos : ∀ z : AddCircle L, 0 < f_cut s z := fun z =>
      hc_min.trans_le (hK_band (f_cut s) (hSpec s hs_ico).1 z).1
    have hTf_pos : ∀ z : AddCircle L,
        0 < S07.Prop01AxialTranslation.translateLittleHolder (AppG.ExteriorDrift.driftShift d₀ t s) (f_cut s) z := by
      intro z
      obtain ⟨x, rfl⟩ := Quotient.exists_rep z
      change 0 < liftCircle L (S07.Prop01AxialTranslation.translateLittleHolder _ (f_cut s)).val x
      exact hc_min.trans_le (hK_band (f_cut s) (hSpec s hs_ico).1 ((x + AppG.ExteriorDrift.driftShift d₀ t s : ℝ) : AddCircle L)).1
    have hEqCov : (fun w => G (S07.Prop01AxialTranslation.translateLittleHolder (AppG.ExteriorDrift.driftShift d₀ t s) w)) =ᶠ[𝓝 (f_cut s)]
        fun w => S07.Prop01AxialTranslation.translateLittleHolder (AppG.ExteriorDrift.driftShift d₀ t s) (G w) := by
      have hBall : Metric.ball (f_cut s) (c_min / 2) ∈ 𝓝 (f_cut s) :=
        Metric.ball_mem_nhds _ (by positivity)
      filter_upwards [hBall] with w hw
      have hw_pos : ∀ z : AddCircle L, 0 < w z := by
        intro z
        obtain ⟨x, rfl⟩ := Quotient.exists_rep z
        change 0 < w (x : AddCircle L)
        have hSub : |(w - f_cut s).val (x : AddCircle (1 / setup.ε))| ≤ ‖w - f_cut s‖ :=
          AppG.ExteriorDriftInterpolation.abs_circleJet_le_littleHolder_norm (j := 0)
            (w - f_cut s) (Nat.zero_le 3) x
        have hDist : ‖w - f_cut s‖ < c_min / 2 := by
          rw [← dist_eq_norm]; exact Metric.mem_ball.mp hw
        have hFc : c_min ≤ (f_cut s).val (x : AddCircle (1 / setup.ε)) :=
          (hK_band (f_cut s) (hSpec s hs_ico).1 (x : AddCircle (1 / setup.ε))).1
        have h1 : |w.val (x : AddCircle (1 / setup.ε)) - (f_cut s).val (x : AddCircle (1 / setup.ε))| < c_min / 2 :=
          hSub.trans_lt hDist
        have hW_lt : -(c_min / 2) < w.val (x : AddCircle (1 / setup.ε)) - (f_cut s).val (x : AddCircle (1 / setup.ε)) :=
          (abs_lt.mp h1).1
        have hw_gt : c_min / 2 < w.val (x : AddCircle (1 / setup.ε)) := by linarith only [hFc, hW_lt]
        exact (by linarith only [hc_min] : (0 : ℝ) < c_min / 2).trans hw_gt
      obtain ⟨u, π, hStokes, hKin⟩ := hG_rep w hw_pos
      apply Subtype.ext; apply Subtype.ext; funext z
      obtain ⟨x, rfl⟩ := Quotient.exists_rep z
      change liftCircle L (G (S07.Prop01AxialTranslation.translateLittleHolder _ w)).val x =
        liftCircle L (S07.Prop01AxialTranslation.translateLittleHolder _ (G w)).val x
      rw [hG_trans w u π hw_pos hStokes]
      exact (hKin (x + AppG.ExteriorDrift.driftShift d₀ t s)).symm
    exact AppG.ExteriorDrift.fderiv_translate_graphVelocity (y s)
      (hG_ana (f_cut s) hf_pos).differentiableAt
      (hG_ana _ hTf_pos).differentiableAt hEqCov
  have hWin_at := fun (s : ℝ) (hs : s ∈ Icc (t - d) t) =>
    let hs_ico := ht_icc_ico (ht_oo_sub (ht_win_sub hs))
    let hS := hSpec s hs_ico
    hWin_spec (f_cut s) (w_r s) (w_z s) hS.1 hS.2.1 hS.2.2.1
      (fun i hi z hz => by
        have hEqZ : liftCircle L (f_cut s).val z = liftCircle L (b.h s) z :=
          hS.2.2.2.2.1 z (hSub_icc_delta hz)
        have hEqN : liftCircle L (f_cut s).val =ᶠ[𝓝 z] liftCircle L (b.h s) := by
          have hz_oo : z ∈ Ioo (a_in - δ) (b_in + δ) :=
            ⟨by linarith only [(hSub_icc_in hz).1, hδ], by linarith only [(hSub_icc_in hz).2, hδ]⟩
          filter_upwards [isOpen_Ioo.mem_nhds hz_oo] with x hx
          exact hS.2.2.2.2.1 x ⟨hx.1.le, hx.2.le⟩
        have _ := hEqZ
        change |iteratedDeriv i (liftCircle L (f_cut s).val) z| ≤ M_k
        rw [hEqN.iteratedDeriv_eq i]
        exact hh_bd s hs_ico i hi z (hSub_icc_in hz))
      (fun z hz w hw => by
        have hEqZ : liftCircle L (f_cut s).val =ᶠ[𝓝 z] liftCircle L (b.h s) := by
          have hz_oo : z ∈ Ioo (a_in - δ) (b_in + δ) :=
            ⟨by linarith only [(hSub_icc_in hz).1, hδ], by linarith only [(hSub_icc_in hz).2, hδ]⟩
          filter_upwards [isOpen_Ioo.mem_nhds hz_oo] with x hx
          exact hS.2.2.2.2.1 x ⟨hx.1.le, hx.2.le⟩
        have hEqW : liftCircle L (f_cut s).val =ᶠ[𝓝 w] liftCircle L (b.h s) := by
          have hw_oo : w ∈ Ioo (a_in - δ) (b_in + δ) :=
            ⟨by linarith only [(hSub_icc_in hw).1, hδ], by linarith only [(hSub_icc_in hw).2, hδ]⟩
          filter_upwards [isOpen_Ioo.mem_nhds hw_oo] with x hx
          exact hS.2.2.2.2.1 x ⟨hx.1.le, hx.2.le⟩
        change |iteratedDeriv k (liftCircle L (f_cut s).val) z -
          iteratedDeriv k (liftCircle L (f_cut s).val) w| ≤ M_k * dist z w ^ (1 / 2 : ℝ)
        rw [hEqZ.iteratedDeriv_eq k, hEqW.iteratedDeriv_eq k]
        exact hh_hol s hs_ico z (hSub_icc_in hz) w (hSub_icc_in hw))
      (hS.2.2.2.2.2.2.1.mono hSub_oo_in)
      (hS.2.2.2.2.2.2.2.1.mono hSub_oo_in)
      (fun i hi z hz => ⟨hS.2.2.2.2.2.2.2.2.1 i hi z (hSub_icc_in hz),
        hS.2.2.2.2.2.2.2.2.2.1 i hi z (hSub_icc_in hz)⟩)
      (fun z hz w hw => ⟨hS.2.2.2.2.2.2.2.2.2.2.1 z (hSub_icc_in hz) w (hSub_icc_in hw),
        hS.2.2.2.2.2.2.2.2.2.2.2.1 z (hSub_icc_in hz) w (hSub_icc_in hw)⟩)
  have hVariation : ∀ s ∈ Icc (t - d) t,
      ‖fderiv ℝ G (S07.Prop01AxialTranslation.translateLittleHolder (AppG.ExteriorDrift.driftShift d₀ t s) (f_cut s)) -
        fderiv ℝ G (f_cut t)‖ ≤ max ((K_lip : ℝ) * (C_f + M_w * (6 * B_f))) (4 * M_w) * d := by
    intro s hs
    have hs_ico := ht_icc_ico (ht_oo_sub (ht_win_sub hs))
    have ht_ico := ht_icc_ico (ht_oo_sub (ht_win_sub ⟨htd_t, le_rfl⟩))
    have hfr_cd := (hSpec s hs_ico).2.1
    obtain ⟨fHigher, hfHigher_lift⟩ :=
      littleHolderOfPeriodicContDiffSucc (m := 4)
        (hfr_cd.of_le (WithTop.coe_le_coe.mpr le_top)) (liftCircle_periodic (f_cut s).val)
    have hLowEq : S07.Prop01AxialDerivative.lowerAxialOrder hL (by norm_num) (by norm_num) fHigher =
        f_cut s := by
      apply Subtype.ext; apply Subtype.ext; funext z
      obtain ⟨x, rfl⟩ := Quotient.exists_rep z
      exact congrFun hfHigher_lift x
    have hAxBd : ‖S07.Prop01AxialDerivative.axialDerivative fHigher‖ ≤ 6 * B_f := by
      obtain ⟨J_f, M_j, H_j, hJB, hSumB⟩ := (hSpec s hs_ico).2.2.2.1
      have hM5_le : M_j 5 ≤ B_f := by
        have hMem5 : 5 ∈ Finset.range (k + 1) := Finset.mem_range.mpr (by omega)
        have hS := Finset.single_le_sum (fun i hi => hJB.M_nonneg i (by
          exact Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))) hMem5
        linarith only [hS, hJB.H_nonneg, hSumB]
      have hJet5 : ∀ i ≤ 5, ∀ z : ℝ, |circleJet L i (f_cut s).val.val z| ≤ B_f := by
        intro i hi z
        rcases eq_or_lt_of_le hi with rfl | hi4
        · have h1 := hJB.jet_le 5 (by omega) z (by simp)
          have h2 := J_f.agree 5 (by omega) (Set.mem_univ z)
          rw [h2, iteratedFDerivWithin_univ] at h1
          have h3 : |circleJet L 5 (f_cut s).val.val z| ≤ ‖iteratedFDeriv ℝ 5 (liftCircle L (f_cut s).val) z‖ := by
            change |iteratedDeriv 5 (liftCircle L (f_cut s).val) z| ≤ _
            rw [iteratedDeriv_eq_iteratedFDeriv, ← Real.norm_eq_abs]
            simpa using (iteratedFDeriv ℝ 5 (liftCircle L (f_cut s).val) z).le_opNorm (fun _ => (1 : ℝ))
          exact h3.trans (h1.trans hM5_le)
        · exact (hSpec s hs_ico).2.2.2.2.2.1 i (by omega) z
      have hHol4 : ∀ x y : ℝ, |circleJet L 3 (S07.Prop01AxialDerivative.axialDerivative fHigher).val.val x -
          circleJet L 3 (S07.Prop01AxialDerivative.axialDerivative fHigher).val.val y| ≤
          (2 * B_f) * dist (x : AddCircle L) (y : AddCircle L) ^ (1 / 2 : ℝ) := by
        have hEq4 : ∀ z : ℝ, circleJet L 3 (S07.Prop01AxialDerivative.axialDerivative fHigher).val.val z =
            circleJet L 4 (f_cut s).val.val z := fun z => by
          change iteratedDeriv 3 (liftCircle L (S07.Prop01AxialDerivative.axialDerivative fHigher).val) z =
            iteratedDeriv 4 (liftCircle L (f_cut s).val) z
          have hL1 : liftCircle L (S07.Prop01AxialDerivative.axialDerivative fHigher).val =
              deriv (liftCircle L (f_cut s).val) := by
            rw [S07.Prop01AxialDerivative.liftCircle_axialDerivative fHigher, hfHigher_lift]
          rw [hL1, ← iteratedDeriv_succ']
        intro x y
        rw [hEq4 x, hEq4 y]
        exact AppG.ExteriorDriftProductNorm.abs_lower_circleJet_sub_le_of_circleJet_bounds
          (by norm_num) (by norm_num) hBf (hfr_cd.of_le (WithTop.coe_le_coe.mpr le_top))
          (by omega : 4 < 5) hJet5 x y
      have hAx3 : ∀ i ≤ 3, ∀ z : ℝ,
          |circleJet L i (S07.Prop01AxialDerivative.axialDerivative fHigher).val.val z| ≤ B_f := by
        intro i hi z
        have hL1 : liftCircle L (S07.Prop01AxialDerivative.axialDerivative fHigher).val =
            deriv (liftCircle L (f_cut s).val) := by
          rw [S07.Prop01AxialDerivative.liftCircle_axialDerivative fHigher, hfHigher_lift]
        have hEq : circleJet L i (S07.Prop01AxialDerivative.axialDerivative fHigher).val.val z =
            circleJet L (i + 1) (f_cut s).val.val z := by
          change iteratedDeriv i (liftCircle L (S07.Prop01AxialDerivative.axialDerivative fHigher).val) z =
            iteratedDeriv (i + 1) (liftCircle L (f_cut s).val) z
          rw [hL1, ← iteratedDeriv_succ']
        rw [hEq]
        exact hJet5 (i + 1) (by omega) z
      have hN := AppG.ExteriorDriftProductNorm.littleHolder_norm_le_of_circleJet_bounds
        (S07.Prop01AxialDerivative.axialDerivative fHigher) hBf (by positivity) hAx3 hHol4
      linarith only [hN]
    have hTime : ‖S07.Prop01AxialDerivative.lowerAxialOrder hL (by norm_num) (by norm_num) fHigher -
        f_cut t‖ ≤ C_f * d := by
      rw [hLowEq]
      refine (hLip_f s hs_ico t ht_ico).trans (mul_le_mul_of_nonneg_left ?_ hCf)
      rw [abs_of_nonpos (sub_nonpos.mpr hs.2), neg_sub]
      linarith only [hs.1]
    have hMemS : S07.Prop01AxialTranslation.translateLittleHolder (AppG.ExteriorDrift.driftShift d₀ t s)
        (S07.Prop01AxialDerivative.lowerAxialOrder hL (by norm_num) (by norm_num) fHigher) ∈
        (fun p : ℝ × LittleHolder L 3 (1 / 2) =>
          S07.Prop01AxialTranslation.translateLittleHolder p.1 p.2) '' (Icc (-L) L ×ˢ K_prof) := by
      rw [hLowEq]
      exact ⟨(AppG.ExteriorDrift.driftShift d₀ t s, f_cut s),
        ⟨abs_le.mp ((hShift_bd s hs).trans hd_shift), (hSpec s hs_ico).1⟩, rfl⟩
    have hMemT : f_cut t ∈ (fun p : ℝ × LittleHolder L 3 (1 / 2) =>
        S07.Prop01AxialTranslation.translateLittleHolder p.1 p.2) '' (Icc (-L) L ×ˢ K_prof) :=
      hf_shift_mem t (ht_oo_sub (ht_win_sub ⟨htd_t, le_rfl⟩))
    have hOp : ‖fderiv ℝ G (S07.Prop01AxialTranslation.translateLittleHolder (AppG.ExteriorDrift.driftShift d₀ t s)
          (S07.Prop01AxialDerivative.lowerAxialOrder hL (by norm_num) (by norm_num) fHigher)) -
          fderiv ℝ G (f_cut t)‖ ≤
        (K_lip : ℝ) * ‖S07.Prop01AxialTranslation.translateLittleHolder (AppG.ExteriorDrift.driftShift d₀ t s)
          (S07.Prop01AxialDerivative.lowerAxialOrder hL (by norm_num) (by norm_num) fHigher) -
          f_cut t‖ :=
      hLip_G.norm_sub_le hMemS hMemT
    have hSub := AppG.ExteriorDriftCoefficients.fderiv_translated_profile_sub_le
      hL (by norm_num) (by norm_num) G fHigher (f_cut t)
      (K_lip.coe_nonneg) (by positivity) hAxBd (hShift_bd s hs) hTime hOp
    rw [hLowEq] at hSub
    exact hSub.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hd_pos.le)
  have hTransport : ∀ s ∈ Icc (t - d) t,
      ‖AppG.ExteriorDrift.timeCutoff t d s • S07.Prop01AxialTranslation.translateLittleHolder
          (AppG.ExteriorDrift.driftShift d₀ t s) (P s)‖ ≤
        (max ((K_lip : ℝ) * (C_f + M_w * (6 * B_f))) (4 * M_w) * ell + ν * Cℓ) *
          ‖AppG.ExteriorDrift.timeCutoff t d s • S07.Prop01AxialTranslation.translateLittleHolder
            (AppG.ExteriorDrift.driftShift d₀ t s) (y s)‖ +
          Cℓν * ‖S07.Prop01AxialDerivative.lowerAxialOrder hL (by norm_num) (by norm_num)
            (AppG.ExteriorDrift.timeCutoff t d s • S07.Prop01AxialTranslation.translateLittleHolder
              (AppG.ExteriorDrift.driftShift d₀ t s) (y s))‖ := by
    intro s hs
    have hs_tlo := ht_oo_sub (ht_win_sub hs)
    let b_sh := AppG.ExteriorDrift.driftShift d₀ t s
    let Y_s := AppG.ExteriorDrift.timeCutoff t d s • S07.Prop01AxialTranslation.translateLittleHolder b_sh (y s)
    let p_s := AppG.ExteriorDrift.timeCutoff t d s • S07.Prop01AxialTranslation.translateLittleHolder b_sh (P s)
    let F_s := S07.Prop01AxialTranslation.translateLittleHolder b_sh (F_loc s)
    have hMul_s : ∀ z : AddCircle L, p_s z = F_s z * S07.Prop01AxialDerivative.axialDerivative Y_s z := by
      intro z
      have hP_z : ∀ w : AddCircle L,
          P s w = (F_loc s : AddCircle L → ℝ) w * S07.Prop01AxialDerivative.axialDerivative (y s) w :=
        hP_mul s hs_tlo
      exact AppG.ExteriorDrift.cutoff_translated_advection_apply (s := s) (t := t) (d := d)
        (b := b_sh) hP_z z
    have hF_norm : ‖F_s‖ ≤ C_block := by
      rw [(S07.Prop01AxialTranslation.translateLittleHolder b_sh).norm_map]
      exact ((hWin_at s hs).1 (F_loc s) (hF_lift s hs_tlo)).1
    have hF_sup : ∀ x : ℝ, |circleJet L 0 F_s.val.val x| ≤ M_w * ell := by
      intro x
      change |liftCircle L (S07.Prop01AxialTranslation.translateLittleHolder b_sh (F_loc s)).val x| ≤ M_w * ell
      exact ((hWin_at s hs).1 (F_loc s) (hF_lift s hs_tlo)).2 (x + b_sh)
    have hProd := hCν_spec (mul_nonneg hMw hell.le) F_s p_s Y_s hF_sup hMul_s
    have hLead_le : (4 * (M_w * ell) + ν * ‖F_s‖) * ‖Y_s‖ ≤
        (max ((K_lip : ℝ) * (C_f + M_w * (6 * B_f))) (4 * M_w) * ell + ν * Cℓ) * ‖Y_s‖ := by
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      apply add_le_add
      · have h1 : 4 * M_w ≤ max ((K_lip : ℝ) * (C_f + M_w * (6 * B_f))) (4 * M_w) := le_max_right _ _
        nlinarith only [h1, hell]
      · exact mul_le_mul_of_nonneg_left (hF_norm.trans hCℓ_block) hν.le
    have hLow_le : (Cν * ‖F_s‖) * ‖S07.Prop01AxialDerivative.lowerAxialOrder hL (by norm_num) (by norm_num) Y_s‖ ≤
        Cℓν * ‖S07.Prop01AxialDerivative.lowerAxialOrder hL (by norm_num) (by norm_num) Y_s‖ := by
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      exact (mul_le_mul_of_nonneg_left (hF_norm.trans hCℓ_block) hCν.le).trans hCℓν
    exact hProd.trans (add_le_add hLead_le hLow_le)
  have hData : ∀ s ∈ Icc (t - d) t,
      ‖g s‖ + ‖S07.Prop01AxialDerivative.lowerAxialOrder hL (by norm_num) (by norm_num) (y s)‖ ≤ Cℓ := by
    obtain ⟨_M_loc, _hMloc_nn, hLoc_bd⟩ := hLoc_succ (t - d) t
      (by linarith only [ht.1, hd_pos]) htd_t ht.2
    intro s hs
    have hs_tlo := ht_oo_sub (ht_win_sub hs)
    have hs_ico := ht_icc_ico hs_tlo
    have hS := hSpec s hs_ico
    have hW := hWin_at s hs
    have hY_bd : ‖S07.Prop01AxialDerivative.lowerAxialOrder hL (by norm_num) (by norm_num) (y s)‖ ≤ C_block :=
      (hW.2.1 (y s) (hy_lift s hs_tlo)).1
    obtain ⟨R_shift, hR_bd, hR_eq⟩ := (hW.2.1 (y s) (hy_lift s hs_tlo)).2
    have hwr_cd3 : ContDiffOn ℝ (k + 1 : ℕ) (w_r s) (Ioo a_in b_in) := (hLoc_bd s hs).1
    have hwz_cd3 : ContDiffOn ℝ (k + 1 : ℕ) (w_z s) (Ioo a_in b_in) := (hLoc_bd s hs).2.1
    have hWr_ex : ∃ G_wr : LittleHolder L 2 (1 / 2),
        liftCircle L G_wr.val = cutoffPeriodicFun a_loc L hL ψj (iteratedDeriv j (w_r s)) := by
      have hCd : ContDiffOn ℝ (2 + 1 : ℕ) (iteratedDeriv j (w_r s)) (Ioo a_loc b_loc) :=
        contDiffOn_iteratedDeriv_open isOpen_Ioo
          ((hwr_cd3.mono hSub_oo_in).of_le (by exact_mod_cast (by omega : j + 3 ≤ k + 1)))
      have hCutCd := cutoffPeriodicFun_contDiff hL ha_loc_supp hab_supp hb_supp_loc hLenL
        hψj_cd hψj_per hψj_zero hCd
      exact littleHolderOfPeriodicContDiffSucc hCutCd (cutoffPeriodicFun_periodic a_loc L hL hψj_per _)
    obtain ⟨G_wr, hGwr_lift⟩ := hWr_ex
    have hGwr_bd : ‖G_wr‖ ≤ C_block := hW.2.2.1 G_wr hGwr_lift
    have hWz_ex : ∀ i : Fin j, ∃ u : LittleHolder L 2 (1 / 2),
        liftCircle L u.val = cutoffPeriodicFun a_loc L hL χ_loc (iteratedDeriv (i.1 + 1) (w_z s)) := by
      intro i
      have hCd : ContDiffOn ℝ (2 + 1 : ℕ) (iteratedDeriv (i.1 + 1) (w_z s)) (Ioo a_loc b_loc) :=
        contDiffOn_iteratedDeriv_open isOpen_Ioo
          ((hwz_cd3.mono hSub_oo_in).of_le (by exact_mod_cast (by omega : (i.1 + 1) + 3 ≤ k + 1)))
      have hCutCd := cutoffPeriodicFun_contDiff hL ha_loc_chi
        (ha_chi_supp.trans (hab_supp.trans hb_supp_chi)) hb_chi_loc hLenL hχ_cd hχ_per hχ_zero hCd
      exact littleHolderOfPeriodicContDiffSucc hCutCd (cutoffPeriodicFun_periodic a_loc L hL hχ_per _)
    choose G_wz hGwz_lift using hWz_ex
    have hGwz_cd : ∀ i : Fin j, ContDiff ℝ (3 : ℕ) (liftCircle L (G_wz i).val) := fun i => by
      rw [hGwz_lift i]
      exact cutoffPeriodicFun_contDiff hL ha_loc_chi
        (ha_chi_supp.trans (hab_supp.trans hb_supp_chi)) hb_chi_loc hLenL hχ_cd hχ_per hχ_zero
        (contDiffOn_iteratedDeriv_open isOpen_Ioo
          ((hwz_cd3.mono hSub_oo_in).of_le (by exact_mod_cast (by omega : (i.1 + 1) + 3 ≤ k + 1))))
    have hH_ex : ∀ i : Fin j, ∃ v : LittleHolder L 2 (1 / 2),
        liftCircle L v.val =
          cutoffPeriodicFun a_loc L hL ψj (iteratedDeriv (j - i.1) (liftCircle L (f_cut s).val)) := by
      intro i
      have hCd : ContDiffOn ℝ (2 + 1 : ℕ)
          (iteratedDeriv (j - i.1) (liftCircle L (f_cut s).val)) (Ioo a_loc b_loc) :=
        contDiffOn_iteratedDeriv_open isOpen_Ioo
          (hS.2.1.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffOn
      have hCutCd := cutoffPeriodicFun_contDiff hL ha_loc_supp hab_supp hb_supp_loc hLenL
        hψj_cd hψj_per hψj_zero hCd
      exact littleHolderOfPeriodicContDiffSucc hCutCd (cutoffPeriodicFun_periodic a_loc L hL hψj_per _)
    choose G_h hGh_lift using hH_ex
    have hGh_cd : ∀ i : Fin j, ContDiff ℝ (3 : ℕ) (liftCircle L (G_h i).val) := fun i => by
      rw [hGh_lift i]
      exact cutoffPeriodicFun_contDiff hL ha_loc_supp hab_supp hb_supp_loc hLenL
        hψj_cd hψj_per hψj_zero (contDiffOn_iteratedDeriv_open isOpen_Ioo
          (hS.2.1.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffOn)
    have hProd_ex : ∀ i : Fin j, ∃ p : LittleHolder L 2 (1 / 2),
        ∀ z : AddCircle L, p z = G_wz i z * G_h i z := fun i =>
      littleHolder_mul_exists (hGwz_cd i) (hGh_cd i)
    choose G_prod hGprod_mul using hProd_ex
    have hProd_bd : ∀ i : Fin j, ‖G_prod i‖ ≤ 26 * C_block * C_block := fun i => by
      have h1 := hW.2.2.2.1 (i.1 + 1) (by omega) (G_wz i) (hGwz_lift i)
      have h2 := hW.2.2.2.2.1 (j - i.1) (by omega) (G_h i) (hGh_lift i)
      exact (littleHolder_mul_norm_le (hGprod_mul i)).trans
        (by nlinarith only [h1, h2, norm_nonneg (G_wz i), norm_nonneg (G_h i), hCblock])
    have hWz0_ex : ∃ u : LittleHolder L 2 (1 / 2),
        liftCircle L u.val = cutoffPeriodicFun a_loc L hL χ_loc (iteratedDeriv 0 (w_z s)) := by
      have hCd : ContDiffOn ℝ (2 + 1 : ℕ) (iteratedDeriv 0 (w_z s)) (Ioo a_loc b_loc) :=
        contDiffOn_iteratedDeriv_open isOpen_Ioo
          ((hwz_cd3.mono hSub_oo_in).of_le (by exact_mod_cast (by omega : 0 + 3 ≤ k + 1)))
      have hCutCd := cutoffPeriodicFun_contDiff hL ha_loc_chi
        (ha_chi_supp.trans (hab_supp.trans hb_supp_chi)) hb_chi_loc hLenL hχ_cd hχ_per hχ_zero hCd
      exact littleHolderOfPeriodicContDiffSucc hCutCd (cutoffPeriodicFun_periodic a_loc L hL hχ_per _)
    obtain ⟨G_wz0, hGwz0_lift⟩ := hWz0_ex
    have hGwz0_cd : ContDiff ℝ (3 : ℕ) (liftCircle L G_wz0.val) := by
      rw [hGwz0_lift]
      exact cutoffPeriodicFun_contDiff hL ha_loc_chi
        (ha_chi_supp.trans (hab_supp.trans hb_supp_chi)) hb_chi_loc hLenL hχ_cd hχ_per hχ_zero
        (contDiffOn_iteratedDeriv_open isOpen_Ioo
          ((hwz_cd3.mono hSub_oo_in).of_le (by exact_mod_cast (by omega : 0 + 3 ≤ k + 1))))
    let ψd : ℝ → ℝ := fun x => deriv ψj x
    have hψd_cd : ContDiff ℝ (↑(⊤ : ℕ∞)) ψd := by
      have hAll : ∀ n : ℕ, ContDiff ℝ n ψd := fun n => by
        have h : ContDiff ℝ (n + 1 : ℕ) ψj := hψj_cd.of_le (WithTop.coe_le_coe.mpr le_top)
        exact (contDiff_nat_iff_iteratedDeriv (n := n)).mpr
          ⟨fun i hi => by
            have hEq : iteratedDeriv i ψd = iteratedDeriv (i + 1) ψj := by
              ext x; simp only [ψd, iteratedDeriv_eq_iterate, Function.iterate_succ_apply]
            rw [hEq]; exact h.continuous_iteratedDeriv (i + 1) (by exact_mod_cast Nat.succ_le_succ hi),
           fun i hi => by
            have hEq : iteratedDeriv i ψd = iteratedDeriv (i + 1) ψj := by
              ext x; simp only [ψd, iteratedDeriv_eq_iterate, Function.iterate_succ_apply]
            rw [hEq]; exact h.differentiable_iteratedDeriv (i + 1) (by exact_mod_cast Nat.succ_lt_succ hi)⟩
      exact contDiff_iff_contDiffAt.mpr fun x =>
        contDiffAt_infty.mpr fun n => (hAll n).contDiffAt
    have hψd_per : Function.Periodic ψd L := fun x => by
      have hEq : (fun y => ψj (y + L)) = ψj := funext hψj_per
      change deriv ψj (x + L) = deriv ψj x
      rw [← deriv_comp_add_const ψj L x, hEq]
    have hψd_zero : ∀ z ∈ Icc a_loc (a_loc + L), z ∉ Ioo a_supp b_supp → ψd z = 0 := by
      intro z hz hzOut
      have hDiffψ : DifferentiableAt ℝ ψ z :=
        (hψ_cd.of_le (WithTop.coe_le_coe.mpr le_top : (1 : ℕ∞ω) ≤ (⊤ : ℕ∞))).differentiable
          one_ne_zero z
      have hPow : deriv (fun y => ψ y ^ j) z = (j : ℝ) * ψ z ^ (j - 1) * deriv ψ z :=
        (hDiffψ.hasDerivAt.pow j).deriv
      change deriv (fun y => ψ y ^ j) z = 0
      rw [hPow, hψ_zero z hz hzOut, zero_pow (by omega : j - 1 ≠ 0), mul_zero, zero_mul]
    have hHd_ex : ∃ v_d : LittleHolder L 2 (1 / 2),
        liftCircle L v_d.val = cutoffPeriodicFun a_loc L hL ψd (iteratedDeriv j (liftCircle L (f_cut s).val)) := by
      have hCd : ContDiffOn ℝ (2 + 1 : ℕ)
          (iteratedDeriv j (liftCircle L (f_cut s).val)) (Ioo a_loc b_loc) :=
        contDiffOn_iteratedDeriv_open isOpen_Ioo
          (hS.2.1.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffOn
      have hCutCd := cutoffPeriodicFun_contDiff hL ha_loc_supp hab_supp hb_supp_loc hLenL
        hψd_cd hψd_per hψd_zero hCd
      exact littleHolderOfPeriodicContDiffSucc hCutCd (cutoffPeriodicFun_periodic a_loc L hL hψd_per _)
    obtain ⟨G_hjd, hGhjd_lift⟩ := hHd_ex
    have hGhjd_cd : ContDiff ℝ (3 : ℕ) (liftCircle L G_hjd.val) := by
      rw [hGhjd_lift]
      exact cutoffPeriodicFun_contDiff hL ha_loc_supp hab_supp hb_supp_loc hLenL
        hψd_cd hψd_per hψd_zero (contDiffOn_iteratedDeriv_open isOpen_Ioo
          (hS.2.1.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffOn)
    obtain ⟨G_prod0, hGprod0_mul⟩ := littleHolder_mul_exists hGwz0_cd hGhjd_cd
    have hProd0_bd : ‖G_prod0‖ ≤ 26 * C_block * C_block := by
      have h1 := hW.2.2.2.1 0 (by omega) G_wz0 hGwz0_lift
      have h2 := hW.2.2.2.2.2 G_hjd hGhjd_lift
      exact (littleHolder_mul_norm_le hGprod0_mul).trans
        (by nlinarith only [h1, h2, norm_nonneg G_wz0, norm_nonneg G_hjd, hCblock])
    have hg_eq : g s = R_shift + G_wr -
        ((∑ i : Fin j, ((j.choose (i.1 + 1) : ℝ) • G_prod i)) - G_prod0) := by
      apply Subtype.ext; apply Subtype.ext; funext z
      obtain ⟨x, rfl⟩ := Quotient.exists_rep z
      let y₀ : ℝ := a_loc + toIcoMod hL 0 (x - a_loc)
      have hy₀_ico : y₀ ∈ Ico a_loc (a_loc + L) :=
        ⟨by linarith only [(toIcoMod_mem_Ico' hL (x - a_loc)).1],
         by linarith only [(toIcoMod_mem_Ico' hL (x - a_loc)).2]⟩
      have hx_eq : y₀ + toIcoDiv hL 0 (x - a_loc) • L = x := by
        have h := toIcoMod_add_toIcoDiv_zsmul hL 0 (x - a_loc); dsimp only [y₀]; linarith only [h]
      have hLhs_per : Function.Periodic (liftCircle L (g s).val) L := liftCircle_periodic (g s).val
      have hRhs_per : Function.Periodic (liftCircle L (R_shift + G_wr -
          ((∑ i : Fin j, ((j.choose (i.1 + 1) : ℝ) • G_prod i)) - G_prod0)).val) L :=
        liftCircle_periodic _
      change liftCircle L (g s).val x = liftCircle L (R_shift + G_wr -
        ((∑ i : Fin j, ((j.choose (i.1 + 1) : ℝ) • G_prod i)) - G_prod0)).val x
      rw [← hx_eq, hLhs_per.zsmul, hRhs_per.zsmul]
      have hEval_sum : ∀ (S : Fin j → LittleHolder L 2 (1 / 2)) (u : ℝ),
          liftCircle L (∑ i : Fin j, ((j.choose (i.1 + 1) : ℝ) • S i)).val u =
            ∑ i : Fin j, (j.choose (i.1 + 1) : ℝ) * liftCircle L (S i).val u := by
        intro S u
        induction Finset.univ (α := Fin j) using Finset.induction_on with
        | empty => simp; rfl
        | insert a s ha ih =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha]
          simp only [← ih]
          rfl
      have hG_at : liftCircle L (g s).val y₀ =
          liftCircle L (Y_dot s).val y₀ - liftCircle L (fderiv ℝ G (f_cut s) (y s)).val y₀ +
            d₀ s * liftCircle L (S07.Prop01AxialDerivative.axialDerivative (y s)).val y₀ +
            liftCircle L (P s).val y₀ := rfl
      have hRhs_at : liftCircle L (R_shift + G_wr -
            ((∑ i : Fin j, ((j.choose (i.1 + 1) : ℝ) • G_prod i)) - G_prod0)).val y₀ =
          liftCircle L R_shift.val y₀ + liftCircle L G_wr.val y₀ -
            ((∑ i : Fin j, (j.choose (i.1 + 1) : ℝ) *
              (liftCircle L (G_wz i).val y₀ * liftCircle L (G_h i).val y₀)) -
             (liftCircle L G_wz0.val y₀ * liftCircle L G_hjd.val y₀)) := by
        change liftCircle L R_shift.val y₀ + liftCircle L G_wr.val y₀ -
          (liftCircle L (∑ i : Fin j, ((j.choose (i.1 + 1) : ℝ) • G_prod i)).val y₀ -
           liftCircle L G_prod0.val y₀) = _
        rw [hEval_sum]
        have h1 : ∀ i : Fin j, liftCircle L (G_prod i).val y₀ =
            liftCircle L (G_wz i).val y₀ * liftCircle L (G_h i).val y₀ := fun i =>
          hGprod_mul i (y₀ : AddCircle L)
        have h2 : liftCircle L G_prod0.val y₀ =
            liftCircle L G_wz0.val y₀ * liftCircle L G_hjd.val y₀ :=
          hGprod0_mul (y₀ : AddCircle L)
        simp only [h1, h2]
      rw [hG_at, hRhs_at]
      have hR_rem_y0 : liftCircle L (fderiv ℝ G (f_cut s) (y s)).val y₀ + liftCircle L R_shift.val y₀ =
          ψ y₀ ^ j * iteratedDeriv j (liftCircle L (G (f_cut s)).val) y₀ := (hR_eq y₀).symm
      by_cases hyIn : y₀ ∈ Ioo a_supp b_supp
      · have hy_loc : y₀ ∈ Ioo a_loc b_loc := ⟨ha_loc_supp.trans hyIn.1, hyIn.2.trans hb_supp_loc⟩
        have hy_in : y₀ ∈ Icc a_in b_in := hSub_icc_in ⟨hy_loc.1.le, hy_loc.2.le⟩
        have hChi1 : χ_loc y₀ = 1 := hχ_one y₀ ⟨hyIn.1.le, hyIn.2.le⟩
        have hY_eq_nhds : liftCircle L (y s).val =ᶠ[𝓝 y₀]
            fun u => ψ u ^ j * iteratedDeriv j (liftCircle L (f_cut s).val) u := by
          filter_upwards [isOpen_Ioo.mem_nhds hy_loc] with u hu
          rw [hy_lift s hs_tlo, cutoffPeriodicFun_eq_on_Ioo hL (by linarith only [hLenL]) ψj _ hu]
        have hAx_y0 : liftCircle L (S07.Prop01AxialDerivative.axialDerivative (y s)).val y₀ =
            deriv (fun u => ψ u ^ j * iteratedDeriv j (liftCircle L (f_cut s).val) u) y₀ := by
          rw [S07.Prop01AxialDerivative.liftCircle_axialDerivative (y s)]
          exact hY_eq_nhds.deriv_eq
        have hP_y0 : liftCircle L (P s).val y₀ =
            (w_z s y₀ - w_z s z_c) * liftCircle L (S07.Prop01AxialDerivative.axialDerivative (y s)).val y₀ := by
          rw [show liftCircle L (P s).val y₀ = P s (y₀ : AddCircle L) from rfl,
            hP_mul s hs_tlo (y₀ : AddCircle L),
            show (F_loc s : AddCircle L → ℝ) (y₀ : AddCircle L) = liftCircle L (F_loc s).val y₀ from rfl,
            hF_lift s hs_tlo, cutoffPeriodicFun_eq_on_Ico hL _ _ hy₀_ico, hChi1, one_mul]
          rfl
        let W_loc : ℝ → ℝ := cutoffPeriodicFun a_loc L hL χ_loc (w_z s)
        have hW_cd : ContDiff ℝ (k + 1 : ℕ) W_loc :=
          cutoffPeriodicFun_contDiff hL ha_loc_chi
            (ha_chi_supp.trans (hab_supp.trans hb_supp_chi)) hb_chi_loc hLenL
            hχ_cd hχ_per hχ_zero (hwz_cd3.mono hSub_oo_in)
        have hW_eq_nhds : W_loc =ᶠ[𝓝 y₀] w_z s := by
          filter_upwards [isOpen_Ioo.mem_nhds hyIn] with u hu
          dsimp only [W_loc]
          rw [cutoffPeriodicFun_eq_on_Ioo hL (by linarith only [hLenL]) χ_loc _
              ⟨ha_loc_supp.trans hu.1, hu.2.trans hb_supp_loc⟩,
            hχ_one u ⟨hu.1.le, hu.2.le⟩, one_mul]
        have hFcut_eq_nhds : liftCircle L (f_cut s).val =ᶠ[𝓝 y₀] fun u => liftCircle L (b.h s) u := by
          filter_upwards [isOpen_Ioo.mem_nhds hy_loc] with u hu
          exact hS.2.2.2.2.1 u (hSub_icc_delta ⟨hu.1.le, hu.2.le⟩)
        have hTime_eq_nhds : (fun u => deriv (fun τ => H (τ, u)) s) =ᶠ[𝓝 y₀]
            fun u => liftCircle L (G (f_cut s)).val u + w_r s u -
              W_loc u * deriv (liftCircle L (f_cut s).val) u := by
          filter_upwards [isOpen_Ioo.mem_nhds hyIn] with u hu
          have hu_loc : u ∈ Ioo a_loc b_loc := ⟨ha_loc_supp.trans hu.1, hu.2.trans hb_supp_loc⟩
          have hu_in : u ∈ Icc a_in b_in := hSub_icc_in ⟨hu_loc.1.le, hu_loc.2.le⟩
          have hDt_u := hS.2.2.2.2.2.2.2.2.2.2.2.2 u hu_in
          have hNhds_s : Ico t₀ b.T₁ ∈ 𝓝 s :=
            mem_nhds_iff.mpr ⟨Ioo t_lo t_hi, ht_oo_sub.trans ht_icc_ico, isOpen_Ioo, ht_win_sub hs⟩
          have hDeriv_u : deriv (fun τ => H (τ, u)) s =
              liftCircle L (G (f_cut s)).val u + w_r s u -
                w_z s u * deriv (liftCircle L (b.h s)) u :=
            (hDt_u.hasDerivAt hNhds_s).deriv
          have hW_u : W_loc u = w_z s u := by
            dsimp only [W_loc]
            rw [cutoffPeriodicFun_eq_on_Ioo hL (by linarith only [hLenL]) χ_loc _ hu_loc,
              hχ_one u ⟨hu.1.le, hu.2.le⟩, one_mul]
          have hF_u : deriv (liftCircle L (b.h s)) u = deriv (liftCircle L (f_cut s).val) u := by
            have hEq_u : (fun x => liftCircle L (b.h s) x) =ᶠ[𝓝 u] liftCircle L (f_cut s).val := by
              filter_upwards [isOpen_Ioo.mem_nhds hu_loc] with x hx
              exact (hS.2.2.2.2.1 x (hSub_icc_delta ⟨hx.1.le, hx.2.le⟩)).symm
            exact hEq_u.deriv_eq
          rw [hDeriv_u, hW_u, hF_u]
        have hYdot_y0 : liftCircle L (Y_dot s).val y₀ =
            ψ y₀ ^ j * iteratedDeriv j (fun u => liftCircle L (G (f_cut s)).val u + w_r s u -
              W_loc u * deriv (liftCircle L (f_cut s).val) u) y₀ := by
          rw [hYdot_lift s hs_tlo, cutoffPeriodicFun_eq_on_Ico hL _ _ hy₀_ico]
          dsimp only [ψj]
          have hC0 : deriv (fun τ => iteratedDeriv j (fun u => H (τ, u)) y₀) s =
              iteratedDeriv j (fun u => deriv (fun τ => H (τ, u)) s) y₀ :=
            ((hComm j).2 s (ht_icc_oo hs_tlo) y₀).deriv
          rw [hC0, hTime_eq_nhds.iteratedDeriv_eq j]
        have hG_at_y0 : ContDiffAt ℝ (j : ℕ∞ω) (liftCircle L (G (f_cut s)).val) y₀ :=
          (hS.2.2.1.of_le (by exact_mod_cast (by omega : j ≤ k - 1))).contDiffAt
        have hWr_at_y0 : ContDiffAt ℝ (j : ℕ∞ω) (w_r s) y₀ :=
          ((hS.2.2.2.2.2.2.1.mono hSub_oo_in).of_le
            (by exact_mod_cast (by omega : j ≤ k))).contDiffAt (isOpen_Ioo.mem_nhds hy_loc)
        have hAdv_at_y0 : ContDiffAt ℝ (j : ℕ∞ω)
            (fun u => W_loc u * deriv (liftCircle L (f_cut s).val) u) y₀ :=
          (hW_cd.of_le (by exact_mod_cast (by omega : j ≤ k + 1))).contDiffAt.mul
            ((hS.2.1.of_le (WithTop.coe_le_coe.mpr le_top :
              ((j + 1 : ℕ) : ℕ∞ω) ≤ (⊤ : ℕ∞))).deriv'.contDiffAt)
        have hSplit_j : iteratedDeriv j (fun u => liftCircle L (G (f_cut s)).val u + w_r s u -
              W_loc u * deriv (liftCircle L (f_cut s).val) u) y₀ =
            iteratedDeriv j (liftCircle L (G (f_cut s)).val) y₀ + iteratedDeriv j (w_r s) y₀ -
              iteratedDeriv j (fun u => W_loc u * deriv (liftCircle L (f_cut s).val) u) y₀ := by
          have h1 : ContDiffAt ℝ (j : ℕ∞ω)
              (fun u => liftCircle L (G (f_cut s)).val u + w_r s u) y₀ := hG_at_y0.add hWr_at_y0
          rw [iteratedDeriv_fun_sub h1 hAdv_at_y0, iteratedDeriv_fun_add hG_at_y0 hWr_at_y0]
        have hLeib := AppG.ExteriorDrift.cutoff_leibniz_advection (ψ := ψ) (W := W_loc)
          (h := liftCircle L (f_cut s).val) j y₀
          ((hψ_cd.of_le (WithTop.coe_le_coe.mpr le_top : (1 : ℕ∞ω) ≤ (⊤ : ℕ∞))).differentiable
            one_ne_zero y₀)
          (hW_cd.of_le (by exact_mod_cast (by omega : j ≤ k + 1)))
          (hS.2.1.of_le (WithTop.coe_le_coe.mpr le_top))
        have hWy0 : W_loc y₀ = w_z s y₀ := hW_eq_nhds.eq_of_nhds
        have hWr_y0 : liftCircle L G_wr.val y₀ = ψ y₀ ^ j * iteratedDeriv j (w_r s) y₀ := by
          rw [hGwr_lift, cutoffPeriodicFun_eq_on_Ico hL _ _ hy₀_ico]
        have hWz_y0 : ∀ i : Fin j, liftCircle L (G_wz i).val y₀ = iteratedDeriv (i.1 + 1) W_loc y₀ :=
          fun i => by
            rw [hGwz_lift i, cutoffPeriodicFun_eq_on_Ico hL _ _ hy₀_ico, hChi1, one_mul,
              hW_eq_nhds.iteratedDeriv_eq (i.1 + 1)]
        have hH_y0 : ∀ i : Fin j, liftCircle L (G_h i).val y₀ =
            ψ y₀ ^ j * iteratedDeriv (j - (i.1 + 1)) (deriv (liftCircle L (f_cut s).val)) y₀ :=
          fun i => by
            rw [hGh_lift i, cutoffPeriodicFun_eq_on_Ico hL _ _ hy₀_ico]
            dsimp only [ψj]
            have hIt : iteratedDeriv (j - i.1) (liftCircle L (f_cut s).val) y₀ =
                iteratedDeriv (j - (i.1 + 1)) (deriv (liftCircle L (f_cut s).val)) y₀ := by
              rw [show j - i.1 = (j - (i.1 + 1)) + 1 by omega, iteratedDeriv_succ']
            rw [hIt]
        have hWz0_y0 : liftCircle L G_wz0.val y₀ = W_loc y₀ := by
          rw [hGwz0_lift, cutoffPeriodicFun_eq_on_Ico hL _ _ hy₀_ico, hChi1, one_mul,
            iteratedDeriv_zero, hWy0]
        have hHjd_y0 : liftCircle L G_hjd.val y₀ =
            deriv (fun u => ψ u ^ j) y₀ * iteratedDeriv j (liftCircle L (f_cut s).val) y₀ := by
          rw [hGhjd_lift, cutoffPeriodicFun_eq_on_Ico hL _ _ hy₀_ico]
        have hSum_match : ∑ i : Fin j, (j.choose (i.1 + 1) : ℝ) *
              (liftCircle L (G_wz i).val y₀ * liftCircle L (G_h i).val y₀) =
            ψ y₀ ^ j * (∑ i ∈ Finset.range j, (j.choose (i + 1) : ℝ) *
              iteratedDeriv (i + 1) W_loc y₀ *
              iteratedDeriv (j - (i + 1)) (deriv (liftCircle L (f_cut s).val)) y₀) := by
          rw [Finset.mul_sum, ← Fin.sum_univ_eq_sum_range (fun i => ψ y₀ ^ j *
            ((j.choose (i + 1) : ℝ) * iteratedDeriv (i + 1) W_loc y₀ *
              iteratedDeriv (j - (i + 1)) (deriv (liftCircle L (f_cut s).val)) y₀))]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [hWz_y0 i, hH_y0 i]
          ring
        rw [hYdot_y0, hSplit_j, mul_sub, mul_add, hLeib, hP_y0, hd₀_eq s hs, hAx_y0, hWr_y0,
          hSum_match, hWz0_y0, hHjd_y0, hWy0]
        linarith only [hR_rem_y0]
      · have hPsi0 : ψ y₀ = 0 := hψ_zero y₀ (Ico_subset_Icc_self hy₀_ico) hyIn
        have hPsij0 : ψj y₀ = 0 := hψj_zero y₀ (Ico_subset_Icc_self hy₀_ico) hyIn
        have hPsid0 : ψd y₀ = 0 := hψd_zero y₀ (Ico_subset_Icc_self hy₀_ico) hyIn
        have hYdot0 : liftCircle L (Y_dot s).val y₀ = 0 := by
          rw [hYdot_lift s hs_tlo, cutoffPeriodicFun_eq_on_Ico hL _ _ hy₀_ico, hPsij0, zero_mul]
        have hRrem0 : liftCircle L (fderiv ℝ G (f_cut s) (y s)).val y₀ + liftCircle L R_shift.val y₀ = 0 := by
          rw [hR_rem_y0, hPsi0, zero_pow (by omega : j ≠ 0), zero_mul]
        have hAx0 : liftCircle L (S07.Prop01AxialDerivative.axialDerivative (y s)).val y₀ = 0 := by
          have hY_all : liftCircle L (y s).val =
              fun u => ψ u ^ j * iteratedDeriv j (liftCircle L (f_cut s).val) u := by
            ext u
            let r₀ : ℝ := a_loc + toIcoMod hL 0 (u - a_loc)
            have hr₀_ico : r₀ ∈ Ico a_loc (a_loc + L) :=
              ⟨by linarith only [(toIcoMod_mem_Ico' hL (u - a_loc)).1],
               by linarith only [(toIcoMod_mem_Ico' hL (u - a_loc)).2]⟩
            have hu_eq : r₀ + toIcoDiv hL 0 (u - a_loc) • L = u := by
              have h := toIcoMod_add_toIcoDiv_zsmul hL 0 (u - a_loc); dsimp only [r₀]; linarith only [h]
            have hPerF : Function.Periodic (iteratedDeriv j (liftCircle L (f_cut s).val)) L := fun w => by
              have hEq : (fun x => liftCircle L (f_cut s).val (x + L)) = liftCircle L (f_cut s).val :=
                funext (liftCircle_periodic (f_cut s).val)
              change iteratedDeriv j (liftCircle L (f_cut s).val) (w + L) =
                iteratedDeriv j (liftCircle L (f_cut s).val) w
              rw [← congrFun (iteratedDeriv_comp_add_const j (liftCircle L (f_cut s).val) L) w, hEq]
            have hPerY : Function.Periodic (liftCircle L (y s).val) L := liftCircle_periodic (y s).val
            rw [← hu_eq, hPerY.zsmul, hψ_per.zsmul, hPerF.zsmul, hy_lift s hs_tlo,
              cutoffPeriodicFun_eq_on_Ico hL _ _ hr₀_ico]
          rw [S07.Prop01AxialDerivative.liftCircle_axialDerivative (y s), hY_all]
          have hDiffψ : DifferentiableAt ℝ ψ y₀ :=
            (hψ_cd.of_le (WithTop.coe_le_coe.mpr le_top : (1 : ℕ∞ω) ≤ (⊤ : ℕ∞))).differentiable
              one_ne_zero y₀
          have hDiffPow : DifferentiableAt ℝ (fun u => ψ u ^ j) y₀ := hDiffψ.pow j
          have hDiffH : DifferentiableAt ℝ (iteratedDeriv j (liftCircle L (f_cut s).val)) y₀ :=
            (hS.2.1.of_le (WithTop.coe_le_coe.mpr le_top :
              ((j + 1 : ℕ) : ℕ∞ω) ≤ (⊤ : ℕ∞))).differentiable_iteratedDeriv j
              (by exact_mod_cast Nat.lt_succ_self j) y₀
          have hPowD : deriv (fun u => ψ u ^ j) y₀ = (j : ℝ) * ψ y₀ ^ (j - 1) * deriv ψ y₀ :=
            (hDiffψ.hasDerivAt.pow j).deriv
          rw [deriv_fun_mul hDiffPow hDiffH, hPowD, hPsi0, zero_pow (by omega : j - 1 ≠ 0),
            zero_pow (by omega : j ≠ 0), mul_zero, zero_mul, zero_mul, zero_mul, add_zero]
        have hP0 : liftCircle L (P s).val y₀ = 0 := by
          change P s (y₀ : AddCircle L) = 0
          rw [hP_mul s hs_tlo (y₀ : AddCircle L)]
          change liftCircle L (F_loc s).val y₀ *
            liftCircle L (S07.Prop01AxialDerivative.axialDerivative (y s)).val y₀ = 0
          rw [hAx0, mul_zero]
        have hWr0 : liftCircle L G_wr.val y₀ = 0 := by
          rw [hGwr_lift, cutoffPeriodicFun_eq_on_Ico hL _ _ hy₀_ico, hPsij0, zero_mul]
        have hGh0 : ∀ i : Fin j, liftCircle L (G_h i).val y₀ = 0 := fun i => by
          rw [hGh_lift i, cutoffPeriodicFun_eq_on_Ico hL _ _ hy₀_ico, hPsij0, zero_mul]
        have hHjd0 : liftCircle L G_hjd.val y₀ = 0 := by
          rw [hGhjd_lift, cutoffPeriodicFun_eq_on_Ico hL _ _ hy₀_ico, hPsid0, zero_mul]
        simp only [hYdot0, hAx0, hP0, hWr0, hGh0, hHjd0, mul_zero, add_zero, sub_zero,
          Finset.sum_const_zero]
        linarith only [hRrem0]
    have hSum_le : ‖∑ i : Fin j, ((j.choose (i.1 + 1) : ℝ) • G_prod i)‖ ≤
        (2 : ℝ) ^ j * (26 * C_block * C_block) := by
      have h1 : ‖∑ i : Fin j, ((j.choose (i.1 + 1) : ℝ) • G_prod i)‖ ≤
          ∑ i : Fin j, (j.choose (i.1 + 1) : ℝ) * ‖G_prod i‖ := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
        rw [norm_smul, Real.norm_of_nonneg (Nat.cast_nonneg _)]
      have h2 : ∑ i : Fin j, (j.choose (i.1 + 1) : ℝ) * ‖G_prod i‖ ≤
          ∑ i : Fin j, (j.choose (i.1 + 1) : ℝ) * (26 * C_block * C_block) :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hProd_bd i) (Nat.cast_nonneg _)
      have h3 : (∑ i : Fin j, (j.choose (i.1 + 1) : ℝ)) ≤ (2 : ℝ) ^ j := by
        rw [Fin.sum_univ_eq_sum_range (fun q => (j.choose (q + 1) : ℝ))]
        have hAll : ∑ q ∈ Finset.range (j + 1), (j.choose q : ℝ) = (2 : ℝ) ^ j := by
          exact_mod_cast Nat.sum_range_choose j
        have hSub : ∑ q ∈ Finset.range j, (j.choose (q + 1) : ℝ) ≤
            ∑ q ∈ Finset.range (j + 1), (j.choose q : ℝ) := by
          rw [Finset.sum_range_succ']
          linarith only [show (0 : ℝ) ≤ (j.choose 0 : ℝ) from Nat.cast_nonneg _]
        linarith only [hAll, hSub]
      calc
        ‖∑ i : Fin j, ((j.choose (i.1 + 1) : ℝ) • G_prod i)‖ ≤
            ∑ i : Fin j, (j.choose (i.1 + 1) : ℝ) * (26 * C_block * C_block) := h1.trans h2
        _ = (∑ i : Fin j, (j.choose (i.1 + 1) : ℝ)) * (26 * C_block * C_block) := by
          rw [← Finset.sum_mul]
        _ ≤ (2 : ℝ) ^ j * (26 * C_block * C_block) :=
          mul_le_mul_of_nonneg_right h3 (by positivity)
    have hg_bd : ‖g s‖ ≤ C_block + C_block + (2 : ℝ) ^ j * (26 * C_block * C_block) +
        26 * C_block * C_block := by
      rw [hg_eq]
      calc
        ‖R_shift + G_wr - ((∑ i : Fin j, ((j.choose (i.1 + 1) : ℝ) • G_prod i)) - G_prod0)‖ ≤
            (‖R_shift‖ + ‖G_wr‖) +
              (‖∑ i : Fin j, ((j.choose (i.1 + 1) : ℝ) • G_prod i)‖ + ‖G_prod0‖) :=
          (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) (norm_sub_le _ _))
        _ ≤ (C_block + C_block) + ((2 : ℝ) ^ j * (26 * C_block * C_block) + 26 * C_block * C_block) :=
          add_le_add (add_le_add hR_bd hGwr_bd) (add_le_add hSum_le hProd0_bd)
        _ = C_block + C_block + (2 : ℝ) ^ j * (26 * C_block * C_block) + 26 * C_block * C_block := by ring
    exact (add_le_add hg_bd hY_bd).trans (by dsimp only [j] at *; linarith only [hCblock, hCℓ_data])
  have hFrozen : ∀ {Z : ℝ → LittleHolder L 3 (1 / 2)} {R : ℝ → LittleHolder L 2 (1 / 2)}
      (hZ : ContinuousOn Z (Icc (t - d) t)) (hR : ContinuousOn R (Icc (t - d) t)),
      Z (t - d) = 0 →
      (∀ s ∈ Icc (t - d) t, HasDerivWithinAt
        (fun r => S07.Prop01AxialDerivative.lowerAxialOrder hL (by norm_num) (by norm_num) (Z r))
        (fderiv ℝ G (f_cut t) (Z s) + R s) (Icc (t - d) t) s) →
      ‖AppG.ExteriorAbsorption.restrictTimePath hZ‖ ≤
        C₀ * ‖AppG.ExteriorAbsorption.restrictTimePath hR‖ := fun {Z R} hZ hR hZ0 hZd =>
    hFrozen_G (f_cut t) (hSpec t (ht_icc_ico (ht_oo_sub (ht_win_sub ⟨htd_t, le_rfl⟩)))).1
      hd_pos hd1 hZ hR hZ0 hZd
  refine ⟨y t, hy_lift t (ht_oo_sub (ht_win_sub ⟨htd_t, le_rfl⟩)), ?_⟩
  exact AppG.ExteriorDriftWindow.norm_final_profile_le hL (by norm_num) (by norm_num) hd_pos
    hDrift hY hP hg hA hEvol hCov (by positivity) hC₀ (hCblock.trans hCℓ_block)
    (by exact (mul_nonneg hCν.le (hCblock.trans hCℓ_block)).trans hCℓν) hell.le hν.le
    hVariation hTransport hData hFrozen hSmall

/-! ### Stage B3: One-step regularity gain, induction in `k`, and Theorem 1.1 assembly -/

/-- One-step regularity upgrade `k → k + 1` on a nested interval `[a₁, b₁] ⊂ (a_in, b_in) ⊂ (a₀, b₀)`. -/
private lemma exterior_step_gain {s : ℝ}
    (setup : Theorem01SobolevInputs.BootstrapSetup s) [Fact (0 < 1 / setup.ε)]
    {f : PeriodicSobolev (1 / setup.ε) s}
    (b : Theorem01Terminal.TerminalBundle setup f)
    (hA05 : AppA.Lemma05Statement.statement)
    (hS07_2 : S07.Lemma02Statement.statement)
    (hS07_3 : S07.Lemma03Statement.statement)
    {G : LittleHolder (1 / setup.ε) 3 (1 / 2) → LittleHolder (1 / setup.ε) 2 (1 / 2)}
    (hG_rep : S07.Lemma03Statement.RepresentsStokesGraphVelocity 1 1 (1 / 2) G)
    (hG_ana : ∀ v : LittleHolder (1 / setup.ε) 3 (1 / 2),
      (∀ z : AddCircle (1 / setup.ε), 0 < v z) → AnalyticAt ℝ G v)
    (hG_trans : ∀ v u π, (∀ z : AddCircle (1 / setup.ε), 0 < v z) →
      ClassicalStokes 1 1 (fun z => v z) u π → ∀ s z,
        liftCircle (1 / setup.ε) (G (S07.Prop01AxialTranslation.translateLittleHolder s v)).val z =
          kinematicVelocity (fun x => v x) u (z + s))
    {a₀ a_in a₁ b₁ b_in b₀ c_min R_max M_k L_u L_p t₀ : ℝ}
    (ha₀ : a₀ < a_in) (ha_in : a_in < a₁) (hab₁ : a₁ < b₁) (hb₁ : b₁ < b_in) (hb_in : b_in < b₀)
    (hLen : b₀ - a₀ < (1 / setup.ε) / 2)
    (ht₀ : t₀ ∈ Ioo 0 b.T₁)
    (hc_min : 0 < c_min) (hc_le : c_min ≤ R_max) (hMk : 0 ≤ M_k) (hLu : 0 ≤ L_u) (hLp : 0 ≤ L_p)
    {k : ℕ} (hk5 : 5 ≤ k)
    (hh_band : ∀ t ∈ Ico t₀ b.T₁, ∀ z ∈ Icc a₀ b₀,
      c_min ≤ liftCircle (1 / setup.ε) (b.h t) z ∧ liftCircle (1 / setup.ε) (b.h t) z ≤ R_max)
    (hh_bd : ∀ t ∈ Ico t₀ b.T₁, ∀ i ≤ k, ∀ z ∈ Icc a₀ b₀,
      |iteratedDeriv i (liftCircle (1 / setup.ε) (b.h t)) z| ≤ M_k)
    (hh_hol : ∀ t ∈ Ico t₀ b.T₁, ∀ z ∈ Icc a₀ b₀, ∀ w ∈ Icc a₀ b₀,
      |iteratedDeriv k (liftCircle (1 / setup.ε) (b.h t)) z -
        iteratedDeriv k (liftCircle (1 / setup.ε) (b.h t)) w| ≤ M_k * dist z w ^ (1 / 2 : ℝ))
    (hh_l2 : ∀ t ∈ Ico t₀ b.T₁, ∀ (c : Cartesian) (R₀ : ℝ),
      c 2 ∈ Icc a₀ b₀ → 0 < R₀ → R₀ ≤ c_min →
        AppA.Lemma05Statement.l2Norm (liftedTube (b.h t) ∩ Metric.ball c R₀) (liftField (1 / setup.ε) (b.u t)) ≤ L_u ∧
        AppA.Lemma05Statement.l2Norm (liftedTube (b.h t) ∩ Metric.ball c R₀) (liftField (1 / setup.ε) (b.π t)) ≤ L_p) :
    ∃ t₁ ∈ Ioo 0 b.T₁, ∃ M_next ≥ 0, ∀ t ∈ Ico t₁ b.T₁,
      (∀ i ≤ k + 1, ∀ z ∈ Icc a₁ b₁,
        |iteratedDeriv i (liftCircle (1 / setup.ε) (b.h t)) z| ≤ M_next) ∧
      (∀ z ∈ Icc a₁ b₁, ∀ w ∈ Icc a₁ b₁,
        |iteratedDeriv (k + 1) (liftCircle (1 / setup.ε) (b.h t)) z -
          iteratedDeriv (k + 1) (liftCircle (1 / setup.ε) (b.h t)) w| ≤ M_next * dist z w ^ (1 / 2 : ℝ)) := by
  let L : ℝ := 1 / setup.ε
  have hL : 0 < L := Fact.out
  have hab_in : a_in < b_in := ha_in.trans (hab₁.trans hb₁)
  obtain ⟨δ, K_prof, B_f, M_w, C_f, hδ, _hδL, _hδR, hK_comp, hK_band, hBf, hMw, hCf,
      f_cut, w_r, w_z, hLip_f, hCont_wr, hCont_wz, hLoc_succ, hSpec⟩ :=
    Theorem01ExteriorLocal.exterior_local_time_package setup b hA05 hS07_2 hS07_3 hG_rep hG_ana
      ha₀ hab_in hb_in hLen ht₀ hc_min hc_le hMk hLu hLp hk5 hh_band hh_bd hh_hol hh_l2
  let K_shift : Set (LittleHolder L 3 (1 / 2)) :=
    (fun p : ℝ × LittleHolder L 3 (1 / 2) =>
      S07.Prop01AxialTranslation.translateLittleHolder p.1 p.2) '' (Icc (-L) L ×ˢ K_prof)
  have hKshift_comp : IsCompact K_shift :=
    AppG.ExteriorDrift.isCompact_translateLittleHolder_image hL (by norm_num) (by norm_num)
      isCompact_Icc hK_comp
  have hKshift_pos : ∀ v ∈ K_shift, ∀ z : AddCircle L, c_min ≤ v z := by
    rintro _ ⟨⟨sh, v⟩, ⟨_, hv⟩, rfl⟩ z
    exact (hK_band v hv (z + (sh : AddCircle L))).1
  obtain ⟨⟨K_lip, hLip_G⟩, ⟨C₀, hC₀, hFrozen_G⟩, _⟩ :=
    Theorem01ExteriorLocal.compact_profile_package (L := L) hS07_2 hS07_3 hG_rep hG_ana
      hKshift_comp hc_min hKshift_pos
  let C : ℝ := max ((K_lip : ℝ) * (C_f + M_w * (6 * B_f))) (4 * M_w)
  have hC_nn : 0 ≤ C := le_trans (by positivity : 0 ≤ 4 * M_w) (le_max_right _ _)
  let ellMax : ℝ := min (L / 8) (min (a₁ - a_in) (b_in - b₁) / 4)
  have hellMax : 0 < ellMax := lt_min (by positivity) (div_pos (lt_min (by linarith only [ha_in])
    (by linarith only [hb₁])) (by norm_num))
  have hWin_grid : ∀ ell : ℝ, 0 < ell → ell < ellMax →
      ∃ Cℓ_val ≥ 0, ∀ i : Fin (Nat.ceil ((b₁ - a₁) / (ell / 4)) + 1),
        let z_c : ℝ := min b₁ (a₁ + (i.1 : ℝ) * (ell / 4))
        ∃ (ψ χ_loc : ℝ → ℝ) (ψ_lh : LittleHolder L 3 (1 / 2)) (C_block : ℝ),
          0 ≤ C_block ∧
          C_block ≤ Cℓ_val ∧
          C_block + (C_block + C_block + (2 : ℝ) ^ (k - 2) * (26 * C_block * C_block) +
            26 * C_block * C_block) + C_block ≤ Cℓ_val ∧
          2 * ell < L / 2 ∧
          Icc (z_c - ell) (z_c + ell) ⊆ Ioo a_in b_in ∧
          ContDiff ℝ (↑(⊤ : ℕ∞)) ψ ∧ Function.Periodic ψ L ∧
          (∀ z : ℝ, 0 ≤ ψ z ∧ ψ z ≤ 1) ∧
          (∀ z ∈ Icc (z_c - 5 * ell / 8) (z_c + 5 * ell / 8), ψ z = 1) ∧
          (∀ z ∈ Icc (z_c - ell) (z_c - ell + L),
            z ∉ Ioo (z_c - 3 * ell / 4) (z_c + 3 * ell / 4) → ψ z = 0) ∧
          liftCircle L ψ_lh.val = ψ ∧
          ContDiff ℝ (↑(⊤ : ℕ∞)) χ_loc ∧ Function.Periodic χ_loc L ∧
          (∀ z : ℝ, 0 ≤ χ_loc z ∧ χ_loc z ≤ 1) ∧
          (∀ z ∈ Icc (z_c - 3 * ell / 4) (z_c + 3 * ell / 4), χ_loc z = 1) ∧
          (∀ z ∈ Icc (z_c - ell) (z_c - ell + L),
            z ∉ Ioo (z_c - 15 * ell / 16) (z_c + 15 * ell / 16) → χ_loc z = 0) ∧
          (∀ (f_s : LittleHolder L 3 (1 / 2)) (w_r_s w_z_s : ℝ → ℝ),
            f_s ∈ K_prof →
            ContDiff ℝ (↑(⊤ : ℕ∞)) (liftCircle L f_s.val) →
            ContDiff ℝ (k - 1 : ℕ) (liftCircle L (G f_s).val) →
            (∀ i ≤ k, ∀ z ∈ Icc (z_c - ell) (z_c + ell), |iteratedDeriv i (liftCircle L f_s.val) z| ≤ M_k) →
            (∀ z ∈ Icc (z_c - ell) (z_c + ell), ∀ w ∈ Icc (z_c - ell) (z_c + ell),
              |iteratedDeriv k (liftCircle L f_s.val) z -
                iteratedDeriv k (liftCircle L f_s.val) w| ≤ M_k * dist z w ^ (1 / 2 : ℝ)) →
            ContDiffOn ℝ k w_r_s (Ioo (z_c - ell) (z_c + ell)) →
            ContDiffOn ℝ k w_z_s (Ioo (z_c - ell) (z_c + ell)) →
            (∀ i ≤ k, ∀ z ∈ Icc (z_c - ell) (z_c + ell),
              |iteratedDeriv i w_r_s z| ≤ M_w ∧ |iteratedDeriv i w_z_s z| ≤ M_w) →
            (∀ z ∈ Icc (z_c - ell) (z_c + ell), ∀ w ∈ Icc (z_c - ell) (z_c + ell),
              |iteratedDeriv k w_r_s z - iteratedDeriv k w_r_s w| ≤ M_w * dist z w ^ (1 / 2 : ℝ) ∧
              |iteratedDeriv k w_z_s z - iteratedDeriv k w_z_s w| ≤ M_w * dist z w ^ (1 / 2 : ℝ)) →
            (∀ F_loc : LittleHolder L 2 (1 / 2),
              liftCircle L F_loc.val =
                cutoffPeriodicFun (z_c - ell) L Fact.out χ_loc (fun x => w_z_s x - w_z_s z_c) →
              ‖F_loc‖ ≤ C_block ∧ ∀ z : ℝ, |liftCircle L F_loc.val z| ≤ M_w * ell) ∧
            (∀ y_s : LittleHolder L 3 (1 / 2),
              liftCircle L y_s.val =
                cutoffPeriodicFun (z_c - ell) L Fact.out (fun x => ψ x ^ (k - 2))
                  (iteratedDeriv (k - 2) (liftCircle L f_s.val)) →
              ‖S07.Prop01AxialDerivative.lowerAxialOrder (Fact.out : 0 < L)
                  (by norm_num) (by norm_num) y_s‖ ≤ C_block ∧
              ∃ R_shift : LittleHolder L 2 (1 / 2),
                ‖R_shift‖ ≤ C_block ∧
                ∀ z : ℝ, ψ z ^ (k - 2) * iteratedDeriv (k - 2) (liftCircle L (G f_s).val) z =
                  liftCircle L (fderiv ℝ G f_s y_s).val z + liftCircle L R_shift.val z) ∧
            (∀ G_wr : LittleHolder L 2 (1 / 2),
              liftCircle L G_wr.val =
                cutoffPeriodicFun (z_c - ell) L Fact.out (fun x => ψ x ^ (k - 2))
                  (iteratedDeriv (k - 2) w_r_s) →
              ‖G_wr‖ ≤ C_block) ∧
            (∀ q ≤ k - 2, ∀ u : LittleHolder L 2 (1 / 2),
              liftCircle L u.val = cutoffPeriodicFun (z_c - ell) L Fact.out χ_loc (iteratedDeriv q w_z_s) →
              ‖u‖ ≤ C_block) ∧
            (∀ q ≤ k - 2, ∀ v : LittleHolder L 2 (1 / 2),
              liftCircle L v.val =
                cutoffPeriodicFun (z_c - ell) L Fact.out (fun x => ψ x ^ (k - 2))
                  (iteratedDeriv q (liftCircle L f_s.val)) →
              ‖v‖ ≤ C_block) ∧
            (∀ v_d : LittleHolder L 2 (1 / 2),
              liftCircle L v_d.val =
                cutoffPeriodicFun (z_c - ell) L Fact.out (fun x => deriv (fun y => ψ y ^ (k - 2)) x)
                  (iteratedDeriv (k - 2) (liftCircle L f_s.val)) →
              ‖v_d‖ ≤ C_block)) := by
    intro ell hell hell_max
    have hLen_ell : 2 * ell < L / 2 := by
      have h1 : ell < L / 8 := hell_max.trans_le (min_le_left _ _)
      linarith only [h1, hL]
    have hEll_in : ell < min (a₁ - a_in) (b_in - b₁) / 4 :=
      hell_max.trans_le (min_le_right _ _)
    have hEach : ∀ i : Fin (Nat.ceil ((b₁ - a₁) / (ell / 4)) + 1),
        let z_c : ℝ := min b₁ (a₁ + (i.1 : ℝ) * (ell / 4))
        ∃ (ψ χ_loc : ℝ → ℝ) (ψ_lh : LittleHolder L 3 (1 / 2)) (C_block C_win : ℝ),
          0 ≤ C_block ∧ C_block ≤ C_win ∧
          C_block + (C_block + C_block + (2 : ℝ) ^ (k - 2) * (26 * C_block * C_block) +
            26 * C_block * C_block) + C_block ≤ C_win ∧
          Icc (z_c - ell) (z_c + ell) ⊆ Ioo a_in b_in ∧
          ContDiff ℝ (↑(⊤ : ℕ∞)) ψ ∧ Function.Periodic ψ L ∧
          (∀ z : ℝ, 0 ≤ ψ z ∧ ψ z ≤ 1) ∧
          (∀ z ∈ Icc (z_c - 5 * ell / 8) (z_c + 5 * ell / 8), ψ z = 1) ∧
          (∀ z ∈ Icc (z_c - ell) (z_c - ell + L),
            z ∉ Ioo (z_c - 3 * ell / 4) (z_c + 3 * ell / 4) → ψ z = 0) ∧
          liftCircle L ψ_lh.val = ψ ∧
          ContDiff ℝ (↑(⊤ : ℕ∞)) χ_loc ∧ Function.Periodic χ_loc L ∧
          (∀ z : ℝ, 0 ≤ χ_loc z ∧ χ_loc z ≤ 1) ∧
          (∀ z ∈ Icc (z_c - 3 * ell / 4) (z_c + 3 * ell / 4), χ_loc z = 1) ∧
          (∀ z ∈ Icc (z_c - ell) (z_c - ell + L),
            z ∉ Ioo (z_c - 15 * ell / 16) (z_c + 15 * ell / 16) → χ_loc z = 0) ∧
          (∀ (f_s : LittleHolder L 3 (1 / 2)) (w_r_s w_z_s : ℝ → ℝ),
            f_s ∈ K_prof →
            ContDiff ℝ (↑(⊤ : ℕ∞)) (liftCircle L f_s.val) →
            ContDiff ℝ (k - 1 : ℕ) (liftCircle L (G f_s).val) →
            (∀ i ≤ k, ∀ z ∈ Icc (z_c - ell) (z_c + ell), |iteratedDeriv i (liftCircle L f_s.val) z| ≤ M_k) →
            (∀ z ∈ Icc (z_c - ell) (z_c + ell), ∀ w ∈ Icc (z_c - ell) (z_c + ell),
              |iteratedDeriv k (liftCircle L f_s.val) z -
                iteratedDeriv k (liftCircle L f_s.val) w| ≤ M_k * dist z w ^ (1 / 2 : ℝ)) →
            ContDiffOn ℝ k w_r_s (Ioo (z_c - ell) (z_c + ell)) →
            ContDiffOn ℝ k w_z_s (Ioo (z_c - ell) (z_c + ell)) →
            (∀ i ≤ k, ∀ z ∈ Icc (z_c - ell) (z_c + ell),
              |iteratedDeriv i w_r_s z| ≤ M_w ∧ |iteratedDeriv i w_z_s z| ≤ M_w) →
            (∀ z ∈ Icc (z_c - ell) (z_c + ell), ∀ w ∈ Icc (z_c - ell) (z_c + ell),
              |iteratedDeriv k w_r_s z - iteratedDeriv k w_r_s w| ≤ M_w * dist z w ^ (1 / 2 : ℝ) ∧
              |iteratedDeriv k w_z_s z - iteratedDeriv k w_z_s w| ≤ M_w * dist z w ^ (1 / 2 : ℝ)) →
            (∀ F_loc : LittleHolder L 2 (1 / 2),
              liftCircle L F_loc.val =
                cutoffPeriodicFun (z_c - ell) L Fact.out χ_loc (fun x => w_z_s x - w_z_s z_c) →
              ‖F_loc‖ ≤ C_block ∧ ∀ z : ℝ, |liftCircle L F_loc.val z| ≤ M_w * ell) ∧
            (∀ y_s : LittleHolder L 3 (1 / 2),
              liftCircle L y_s.val =
                cutoffPeriodicFun (z_c - ell) L Fact.out (fun x => ψ x ^ (k - 2))
                  (iteratedDeriv (k - 2) (liftCircle L f_s.val)) →
              ‖S07.Prop01AxialDerivative.lowerAxialOrder (Fact.out : 0 < L)
                  (by norm_num) (by norm_num) y_s‖ ≤ C_block ∧
              ∃ R_shift : LittleHolder L 2 (1 / 2),
                ‖R_shift‖ ≤ C_block ∧
                ∀ z : ℝ, ψ z ^ (k - 2) * iteratedDeriv (k - 2) (liftCircle L (G f_s).val) z =
                  liftCircle L (fderiv ℝ G f_s y_s).val z + liftCircle L R_shift.val z) ∧
            (∀ G_wr : LittleHolder L 2 (1 / 2),
              liftCircle L G_wr.val =
                cutoffPeriodicFun (z_c - ell) L Fact.out (fun x => ψ x ^ (k - 2))
                  (iteratedDeriv (k - 2) w_r_s) →
              ‖G_wr‖ ≤ C_block) ∧
            (∀ q ≤ k - 2, ∀ u : LittleHolder L 2 (1 / 2),
              liftCircle L u.val = cutoffPeriodicFun (z_c - ell) L Fact.out χ_loc (iteratedDeriv q w_z_s) →
              ‖u‖ ≤ C_block) ∧
            (∀ q ≤ k - 2, ∀ v : LittleHolder L 2 (1 / 2),
              liftCircle L v.val =
                cutoffPeriodicFun (z_c - ell) L Fact.out (fun x => ψ x ^ (k - 2))
                  (iteratedDeriv q (liftCircle L f_s.val)) →
              ‖v‖ ≤ C_block) ∧
            (∀ v_d : LittleHolder L 2 (1 / 2),
              liftCircle L v_d.val =
                cutoffPeriodicFun (z_c - ell) L Fact.out (fun x => deriv (fun y => ψ y ^ (k - 2)) x)
                  (iteratedDeriv (k - 2) (liftCircle L f_s.val)) →
              ‖v_d‖ ≤ C_block)) := by
      intro i
      let z_c : ℝ := min b₁ (a₁ + (i.1 : ℝ) * (ell / 4))
      have hz_mem : z_c ∈ Icc a₁ b₁ :=
        ⟨le_min hab₁.le (le_add_of_nonneg_right (by positivity)), min_le_left _ _⟩
      have hSub_win : Icc (z_c - ell) (z_c + ell) ⊆ Ioo a_in b_in := fun x hx =>
        ⟨by have := (hEll_in.trans_le (div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)));
            linarith only [hz_mem.1, hx.1, this, ha_in],
         by have := (hEll_in.trans_le (div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)));
            linarith only [hz_mem.2, hx.2, this, hb₁]⟩
      obtain ⟨ψ, χ_loc, ψ_lh, C_block, hCb0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, hWspec⟩ :=
        exterior_window_cutoff_bound hS07_2 hG_rep hK_comp hc_min hMk hMw hK_band hk5 hell hLen_ell
      let C_win : ℝ := C_block + (C_block + C_block + (2 : ℝ) ^ (k - 2) * (26 * C_block * C_block) +
        26 * C_block * C_block) + C_block
      refine ⟨ψ, χ_loc, ψ_lh, C_block, C_win, hCb0, ?_, le_rfl, hSub_win,
        h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, hWspec⟩
      dsimp only [C_win]
      have hSq : 0 ≤ 26 * C_block * C_block := by positivity
      have hPow : 0 ≤ (2 : ℝ) ^ (k - 2) * (26 * C_block * C_block) := by positivity
      linarith only [hCb0, hSq, hPow]
    choose ψi χi ψlhi Cbi Cwi hCbi0 hCbi_le hCwi_le hSub_i h1i h2i h3i h4i h5i h6i h7i h8i h9i h10i h11i hWsi
      using hEach
    let Cℓ_val : ℝ := (Finset.univ.image Cwi).max' (Finset.univ_nonempty.image _)
    have hCℓ_nn : 0 ≤ Cℓ_val :=
      ((hCbi0 0).trans (hCbi_le 0)).trans
        (Finset.le_max' _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ 0)))
    refine ⟨Cℓ_val, hCℓ_nn, fun i => ?_⟩
    have hi_le : Cwi i ≤ Cℓ_val :=
      Finset.le_max' _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
    exact ⟨ψi i, χi i, ψlhi i, Cbi i, hCbi0 i, (hCbi_le i).trans hi_le, (hCwi_le i).trans hi_le,
      hLen_ell, hSub_i i, h1i i, h2i i, h3i i, h4i i, h5i i, h6i i, h7i i, h8i i, h9i i, h10i i, h11i i,
      hWsi i⟩
  let Cℓ : ℝ → ℝ := fun ell =>
    if h : 0 < ell ∧ ell < ellMax then Classical.choose (hWin_grid ell h.1 h.2) else 0
  have hCℓ_nn : ∀ ell > 0, 0 ≤ Cℓ ell := fun ell hell => by
    dsimp only [Cℓ]
    split_ifs with h
    · exact (Classical.choose_spec (hWin_grid ell h.1 h.2)).1
    · exact le_rfl
  let νMax : ℝ → ℝ := fun _ => 1
  let dMax : ℝ → ℝ → ℝ := fun _ _ => min (min ((b.T₁ - t₀) / 4) (L / (M_w + 1))) 1
  obtain ⟨ell, hell, hell_max, ν, hν, _hνMax, d, hd_pos, hd_max, hd1, hSmall⟩ :=
    AppG.ExteriorAbsorption.exists_exterior_absorption_parameters hC_nn hC₀ hellMax Cℓ νMax dMax
      hCℓ_nn (fun _ _ => zero_lt_one) (fun _ _ _ _ =>
        lt_min (lt_min (div_pos (sub_pos.mpr ht₀.2) (by norm_num)) (div_pos hL (by positivity))) zero_lt_one)
  have hCℓ_spec := (Classical.choose_spec (hWin_grid ell hell hell_max)).2
  have hCℓ_def : Cℓ ell = Classical.choose (hWin_grid ell hell hell_max) := by
    dsimp only [Cℓ]; split_ifs with h
    · rfl
    · exact (h ⟨hell, hell_max⟩).elim
  obtain ⟨Cν, hCν_pos, hCν_spec⟩ :=
    AppG.ExteriorDriftProduct.exists_advection_interpolation_constant (L := L) (α := 1 / 2)
      hL (by norm_num) (by norm_num) hν
  let Cℓν : ℝ := Cν * Cℓ ell
  have hd_shift : M_w * d ≤ L := by
    have h1 : d < L / (M_w + 1) := (hd_max.trans_le (min_le_left _ _)).trans_le (min_le_right _ _)
    have hMw1 : 0 < M_w + 1 := by linarith only [hMw]
    have h2 : (M_w + 1) * d < L := (lt_div_iff₀' hMw1).mp h1
    nlinarith only [h2, hd_pos]
  let t₁ : ℝ := t₀ + 2 * d
  have hd_time : d < (b.T₁ - t₀) / 4 :=
    (hd_max.trans_le (min_le_left _ _)).trans_le (min_le_left _ _)
  have ht₁_mem : t₁ ∈ Ioo 0 b.T₁ :=
    ⟨by dsimp only [t₁]; linarith only [ht₀.1, hd_pos],
     by dsimp only [t₁]; linarith only [hd_time, ht₀.2]⟩
  let B_bound : ℝ := 2 * C₀ * (Cℓν * Cℓ ell + Cℓ ell * (1 + 2 / d))
  have hB_nn : 0 ≤ B_bound := by
    have := hCℓ_nn ell hell
    dsimp only [B_bound, Cℓν]
    positivity
  let M_next : ℝ := max M_k (max B_bound (2 * B_bound / Real.sqrt (ell / 4)))
  have hMnext_nn : 0 ≤ M_next := hMk.trans (le_max_left _ _)
  have hM_ge_Mk : M_k ≤ M_next := le_max_left _ _
  have hM_ge_B : B_bound ≤ M_next := (le_max_left _ _).trans (le_max_right _ _)
  have hM_ge_jump : 2 * B_bound / Real.sqrt (ell / 4) ≤ M_next :=
    (le_max_right _ _).trans (le_max_right _ _)
  let N : ℕ := Nat.ceil ((b₁ - a₁) / (ell / 4)) + 1
  have hGrid_cover : ∀ z ∈ Icc a₁ b₁, ∃ i : Fin N,
      |z - min b₁ (a₁ + (i.1 : ℝ) * (ell / 4))| ≤ ell / 4 := by
    intro z hz
    have hStep : 0 < ell / 4 := by positivity
    let m : ℕ := Nat.floor ((z - a₁) / (ell / 4))
    have hm_le : (m : ℝ) ≤ (z - a₁) / (ell / 4) := Nat.floor_le (div_nonneg (sub_nonneg.mpr hz.1) hStep.le)
    have hm_lt : (z - a₁) / (ell / 4) < (m : ℝ) + 1 := Nat.lt_floor_add_one _
    have hm_N : m < N := by
      dsimp only [N]
      have h1 : (m : ℝ) ≤ (b₁ - a₁) / (ell / 4) :=
        hm_le.trans (div_le_div_of_nonneg_right (sub_le_sub_right hz.2 _) hStep.le)
      have hCeil : (b₁ - a₁) / (ell / 4) ≤ (Nat.ceil ((b₁ - a₁) / (ell / 4)) : ℝ) := Nat.le_ceil _
      have hCast : (m : ℝ) < (Nat.ceil ((b₁ - a₁) / (ell / 4)) + 1 : ℝ) := by linarith only [h1, hCeil]
      exact_mod_cast hCast
    refine ⟨⟨m, hm_N⟩, ?_⟩
    have hm_mul : (m : ℝ) * (ell / 4) ≤ z - a₁ := (le_div_iff₀ hStep).mp hm_le
    have hm_mul_lt : z - a₁ < ((m : ℝ) + 1) * (ell / 4) := (div_lt_iff₀ hStep).mp hm_lt
    have hA_le : a₁ + (m : ℝ) * (ell / 4) ≤ z := by linarith only [hm_mul]
    have hZ_lt : z < a₁ + (m : ℝ) * (ell / 4) + ell / 4 := by linarith only [hm_mul_lt]
    rw [min_eq_right (by linarith only [hA_le, hz.2])]
    exact abs_le.mpr ⟨by linarith only [hA_le, hStep], by linarith only [hZ_lt]⟩
  have hWindow_est : ∀ (i : Fin N) (t : ℝ), t ∈ Ico t₁ b.T₁ →
      let z_c : ℝ := min b₁ (a₁ + (i.1 : ℝ) * (ell / 4))
      ∃ y_t : LittleHolder L 3 (1 / 2),
        ‖y_t‖ ≤ B_bound ∧
        ∃ ψ : ℝ → ℝ, Function.Periodic ψ L ∧
          (∀ z ∈ Icc (z_c - 5 * ell / 8) (z_c + 5 * ell / 8), ψ z = 1) ∧
          Icc (z_c - ell) (z_c + ell) ⊆ Ioo a_in b_in ∧
          ∀ z : ℝ, liftCircle L y_t.val z =
            cutoffPeriodicFun (z_c - ell) L Fact.out (fun x => ψ x ^ (k - 2))
              (iteratedDeriv (k - 2) (liftCircle L (f_cut t).val)) z := by
    intro i t ht
    obtain ⟨ψ, χ_loc, ψ_lh, C_block, hCb0, hCb_Cℓ, hData_Cℓ, hLen_ell, hSub_win,
        hψ_cd, hψ_per, _hψ_bd, hψ_one, hψ_zero, _hψ_lh,
        hχ_cd, hχ_per, _hχ_bd, hχ_one, hχ_zero, hWspec⟩ := hCℓ_spec i
    rw [← hCℓ_def] at hCb_Cℓ hData_Cℓ
    have ht_t02d : t ∈ Ico (t₀ + 2 * d) b.T₁ := ⟨ht.1, ht.2⟩
    have hSmall' : C₀ * (C * ell + ν * Cℓ ell + C * d) ≤ 1 / 2 := hSmall.le
    obtain ⟨y_t, hy_lift, hy_norm⟩ :=
      exterior_window_absorption setup b hG_rep hG_ana hG_trans
        hab_in ht₀ hc_min hδ hMk hBf hMw hCf hk5
        hK_band hLip_f hCont_wr hCont_wz hLoc_succ hSpec
        (fun τ hτ i hi z hz => hh_bd τ hτ i hi z ⟨ha₀.le.trans hz.1, hz.2.trans hb_in.le⟩)
        (fun τ hτ z hz w hw => hh_hol τ hτ z ⟨ha₀.le.trans hz.1, hz.2.trans hb_in.le⟩
          w ⟨ha₀.le.trans hw.1, hw.2.trans hb_in.le⟩)
        hC₀ hLip_G (fun v hv => hFrozen_G v ⟨(0, v), ⟨⟨by linarith only [hL], hL.le⟩, hv⟩, by
          apply Subtype.ext; apply Subtype.ext; funext z
          obtain ⟨x, rfl⟩ := Quotient.exists_rep z
          have hEq : liftCircle L (S07.Prop01AxialTranslation.translateLittleHolder 0 v).val x =
              liftCircle L v.val (x + 0) := rfl
          change liftCircle L (S07.Prop01AxialTranslation.translateLittleHolder 0 v).val x =
            liftCircle L v.val x
          rw [hEq, add_zero]⟩)
        hell hLen_ell hSub_win hCb0 hψ_cd hψ_per hψ_zero
        hχ_cd hχ_per hχ_one hχ_zero hWspec hν hCν_pos hCν_spec hCb_Cℓ hData_Cℓ le_rfl
        hd_pos hd1 hd_shift ht_t02d hSmall'
    exact ⟨y_t, hy_norm, ψ, hψ_per, hψ_one, hSub_win, fun z => congrFun hy_lift z⟩
  refine ⟨t₁, ht₁_mem, M_next, hMnext_nn, fun t ht => ?_⟩
  have ht_t0 : t ∈ Ico t₀ b.T₁ := ⟨by dsimp only [t₁] at ht; linarith only [ht.1, hd_pos], ht.2⟩
  have hf_h_eq : ∀ z ∈ Icc (a_in - δ) (b_in + δ),
      liftCircle L (f_cut t).val z = liftCircle L (b.h t) z := (hSpec t ht_t0).2.2.2.2.1
  have hWin_pt : ∀ (i : Fin N) (z : ℝ),
      z ∈ Ioo (min b₁ (a₁ + (i.1 : ℝ) * (ell / 4)) - 5 * ell / 8)
              (min b₁ (a₁ + (i.1 : ℝ) * (ell / 4)) + 5 * ell / 8) →
      (∀ i_ord ≤ 3, |iteratedDeriv (k - 2 + i_ord) (liftCircle L (b.h t)) z| ≤ B_bound) := by
    intro i z hz
    obtain ⟨y_t, hy_norm, ψ, hψ_per, hψ_one, hSub_win, hy_lift⟩ := hWindow_est i t ht
    let z_c : ℝ := min b₁ (a₁ + (i.1 : ℝ) * (ell / 4))
    have hOne_z : ∀ᶠ x in 𝓝 z, ψ x = 1 := by
      filter_upwards [isOpen_Ioo.mem_nhds hz] with x hx
      exact hψ_one x ⟨hx.1.le, hx.2.le⟩
    have hy_all : ∀ x : ℝ, liftCircle L y_t.val x =
        ψ x ^ (k - 2) * iteratedDeriv (k - 2) (liftCircle L (f_cut t).val) x := by
      intro x
      rw [hy_lift x]
      let r₀ : ℝ := (z_c - ell) + toIcoMod hL 0 (x - (z_c - ell))
      have hr₀_ico : r₀ ∈ Ico (z_c - ell) ((z_c - ell) + L) :=
        ⟨by linarith only [(toIcoMod_mem_Ico' hL (x - (z_c - ell))).1],
         by linarith only [(toIcoMod_mem_Ico' hL (x - (z_c - ell))).2]⟩
      have hx_eq : r₀ + toIcoDiv hL 0 (x - (z_c - ell)) • L = x := by
        have h := toIcoMod_add_toIcoDiv_zsmul hL 0 (x - (z_c - ell)); dsimp only [r₀]; linarith only [h]
      have hPerF : Function.Periodic (iteratedDeriv (k - 2) (liftCircle L (f_cut t).val)) L := fun w => by
        have hEq : (fun u => liftCircle L (f_cut t).val (u + L)) = liftCircle L (f_cut t).val :=
          funext (liftCircle_periodic (f_cut t).val)
        change iteratedDeriv (k - 2) (liftCircle L (f_cut t).val) (w + L) =
          iteratedDeriv (k - 2) (liftCircle L (f_cut t).val) w
        rw [← congrFun (iteratedDeriv_comp_add_const (k - 2) (liftCircle L (f_cut t).val) L) w, hEq]
      have hCutPer := cutoffPeriodicFun_periodic (z_c - ell) L hL (χ := fun x => ψ x ^ (k - 2))
        (fun w => by change ψ (w + L) ^ (k - 2) = ψ w ^ (k - 2); rw [hψ_per w])
        (iteratedDeriv (k - 2) (liftCircle L (f_cut t).val))
      rw [← hx_eq, hCutPer.zsmul, hψ_per.zsmul, hPerF.zsmul, cutoffPeriodicFun_eq_on_Ico hL _ _ hr₀_ico]
    have hHz_mem : z ∈ Ioo a_in b_in :=
      hSub_win ⟨by linarith only [hz.1, hell], by linarith only [hz.2, hell]⟩
    have hEq_nhds : liftCircle L (f_cut t).val =ᶠ[𝓝 z] liftCircle L (b.h t) := by
      have hz_d : z ∈ Ioo (a_in - δ) (b_in + δ) :=
        ⟨by linarith only [hHz_mem.1, hδ], by linarith only [hHz_mem.2, hδ]⟩
      filter_upwards [isOpen_Ioo.mem_nhds hz_d] with u hu
      exact hf_h_eq u ⟨hu.1.le, hu.2.le⟩
    intro i_ord hi_ord
    rw [← hEq_nhds.iteratedDeriv_eq (k - 2 + i_ord)]
    exact (AppG.ExteriorDriftWindow.abs_localized_jet_le (k - 2) i_ord hi_ord hy_all hOne_z).trans
      hy_norm
  refine ⟨fun i hi z hz => ?_, fun z hz w hw => ?_⟩
  · by_cases hi_k : i ≤ k
    · exact (hh_bd t ht_t0 i hi_k z ⟨(ha₀.trans (ha_in.trans_le hz.1)).le,
        (hz.2.trans_lt (hb₁.trans hb_in)).le⟩).trans hM_ge_Mk
    · have hi_eq : i = k + 1 := by omega
      subst hi_eq
      obtain ⟨iG, hiG⟩ := hGrid_cover z hz
      have hz_oo : z ∈ Ioo (min b₁ (a₁ + (iG.1 : ℝ) * (ell / 4)) - 5 * ell / 8)
          (min b₁ (a₁ + (iG.1 : ℝ) * (ell / 4)) + 5 * ell / 8) :=
        ⟨by linarith only [(abs_le.mp hiG).1, hell], by linarith only [(abs_le.mp hiG).2, hell]⟩
      have h3 := hWin_pt iG z hz_oo 3 (le_rfl)
      rw [show k - 2 + 3 = k + 1 by omega] at h3
      exact h3.trans hM_ge_B
  · by_cases hDist : |z - w| < ell / 4
    · obtain ⟨iG, hiG⟩ := hGrid_cover z hz
      let z_c : ℝ := min b₁ (a₁ + (iG.1 : ℝ) * (ell / 4))
      have hz_oo : z ∈ Ioo (z_c - 5 * ell / 8) (z_c + 5 * ell / 8) :=
        ⟨by linarith only [(abs_le.mp hiG).1, hell], by linarith only [(abs_le.mp hiG).2, hell]⟩
      have hw_oo : w ∈ Ioo (z_c - 5 * ell / 8) (z_c + 5 * ell / 8) := by
        have hw_c : |w - z_c| ≤ |w - z| + |z - z_c| := by
          simpa only [sub_add_sub_cancel] using abs_add_le (w - z) (z - z_c)
        have hzw : |w - z| < ell / 4 := by rwa [abs_sub_comm]
        have hw_lt : |w - z_c| < 5 * ell / 8 := by linarith only [hw_c, hzw, hiG, hell]
        exact ⟨by linarith only [(abs_lt.mp hw_lt).1], by linarith only [(abs_lt.mp hw_lt).2]⟩
      obtain ⟨y_t, hy_norm, ψ, hψ_per, hψ_one, hSub_win, hy_lift⟩ := hWindow_est iG t ht
      have hOne_z : ∀ᶠ x in 𝓝 z, ψ x = 1 := by
        filter_upwards [isOpen_Ioo.mem_nhds hz_oo] with x hx; exact hψ_one x ⟨hx.1.le, hx.2.le⟩
      have hOne_w : ∀ᶠ x in 𝓝 w, ψ x = 1 := by
        filter_upwards [isOpen_Ioo.mem_nhds hw_oo] with x hx; exact hψ_one x ⟨hx.1.le, hx.2.le⟩
      have hy_all : ∀ x : ℝ, liftCircle L y_t.val x =
          ψ x ^ (k - 2) * iteratedDeriv (k - 2) (liftCircle L (f_cut t).val) x := by
        intro x
        rw [hy_lift x]
        let r₀ : ℝ := (z_c - ell) + toIcoMod hL 0 (x - (z_c - ell))
        have hr₀_ico : r₀ ∈ Ico (z_c - ell) ((z_c - ell) + L) :=
          ⟨by linarith only [(toIcoMod_mem_Ico' hL (x - (z_c - ell))).1],
           by linarith only [(toIcoMod_mem_Ico' hL (x - (z_c - ell))).2]⟩
        have hx_eq : r₀ + toIcoDiv hL 0 (x - (z_c - ell)) • L = x := by
          have h := toIcoMod_add_toIcoDiv_zsmul hL 0 (x - (z_c - ell)); dsimp only [r₀]; linarith only [h]
        have hPerF : Function.Periodic (iteratedDeriv (k - 2) (liftCircle L (f_cut t).val)) L := fun u => by
          have hEq : (fun v => liftCircle L (f_cut t).val (v + L)) = liftCircle L (f_cut t).val :=
            funext (liftCircle_periodic (f_cut t).val)
          change iteratedDeriv (k - 2) (liftCircle L (f_cut t).val) (u + L) =
            iteratedDeriv (k - 2) (liftCircle L (f_cut t).val) u
          rw [← congrFun (iteratedDeriv_comp_add_const (k - 2) (liftCircle L (f_cut t).val) L) u, hEq]
        have hCutPer := cutoffPeriodicFun_periodic (z_c - ell) L hL (χ := fun x => ψ x ^ (k - 2))
          (fun u => by change ψ (u + L) ^ (k - 2) = ψ u ^ (k - 2); rw [hψ_per u])
          (iteratedDeriv (k - 2) (liftCircle L (f_cut t).val))
        rw [← hx_eq, hCutPer.zsmul, hψ_per.zsmul, hPerF.zsmul, cutoffPeriodicFun_eq_on_Ico hL _ _ hr₀_ico]
      have hEqZ : liftCircle L (f_cut t).val =ᶠ[𝓝 z] liftCircle L (b.h t) := by
        have hMem : z ∈ Ioo a_in b_in :=
          hSub_win ⟨by dsimp only [z_c] at hz_oo; linarith only [hz_oo.1, hell],
            by dsimp only [z_c] at hz_oo; linarith only [hz_oo.2, hell]⟩
        filter_upwards [isOpen_Ioo.mem_nhds
          (⟨by linarith only [hMem.1, hδ], by linarith only [hMem.2, hδ]⟩ : z ∈ Ioo (a_in - δ) (b_in + δ))]
          with u hu
        exact hf_h_eq u ⟨hu.1.le, hu.2.le⟩
      have hEqW : liftCircle L (f_cut t).val =ᶠ[𝓝 w] liftCircle L (b.h t) := by
        have hMem : w ∈ Ioo a_in b_in :=
          hSub_win ⟨by dsimp only [z_c] at hw_oo; linarith only [hw_oo.1, hell],
            by dsimp only [z_c] at hw_oo; linarith only [hw_oo.2, hell]⟩
        filter_upwards [isOpen_Ioo.mem_nhds
          (⟨by linarith only [hMem.1, hδ], by linarith only [hMem.2, hδ]⟩ : w ∈ Ioo (a_in - δ) (b_in + δ))]
          with u hu
        exact hf_h_eq u ⟨hu.1.le, hu.2.le⟩
      have hTop := AppG.ExteriorDriftWindow.abs_localized_top_jet_sub_le (k - 2) hy_all hOne_z hOne_w
      rw [show k - 2 + 3 = k + 1 by omega] at hTop
      rw [← hEqZ.iteratedDeriv_eq (k + 1), ← hEqW.iteratedDeriv_eq (k + 1)]
      have hDist_le : dist (z : AddCircle L) (w : AddCircle L) ≤ dist z w := by
        rw [dist_eq_norm, ← QuotientAddGroup.mk_sub]
        simpa only [Real.norm_eq_abs, Real.dist_eq] using
          QuotientAddGroup.norm_mk_le_norm (S := AddSubgroup.zmultiples L) (m := z - w)
      have hRpow_le : dist (z : AddCircle L) (w : AddCircle L) ^ (1 / 2 : ℝ) ≤ dist z w ^ (1 / 2 : ℝ) :=
        Real.rpow_le_rpow dist_nonneg hDist_le (by norm_num)
      calc
        |iteratedDeriv (k + 1) (liftCircle L (f_cut t).val) z -
            iteratedDeriv (k + 1) (liftCircle L (f_cut t).val) w| ≤
            ‖y_t‖ * dist (z : AddCircle L) (w : AddCircle L) ^ (1 / 2 : ℝ) := hTop
        _ ≤ B_bound * dist z w ^ (1 / 2 : ℝ) :=
          mul_le_mul hy_norm hRpow_le (Real.rpow_nonneg dist_nonneg _) hB_nn
        _ ≤ M_next * dist z w ^ (1 / 2 : ℝ) :=
          mul_le_mul_of_nonneg_right hM_ge_B (Real.rpow_nonneg dist_nonneg _)
    · push Not at hDist
      obtain ⟨iZ, hiZ⟩ := hGrid_cover z hz
      obtain ⟨iW, hiW⟩ := hGrid_cover w hw
      have hz_oo : z ∈ Ioo (min b₁ (a₁ + (iZ.1 : ℝ) * (ell / 4)) - 5 * ell / 8)
          (min b₁ (a₁ + (iZ.1 : ℝ) * (ell / 4)) + 5 * ell / 8) :=
        ⟨by linarith only [(abs_le.mp hiZ).1, hell], by linarith only [(abs_le.mp hiZ).2, hell]⟩
      have hw_oo : w ∈ Ioo (min b₁ (a₁ + (iW.1 : ℝ) * (ell / 4)) - 5 * ell / 8)
          (min b₁ (a₁ + (iW.1 : ℝ) * (ell / 4)) + 5 * ell / 8) :=
        ⟨by linarith only [(abs_le.mp hiW).1, hell], by linarith only [(abs_le.mp hiW).2, hell]⟩
      have hBz := hWin_pt iZ z hz_oo 3 le_rfl
      have hBw := hWin_pt iW w hw_oo 3 le_rfl
      rw [show k - 2 + 3 = k + 1 by omega] at hBz hBw
      have hTri : |iteratedDeriv (k + 1) (liftCircle L (b.h t)) z -
          iteratedDeriv (k + 1) (liftCircle L (b.h t)) w| ≤ 2 * B_bound :=
        (abs_sub _ _).trans (by linarith only [hBz, hBw])
      have hSqrt_pos : 0 < Real.sqrt (ell / 4) := Real.sqrt_pos.mpr (by positivity)
      have hRpow_ge : Real.sqrt (ell / 4) ≤ dist z w ^ (1 / 2 : ℝ) := by
        rw [Real.dist_eq, ← Real.sqrt_eq_rpow]
        exact Real.sqrt_le_sqrt hDist
      have hMul1 : 2 * B_bound ≤ (2 * B_bound / Real.sqrt (ell / 4)) * dist z w ^ (1 / 2 : ℝ) := by
        calc
          2 * B_bound = (2 * B_bound / Real.sqrt (ell / 4)) * Real.sqrt (ell / 4) := by
            field_simp [hSqrt_pos.ne']
          _ ≤ (2 * B_bound / Real.sqrt (ell / 4)) * dist z w ^ (1 / 2 : ℝ) :=
            mul_le_mul_of_nonneg_left hRpow_ge (by positivity)
      exact hTri.trans (hMul1.trans (mul_le_mul_of_nonneg_right hM_ge_jump
        (Real.rpow_nonneg dist_nonneg _)))

/-- Interior interval derivative bounds of every finite order `k` off the periodic pinch orbit. -/
private lemma exterior_interval_bounds {s : ℝ}
    (setup : Theorem01SobolevInputs.BootstrapSetup s) [Fact (0 < 1 / setup.ε)]
    {f : PeriodicSobolev (1 / setup.ε) s}
    (b : Theorem01Terminal.TerminalBundle setup f)
    (hA05 : AppA.Lemma05Statement.statement)
    (hS07_2 : S07.Lemma02Statement.statement)
    (hS07_3 : S07.Lemma03Statement.statement)
    {G : LittleHolder (1 / setup.ε) 3 (1 / 2) → LittleHolder (1 / setup.ε) 2 (1 / 2)}
    (hG_rep : S07.Lemma03Statement.RepresentsStokesGraphVelocity 1 1 (1 / 2) G)
    (hG_ana : ∀ v : LittleHolder (1 / setup.ε) 3 (1 / 2),
      (∀ z : AddCircle (1 / setup.ε), 0 < v z) → AnalyticAt ℝ G v)
    (hG_trans : ∀ v u π, (∀ z : AddCircle (1 / setup.ε), 0 < v z) →
      ClassicalStokes 1 1 (fun z => v z) u π → ∀ s z,
        liftCircle (1 / setup.ε) (G (S07.Prop01AxialTranslation.translateLittleHolder s v)).val z =
          kinematicVelocity (fun x => v x) u (z + s))
    {a₀ a_target b_target b₀ : ℝ}
    (ha₀ : a₀ < a_target) (hab_t : a_target < b_target) (hb₀ : b_target < b₀)
    (hLen : b₀ - a₀ < (1 / setup.ε) / 2)
    (hSub : Icc a₀ b₀ ⊆ (AppG.Prop01InverseLift.periodicOrbit (1 / setup.ε) (b.Zlim b.sStar))ᶜ)
    (n : ℕ) :
    ∃ t_n ∈ Ioo 0 b.T₁, ∃ M_n ≥ 0, ∀ t ∈ Ico t_n b.T₁,
      ∀ i ≤ n, ∀ z ∈ Icc a_target b_target,
        |iteratedDeriv i (liftCircle (1 / setup.ε) (b.h t)) z| ≤ M_n := by
  let L : ℝ := 1 / setup.ε
  obtain ⟨t₀, c_min, R_max, M_10, _B_vel, L_u, L_p, ht₀, hc_min, hRmax, hM10, _hBvel, hLu, hLp, hBase⟩ :=
    Theorem01ExteriorLocal.exterior_ball_l2_bounds setup b (ha₀.trans (hab_t.trans hb₀)) hSub
  have hc_le : c_min ≤ R_max := by
    have ht₀_ico : t₀ ∈ Ico t₀ b.T₁ := ⟨le_rfl, ht₀.2⟩
    have hMem := (hBase t₀ ht₀_ico).1 a₀ ⟨le_rfl, (ha₀.trans (hab_t.trans hb₀)).le⟩
    exact hMem.1.trans hMem.2
  let a_seq : ℕ → ℝ := fun m => a_target - (a_target - a₀) / (2 : ℝ) ^ m
  let b_seq : ℕ → ℝ := fun m => b_target + (b₀ - b_target) / (2 : ℝ) ^ m
  have ha_sub : ∀ m : ℕ, a₀ ≤ a_seq m ∧ a_seq m < a_target := fun m => by
    have hPow : (1 : ℝ) ≤ (2 : ℝ) ^ m := one_le_pow₀ (by norm_num)
    have hDiv : (a_target - a₀) / (2 : ℝ) ^ m ≤ a_target - a₀ :=
      div_le_self (by linarith only [ha₀]) hPow
    have hPos : 0 < (a_target - a₀) / (2 : ℝ) ^ m := div_pos (sub_pos.mpr ha₀) (by positivity)
    exact ⟨by dsimp only [a_seq]; linarith only [hDiv], by dsimp only [a_seq]; linarith only [hPos]⟩
  have hb_sub : ∀ m : ℕ, b_target < b_seq m ∧ b_seq m ≤ b₀ := fun m => by
    have hPow : (1 : ℝ) ≤ (2 : ℝ) ^ m := one_le_pow₀ (by norm_num)
    have hDiv : (b₀ - b_target) / (2 : ℝ) ^ m ≤ b₀ - b_target :=
      div_le_self (by linarith only [hb₀]) hPow
    have hPos : 0 < (b₀ - b_target) / (2 : ℝ) ^ m := div_pos (sub_pos.mpr hb₀) (by positivity)
    exact ⟨by dsimp only [b_seq]; linarith only [hPos], by dsimp only [b_seq]; linarith only [hDiv]⟩
  have ha_step : ∀ m : ℕ, a_seq m < a_seq (m + 1) := fun m => by
    dsimp only [a_seq]
    have h1 : (a_target - a₀) / (2 : ℝ) ^ (m + 1) < (a_target - a₀) / (2 : ℝ) ^ m := by
      rw [pow_succ]
      have hPos : 0 < (a_target - a₀) / (2 : ℝ) ^ m := div_pos (sub_pos.mpr ha₀) (by positivity)
      rw [div_mul_eq_div_div]
      linarith only [hPos]
    linarith only [h1]
  have hb_step : ∀ m : ℕ, b_seq (m + 1) < b_seq m := fun m => by
    dsimp only [b_seq]
    have h1 : (b₀ - b_target) / (2 : ℝ) ^ (m + 1) < (b₀ - b_target) / (2 : ℝ) ^ m := by
      rw [pow_succ]
      have hPos : 0 < (b₀ - b_target) / (2 : ℝ) ^ m := div_pos (sub_pos.mpr hb₀) (by positivity)
      rw [div_mul_eq_div_div]
      linarith only [hPos]
    linarith only [h1]
  have hInd : ∀ m : ℕ, ∃ t_m ∈ Ioo 0 b.T₁, ∃ M_m ≥ 0, ∀ t ∈ Ico t_m b.T₁,
      (∀ i ≤ 5 + m, ∀ z ∈ Icc (a_seq m) (b_seq m), |iteratedDeriv i (liftCircle L (b.h t)) z| ≤ M_m) ∧
      (∀ z ∈ Icc (a_seq m) (b_seq m), ∀ w ∈ Icc (a_seq m) (b_seq m),
        |iteratedDeriv (5 + m) (liftCircle L (b.h t)) z -
          iteratedDeriv (5 + m) (liftCircle L (b.h t)) w| ≤ M_m * dist z w ^ (1 / 2 : ℝ)) := by
    intro m
    induction m with
    | zero =>
      let M₀ : ℝ := max (2 * M_10) (2 * R_max)
      have hM₀_nn : 0 ≤ M₀ := by linarith only [hM10, le_max_left (2 * M_10) (2 * R_max)]
      refine ⟨t₀, ht₀, M₀, hM₀_nn, fun t ht => ?_⟩
      have ha₀_eq : a_seq 0 = a₀ := by dsimp only [a_seq]; norm_num
      have hb₀_eq : b_seq 0 = b₀ := by dsimp only [b_seq]; norm_num
      rw [ha₀_eq, hb₀_eq]
      refine ⟨fun i hi z hz => ?_, fun z hz w hw => ?_⟩
      · rcases i with _ | i
        · simp only [iteratedDeriv_zero]
          have hB := ((hBase t ht).1 z hz).2
          have hPos := hc_min.le.trans ((hBase t ht).1 z hz).1
          rw [abs_of_nonneg hPos]
          exact hB.trans (by linarith only [hRmax, le_max_right (2 * M_10) (2 * R_max)])
        · have hB := (hBase t ht).2.1 (i + 1) ⟨by omega, by omega⟩ z hz
          exact hB.trans (by linarith only [hM10, le_max_left (2 * M_10) (2 * R_max)])
      · have ht_oo : t ∈ Ioo 0 b.T₁ := ⟨ht₀.1.trans_le ht.1, ht.2⟩
        have hSlice : ContDiff ℝ (↑(⊤ : ℕ∞)) (liftCircle L (b.h t)) :=
          contDiff_iff_contDiffAt.mpr fun x =>
            contDiffAt_infty.mpr fun q =>
              ((b.hSmooth.of_le (WithTop.coe_le_coe.mpr le_top :
                (q : ℕ∞ω) ≤ (⊤ : ℕ∞))).contDiffAt
                (((isOpen_lt continuous_const continuous_fst).and
                  (isOpen_lt continuous_fst continuous_const)).mem_nhds ⟨ht_oo.1, ht_oo.2⟩)).comp x
                (contDiffAt_const.prodMk contDiffAt_id)
        have hDiff5 : ∀ x ∈ Icc a₀ b₀, DifferentiableAt ℝ (iteratedDeriv 5 (liftCircle L (b.h t))) x :=
          fun x _ =>
            hSlice.differentiable_iteratedDeriv 5
              (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top 5)) x
        have hBd5 : ∀ x ∈ Icc a₀ b₀, |iteratedDeriv 5 (liftCircle L (b.h t)) x| ≤ M_10 := fun x hx =>
          (hBase t ht).2.1 5 ⟨by omega, by omega⟩ x hx
        have hBd6 : ∀ x ∈ Icc a₀ b₀, |deriv (iteratedDeriv 5 (liftCircle L (b.h t))) x| ≤ M_10 :=
          fun x hx => by
            rw [← iteratedDeriv_succ]
            exact (hBase t ht).2.1 6 ⟨by omega, by omega⟩ x hx
        exact (holder_half_of_deriv_bound hM10 hDiff5 hBd5 hBd6 z hz w hw).trans
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg dist_nonneg _))
    | succ m ih =>
      obtain ⟨t_m, ht_m, M_m, hMm_nn, hBd_m⟩ := ih
      let a_in : ℝ := (a_seq m + a_seq (m + 1)) / 2
      let b_in : ℝ := (b_seq (m + 1) + b_seq m) / 2
      have ha_in1 : a_seq m < a_in := by dsimp only [a_in]; linarith only [ha_step m]
      have ha_in2 : a_in < a_seq (m + 1) := by dsimp only [a_in]; linarith only [ha_step m]
      have hab1 : a_seq (m + 1) < b_seq (m + 1) :=
        (ha_sub (m + 1)).2.trans (hab_t.trans (hb_sub (m + 1)).1)
      have hb_in1 : b_seq (m + 1) < b_in := by dsimp only [b_in]; linarith only [hb_step m]
      have hb_in2 : b_in < b_seq m := by dsimp only [b_in]; linarith only [hb_step m]
      have hSub_m : Icc (a_seq m) (b_seq m) ⊆ Icc a₀ b₀ := fun x hx =>
        ⟨(ha_sub m).1.trans hx.1, hx.2.trans (hb_sub m).2⟩
      have hLen_m : b_seq m - a_seq m < L / 2 := by
        linarith only [(ha_sub m).1, (hb_sub m).2, hLen]
      let t_star : ℝ := max t₀ t_m
      have ht_star : t_star ∈ Ioo 0 b.T₁ := ⟨lt_of_lt_of_le ht₀.1 (le_max_left _ _), max_lt ht₀.2 ht_m.2⟩
      have ht_ge_t0 : t₀ ≤ t_star := le_max_left _ _
      have ht_ge_tm : t_m ≤ t_star := le_max_right _ _
      have hh_band_m : ∀ t ∈ Ico t_star b.T₁, ∀ z ∈ Icc (a_seq m) (b_seq m),
          c_min ≤ liftCircle L (b.h t) z ∧ liftCircle L (b.h t) z ≤ R_max := fun t ht z hz =>
        (hBase t ⟨ht_ge_t0.trans ht.1, ht.2⟩).1 z (hSub_m hz)
      have hh_bd_m : ∀ t ∈ Ico t_star b.T₁, ∀ i ≤ 5 + m, ∀ z ∈ Icc (a_seq m) (b_seq m),
          |iteratedDeriv i (liftCircle L (b.h t)) z| ≤ M_m := fun t ht =>
        (hBd_m t ⟨ht_ge_tm.trans ht.1, ht.2⟩).1
      have hh_hol_m : ∀ t ∈ Ico t_star b.T₁, ∀ z ∈ Icc (a_seq m) (b_seq m),
          ∀ w ∈ Icc (a_seq m) (b_seq m),
          |iteratedDeriv (5 + m) (liftCircle L (b.h t)) z -
            iteratedDeriv (5 + m) (liftCircle L (b.h t)) w| ≤ M_m * dist z w ^ (1 / 2 : ℝ) :=
        fun t ht => (hBd_m t ⟨ht_ge_tm.trans ht.1, ht.2⟩).2
      have hh_l2_m : ∀ t ∈ Ico t_star b.T₁, ∀ (c : Cartesian) (R₀ : ℝ),
          c 2 ∈ Icc (a_seq m) (b_seq m) → 0 < R₀ → R₀ ≤ c_min →
            AppA.Lemma05Statement.l2Norm (liftedTube (b.h t) ∩ Metric.ball c R₀) (liftField L (b.u t)) ≤ L_u ∧
            AppA.Lemma05Statement.l2Norm (liftedTube (b.h t) ∩ Metric.ball c R₀) (liftField L (b.π t)) ≤ L_p :=
        fun t ht c R₀ hc hR₀ hRc => (hBase t ⟨ht_ge_t0.trans ht.1, ht.2⟩).2.2 c R₀ (hSub_m hc) hR₀ hRc
      obtain ⟨t_next, ht_next, M_next, hMnext_nn, hBd_next⟩ :=
        exterior_step_gain setup b hA05 hS07_2 hS07_3 hG_rep hG_ana hG_trans
          ha_in1 ha_in2 hab1 hb_in1 hb_in2 hLen_m ht_star hc_min hc_le hMm_nn hLu hLp
          (by omega : 5 ≤ 5 + m) hh_band_m hh_bd_m hh_hol_m hh_l2_m
      rw [show 5 + m + 1 = 5 + (m + 1) by omega] at hBd_next
      exact ⟨t_next, ht_next, M_next, hMnext_nn, hBd_next⟩
  obtain ⟨t_n, ht_n, M_n, hMn_nn, hBd_n⟩ := hInd n
  refine ⟨t_n, ht_n, M_n, hMn_nn, fun t ht i hi z hz => ?_⟩
  have hz_seq : z ∈ Icc (a_seq n) (b_seq n) :=
    ⟨(ha_sub n).2.le.trans hz.1, hz.2.trans (hb_sub n).1.le⟩
  exact (hBd_n t ht).1 i (by omega) z hz_seq

/-- Exact proof of `DropFormation.Manuscript.S01.Theorem01.ExteriorBoundsInput` (`proof-exterior.tex:55-179`). -/
theorem exterior_bounds_of_terminal
    (hA05 : AppA.Lemma05Statement.statement)
    (hS07_2 : S07.Lemma02Statement.statement)
    (hS07_3 : S07.Lemma03Statement.statement)
    {s : ℝ} (setup : Theorem01SobolevInputs.BootstrapSetup s) [Fact (0 < 1 / setup.ε)]
    {f : PeriodicSobolev (1 / setup.ε) s}
    (b : Theorem01Terminal.TerminalBundle setup f) :
    ∀ J : Set ℝ, IsCompact J →
      J ⊆ (AppG.Prop01InverseLift.periodicOrbit (1 / setup.ε) (b.Zlim b.sStar))ᶜ →
      ∀ k : ℕ, ∃ M ≥ 0, ∀ᶠ t in 𝓝[<] b.T₁, ∀ z ∈ J, ∀ j, 1 ≤ j → j ≤ k →
        |iteratedDeriv j (liftCircle (1 / setup.ε) (b.h t)) z| ≤ M := by
  let L : ℝ := 1 / setup.ε
  have hL : 0 < L := Fact.out
  obtain ⟨G, hG_rep, hG_ana, hG_trans⟩ :=
    Theorem01ExteriorLocal.global_graph_velocity_package (L := L) hS07_2 hS07_3
  intro J hJ_comp hJ_sub k
  have hU_open : IsOpen (AppG.Prop01InverseLift.periodicOrbit L (b.Zlim b.sStar))ᶜ :=
    (AppG.Prop01InverseLift.isClosed_periodicOrbit L (b.Zlim b.sStar)).isOpen_compl
  have hCover_pt : ∀ x ∈ J, ∃ r > 0, r < L / 8 ∧
      Icc (x - 2 * r) (x + 2 * r) ⊆ (AppG.Prop01InverseLift.periodicOrbit L (b.Zlim b.sStar))ᶜ := by
    intro x hx
    obtain ⟨ε₀, hε₀, hBall⟩ := Metric.isOpen_iff.mp hU_open x (hJ_sub hx)
    let r : ℝ := min (ε₀ / 4) (L / 16)
    have hr : 0 < r := lt_min (by positivity) (by positivity)
    refine ⟨r, hr, (min_le_right _ _).trans_lt (by linarith only [hL]), fun y hy => hBall ?_⟩
    rw [Metric.mem_ball, Real.dist_eq]
    have h2r : 2 * r ≤ ε₀ / 2 := by
      have : r ≤ ε₀ / 4 := min_le_left _ _
      linarith only [this]
    have hAbs : |y - x| ≤ 2 * r := abs_le.mpr ⟨by linarith only [hy.1], by linarith only [hy.2]⟩
    linarith only [hAbs, h2r, hε₀]
  by_cases hJ_ne : J.Nonempty
  · choose r_pt hr_pos hr_lt hBall_pt using fun x : J => hCover_pt x.1 x.2
    obtain ⟨s, hs_cov⟩ := hJ_comp.elim_finite_subcover
      (fun x : J => Ioo (x.1 - r_pt x) (x.1 + r_pt x)) (fun _ => isOpen_Ioo)
      (fun x hx => Set.mem_iUnion.mpr ⟨⟨x, hx⟩,
        ⟨by linarith only [hr_pos ⟨x, hx⟩], by linarith only [hr_pos ⟨x, hx⟩]⟩⟩)
    have hInt : ∀ x : J, ∃ t_x ∈ Ioo 0 b.T₁, ∃ M_x ≥ 0, ∀ t ∈ Ico t_x b.T₁,
        ∀ j ≤ k, ∀ z ∈ Icc (x.1 - r_pt x) (x.1 + r_pt x),
          |iteratedDeriv j (liftCircle (1 / setup.ε) (b.h t)) z| ≤ M_x := by
      intro x
      have hr_pos_x := hr_pos x
      have hr_lt_x := hr_lt x
      have hSub_x := hBall_pt x
      exact exterior_interval_bounds setup b hA05 hS07_2 hS07_3 hG_rep hG_ana hG_trans
        (a₀ := x.1 - 2 * r_pt x) (a_target := x.1 - r_pt x)
        (b_target := x.1 + r_pt x) (b₀ := x.1 + 2 * r_pt x)
        (by linarith only [hr_pos_x]) (by linarith only [hr_pos_x]) (by linarith only [hr_pos_x])
        (by dsimp only [L] at hr_lt_x; linarith only [hr_lt_x])
        (fun z hz => by dsimp only [L] at hSub_x; exact hSub_x hz) k
    choose t_pt ht_pt M_pt hM_pt hBd_pt using hInt
    have hs_ne : s.Nonempty := by
      by_contra hs_empty
      rw [Finset.not_nonempty_iff_eq_empty] at hs_empty
      obtain ⟨x₀, hx₀⟩ := hJ_ne
      obtain ⟨x, hx_s, _⟩ := Set.mem_iUnion₂.mp (hs_cov hx₀)
      rw [hs_empty] at hx_s
      exact Finset.notMem_empty x hx_s
    let T_set := s.image t_pt
    let M_set := s.image M_pt
    have hT_ne : T_set.Nonempty := hs_ne.image t_pt
    have hM_ne : M_set.Nonempty := hs_ne.image M_pt
    let t_fin : ℝ := T_set.max' hT_ne
    let M_fin : ℝ := M_set.max' hM_ne
    have ht_lt : t_fin < b.T₁ := (Finset.max'_lt_iff T_set hT_ne).mpr fun t ht => by
      obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp ht
      exact (ht_pt x).2
    have hM_nn : 0 ≤ M_fin := by
      obtain ⟨x, hx_s⟩ := hs_ne
      exact (hM_pt x).trans (Finset.le_max' M_set (M_pt x) (Finset.mem_image_of_mem M_pt hx_s))
    refine ⟨M_fin, hM_nn, Filter.eventually_of_mem (Ioo_mem_nhdsLT ht_lt) fun t ht z hz j _ hj_le => ?_⟩
    obtain ⟨x, hx_s, hz_x⟩ := Set.mem_iUnion₂.mp (hs_cov hz)
    have ht_x : t ∈ Ico (t_pt x) b.T₁ :=
      ⟨(Finset.le_max' T_set (t_pt x) (Finset.mem_image_of_mem t_pt hx_s)).trans ht.1.le, ht.2⟩
    have hz_icc : z ∈ Icc (x.1 - r_pt x) (x.1 + r_pt x) := ⟨hz_x.1.le, hz_x.2.le⟩
    exact (hBd_pt x t ht_x j hj_le z hz_icc).trans
      (Finset.le_max' M_set (M_pt x) (Finset.mem_image_of_mem M_pt hx_s))
  · exact ⟨0, le_rfl, Filter.Eventually.of_forall fun _ z hz => False.elim (hJ_ne ⟨z, hz⟩)⟩

/-- Exact proof of `HasSmoothExteriorLimit b.h b.T₁ (b.Zlim b.sStar)` (`proof-exterior.tex:55-179`). -/
theorem hasSmoothExteriorLimit_of_terminal
    (hA05 : AppA.Lemma05Statement.statement)
    (hS07_2 : S07.Lemma02Statement.statement)
    (hS07_3 : S07.Lemma03Statement.statement)
    {s : ℝ} (setup : Theorem01SobolevInputs.BootstrapSetup s) [Fact (0 < 1 / setup.ε)]
    {f : PeriodicSobolev (1 / setup.ε) s}
    (b : Theorem01Terminal.TerminalBundle setup f) :
    HasSmoothExteriorLimit b.h b.T₁ (b.Zlim b.sStar) := by
  refine S08.ExteriorFromBounds.hasSmoothExteriorLimit_of_bounds
    b.hT₁ ?_ b.hHlim_per b.hHlim_pos ?_ (exterior_bounds_of_terminal hA05 hS07_2 hS07_3 setup b)
  · exact b.hSmooth.mono fun tz htz => ⟨htz.1.1, htz.1.2⟩
  · simpa only [b.hF_h] using b.hHlim_conv

end DropFormation.Manuscript.S01.Theorem01Exterior

