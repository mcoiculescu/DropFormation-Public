/-
Copyright (c) 2026 DropFormation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import DropFormation.Manuscript.AppC.WindowSetting
import DropFormation.Manuscript.AppC.Lemma02TubeDecay
import DropFormation.Manuscript.AppC.Lemma03
import DropFormation.Manuscript.AppC.Lemma04AngularKernelBounds
import DropFormation.Manuscript.AppC.Lemma05DistributionDilation
import DropFormation.Manuscript.AppC.Lemma06BoundaryHolder
import DropFormation.Manuscript.AppC.Lemma06Kinematics
import DropFormation.Manuscript.AppC.Prop01GraphChange
import DropFormation.Manuscript.AppC.Prop01Perturbation
import DropFormation.Manuscript.AppC.Prop01HolderRestriction
import DropFormation.Manuscript.AppC.Prop01Statement
import DropFormation.Manuscript.AppC.Prop01RemoteComparison

/-!
# Proposition C.1 Rescaling (`R = 1` to `R ∈ [1/2, 2]`)

This module reduces `DropFormation.Manuscript.AppC.Prop01Statement.statement` for general
radius `R ∈ [1/2, 2]` to the normalized unit-radius (`R = 1`) statement `UnitProp01Statement`
(or pointwise `UnitProp01At (2 * K) σ k`).

Under `z = R * ζ`, `H(ζ) = h(R * ζ) / R = 1 + R⁻¹ * w(R * ζ)`, `T₁ = T / R`, the reduced graph
velocity transforms with unit amplitude, `(V w).onReal z = (V₁ w₁).onReal (z / R)`, while
`R * backgroundStrain R T = backgroundStrain 1 (T / R)` cancels with the Fourier dilation identity
`dilateDistribution` to reproduce `cylinderAngularSymbol R (backgroundStrain R T)`.
-/

namespace DropFormation.Manuscript.AppC.Prop01Rescaling

open scoped Topology Filter ENNReal
open Set MeasureTheory Filter
open DropFormation
open DropFormation.Manuscript.AppC.WindowSetting
open DropFormation.Manuscript.AppC.Lemma02TubeDecay
open DropFormation.Manuscript.AppC.Lemma04HolderInput
open DropFormation.Manuscript.AppC.Lemma04DyadicMultiplier
open DropFormation.Manuscript.AppC.Lemma04AngularKernelBounds
open DropFormation.Manuscript.AppC.Lemma04Strip
open DropFormation.Manuscript.AppC.Lemma05DistributionDilation
open DropFormation.Manuscript.AppC.Lemma06BoundaryHolder
open DropFormation.Manuscript.AppC.Lemma06Kinematics
open DropFormation.Manuscript.AppC.Prop01GraphChange
open DropFormation.Manuscript.AppC.Prop01Perturbation
open DropFormation.Manuscript.AppC.Prop01HolderRestriction
open DropFormation.Manuscript.AppC.Prop01RemoteComparison

noncomputable section

/-! ## Section 1: `LineHolderProfile` and `LineSupportedHolderProfile` rescaling operators -/

/-- Extensionality for `LineHolderProfile` via `.onReal`. -/
theorem lineHolder_eq_of_onReal {k : ℕ} {σ : ℝ} {f g : LineHolderProfile k σ}
    (h : f.onReal = g.onReal) : f = g := by
  apply Subtype.ext
  funext q
  refine QuotientAddGroup.induction_on q fun x => ?_
  exact congrFun h x

private lemma iteratedDeriv_comp_scale {k : ℕ} {f : ℝ → ℝ} (hf : ContDiff ℝ k f)
    (s : ℝ) {j : ℕ} (hj : j ≤ k) (ζ : ℝ) :
    iteratedDeriv j (fun t => f (s * t)) ζ = s ^ j * iteratedDeriv j f (s * ζ) := by
  have hAt : ContDiffAt ℝ j f (0 + s * ζ) := (hf.of_le (by exact_mod_cast hj)).contDiffAt
  have hAff := iteratedDeriv_comp_affine_at (f := f) (c₀ := 0) (R₀ := s) (j := j) (z := ζ) hAt
  simpa only [zero_add, smul_eq_mul] using hAff

private def scaleLineHolderFun (k : ℕ) {σ R : ℝ} (hσ₀ : 0 ≤ σ) (hσ₁ : σ ≤ 1)
    (hR : R ∈ Icc (1 / 2 : ℝ) 2) (f : LineHolderProfile k σ) : LineHolderProfile k σ :=
  let g : ℝ → ℝ := fun ζ => R⁻¹ * f.onReal (R * ζ)
  have hRpos : 0 < R := by linarith only [hR.1]
  have hRinv : R⁻¹ ≤ 2 := by simpa using inv_anti₀ (by norm_num : (0 : ℝ) < 1 / 2) hR.1
  have hPow2 (j : ℕ) (hj : j ≤ k) : R ^ j ≤ (2 : ℝ) ^ k :=
    (pow_le_pow_left₀ hRpos.le hR.2 j).trans (pow_le_pow_right₀ (by norm_num) hj)
  have hgCD : ContDiff ℝ k g :=
    contDiff_const.mul (f.contDiff.comp (contDiff_const.mul contDiff_id))
  have hDer (j : ℕ) (hj : j ≤ k) (ζ : ℝ) :
      iteratedDeriv j g ζ = R⁻¹ * R ^ j * iteratedDeriv j f.onReal (R * ζ) := by
    dsimp only [g]
    rw [iteratedDeriv_const_mul_field, iteratedDeriv_comp_scale f.contDiff R hj ζ, ← mul_assoc]
  have hB : ∀ j ≤ k, ∀ ζ : ℝ, |iteratedDeriv j g ζ| ≤ (2 : ℝ) ^ (k + 1) * ‖f‖ := by
    intro j hj ζ
    rw [hDer j hj ζ, abs_mul, abs_mul, abs_of_pos (inv_pos.mpr hRpos), abs_of_nonneg (pow_nonneg hRpos.le j)]
    have hCoef : R⁻¹ * R ^ j ≤ (2 : ℝ) ^ (k + 1) := by
      calc
        R⁻¹ * R ^ j ≤ 2 * (2 : ℝ) ^ k :=
          mul_le_mul hRinv (hPow2 j hj) (pow_nonneg hRpos.le j) (by norm_num)
        _ = (2 : ℝ) ^ (k + 1) := by rw [pow_succ']
    exact mul_le_mul hCoef (f.abs_iteratedDeriv_le hj (R * ζ)) (abs_nonneg _) (by positivity)
  have hInc : ∀ ζ₁ ζ₂ : ℝ,
      |iteratedDeriv k g ζ₁ - iteratedDeriv k g ζ₂| ≤ ((2 : ℝ) ^ (k + 2) * ‖f‖) * |ζ₁ - ζ₂| ^ σ := by
    intro ζ₁ ζ₂
    rw [hDer k le_rfl ζ₁, hDer k le_rfl ζ₂, ← mul_sub, abs_mul, abs_mul,
      abs_of_pos (inv_pos.mpr hRpos), abs_of_nonneg (pow_nonneg hRpos.le k)]
    have hCoef : R⁻¹ * R ^ k ≤ (2 : ℝ) ^ (k + 1) := by
      calc
        R⁻¹ * R ^ k ≤ 2 * (2 : ℝ) ^ k :=
          mul_le_mul hRinv (hPow2 k le_rfl) (pow_nonneg hRpos.le k) (by norm_num)
        _ = (2 : ℝ) ^ (k + 1) := by rw [pow_succ']
    have hJet := f.abs_topJet_sub_le (R * ζ₁) (R * ζ₂)
    have hDist : |R * ζ₁ - R * ζ₂| ^ σ = R ^ σ * |ζ₁ - ζ₂| ^ σ := by
      rw [← mul_sub, abs_mul, abs_of_pos hRpos, Real.mul_rpow hRpos.le (abs_nonneg _)]
    have hRσ : R ^ σ ≤ 2 := by
      have h1 : R ^ σ ≤ (2 : ℝ) ^ σ := Real.rpow_le_rpow hRpos.le hR.2 hσ₀
      have h2 : (2 : ℝ) ^ σ ≤ (2 : ℝ) ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) hσ₁
      simpa only [Real.rpow_one] using h1.trans h2
    calc
      R⁻¹ * R ^ k * |iteratedDeriv k f.onReal (R * ζ₁) - iteratedDeriv k f.onReal (R * ζ₂)|
        ≤ (2 : ℝ) ^ (k + 1) * (‖f‖ * |R * ζ₁ - R * ζ₂| ^ σ) :=
          mul_le_mul hCoef hJet (abs_nonneg _) (by positivity)
      _ = (2 : ℝ) ^ (k + 1) * R ^ σ * ‖f‖ * |ζ₁ - ζ₂| ^ σ := by rw [hDist]; ring
      _ ≤ (2 : ℝ) ^ (k + 1) * 2 * ‖f‖ * |ζ₁ - ζ₂| ^ σ := by gcongr
      _ = ((2 : ℝ) ^ (k + 2) * ‖f‖) * |ζ₁ - ζ₂| ^ σ := by
          rw [show k + 2 = (k + 1) + 1 from rfl, pow_succ]
          ring
  LineHolderProfile.ofBounds hgCD (mul_nonneg (by positivity) (norm_nonneg f)) hB hInc

/-- Rescaling continuous linear map `f ↦ (ζ ↦ R⁻¹ * f(R * ζ))` on `LineHolderProfile k σ`. -/
def scaleLineHolderCLM (k : ℕ) {σ R : ℝ} (hσ₀ : 0 ≤ σ) (hσ₁ : σ ≤ 1)
    (hR : R ∈ Icc (1 / 2 : ℝ) 2) : LineHolderProfile k σ →L[ℝ] LineHolderProfile k σ :=
  LinearMap.mkContinuous
    { toFun := scaleLineHolderFun k hσ₀ hσ₁ hR
      map_add' := fun f g => by
        apply lineHolder_eq_of_onReal
        funext ζ
        simp only [scaleLineHolderFun, LineHolderProfile.ofBounds_onReal, LineHolderProfile.add_onReal]
        simp [mul_add]
      map_smul' := fun c f => by
        apply lineHolder_eq_of_onReal
        funext ζ
        simp only [scaleLineHolderFun, LineHolderProfile.ofBounds_onReal, LineHolderProfile.smul_onReal,
          RingHom.id_apply]
        simp only [Pi.smul_apply, smul_eq_mul]
        ring }
    ((k + 1 : ℝ) * (2 : ℝ) ^ (k + 1) + (2 : ℝ) ^ (k + 2))
    (fun f => by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      have hN := LineHolderProfile.norm_ofBounds_le
        (f := fun ζ => R⁻¹ * f.onReal (R * ζ))
        (B := fun _ => (2 : ℝ) ^ (k + 1) * ‖f‖)
        (H := (2 : ℝ) ^ (k + 2) * ‖f‖)
        (contDiff_const.mul (f.contDiff.comp (contDiff_const.mul contDiff_id)))
        (mul_nonneg (by positivity) (norm_nonneg f))
        (fun j hj ζ => by
          have hRpos : 0 < R := by linarith only [hR.1]
          have hRinv : R⁻¹ ≤ 2 := by simpa using inv_anti₀ (by norm_num : (0 : ℝ) < 1 / 2) hR.1
          have hPow2 : R ^ j ≤ (2 : ℝ) ^ k :=
            (pow_le_pow_left₀ hRpos.le hR.2 j).trans (pow_le_pow_right₀ (by norm_num) hj)
          rw [iteratedDeriv_const_mul_field, iteratedDeriv_comp_scale f.contDiff R hj ζ, ← mul_assoc,
            abs_mul, abs_mul, abs_of_pos (inv_pos.mpr hRpos), abs_of_nonneg (pow_nonneg hRpos.le j)]
          have hCoef : R⁻¹ * R ^ j ≤ (2 : ℝ) ^ (k + 1) := by
            calc
              R⁻¹ * R ^ j ≤ 2 * (2 : ℝ) ^ k :=
                mul_le_mul hRinv hPow2 (pow_nonneg hRpos.le j) (by norm_num)
              _ = (2 : ℝ) ^ (k + 1) := by rw [pow_succ']
          exact mul_le_mul hCoef (f.abs_iteratedDeriv_le hj (R * ζ)) (abs_nonneg _) (by positivity))
        (fun ζ₁ ζ₂ => by
          have hRpos : 0 < R := by linarith only [hR.1]
          have hRinv : R⁻¹ ≤ 2 := by simpa using inv_anti₀ (by norm_num : (0 : ℝ) < 1 / 2) hR.1
          have hPow2 : R ^ k ≤ (2 : ℝ) ^ k := pow_le_pow_left₀ hRpos.le hR.2 k
          rw [iteratedDeriv_const_mul_field, iteratedDeriv_const_mul_field,
            iteratedDeriv_comp_scale f.contDiff R le_rfl ζ₁,
            iteratedDeriv_comp_scale f.contDiff R le_rfl ζ₂,
            ← mul_assoc, ← mul_assoc, ← mul_sub, abs_mul, abs_mul,
            abs_of_pos (inv_pos.mpr hRpos), abs_of_nonneg (pow_nonneg hRpos.le k)]
          have hCoef : R⁻¹ * R ^ k ≤ (2 : ℝ) ^ (k + 1) := by
            calc
              R⁻¹ * R ^ k ≤ 2 * (2 : ℝ) ^ k :=
                mul_le_mul hRinv hPow2 (pow_nonneg hRpos.le k) (by norm_num)
              _ = (2 : ℝ) ^ (k + 1) := by rw [pow_succ']
          have hDist : |R * ζ₁ - R * ζ₂| ^ σ = R ^ σ * |ζ₁ - ζ₂| ^ σ := by
            rw [← mul_sub, abs_mul, abs_of_pos hRpos, Real.mul_rpow hRpos.le (abs_nonneg _)]
          have hRσ : R ^ σ ≤ 2 := by
            have h1 : R ^ σ ≤ (2 : ℝ) ^ σ := Real.rpow_le_rpow hRpos.le hR.2 hσ₀
            have h2 : (2 : ℝ) ^ σ ≤ (2 : ℝ) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) hσ₁
            simpa only [Real.rpow_one] using h1.trans h2
          calc
            R⁻¹ * R ^ k * |iteratedDeriv k f.onReal (R * ζ₁) - iteratedDeriv k f.onReal (R * ζ₂)|
              ≤ (2 : ℝ) ^ (k + 1) * (‖f‖ * |R * ζ₁ - R * ζ₂| ^ σ) :=
                mul_le_mul hCoef (f.abs_topJet_sub_le (R * ζ₁) (R * ζ₂)) (abs_nonneg _) (by positivity)
            _ = (2 : ℝ) ^ (k + 1) * R ^ σ * ‖f‖ * |ζ₁ - ζ₂| ^ σ := by rw [hDist]; ring
            _ ≤ (2 : ℝ) ^ (k + 1) * 2 * ‖f‖ * |ζ₁ - ζ₂| ^ σ := by gcongr
            _ = ((2 : ℝ) ^ (k + 2) * ‖f‖) * |ζ₁ - ζ₂| ^ σ := by
                rw [show k + 2 = (k + 1) + 1 from rfl, pow_succ]
                ring)
      refine hN.trans_eq ?_
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
      ring)

@[simp]
theorem scaleLineHolderCLM_onReal (k : ℕ) {σ R : ℝ} (hσ₀ : 0 ≤ σ) (hσ₁ : σ ≤ 1)
    (hR : R ∈ Icc (1 / 2 : ℝ) 2) (f : LineHolderProfile k σ) (ζ : ℝ) :
    (scaleLineHolderCLM k hσ₀ hσ₁ hR f).onReal ζ = R⁻¹ * f.onReal (R * ζ) :=
  rfl

theorem norm_scaleLineHolderCLM_apply_le (k : ℕ) {σ R : ℝ} (hσ₀ : 0 ≤ σ) (hσ₁ : σ ≤ 1)
    (hR : R ∈ Icc (1 / 2 : ℝ) 2) (f : LineHolderProfile k σ) :
    ‖scaleLineHolderCLM k hσ₀ hσ₁ hR f‖ ≤ ((k + 1 : ℝ) * (2 : ℝ) ^ (k + 1) + (2 : ℝ) ^ (k + 2)) * ‖f‖ :=
  (scaleLineHolderCLM k hσ₀ hσ₁ hR).le_opNorm f |>.trans
    (mul_le_mul_of_nonneg_right
      (LinearMap.mkContinuous_norm_le _ (by positivity) _) (norm_nonneg f))

/-- Rescaling CLM on compactly supported perturbations:
`LineSupportedHolderProfile 2 σ M →L[ℝ] LineSupportedHolderProfile 2 σ (2 * M)`. -/
def scalePerturbationCLM {σ M R : ℝ} (hσ₀ : 0 ≤ σ) (hσ₁ : σ ≤ 1)
    (hR : R ∈ Icc (1 / 2 : ℝ) 2) :
    LineSupportedHolderProfile 2 σ M →L[ℝ] LineSupportedHolderProfile 2 σ (2 * M) :=
  ((scaleLineHolderCLM 2 hσ₀ hσ₁ hR).comp
    (lineSupportedHolderSubmodule 2 σ M).subtypeL).codRestrict
      (lineSupportedHolderSubmodule 2 σ (2 * M))
      (fun w ζ hζ => by
        dsimp only [ContinuousLinearMap.comp_apply, Submodule.coe_subtypeL, Submodule.subtype_apply,
          scaleLineHolderCLM_onReal]
        have hNotMem : R * ζ ∉ Icc (-M) M := fun hMem => by
          have hM0 : 0 ≤ M := by linarith only [hMem.1, hMem.2]
          exact hζ ⟨by nlinarith only [hR.1, hMem.1, hM0], by nlinarith only [hR.1, hMem.2, hM0]⟩
        change R⁻¹ * LineSupportedHolderProfile.onReal w (R * ζ) = 0
        rw [LineSupportedHolderProfile.zero_of_not_mem w hNotMem, mul_zero])

@[simp]
theorem scalePerturbationCLM_onReal {σ M R : ℝ} (hσ₀ : 0 ≤ σ) (hσ₁ : σ ≤ 1)
    (hR : R ∈ Icc (1 / 2 : ℝ) 2) (w : LineSupportedHolderProfile 2 σ M) (ζ : ℝ) :
    (scalePerturbationCLM hσ₀ hσ₁ hR w).onReal ζ = R⁻¹ * w.onReal (R * ζ) :=
  rfl

theorem norm_scalePerturbationCLM_apply_le {σ M R : ℝ} (hσ₀ : 0 ≤ σ) (hσ₁ : σ ≤ 1)
    (hR : R ∈ Icc (1 / 2 : ℝ) 2) (w : LineSupportedHolderProfile 2 σ M) :
    ‖scalePerturbationCLM hσ₀ hσ₁ hR w‖ ≤ 40 * ‖w‖ := by
  have hN := norm_scaleLineHolderCLM_apply_le 2 hσ₀ hσ₁ hR w.val
  have hC : (((2 : ℕ) : ℝ) + 1) * (2 : ℝ) ^ (2 + 1) + (2 : ℝ) ^ (2 + 2) = 40 := by norm_num
  rw [hC] at hN
  exact hN

private lemma unscaleHolder_deriv_bound (k : ℕ) {σ R : ℝ} (hR : R ∈ Icc (1 / 2 : ℝ) 2)
    (f : LineHolderProfile k σ) {j : ℕ} (hj : j ≤ k) (z : ℝ) :
    |iteratedDeriv j (fun t => f.onReal (R⁻¹ * t)) z| ≤ (2 : ℝ) ^ k * ‖f‖ := by
  have hRpos : 0 < R := by linarith only [hR.1]
  have hRinvPos : 0 < R⁻¹ := inv_pos.mpr hRpos
  have hRinvLe : R⁻¹ ≤ 2 := by simpa using inv_anti₀ (by norm_num : (0 : ℝ) < 1 / 2) hR.1
  rw [iteratedDeriv_comp_scale f.contDiff R⁻¹ hj z, abs_mul, abs_of_nonneg (pow_nonneg hRinvPos.le j)]
  have hPow : (R⁻¹) ^ j ≤ (2 : ℝ) ^ k :=
    (pow_le_pow_left₀ hRinvPos.le hRinvLe j).trans (pow_le_pow_right₀ (by norm_num) hj)
  exact mul_le_mul hPow (f.abs_iteratedDeriv_le hj (R⁻¹ * z)) (abs_nonneg _) (by positivity)

private lemma unscaleHolder_topJet_bound (k : ℕ) {σ R : ℝ} (hσ₀ : 0 ≤ σ) (hσ₁ : σ ≤ 1)
    (hR : R ∈ Icc (1 / 2 : ℝ) 2) (f : LineHolderProfile k σ) (z₁ z₂ : ℝ) :
    |iteratedDeriv k (fun t => f.onReal (R⁻¹ * t)) z₁ -
        iteratedDeriv k (fun t => f.onReal (R⁻¹ * t)) z₂| ≤
      ((2 : ℝ) ^ (k + 1) * ‖f‖) * |z₁ - z₂| ^ σ := by
  have hRpos : 0 < R := by linarith only [hR.1]
  have hRinvPos : 0 < R⁻¹ := inv_pos.mpr hRpos
  have hRinvLe : R⁻¹ ≤ 2 := by simpa using inv_anti₀ (by norm_num : (0 : ℝ) < 1 / 2) hR.1
  rw [iteratedDeriv_comp_scale f.contDiff R⁻¹ le_rfl z₁,
    iteratedDeriv_comp_scale f.contDiff R⁻¹ le_rfl z₂,
    ← mul_sub, abs_mul, abs_of_nonneg (pow_nonneg hRinvPos.le k)]
  have hPow : (R⁻¹) ^ k ≤ (2 : ℝ) ^ k := pow_le_pow_left₀ hRinvPos.le hRinvLe k
  have hJet := f.abs_topJet_sub_le (R⁻¹ * z₁) (R⁻¹ * z₂)
  have hDist : |R⁻¹ * z₁ - R⁻¹ * z₂| ^ σ = (R⁻¹) ^ σ * |z₁ - z₂| ^ σ := by
    rw [← mul_sub, abs_mul, abs_of_pos hRinvPos, Real.mul_rpow hRinvPos.le (abs_nonneg _)]
  have hRinvσ : (R⁻¹) ^ σ ≤ 2 := by
    have h1 : (R⁻¹) ^ σ ≤ (2 : ℝ) ^ σ := Real.rpow_le_rpow hRinvPos.le hRinvLe hσ₀
    have h2 : (2 : ℝ) ^ σ ≤ (2 : ℝ) ^ (1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) hσ₁
    simpa only [Real.rpow_one] using h1.trans h2
  calc
    (R⁻¹) ^ k * |iteratedDeriv k f.onReal (R⁻¹ * z₁) - iteratedDeriv k f.onReal (R⁻¹ * z₂)|
      ≤ (2 : ℝ) ^ k * (‖f‖ * |R⁻¹ * z₁ - R⁻¹ * z₂| ^ σ) :=
        mul_le_mul hPow hJet (abs_nonneg _) (by positivity)
    _ = (2 : ℝ) ^ k * (R⁻¹) ^ σ * ‖f‖ * |z₁ - z₂| ^ σ := by rw [hDist]; ring
    _ ≤ (2 : ℝ) ^ k * 2 * ‖f‖ * |z₁ - z₂| ^ σ := by gcongr
    _ = ((2 : ℝ) ^ (k + 1) * ‖f‖) * |z₁ - z₂| ^ σ := by rw [pow_succ]

private def unscaleHolderFun (k : ℕ) {σ R : ℝ} (hσ₀ : 0 ≤ σ) (hσ₁ : σ ≤ 1)
    (hR : R ∈ Icc (1 / 2 : ℝ) 2) (f : LineHolderProfile k σ) : LineHolderProfile k σ :=
  LineHolderProfile.ofBounds (f.contDiff.comp (contDiff_const.mul contDiff_id))
    (mul_nonneg (by positivity) (norm_nonneg f))
    (fun _ hj z => unscaleHolder_deriv_bound k hR f hj z)
    (fun z₁ z₂ => unscaleHolder_topJet_bound k hσ₀ hσ₁ hR f z₁ z₂)

/-- Unscaling CLM `f ↦ (z ↦ f(z / R))` on `LineHolderProfile k σ`. -/
def unscaleHolderCLM (k : ℕ) {σ R : ℝ} (hσ₀ : 0 ≤ σ) (hσ₁ : σ ≤ 1)
    (hR : R ∈ Icc (1 / 2 : ℝ) 2) : LineHolderProfile k σ →L[ℝ] LineHolderProfile k σ :=
  LinearMap.mkContinuous
    { toFun := unscaleHolderFun k hσ₀ hσ₁ hR
      map_add' := fun f g => by
        apply lineHolder_eq_of_onReal
        funext z
        simp only [unscaleHolderFun, LineHolderProfile.ofBounds_onReal, LineHolderProfile.add_onReal]
        rfl
      map_smul' := fun c f => by
        apply lineHolder_eq_of_onReal
        funext z
        simp only [unscaleHolderFun, LineHolderProfile.ofBounds_onReal, LineHolderProfile.smul_onReal,
          RingHom.id_apply]
        rfl }
    ((k + 1 : ℝ) * (2 : ℝ) ^ k + (2 : ℝ) ^ (k + 1))
    (fun f => by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      have hN := LineHolderProfile.norm_ofBounds_le
        (f := fun z => f.onReal (R⁻¹ * z))
        (B := fun _ => (2 : ℝ) ^ k * ‖f‖)
        (H := (2 : ℝ) ^ (k + 1) * ‖f‖)
        (f.contDiff.comp (contDiff_const.mul contDiff_id))
        (mul_nonneg (by positivity) (norm_nonneg f))
        (fun _ hj z => unscaleHolder_deriv_bound k hR f hj z)
        (fun z₁ z₂ => unscaleHolder_topJet_bound k hσ₀ hσ₁ hR f z₁ z₂)
      refine hN.trans_eq ?_
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
      ring)

@[simp]
theorem unscaleHolderCLM_onReal (k : ℕ) {σ R : ℝ} (hσ₀ : 0 ≤ σ) (hσ₁ : σ ≤ 1)
    (hR : R ∈ Icc (1 / 2 : ℝ) 2) (f : LineHolderProfile k σ) (z : ℝ) :
    (unscaleHolderCLM k hσ₀ hσ₁ hR f).onReal z = f.onReal (z / R) := by
  change f.onReal (R⁻¹ * z) = f.onReal (z / R)
  rw [div_eq_inv_mul]

theorem norm_unscaleHolderCLM_apply_le (k : ℕ) {σ R : ℝ} (hσ₀ : 0 ≤ σ) (hσ₁ : σ ≤ 1)
    (hR : R ∈ Icc (1 / 2 : ℝ) 2) (f : LineHolderProfile k σ) :
    ‖unscaleHolderCLM k hσ₀ hσ₁ hR f‖ ≤ ((k + 1 : ℝ) * (2 : ℝ) ^ k + (2 : ℝ) ^ (k + 1)) * ‖f‖ :=
  (unscaleHolderCLM k hσ₀ hσ₁ hR).le_opNorm f |>.trans
    (mul_le_mul_of_nonneg_right
      (LinearMap.mkContinuous_norm_le _ (by positivity) _) (norm_nonneg f))

/-- Unscaling CLM `f ↦ (z ↦ f(z / R))` on `LineHolderProfile 1 σ`. -/
abbrev unscaleVelocityCLM {σ R : ℝ} (hσ₀ : 0 ≤ σ) (hσ₁ : σ ≤ 1)
    (hR : R ∈ Icc (1 / 2 : ℝ) 2) : LineHolderProfile 1 σ →L[ℝ] LineHolderProfile 1 σ :=
  unscaleHolderCLM 1 hσ₀ hσ₁ hR

@[simp]
theorem unscaleVelocityCLM_onReal {σ R : ℝ} (hσ₀ : 0 ≤ σ) (hσ₁ : σ ≤ 1)
    (hR : R ∈ Icc (1 / 2 : ℝ) 2) (f : LineHolderProfile 1 σ) (z : ℝ) :
    (unscaleVelocityCLM hσ₀ hσ₁ hR f).onReal z = f.onReal (z / R) :=
  unscaleHolderCLM_onReal 1 hσ₀ hσ₁ hR f z

theorem norm_unscaleVelocityCLM_apply_le {σ R : ℝ} (hσ₀ : 0 ≤ σ) (hσ₁ : σ ≤ 1)
    (hR : R ∈ Icc (1 / 2 : ℝ) 2) (f : LineHolderProfile 1 σ) :
    ‖unscaleVelocityCLM hσ₀ hσ₁ hR f‖ ≤ 8 * ‖f‖ := by
  have hN := norm_unscaleHolderCLM_apply_le 1 hσ₀ hσ₁ hR f
  norm_num at hN
  exact hN

private theorem restrictLineHolder_norm_le_of_bounds
    {a b σ B₀ B₁ : ℝ} (hab : a ≤ b) (hσ₀ : 0 ≤ σ) (hσ₁ : σ ≤ 1)
    (hB₀ : 0 ≤ B₀) (hB₁ : 0 ≤ B₁) (φ : LineHolderProfile 1 σ)
    (hVal : ∀ z ∈ Icc a b, |φ.onReal z| ≤ B₀)
    (hHol : ∀ z₁ ∈ Icc a b, ∀ z₂ ∈ Icc a b, |φ.onReal z₁ - φ.onReal z₂| ≤ B₁ * |z₁ - z₂| ^ σ) :
    ‖restrictLineHolder hab hσ₀ hσ₁ φ‖ ≤ B₀ + B₁ := by
  rw [norm_restrictLineHolder_apply_eq hab hσ₀ hσ₁ φ]
  unfold intervalHolderENorm
  have hSup1 : (⨆ x : Icc a b, ENNReal.ofReal |φ.onReal (x : ℝ)|) ≤ ENNReal.ofReal B₀ :=
    iSup_le fun x => ENNReal.ofReal_le_ofReal (hVal x.1 x.2)
  have hSup2 : (⨆ x : Icc a b, ⨆ y : Icc a b,
      if (x : ℝ) = (y : ℝ) then 0 else
        ENNReal.ofReal (|φ.onReal (x : ℝ) - φ.onReal (y : ℝ)| / |(x : ℝ) - (y : ℝ)| ^ σ)) ≤
      ENNReal.ofReal B₁ := by
    refine iSup_le fun x => iSup_le fun y => ?_
    split_ifs with hxy
    · simp
    · apply ENNReal.ofReal_le_ofReal
      have hPos : 0 < |(x : ℝ) - (y : ℝ)| ^ σ :=
        Real.rpow_pos_of_pos (abs_pos.mpr (sub_ne_zero.mpr hxy)) _
      exact (div_le_iff₀ hPos).mpr (hHol x.1 x.2 y.1 y.2)
  calc
    ((⨆ x : Icc a b, ENNReal.ofReal |φ.onReal (x : ℝ)|) +
        ⨆ x : Icc a b, ⨆ y : Icc a b,
          if (x : ℝ) = (y : ℝ) then 0 else
            ENNReal.ofReal (|φ.onReal (x : ℝ) - φ.onReal (y : ℝ)| / |(x : ℝ) - (y : ℝ)| ^ σ)).toReal
      ≤ (ENNReal.ofReal B₀ + ENNReal.ofReal B₁).toReal :=
          ENNReal.toReal_mono (by simp) (add_le_add hSup1 hSup2)
    _ = B₀ + B₁ := by rw [← ENNReal.ofReal_add hB₀ hB₁, ENNReal.toReal_ofReal (add_nonneg hB₀ hB₁)]

/-- Local `C^{0,σ}` restriction bound under velocity unscaling `z ↦ φ(z / R)`. -/
theorem norm_restrictLineHolder_unscale_le {a b σ R : ℝ} (hab : a ≤ b) (hσ₀ : 0 ≤ σ) (hσ₁ : σ ≤ 1)
    (hR : R ∈ Icc (1 / 2 : ℝ) 2) (φ : LineHolderProfile 1 σ) :
    ‖restrictLineHolder hab hσ₀ hσ₁ (unscaleVelocityCLM hσ₀ hσ₁ hR φ)‖ ≤
      3 * ‖restrictLineHolder (div_le_div_of_nonneg_right hab (by linarith only [hR.1])) hσ₀ hσ₁ φ‖ := by
  have hRpos : 0 < R := by linarith only [hR.1]
  have hab' : a / R ≤ b / R := div_le_div_of_nonneg_right hab hRpos.le
  let r₁ : LineHolderProfile 0 σ := restrictLineHolder hab' hσ₀ hσ₁ φ
  have hMemMap {z : ℝ} (hz : z ∈ Icc a b) : z / R ∈ Icc (a / R) (b / R) :=
    ⟨div_le_div_of_nonneg_right hz.1 hRpos.le, div_le_div_of_nonneg_right hz.2 hRpos.le⟩
  have hVal : ∀ z ∈ Icc a b, |(unscaleVelocityCLM hσ₀ hσ₁ hR φ).onReal z| ≤ ‖r₁‖ := by
    intro z hz
    rw [unscaleVelocityCLM_onReal, ← restrictLineHolder_apply_of_mem hab' hσ₀ hσ₁ φ (hMemMap hz)]
    exact r₁.abs_apply_le (z / R)
  have hHol : ∀ z₁ ∈ Icc a b, ∀ z₂ ∈ Icc a b,
      |(unscaleVelocityCLM hσ₀ hσ₁ hR φ).onReal z₁ - (unscaleVelocityCLM hσ₀ hσ₁ hR φ).onReal z₂| ≤
        (2 * ‖r₁‖) * |z₁ - z₂| ^ σ := by
    intro z₁ hz₁ z₂ hz₂
    rw [unscaleVelocityCLM_onReal, unscaleVelocityCLM_onReal,
      ← restrictLineHolder_apply_of_mem hab' hσ₀ hσ₁ φ (hMemMap hz₁),
      ← restrictLineHolder_apply_of_mem hab' hσ₀ hσ₁ φ (hMemMap hz₂)]
    have hJet := r₁.abs_topJet_sub_le (z₁ / R) (z₂ / R)
    simp only [iteratedDeriv_zero] at hJet
    have hRinvLe : R⁻¹ ≤ 2 := by simpa using inv_anti₀ (by norm_num : (0 : ℝ) < 1 / 2) hR.1
    have hDist : |z₁ / R - z₂ / R| ^ σ ≤ 2 * |z₁ - z₂| ^ σ := by
      rw [← sub_div, abs_div, abs_of_pos hRpos, div_eq_mul_inv, mul_comm,
        Real.mul_rpow (inv_nonneg.mpr hRpos.le) (abs_nonneg _)]
      have hPow : (R⁻¹) ^ σ ≤ 2 := by
        have h1 : (R⁻¹) ^ σ ≤ (2 : ℝ) ^ σ := Real.rpow_le_rpow (inv_nonneg.mpr hRpos.le) hRinvLe hσ₀
        have h2 : (2 : ℝ) ^ σ ≤ (2 : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) hσ₁
        simpa only [Real.rpow_one] using h1.trans h2
      exact mul_le_mul_of_nonneg_right hPow (Real.rpow_nonneg (abs_nonneg _) _)
    calc
      |r₁.onReal (z₁ / R) - r₁.onReal (z₂ / R)|
        ≤ ‖r₁‖ * |z₁ / R - z₂ / R| ^ σ := hJet
      _ ≤ ‖r₁‖ * (2 * |z₁ - z₂| ^ σ) := mul_le_mul_of_nonneg_left hDist (norm_nonneg r₁)
      _ = (2 * ‖r₁‖) * |z₁ - z₂| ^ σ := by ring
  have hRes := restrictLineHolder_norm_le_of_bounds hab hσ₀ hσ₁ (norm_nonneg r₁)
    (mul_nonneg (by norm_num) (norm_nonneg r₁)) (unscaleVelocityCLM hσ₀ hσ₁ hR φ) hVal hHol
  refine hRes.trans_eq ?_
  ring

/-! ## Section 2: Fixed-force PDE, `graphOperator`, and Fourier multiplier rescaling -/

private lemma normalized_properties_of_unitNorm {σ M : ℝ}
    {w₁ : LineSupportedHolderProfile 2 σ M} (hw₁ : ‖w₁‖ ≤ 1 / 100) :
    ContDiff ℝ 2 (fun ζ => 1 + w₁.onReal ζ) ∧
    (∀ ζ : ℝ, 9 / 10 ≤ 1 + w₁.onReal ζ ∧ 1 + w₁.onReal ζ ≤ 11 / 10) ∧
    (∀ ζ : ℝ, |deriv (fun ζ => 1 + w₁.onReal ζ) ζ| ≤ 1 / 40) ∧
    (∀ ζ : ℝ, |(1 + w₁.onReal ζ) * deriv (deriv (fun ζ => 1 + w₁.onReal ζ)) ζ| ≤ 1 / 40) ∧
    (∀ ζ ∉ Icc (-M) M, 1 + w₁.onReal ζ = 1) := by
  have hCD : ContDiff ℝ 2 (fun ζ => 1 + w₁.onReal ζ) := contDiff_const.add w₁.val.contDiff
  have hBand : ∀ ζ : ℝ, 9 / 10 ≤ 1 + w₁.onReal ζ ∧ 1 + w₁.onReal ζ ≤ 11 / 10 := fun ζ => by
    have hA : |w₁.onReal ζ| ≤ 1 / 100 := (w₁.val.abs_apply_le ζ).trans hw₁
    have := abs_le.mp hA
    exact ⟨by linarith only [this.1], by linarith only [this.2]⟩
  have hSlope : ∀ ζ : ℝ, |deriv (fun ζ => 1 + w₁.onReal ζ) ζ| ≤ 1 / 40 := fun ζ => by
    have hD : deriv (fun ζ => 1 + w₁.onReal ζ) ζ = deriv w₁.onReal ζ := by
      have hd : HasDerivAt (fun ζ => 1 + w₁.onReal ζ) (0 + deriv w₁.onReal ζ) ζ :=
        (hasDerivAt_const ζ (1 : ℝ)).add ((w₁.val.contDiff.differentiable (by norm_num) ζ).hasDerivAt)
      simpa only [zero_add] using hd.deriv
    rw [hD, ← iteratedDeriv_one]
    exact ((w₁.val.abs_iteratedDeriv_le (by norm_num) ζ).trans hw₁).trans (by norm_num)
  have hCurv : ∀ ζ : ℝ, |(1 + w₁.onReal ζ) * deriv (deriv (fun ζ => 1 + w₁.onReal ζ)) ζ| ≤ 1 / 40 := fun ζ => by
    have hD1 : deriv (fun ζ => 1 + w₁.onReal ζ) = deriv w₁.onReal := funext fun t => by
      have hd : HasDerivAt (fun ζ => 1 + w₁.onReal ζ) (0 + deriv w₁.onReal t) t :=
        (hasDerivAt_const t (1 : ℝ)).add ((w₁.val.contDiff.differentiable (by norm_num) t).hasDerivAt)
      simpa only [zero_add] using hd.deriv
    rw [show deriv (fun ζ => 1 + w₁.onReal ζ) = deriv w₁.onReal from hD1]
    rw [show deriv (deriv w₁.onReal) ζ = iteratedDeriv 2 w₁.onReal ζ by
      rw [iteratedDeriv_succ, iteratedDeriv_one]]
    have h2 : |iteratedDeriv 2 w₁.onReal ζ| ≤ 1 / 100 :=
      (w₁.val.abs_iteratedDeriv_le le_rfl ζ).trans hw₁
    have hB1 : |1 + w₁.onReal ζ| ≤ 11 / 10 :=
      abs_le.mpr ⟨by linarith only [(hBand ζ).1], (hBand ζ).2⟩
    rw [abs_mul]
    calc
      |1 + w₁.onReal ζ| * |iteratedDeriv 2 w₁.onReal ζ|
        ≤ (11 / 10) * (1 / 100) := mul_le_mul hB1 h2 (abs_nonneg _) (by norm_num)
      _ ≤ 1 / 40 := by norm_num
  have hFlat : ∀ ζ ∉ Icc (-M) M, 1 + w₁.onReal ζ = 1 := fun ζ hζ => by
    rw [w₁.zero_of_not_mem hζ, add_zero]
  exact ⟨hCD, hBand, hSlope, hCurv, hFlat⟩

/-- Rescaling an `R = 1` regular fixed-force solution at `(T / R, h₁)` back to `(R, T, fun z => R + w z)`. -/
theorem isRegularFixedForceSolution_rescale {σ M R T : ℝ} (hR : R ∈ Icc (1 / 2 : ℝ) 2)
    (w : LineSupportedHolderProfile 2 σ M)
    (hPos₁ : ∀ ζ : ℝ, 0 < 1 + R⁻¹ * w.onReal (R * ζ))
    {u₁ : Cartesian → Cartesian} {p₁ : Cartesian → ℝ}
    (hSol₁ : IsRegularFixedForceSolution 1 (T / R) (fun ζ => 1 + R⁻¹ * w.onReal (R * ζ)) u₁ p₁) :
    IsRegularFixedForceSolution R T (fun z => R + w.onReal z)
      (fun x => u₁ (R⁻¹ • x)) (fun x => R⁻¹ * p₁ (R⁻¹ • x)) := by
  have hRpos : 0 < R := by linarith only [hR.1]
  have hRinvPos : 0 < R⁻¹ := inv_pos.mpr hRpos
  rcases hSol₁ with ⟨A₁, hFix₁, hu₁Cont⟩
  have hh₁CD : ContDiff ℝ 2 (fun ζ => 1 + R⁻¹ * w.onReal (R * ζ)) :=
    contDiff_const.add (contDiff_const.mul (w.val.contDiff.comp (contDiff_const.mul contDiff_id)))
  have hFixSc := isFixedForceSolution_scale one_pos hRinvPos hh₁CD hPos₁ hFix₁
  have hContSc := continuousOn_dilation hRinvPos hu₁Cont
  have h1 : 1 / R⁻¹ = R := by field_simp [hRpos.ne']
  have h2 : (T / R) / R⁻¹ = T := by field_simp [hRpos.ne']
  have h3 : (fun z : ℝ => (1 + R⁻¹ * w.onReal (R * (R⁻¹ * z))) / R⁻¹) = fun z => R + w.onReal z := by
    funext z; field_simp [hRpos.ne']
  rw [h1, h2, h3] at hFixSc
  rw [h3] at hContSc
  exact ⟨fun x => R⁻¹ • A₁ (R⁻¹ • x), hFixSc, hContSc⟩

private theorem eqOn_closure_of_ae_eq_open_rescaling {E F : Type*}
    [TopologicalSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]
    [TopologicalSpace F] [T2Space F]
    {μ : Measure E} [μ.IsOpenPosMeasure] {U : Set E} (hU : IsOpen U)
    {f g : E → F} (hf : ContinuousOn f (closure U)) (hg : ContinuousOn g (closure U))
    (hae : f =ᵐ[μ.restrict U] g) : EqOn f g (closure U) := by
  have hOnU : EqOn f g U := by
    intro x hx
    by_contra hne
    have hCf : ContinuousAt f x := (hf.mono subset_closure).continuousAt (hU.mem_nhds hx)
    have hCg : ContinuousAt g x := (hg.mono subset_closure).continuousAt (hU.mem_nhds hx)
    have hNh : {y | f y ≠ g y} ∈ 𝓝 x :=
      (hCf.prodMk hCg).preimage_mem_nhds (isClosed_diagonal.isOpen_compl.mem_nhds hne)
    obtain ⟨V, hVSub, hVOpen, hxV⟩ := mem_nhds_iff.mp (Filter.inter_mem (hU.mem_nhds hx) hNh)
    have hNull : μ (V ∩ U) = 0 := by
      rw [← Measure.restrict_apply hVOpen.measurableSet]
      refine measure_mono_null (fun y hy => ?_) hae
      exact (hVSub hy).2
    have hEqV : V ∩ U = V := inter_eq_left.mpr fun y hy => (hVSub hy).1
    rw [hEqV] at hNull
    exact (hVOpen.measure_pos μ ⟨x, hxV⟩).ne' hNull
  intro x hx
  have hNe : NeBot (𝓝[U] x) := mem_closure_iff_nhdsWithin_neBot.mp hx
  have hLimF : Tendsto f (𝓝[U] x) (𝓝 (f x)) :=
    (hf x hx).mono_left (nhdsWithin_mono x subset_closure)
  have hLimG : Tendsto g (𝓝[U] x) (𝓝 (g x)) :=
    (hg x hx).mono_left (nhdsWithin_mono x subset_closure)
  exact tendsto_nhds_unique (hLimF.congr' (eventually_nhdsWithin_of_forall hOnU)) hLimG

/-- Any two regular fixed-force solutions on a flat-ended admissible unit profile have identical `reducedGraphVelocity`. -/
theorem reducedGraphVelocity_eq_of_isRegularFixedForceSolution
    {M T₁ : ℝ} (hM : 1 ≤ M) {h : ℝ → ℝ}
    (hh : ContDiff ℝ 2 h)
    (hBand : ∀ z : ℝ, 9 / 10 ≤ h z ∧ h z ≤ 11 / 10)
    (hSlope : ∀ z : ℝ, |deriv h z| ≤ 1 / 40)
    (hCurv : ∀ z : ℝ, |h z * deriv (deriv h) z| ≤ 1 / 40)
    (hFlat : ∀ z ∉ Icc (-M) M, h z = 1)
    {u_a u_b : Cartesian → Cartesian} {p_a p_b : Cartesian → ℝ}
    (hSol_a : IsRegularFixedForceSolution 1 T₁ h u_a p_a)
    (hSol_b : IsRegularFixedForceSolution 1 T₁ h u_b p_b) :
    reducedGraphVelocity h u_a = reducedGraphVelocity h u_b := by
  obtain ⟨_C₃, _hC₃, hL3⟩ := AppC.Lemma03.result
  obtain ⟨u₀, A₀, p₀, _hFix₀, hUniq, _⟩ := hL3 M T₁ h hM hh hBand hSlope hCurv hFlat
  rcases hSol_a with ⟨A_a, hFix_a, huCont_a⟩
  rcases hSol_b with ⟨A_b, hFix_b, huCont_b⟩
  have hua_ae := (hUniq u_a A_a p_a hFix_a.toIsCapillarySolution).1
  have hub_ae := (hUniq u_b A_b p_b hFix_b.toIsCapillarySolution).1
  have hOpen : IsOpen (graphTube h) := isOpen_graphTube hh.continuous
  have hEqCl : EqOn u_a u_b (closure (graphTube h)) :=
    eqOn_closure_of_ae_eq_open_rescaling hOpen huCont_a huCont_b (hua_ae.trans hub_ae.symm)
  funext z
  have hzPos : 0 < h z := by linarith only [(hBand z).1]
  have hMerCl (r : ℝ) (hr : r ∈ uIcc 0 (h z)) : meridianPoint r z ∈ closure (graphTube h) := by
    rw [uIcc_of_le hzPos.le] at hr
    rcases lt_or_eq_of_le hr.2 with hlt | rfl
    · refine subset_closure ?_
      change ‖(WithLp.toLp 2 ![r, 0] : Transverse)‖ < h z
      have hN : ‖(WithLp.toLp 2 ![r, 0] : Transverse)‖ = r := by
        rw [EuclideanSpace.norm_eq]
        simpa [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs] using Real.sqrt_sq hr.1
      rw [hN]; exact hlt
    · let seq : ℕ → Cartesian := fun n => meridianPoint ((1 - 1 / ((n : ℝ) + 2)) * h z) z
      have hMem : ∀ n, seq n ∈ graphTube h := fun n => by
        have hn : (2 : ℝ) ≤ (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
        have hC0 : 0 ≤ 1 - 1 / ((n : ℝ) + 2) := by
          have := one_div_le_one_div_of_le (by norm_num) hn; linarith
        have hC1 : 1 - 1 / ((n : ℝ) + 2) < 1 := by
          have : 0 < 1 / ((n : ℝ) + 2) := by positivity
          linarith
        change ‖(WithLp.toLp 2 ![(1 - 1 / ((n : ℝ) + 2)) * h z, 0] : Transverse)‖ < h z
        have hN : ‖(WithLp.toLp 2 ![(1 - 1 / ((n : ℝ) + 2)) * h z, 0] : Transverse)‖ =
            (1 - 1 / ((n : ℝ) + 2)) * h z := by
          rw [EuclideanSpace.norm_eq]
          simpa [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs] using
            Real.sqrt_sq (mul_nonneg hC0 hzPos.le)
        rw [hN]
        exact mul_lt_of_lt_one_left hzPos hC1
      have hLim : Tendsto seq atTop (𝓝 (meridianPoint (h z) z)) := by
        have hDiv : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 0) := by
          rw [show (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 2)) =
              (fun m : ℕ => (1 : ℝ) / ((m : ℝ) + 1)) ∘ (fun n => n + 1) by
            ext n; simp [Nat.cast_add]; ring]
          exact tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)
        have h1Sub : Tendsto (fun n : ℕ => (1 : ℝ) - 1 / ((n : ℝ) + 2)) atTop (𝓝 1) := by
          simpa only [sub_zero] using tendsto_const_nhds.sub hDiv
        have hRad : Tendsto (fun n : ℕ => (1 - 1 / ((n : ℝ) + 2)) * h z) atTop (𝓝 (h z)) := by
          simpa only [one_mul] using h1Sub.mul_const (h z)
        have hC : Continuous (fun r : ℝ => meridianPoint r z) := by
          apply (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp
          refine continuous_pi fun i => ?_; fin_cases i
          · exact continuous_id
          · exact continuous_const
          · exact continuous_const
        exact (hC.tendsto _).comp hRad
      exact mem_closure_iff_seq_limit.mpr ⟨seq, hMem, hLim⟩
  have hMeanEq : Prop01RadialTrace.radialMean (h z) (fun r => (u_a (meridianPoint r z)).ofLp 2) =
      Prop01RadialTrace.radialMean (h z) (fun r => (u_b (meridianPoint r z)).ofLp 2) := by
    unfold Prop01RadialTrace.radialMean
    congr 1
    apply intervalIntegral.integral_congr
    intro r hr
    dsimp only
    rw [hEqCl (hMerCl r hr)]
  unfold reducedGraphVelocity sectionAxialMean
  rw [hEqCl (hMerCl (h z) right_mem_uIcc), hMeanEq]

/-- Exact `graphOperator` rescaling when `w₁(ζ) = R⁻¹ * w(R * ζ)` has norm `≤ 1 / 100`. -/
theorem graphOperator_rescale {σ M R T : ℝ} (hσ₀ : 0 < σ) (hσ₁ : σ < 1)
    (hM : 1 ≤ M) (hR : R ∈ Icc (1 / 2 : ℝ) 2)
    (w : LineSupportedHolderProfile 2 σ M)
    (hNorm₁ : ‖scalePerturbationCLM hσ₀.le hσ₁.le hR w‖ ≤ 1 / 100)
    (hEx₁ : ∃ u₁ p₁,
      IsRegularFixedForceSolution 1 (T / R)
        (fun ζ => 1 + (scalePerturbationCLM hσ₀.le hσ₁.le hR w).onReal ζ) u₁ p₁) :
    graphOperator R T (fun z => R + w.onReal z) =
      fun z => graphOperator 1 (T / R)
        (fun ζ => 1 + (scalePerturbationCLM hσ₀.le hσ₁.le hR w).onReal ζ) (z / R) := by
  have hRpos : 0 < R := by linarith only [hR.1]
  let w₁ : LineSupportedHolderProfile 2 σ (2 * M) := scalePerturbationCLM hσ₀.le hσ₁.le hR w
  let h₁ : ℝ → ℝ := fun ζ => 1 + w₁.onReal ζ
  let h : ℝ → ℝ := fun z => R + w.onReal z
  obtain ⟨hh₁CD, hBand₁, hSlope₁, hCurv₁, hFlat₁⟩ := normalized_properties_of_unitNorm hNorm₁
  have hPos₁ : ∀ ζ : ℝ, 0 < h₁ ζ := fun ζ => by linarith only [(hBand₁ ζ).1]
  have hPos : ∀ z : ℝ, 0 < h z := fun z => by
    have hEqH : h z = R * h₁ (z / R) := by
      dsimp only [h, h₁, w₁, scalePerturbationCLM_onReal]
      field_simp [hRpos.ne']
    rw [hEqH]
    exact mul_pos hRpos (hPos₁ (z / R))
  have hhCD : ContDiff ℝ 2 h := contDiff_const.add w.val.contDiff
  have hExR : ∃ u p, IsRegularFixedForceSolution R T h u p := by
    rcases hEx₁ with ⟨u₁, p₁, hSol₁⟩
    exact ⟨_, _, isRegularFixedForceSolution_rescale hR w hPos₁ hSol₁⟩
  have hVelR_eq : fixedForceVelocity R T h = hExR.choose := by
    dsimp only [fixedForceVelocity]; split_ifs; rfl
  obtain ⟨pR, hSolR⟩ := hExR.choose_spec
  rw [← hVelR_eq] at hSolR
  have hEx₁' : ∃ u p, IsRegularFixedForceSolution 1 (T / R) h₁ u p := hEx₁
  have hVel1_eq : fixedForceVelocity 1 (T / R) h₁ = hEx₁'.choose := by
    dsimp only [fixedForceVelocity]; split_ifs; rfl
  obtain ⟨p₁', hSol₁'⟩ := hEx₁'.choose_spec
  rw [← hVel1_eq] at hSol₁'
  have hSol_scaled : IsRegularFixedForceSolution 1 (T / R) h₁
      (fun y => fixedForceVelocity R T h (R • y)) (fun y => R * pR (R • y)) := by
    rcases hSolR with ⟨AR, hFixR, huRCont⟩
    have hFixSc := isFixedForceSolution_scale hRpos hRpos hhCD hPos hFixR
    have hContSc := continuousOn_dilation hRpos huRCont
    have hEqDiv : (fun ζ => h (R * ζ) / R) = h₁ := by
      funext ζ; dsimp only [h, h₁, w₁, scalePerturbationCLM_onReal]; field_simp [hRpos.ne']
    rw [div_self hRpos.ne', hEqDiv] at hFixSc
    rw [hEqDiv] at hContSc
    exact ⟨fun y => R • AR (R • y), hFixSc, hContSc⟩
  have hRedEq := reducedGraphVelocity_eq_of_isRegularFixedForceSolution (by linarith only [hM])
    hh₁CD hBand₁ hSlope₁ hCurv₁ hFlat₁ hSol_scaled hSol₁'
  funext z
  have hScale := reducedGraphVelocity_scale hRpos (hhCD.differentiable (by norm_num)) hPos
    (fixedForceVelocity R T h) (z / R)
  have hEqDiv : (fun t => h (R * t) / R) = h₁ := by
    funext t; dsimp only [h, h₁, w₁, scalePerturbationCLM_onReal]; field_simp [hRpos.ne']
  rw [hEqDiv, mul_div_cancel₀ _ hRpos.ne'] at hScale
  dsimp only [graphOperator]
  rw [← hScale]
  exact congrFun hRedEq (z / R)

private lemma lineMultiplier_const_mul {m : ℝ → ℂ} (hm : m.HasTemperateGrowth) (c : ℂ)
    (u : TemperedDistribution ℝ ℂ) :
    lineMultiplier (fun ξ => c * m ξ) u = c • lineMultiplier m u := by
  have hcm : (fun ξ => c * m ξ).HasTemperateGrowth :=
    (Function.HasTemperateGrowth.const c).mul hm
  ext φ
  simp only [lineMultiplier, TemperedDistribution.fourierInv_apply,
    TemperedDistribution.smulLeftCLM_apply_apply, TemperedDistribution.fourier_apply]
  have hS : SchwartzMap.smulLeftCLM ℂ (fun ξ => c * m ξ) (FourierTransformInv.fourierInv φ) =
      c • SchwartzMap.smulLeftCLM ℂ m (FourierTransformInv.fourierInv φ) := by
    ext x
    simp [SchwartzMap.smulLeftCLM_apply_apply hcm, SchwartzMap.smulLeftCLM_apply_apply hm, mul_assoc]
  rw [hS, FourierTransform.fourier_smul, map_smul]
  rfl

private lemma lineMultiplier_smul_right (m : ℝ → ℂ) (c : ℂ) (u : TemperedDistribution ℝ ℂ) :
    lineMultiplier m (c • u) = c • lineMultiplier m u := by
  ext φ
  simp only [lineMultiplier, TemperedDistribution.fourierInv_apply,
    TemperedDistribution.smulLeftCLM_apply_apply, TemperedDistribution.fourier_apply]
  rfl

private lemma dilateDistribution_smul (a : ℝ) (ha : 0 < a) (c : ℂ) (U : TemperedDistribution ℝ ℂ) :
    dilateDistribution a ha (c • U) = c • dilateDistribution a ha U := by
  ext φ
  simp only [dilateDistribution_apply]
  change (a : ℂ)⁻¹ * (c * U (dilateTest a⁻¹ (inv_pos.mpr ha) φ)) =
    c * ((a : ℂ)⁻¹ * U (dilateTest a⁻¹ (inv_pos.mpr ha) φ))
  ring

private lemma realProfileLInf_smul {f : ℝ → ℝ} {B : ℝ} (hf : Continuous f) (hB : ∀ x, |f x| ≤ B)
    (c : ℝ) (hc : ∀ x, |c * f x| ≤ |c| * B) :
    Lp.toTemperedDistribution (realProfileLInf (continuous_const.mul hf) hc) =
      (c : ℂ) • Lp.toTemperedDistribution (realProfileLInf hf hB) := by
  have hEq : realProfileLInf (continuous_const.mul hf) hc =
      (c : ℂ) • realProfileLInf hf hB := by
    apply Lp.ext
    filter_upwards [realProfileLInf_ae (continuous_const.mul hf) hc,
      realProfileLInf_ae hf hB,
      Lp.coeFn_smul (c : ℂ) (realProfileLInf hf hB)] with x hx1 hx2 hx3
    rw [hx1, hx3]
    simp [hx2, smul_eq_mul]
  rw [hEq]
  exact (Lp.toTemperedDistributionCLM ℂ (E := ℝ) volume ⊤).map_smul (c : ℂ) _

private lemma realProfileLInf_congr {f g : ℝ → ℝ} {Bf Bg : ℝ}
    (hf : Continuous f) (hBf : ∀ x, |f x| ≤ Bf)
    (hg : Continuous g) (hBg : ∀ x, |g x| ≤ Bg)
    (hEq : ∀ x, f x = g x) :
    realProfileLInf hf hBf = realProfileLInf hg hBg := by
  apply Lp.ext
  filter_upwards [realProfileLInf_ae hf hBf, realProfileLInf_ae hg hBg] with x hx1 hx2
  rw [hx1, hx2, hEq x]

private lemma cylinderAngularSymbol_rescale {R T : ℝ} (hR : R ∈ Icc (1 / 2 : ℝ) 2) (ξ : ℝ) :
    cylinderAngularSymbol R (backgroundStrain R T) ξ =
      (R⁻¹ : ℂ) * cylinderAngularSymbol 1 (backgroundStrain 1 (T / R)) (R * ξ) := by
  have hR0 : R ≠ 0 := by linarith only [hR.1]
  dsimp only [cylinderAngularSymbol,
    DropFormation.Manuscript.AppC.Lemma04OffZeroKernel.cylinderWeighted,
    cylinderMultiplier, backgroundStrain]
  simp only [pow_zero, one_mul]
  have hArg : (R : ℂ) * ((2 * Real.pi * ξ : ℝ) : ℂ) =
      ((1 : ℝ) : ℂ) * ((2 * Real.pi * (R * ξ) : ℝ) : ℂ) := by
    push_cast; ring
  have hStrain : (((T - R) / (3 * R ^ 2) : ℝ) : ℂ) =
      (R : ℂ)⁻¹ * (((T / R - 1) / (3 * 1 ^ 2) : ℝ) : ℂ) := by
    push_cast; field_simp [hR0]
  rw [hArg, hStrain]
  simp only [Complex.ofReal_one, inv_one]
  ring

/-- Rescaling of the linearized Fourier multiplier equation from `R = 1` to `R ∈ [1/2, 2]`. -/
theorem lineMultiplier_cylinderAngularSymbol_rescale
    {R T : ℝ} (hR : R ∈ Icc (1 / 2 : ℝ) 2)
    {F₁ G : ℝ → ℝ} {BF BG : ℝ}
    (hF₁ : Continuous F₁) (hBF : ∀ ζ : ℝ, |F₁ ζ| ≤ BF)
    (hG : Continuous G) (hBG : ∀ z : ℝ, |G z| ≤ BG)
    (hUnit :
      let G₁ := fun ζ => R⁻¹ * G (R * ζ)
      have hG₁C : Continuous G₁ := continuous_const.mul (hG.comp (continuous_const.mul continuous_id))
      have hG₁B : ∀ ζ : ℝ, |G₁ ζ| ≤ |R⁻¹| * BG := fun ζ => by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hBG (R * ζ)) (abs_nonneg _)
      Lp.toTemperedDistribution (realProfileLInf hF₁ hBF) =
        lineMultiplier (cylinderAngularSymbol 1 (backgroundStrain 1 (T / R)))
          (Lp.toTemperedDistribution (realProfileLInf hG₁C hG₁B))) :
    let F := fun z => F₁ (z / R)
    have hFC : Continuous F := hF₁.comp (continuous_id.div_const R)
    have hFB : ∀ z : ℝ, |F z| ≤ BF := fun z => hBF (z / R)
    Lp.toTemperedDistribution (realProfileLInf hFC hFB) =
      lineMultiplier (cylinderAngularSymbol R (backgroundStrain R T))
        (Lp.toTemperedDistribution (realProfileLInf hG hBG)) := by
  intro F hFC hFB
  have hRpos : 0 < R := by linarith only [hR.1]
  have hRinvPos : 0 < R⁻¹ := inv_pos.mpr hRpos
  let G₀ := fun ζ => G (R * ζ)
  have hG₀C : Continuous G₀ := hG.comp (continuous_const.mul continuous_id)
  have hG₀B : ∀ ζ : ℝ, |G₀ ζ| ≤ BG := fun ζ => hBG (R * ζ)
  let G₁ := fun ζ => R⁻¹ * G (R * ζ)
  have hG₁C : Continuous G₁ := continuous_const.mul hG₀C
  have hG₁B : ∀ ζ : ℝ, |G₁ ζ| ≤ |R⁻¹| * BG := fun ζ => by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hBG (R * ζ)) (abs_nonneg _)
  have hDil := congrArg (dilateDistribution R⁻¹ hRinvPos) hUnit
  have hLHS :
      dilateDistribution R⁻¹ hRinvPos (Lp.toTemperedDistribution (realProfileLInf hF₁ hBF)) =
        Lp.toTemperedDistribution (realProfileLInf hFC hFB) := by
    rw [dilateDistribution_realProfile R⁻¹ hRinvPos hF₁ hBF]
    congr 1
    apply Lp.ext
    filter_upwards [realProfileLInf_ae (hF₁.comp (continuous_const.mul continuous_id))
        (fun z => hBF (R⁻¹ * z)), realProfileLInf_ae hFC hFB] with z hz1 hz2
    rw [hz1, hz2]
    dsimp only [F, Function.comp_def, Pi.mul_apply, id_eq]
    rw [div_eq_inv_mul]
  have hK_bd : 0 ≤ |backgroundStrain 1 (T / R)| := abs_nonneg _
  have hm1 : (cylinderAngularSymbol 1 (backgroundStrain 1 (T / R))).HasTemperateGrowth :=
    cylinderAngularSymbol_temperate hK_bd ⟨by norm_num, by norm_num⟩ (le_refl _)
  have hmR_comp : (fun ξ : ℝ => cylinderAngularSymbol 1 (backgroundStrain 1 (T / R)) (R * ξ)).HasTemperateGrowth :=
    hm1.comp ((ContinuousLinearMap.mul ℝ ℝ R).hasTemperateGrowth)
  have hDilG :
      dilateDistribution R⁻¹ hRinvPos (Lp.toTemperedDistribution (realProfileLInf hG₁C hG₁B)) =
        (R⁻¹ : ℂ) • Lp.toTemperedDistribution (realProfileLInf hG hBG) := by
    rw [realProfileLInf_smul hG₀C hG₀B R⁻¹ hG₁B, dilateDistribution_smul R⁻¹ hRinvPos,
      dilateDistribution_realProfile R⁻¹ hRinvPos hG₀C hG₀B]
    have hCast : ((R⁻¹ : ℝ) : ℂ) = (R : ℂ)⁻¹ := Complex.ofReal_inv R
    rw [hCast]
    congr 2
    apply Lp.ext
    filter_upwards [realProfileLInf_ae (hG₀C.comp (continuous_const.mul continuous_id))
        (fun z => hG₀B (R⁻¹ * z)), realProfileLInf_ae hG hBG] with z hz1 hz2
    rw [hz1, hz2]
    dsimp only [G₀, Function.comp_def, Pi.mul_apply, id_eq]
    rw [← mul_assoc, mul_inv_cancel₀ hRpos.ne', one_mul]
  have hRHS :
      dilateDistribution R⁻¹ hRinvPos
          (lineMultiplier (cylinderAngularSymbol 1 (backgroundStrain 1 (T / R)))
            (Lp.toTemperedDistribution (realProfileLInf hG₁C hG₁B))) =
        lineMultiplier (cylinderAngularSymbol R (backgroundStrain R T))
          (Lp.toTemperedDistribution (realProfileLInf hG hBG)) := by
    rw [dilateDistribution_lineMultiplier R⁻¹ hRinvPos hm1]
    have hDivEq : (fun ξ : ℝ => cylinderAngularSymbol 1 (backgroundStrain 1 (T / R)) (ξ / R⁻¹)) =
        fun ξ : ℝ => cylinderAngularSymbol 1 (backgroundStrain 1 (T / R)) (R * ξ) := by
      funext ξ; rw [div_inv_eq_mul, mul_comm]
    rw [hDivEq, hDilG, lineMultiplier_smul_right, ← lineMultiplier_const_mul hmR_comp (R⁻¹ : ℂ)]
    have hSymEq : (fun ξ : ℝ => (R⁻¹ : ℂ) * cylinderAngularSymbol 1 (backgroundStrain 1 (T / R)) (R * ξ)) =
        cylinderAngularSymbol R (backgroundStrain R T) := by
      funext ξ; exact (cylinderAngularSymbol_rescale hR ξ).symm
    rw [hSymEq]
  exact hLHS.symm.trans (hDil.trans hRHS)

/-! ## Section 3: Analyticity and `iteratedFDeriv` chain rules -/

/-- Local `iteratedFDeriv` right-composition rule with a continuous linear map for analytic functions. -/
theorem iteratedFDeriv_comp_clm_of_analyticAt
    {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    [CompleteSpace G] (S : E →L[ℝ] F) (f : F → G) (m : ℕ) :
    ∀ (x : E), AnalyticAt ℝ f (S x) →
      iteratedFDeriv ℝ m (f ∘ S) x = (iteratedFDeriv ℝ m f (S x)).compContinuousLinearMap (fun _ => S) := by
  induction m with
  | zero =>
    intro x _
    ext v
    simp [iteratedFDeriv_zero_apply]
  | succ m ih =>
    intro x hf
    have hEq : iteratedFDeriv ℝ m (f ∘ S) =ᶠ[𝓝 x]
        fun y => (iteratedFDeriv ℝ m f (S y)).compContinuousLinearMap (fun _ => S) := by
      have hNh : ∀ᶠ y in 𝓝 x, AnalyticAt ℝ f (S y) :=
        S.continuous.continuousAt.eventually hf.eventually_analyticAt
      filter_upwards [hNh] with y hy
      exact ih y hy
    let compCLM : ContinuousMultilinearMap ℝ (fun _ : Fin m => F) G →L[ℝ]
        ContinuousMultilinearMap ℝ (fun _ : Fin m => E) G :=
      ContinuousMultilinearMap.compContinuousLinearMapL (fun _ => S)
    have hDF : HasFDerivAt (fun y : F => iteratedFDeriv ℝ m f y)
        (fderiv ℝ (iteratedFDeriv ℝ m f) (S x)) (S x) :=
      (((hf.contDiffAt (n := ⊤)).iteratedFDeriv_right (i := m) (m := 1)
        le_top).differentiableAt one_ne_zero).hasFDerivAt
    have hComp : HasFDerivAt
        (fun y => compCLM (iteratedFDeriv ℝ m f (S y)))
        (compCLM.comp ((fderiv ℝ (iteratedFDeriv ℝ m f) (S x)).comp S)) x :=
      compCLM.hasFDerivAt.comp x (hDF.comp x S.hasFDerivAt)
    have hFDeriv : fderiv ℝ (iteratedFDeriv ℝ m (f ∘ S)) x =
        compCLM.comp ((fderiv ℝ (iteratedFDeriv ℝ m f) (S x)).comp S) := by
      rw [hEq.fderiv_eq]
      exact hComp.fderiv
    ext v
    rw [iteratedFDeriv_succ_apply_left, hFDeriv]
    simp [compCLM, iteratedFDeriv_succ_apply_left, ContinuousMultilinearMap.compContinuousLinearMapL_apply]
    rfl

/-- Exact formula `(iteratedFDeriv ℝ m (U ∘ V₁ ∘ S) w) f = U ((iteratedFDeriv ℝ m V₁ (S w)) (fun i => S (f i)))`
when `V₁` is analytic at `S w`. -/
theorem iteratedFDeriv_unscale_comp_scale
    {E F G H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    [CompleteSpace G] [CompleteSpace H]
    (U : G →L[ℝ] H) (S : E →L[ℝ] F) (V₁ : F → G)
    (w : E) (hAn : AnalyticAt ℝ V₁ (S w)) (m : ℕ) (f : Fin m → E) :
    (iteratedFDeriv ℝ m (fun x => U (V₁ (S x))) w) f =
      U ((iteratedFDeriv ℝ m V₁ (S w)) (fun i => S (f i))) := by
  have hCD : ContDiffAt ℝ ⊤ (V₁ ∘ S) w := (hAn.comp (S.analyticAt w)).contDiffAt
  have hL := U.iteratedFDeriv_comp_left hCD le_top (i := m)
  have hR := iteratedFDeriv_comp_clm_of_analyticAt S V₁ m w hAn
  change (iteratedFDeriv ℝ m (⇑U ∘ (V₁ ∘ ⇑S)) w) f = _
  rw [hL, hR]
  rfl

/-- Exact first derivative `fderiv ℝ (fun w => U (V₁ (S w))) w f = U ((fderiv ℝ V₁ (S w)) (S f))`
when `V₁` is analytic at `S w`. -/
theorem fderiv_unscale_comp_scale
    {E F G H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    (U : G →L[ℝ] H) (S : E →L[ℝ] F) (V₁ : F → G)
    (w : E) (hAn : AnalyticAt ℝ V₁ (S w)) (f : E) :
    ((fderiv ℝ (fun x => U (V₁ (S x))) w) f) = U ((fderiv ℝ V₁ (S w)) (S f)) := by
  have hFD : HasFDerivAt (fun x => U (V₁ (S x)))
      (U.comp ((fderiv ℝ V₁ (S w)).comp S)) w :=
    (U.hasFDerivAt.comp (S w) hAn.differentiableAt.hasFDerivAt).comp w S.hasFDerivAt
  rw [hFD.fderiv]
  rfl

/-! ## Section 4: Reduction of `Prop01Statement.statement` to `R = 1` -/

/-- Unit-radius (`R = 1`) specialization of `Prop01Statement.statement` at fixed `(K, σ, k)`. -/
def UnitProp01At (K σ : ℝ) (k : ℕ) (hσ₀ : 0 < σ) (hσ₁ : σ < 1) : Prop :=
  ∃ c₀ > 0,
    ∃ Cstar > 0,
      ∃ pstar : ℝ,
        0 ≤ pstar ∧
          ∃ cstar > 0,
            ∀ (M : ℝ),
              1 ≤ M →
                ∀ (T : ℝ),
                  |T| ≤ K →
                    let rM := perturbationRadius c₀ M
                    let Pstar := Cstar * (1 + M) ^ pstar
                    ∃ V : LineSupportedHolderProfile 2 σ M → LineHolderProfile 1 σ,
                      (∀ w : LineSupportedHolderProfile 2 σ M,
                        ‖w‖ ≤ rM / 4 →
                          (∃ u p, IsRegularFixedForceSolution 1 T (fun z => 1 + w.onReal z) u p) ∧
                          (V w).onReal = graphOperator 1 T (fun z => 1 + w.onReal z)) ∧
                      AnalyticOnNhd ℝ V (Metric.closedBall 0 (rM / 4)) ∧
                      (∀ w : LineSupportedHolderProfile 2 σ M,
                        ‖w‖ ≤ rM / 4 →
                          ∀ m : ℕ, 1 ≤ m → m ≤ k + 2 →
                            ∀ f : Fin m → LineSupportedHolderProfile 2 σ M,
                              ‖(iteratedFDeriv ℝ m V w) f‖ ≤ Pstar * ∏ i, ‖f i‖) ∧
                      (∀ g : LineSupportedHolderProfile 2 σ M,
                        Lp.toTemperedDistribution
                            (realProfileLInf ((fderiv ℝ V 0 g).contDiff.continuous)
                              (fderiv ℝ V 0 g).abs_apply_le) =
                          lineMultiplier (cylinderAngularSymbol 1 (backgroundStrain 1 T))
                            (Lp.toTemperedDistribution
                              (realProfileLInf g.val.contDiff.continuous g.val.abs_apply_le))) ∧
                      (∀ w : LineSupportedHolderProfile 2 σ M,
                        ‖w‖ ≤ rM / 4 →
                          ∀ w₃ : LineHolderProfile 3 σ,
                            w₃.onReal = w.onReal →
                              ∀ (f : LineSupportedHolderProfile 2 σ M) (f₁ : LineHolderProfile 1 σ),
                                f₁.onReal = f.onReal →
                                  ∃ dVf₀ Af : LineHolderProfile 0 σ,
                                    dVf₀.onReal = ((fderiv ℝ V w) f).onReal ∧
                                    Lp.toTemperedDistribution
                                        (realProfileLInf Af.contDiff.continuous Af.abs_apply_le) =
                                      lineMultiplier (cylinderAngularSymbol 1 (backgroundStrain 1 T))
                                        (Lp.toTemperedDistribution
                                          (realProfileLInf f.val.contDiff.continuous f.val.abs_apply_le)) ∧
                                    ‖dVf₀ - Af‖ ≤ Pstar * ‖w₃‖ * ‖f₁‖) ∧
                      (∀ w : LineSupportedHolderProfile 2 σ M,
                        ‖w‖ ≤ rM / 4 →
                          ∀ (a d : ℝ) (hd : 0 ≤ d) (m : ℕ),
                            1 ≤ m → m ≤ k + 2 →
                              ∀ f : Fin m → LineSupportedHolderProfile 2 σ M,
                                (∃ i, ∀ z ∈ Icc (a - d) (a + d), (f i).onReal z = 0) →
                                  ‖restrictLineHolder (show a - d / 2 ≤ a + d / 2 by linarith only [hd])
                                      hσ₀.le hσ₁.le ((iteratedFDeriv ℝ m V w) f)‖ ≤
                                    Pstar * Real.exp (-cstar * d) * ∏ i, ‖f i‖)

/-- Universal unit-radius (`R = 1`) form of `Prop01Statement.statement`. -/
def UnitProp01Statement : Prop :=
  ∀ (K σ : ℝ) (k : ℕ), 0 ≤ K → ∀ (hσ₀ : 0 < σ) (hσ₁ : σ < 1), 1 ≤ k →
    UnitProp01At K σ k hσ₀ hσ₁

/-- Pointwise reduction from `UnitProp01At (2 * K) σ k` to the `R ∈ [1/2, 2]` statement at `(K, σ, k)`. -/
theorem prop01At_of_unitAt {K σ : ℝ} {k : ℕ} (hK : 0 ≤ K) (hσ₀ : 0 < σ) (hσ₁ : σ < 1)
    (hk : 1 ≤ k) (hUnit : UnitProp01At (2 * K) σ k hσ₀ hσ₁) :
    ∃ c₀ > 0,
      ∃ Cstar > 0,
        ∃ pstar : ℝ,
          0 ≤ pstar ∧
            ∃ cstar > 0,
              ∀ (M : ℝ),
                1 ≤ M →
                  ∀ R ∈ Icc (1 / 2 : ℝ) 2,
                    ∀ (T : ℝ),
                      |T| ≤ K →
                        have rM := perturbationRadius c₀ M;
                        have Pstar := Cstar * (1 + M) ^ pstar;
                        ∃ V : LineSupportedHolderProfile 2 σ M → LineHolderProfile 1 σ,
                          (∀ (w : LineSupportedHolderProfile 2 σ M),
                              ‖w‖ ≤ rM / 4 →
                                (∃ u p,
                                    IsRegularFixedForceSolution R T (fun z => R + w.onReal z) u p) ∧
                                  (V w).onReal = graphOperator R T fun z => R + w.onReal z) ∧
                            AnalyticOnNhd ℝ V (Metric.closedBall 0 (rM / 4)) ∧
                              (∀ (w : LineSupportedHolderProfile 2 σ M),
                                  ‖w‖ ≤ rM / 4 →
                                    ∀ (m : ℕ),
                                      1 ≤ m →
                                        m ≤ k + 2 →
                                          ∀ (f : Fin m → LineSupportedHolderProfile 2 σ M),
                                            ‖(iteratedFDeriv ℝ m V w) f‖ ≤ Pstar * ∏ i, ‖f i‖) ∧
                                (∀ (g : LineSupportedHolderProfile 2 σ M),
                                    Lp.toTemperedDistribution
                                        (realProfileLInf ((fderiv ℝ V 0) g).contDiff.continuous
                                          ((fderiv ℝ V 0) g).abs_apply_le) =
                                      lineMultiplier
                                        (cylinderAngularSymbol R (backgroundStrain R T))
                                        (Lp.toTemperedDistribution
                                          (realProfileLInf g.val.contDiff.continuous g.val.abs_apply_le))) ∧
                                  (∀ (w : LineSupportedHolderProfile 2 σ M),
                                      ‖w‖ ≤ rM / 4 →
                                        ∀ (w₃ : LineHolderProfile 3 σ),
                                          w₃.onReal = w.onReal →
                                            ∀ (f : LineSupportedHolderProfile 2 σ M) (f₁ : LineHolderProfile 1 σ),
                                              f₁.onReal = f.onReal →
                                                ∃ dVf₀ Af : LineHolderProfile 0 σ,
                                                  dVf₀.onReal = ((fderiv ℝ V w) f).onReal ∧
                                                    Lp.toTemperedDistribution
                                                          (realProfileLInf Af.contDiff.continuous Af.abs_apply_le) =
                                                        lineMultiplier
                                                          (cylinderAngularSymbol R (backgroundStrain R T))
                                                          (Lp.toTemperedDistribution
                                                            (realProfileLInf f.val.contDiff.continuous f.val.abs_apply_le)) ∧
                                                      ‖dVf₀ - Af‖ ≤ Pstar * ‖w₃‖ * ‖f₁‖) ∧
                                    ∀ (w : LineSupportedHolderProfile 2 σ M),
                                      ‖w‖ ≤ rM / 4 →
                                        ∀ (a d : ℝ) (hd : 0 ≤ d) (m : ℕ),
                                          1 ≤ m →
                                            m ≤ k + 2 →
                                              ∀ (f : Fin m → LineSupportedHolderProfile 2 σ M),
                                                (∃ i, ∀ z ∈ Icc (a - d) (a + d), (f i).onReal z = 0) →
                                                  ‖(restrictLineHolder
                                                          (show a - d / 2 ≤ a + d / 2 by linarith only [hd])
                                                          hσ₀.le hσ₁.le)
                                                        ((iteratedFDeriv ℝ m V w) f)‖ ≤
                                                    Pstar * Real.exp (-cstar * d) * ∏ i, ‖f i‖ := by
  rcases hUnit with ⟨c₁, hc₁, Cstar₁, hCstar₁, pstar₁, hpstar₁, cstar₁, hcstar₁, H₁⟩
  let c₀ : ℝ := min (c₁ / 160) (1 / 1000)
  have hc₀ : 0 < c₀ := lt_min (by linarith only [hc₁]) (by norm_num)
  let Cstar : ℝ := 8 * (96 : ℝ) ^ (k + 2) * Cstar₁ * (2 : ℝ) ^ pstar₁
  have hCstar : 0 < Cstar := by positivity
  let cstar : ℝ := cstar₁ / 2
  have hcstar : 0 < cstar := half_pos hcstar₁
  refine ⟨c₀, hc₀, Cstar, hCstar, pstar₁, hpstar₁, cstar, hcstar, ?_⟩
  intro M hM R hR T hT
  have hRpos : 0 < R := by linarith only [hR.1]
  have hRinv : R⁻¹ ≤ 2 := by simpa using inv_anti₀ (by norm_num : (0 : ℝ) < 1 / 2) hR.1
  have hM₁ : 1 ≤ 2 * M := by linarith only [hM]
  have hT₁ : |T / R| ≤ 2 * K := by
    rw [abs_div, abs_of_pos hRpos, div_eq_mul_inv]
    calc
      |T| * R⁻¹ ≤ K * 2 := mul_le_mul hT hRinv (inv_nonneg.mpr hRpos.le) hK
      _ = 2 * K := by ring
  obtain ⟨V₁, h1₁, h2₁, h3₁, h4₁, h5₁, h6₁⟩ := H₁ (2 * M) hM₁ (T / R) hT₁
  let S : LineSupportedHolderProfile 2 σ M →L[ℝ] LineSupportedHolderProfile 2 σ (2 * M) :=
    scalePerturbationCLM hσ₀.le hσ₁.le hR
  let U : LineHolderProfile 1 σ →L[ℝ] LineHolderProfile 1 σ :=
    unscaleVelocityCLM hσ₀.le hσ₁.le hR
  let V : LineSupportedHolderProfile 2 σ M → LineHolderProfile 1 σ := fun w => U (V₁ (S w))
  have h1M : 1 ≤ 1 + M := by linarith only [hM]
  have hPow2M : (1 + 2 * M) ^ pstar₁ ≤ (2 : ℝ) ^ pstar₁ * (1 + M) ^ pstar₁ := by
    have hLe : 1 + 2 * M ≤ 2 * (1 + M) := by linarith only [hM]
    calc
      (1 + 2 * M) ^ pstar₁ ≤ (2 * (1 + M)) ^ pstar₁ :=
          Real.rpow_le_rpow (by linarith only [hM]) hLe hpstar₁
      _ = (2 : ℝ) ^ pstar₁ * (1 + M) ^ pstar₁ := Real.mul_rpow (by norm_num) (by linarith only [hM])
  have hwScale_rad {w : LineSupportedHolderProfile 2 σ M} (hw : ‖w‖ ≤ perturbationRadius c₀ M / 4) :
      ‖S w‖ ≤ perturbationRadius c₁ (2 * M) / 4 ∧ ‖S w‖ ≤ 1 / 100 := by
    have hSW : ‖S w‖ ≤ 40 * ‖w‖ := norm_scalePerturbationCLM_apply_le hσ₀.le hσ₁.le hR w
    have hM_rad : 1 + 2 * M ≤ 2 * (1 + M) := by linarith only [hM]
    have hRpow_rad : (2 : ℝ) ^ (-(3 / 2 : ℝ)) * (1 + M) ^ (-(3 / 2 : ℝ)) ≤ (1 + 2 * M) ^ (-(3 / 2 : ℝ)) := by
      rw [← Real.mul_rpow (by norm_num) (by linarith only [hM])]
      exact Real.rpow_le_rpow_of_nonpos (by linarith only [hM]) hM_rad (by norm_num)
    have hTwoPow : (1 / 4 : ℝ) ≤ (2 : ℝ) ^ (-(3 / 2 : ℝ)) := by
      have h1 : (2 : ℝ) ^ (-(2 : ℝ)) ≤ (2 : ℝ) ^ (-(3 / 2 : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num : -(2 : ℝ) ≤ -(3 / 2 : ℝ))
      have h2 : (2 : ℝ) ^ (-(2 : ℝ)) = 1 / 4 := by
        rw [Real.rpow_neg (by norm_num), show (2 : ℝ) = ((2 : ℕ) : ℝ) from rfl, Real.rpow_natCast]
        norm_num
      linarith only [h1, h2]
    have hPow1M_nn : 0 ≤ (1 + M) ^ (-(3 / 2 : ℝ)) := Real.rpow_nonneg (by linarith only [hM]) _
    have hPow1M_le : (1 + M) ^ (-(3 / 2 : ℝ)) ≤ 1 := by
      simpa only [Real.rpow_zero] using Real.rpow_le_rpow_of_exponent_le h1M (by norm_num : -(3 / 2 : ℝ) ≤ 0)
    have hRad1 : ‖S w‖ ≤ perturbationRadius c₁ (2 * M) / 4 := by
      have hc0_1 : c₀ ≤ c₁ / 160 := min_le_left _ _
      calc
        ‖S w‖ ≤ 40 * ‖w‖ := hSW
        _ ≤ 40 * (perturbationRadius c₀ M / 4) := mul_le_mul_of_nonneg_left hw (by norm_num)
        _ = 10 * c₀ * (1 + M) ^ (-(3 / 2 : ℝ)) := by dsimp only [perturbationRadius]; ring
        _ ≤ 10 * (c₁ / 160) * (1 + M) ^ (-(3 / 2 : ℝ)) := by gcongr
        _ = (1 / 4 : ℝ) * (c₁ / 4) * (1 + M) ^ (-(3 / 2 : ℝ)) := by ring
        _ ≤ (2 : ℝ) ^ (-(3 / 2 : ℝ)) * (c₁ / 4) * (1 + M) ^ (-(3 / 2 : ℝ)) := by gcongr
        _ = (c₁ / 4) * ((2 : ℝ) ^ (-(3 / 2 : ℝ)) * (1 + M) ^ (-(3 / 2 : ℝ))) := by ring
        _ ≤ (c₁ / 4) * (1 + 2 * M) ^ (-(3 / 2 : ℝ)) := mul_le_mul_of_nonneg_left hRpow_rad (by linarith only [hc₁])
        _ = perturbationRadius c₁ (2 * M) / 4 := by dsimp only [perturbationRadius]; ring
    have hRad100 : ‖S w‖ ≤ 1 / 100 := by
      have hc0_2 : c₀ ≤ 1 / 1000 := min_le_right _ _
      calc
        ‖S w‖ ≤ 40 * ‖w‖ := hSW
        _ ≤ 40 * (perturbationRadius c₀ M / 4) := mul_le_mul_of_nonneg_left hw (by norm_num)
        _ = 10 * c₀ * (1 + M) ^ (-(3 / 2 : ℝ)) := by dsimp only [perturbationRadius]; ring
        _ ≤ 10 * (1 / 1000) * 1 := mul_le_mul (by linarith only [hc0_2]) hPow1M_le hPow1M_nn (by norm_num)
        _ = 1 / 100 := by norm_num
    exact ⟨hRad1, hRad100⟩
  refine ⟨V, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- (1) Fixed-force realization and `graphOperator`
    intro w hw
    rcases hwScale_rad hw with ⟨hw1, hw100⟩
    obtain ⟨hEx₁, hV1Eq⟩ := h1₁ (S w) hw1
    have hPos₁ : ∀ ζ : ℝ, 0 < 1 + R⁻¹ * w.onReal (R * ζ) :=
      fun ζ => by
        have := (normalized_properties_of_unitNorm hw100).2.1 ζ
        change 9 / 10 ≤ 1 + R⁻¹ * w.onReal (R * ζ) ∧ _ at this
        linarith only [this.1]
    constructor
    · rcases hEx₁ with ⟨u₁, p₁, hSol₁⟩
      exact ⟨_, _, isRegularFixedForceSolution_rescale hR w hPos₁ hSol₁⟩
    · have hOpSc := graphOperator_rescale hσ₀ hσ₁ hM hR w hw100 hEx₁
      rw [hOpSc]
      funext z
      dsimp only [V]
      rw [unscaleVelocityCLM_onReal]
      exact congrFun hV1Eq (z / R)
  · -- (2) Analyticity on `closedBall 0 (rM / 4)`
    have hMaps : MapsTo S (Metric.closedBall 0 (perturbationRadius c₀ M / 4))
        (Metric.closedBall 0 (perturbationRadius c₁ (2 * M) / 4)) := fun w hw =>
      mem_closedBall_zero_iff.mpr (hwScale_rad (mem_closedBall_zero_iff.mp hw)).1
    exact (U.analyticOnNhd univ).comp
      (h2₁.comp (S.analyticOnNhd _) hMaps) fun _ _ => mem_univ _
  · -- (3) Multilinear derivative operator bounds
    intro w hw m hm1 hmk f
    have hw1 := (hwScale_rad hw).1
    have hAn : AnalyticAt ℝ V₁ (S w) := h2₁ (S w) (mem_closedBall_zero_iff.mpr hw1)
    have hDerEq : (iteratedFDeriv ℝ m V w) f =
        U ((iteratedFDeriv ℝ m V₁ (S w)) (fun i => S (f i))) :=
      iteratedFDeriv_unscale_comp_scale U S V₁ w hAn m f
    rw [hDerEq]
    have hU := norm_unscaleVelocityCLM_apply_le hσ₀.le hσ₁.le hR
      ((iteratedFDeriv ℝ m V₁ (S w)) (fun i => S (f i)))
    have hB := h3₁ (S w) hw1 m hm1 hmk (fun i => S (f i))
    have hProd : ∏ i : Fin m, ‖S (f i)‖ ≤ (40 : ℝ) ^ m * ∏ i : Fin m, ‖f i‖ := by
      calc
        ∏ i : Fin m, ‖S (f i)‖
          ≤ ∏ i : Fin m, (40 * ‖f i‖) :=
              Finset.prod_le_prod (fun _ _ => norm_nonneg _)
                fun i _ => norm_scalePerturbationCLM_apply_le hσ₀.le hσ₁.le hR (f i)
        _ = (40 : ℝ) ^ m * ∏ i : Fin m, ‖f i‖ := by
              rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin]
    have h40Le : (40 : ℝ) ^ m ≤ (96 : ℝ) ^ (k + 2) :=
      (pow_le_pow_left₀ (by norm_num) (by norm_num : (40 : ℝ) ≤ 96) m).trans
        (pow_le_pow_right₀ (by norm_num) hmk)
    have hP1_nn : 0 ≤ Cstar₁ * (1 + 2 * M) ^ pstar₁ :=
      mul_nonneg hCstar₁.le (Real.rpow_nonneg (by linarith only [hM]) _)
    have hProd_nn : 0 ≤ ∏ i : Fin m, ‖f i‖ := Finset.prod_nonneg fun _ _ => norm_nonneg _
    calc
      ‖U ((iteratedFDeriv ℝ m V₁ (S w)) (fun i => S (f i)))‖
        ≤ 8 * ‖(iteratedFDeriv ℝ m V₁ (S w)) (fun i => S (f i))‖ := hU
      _ ≤ 8 * ((Cstar₁ * (1 + 2 * M) ^ pstar₁) * ∏ i : Fin m, ‖S (f i)‖) :=
            mul_le_mul_of_nonneg_left hB (by norm_num)
      _ ≤ 8 * ((Cstar₁ * (1 + 2 * M) ^ pstar₁) * ((40 : ℝ) ^ m * ∏ i : Fin m, ‖f i‖)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hProd hP1_nn) (by norm_num)
      _ = (8 * (40 : ℝ) ^ m) * (Cstar₁ * (1 + 2 * M) ^ pstar₁) * ∏ i : Fin m, ‖f i‖ := by ring
      _ ≤ (8 * (96 : ℝ) ^ (k + 2)) * (Cstar₁ * ((2 : ℝ) ^ pstar₁ * (1 + M) ^ pstar₁)) *
            ∏ i : Fin m, ‖f i‖ := by
            gcongr
      _ = (Cstar * (1 + M) ^ pstar₁) * ∏ i : Fin m, ‖f i‖ := by dsimp only [Cstar]; ring
  · -- (4) Linearization at `w = 0` matches `lineMultiplier (cylinderAngularSymbol R e)`
    intro g
    have h0Mem : (0 : LineSupportedHolderProfile 2 σ (2 * M)) ∈
        Metric.closedBall 0 (perturbationRadius c₁ (2 * M) / 4) := by
      rw [mem_closedBall_zero_iff, norm_zero]
      have hPos : 0 < perturbationRadius c₁ (2 * M) :=
        mul_pos hc₁ (Real.rpow_pos_of_pos (by linarith only [hM]) _)
      linarith only [hPos]
    have hAn0 : AnalyticAt ℝ V₁ (S 0) := by
      rw [map_zero]; exact h2₁ 0 h0Mem
    have hDf0 : (fderiv ℝ V 0) g = U ((fderiv ℝ V₁ 0) (S g)) := by
      have hEq := fderiv_unscale_comp_scale U S V₁ 0 hAn0 g
      rw [map_zero] at hEq
      exact hEq
    have hUnit4 := h4₁ (S g)
    have hResc := lineMultiplier_cylinderAngularSymbol_rescale hR
      ((fderiv ℝ V₁ 0) (S g)).contDiff.continuous ((fderiv ℝ V₁ 0) (S g)).abs_apply_le
      g.val.contDiff.continuous g.val.abs_apply_le
      (by
        refine hUnit4.trans (congrArg (lineMultiplier _) (congrArg Lp.toTemperedDistribution ?_))
        exact realProfileLInf_congr _ _ _ _ fun _ => rfl)
    refine (congrArg Lp.toTemperedDistribution ?_).trans hResc
    exact realProfileLInf_congr _ _ _ _ fun z => by
      rw [hDf0, unscaleVelocityCLM_onReal]
  · -- (5) Fréchet derivative approximation with `‖w₃‖ * ‖f₁‖` error bound
    intro w hw w₃ hw₃ f f₁ hf₁
    have hw1 := (hwScale_rad hw).1
    have hAn : AnalyticAt ℝ V₁ (S w) := h2₁ (S w) (mem_closedBall_zero_iff.mpr hw1)
    let w₃_s : LineHolderProfile 3 σ := scaleLineHolderCLM 3 hσ₀.le hσ₁.le hR w₃
    let f₁_s : LineHolderProfile 1 σ := scaleLineHolderCLM 1 hσ₀.le hσ₁.le hR f₁
    have hw3_eq : w₃_s.onReal = (S w).onReal := by
      funext ζ; dsimp only [w₃_s]; rw [scaleLineHolderCLM_onReal, scalePerturbationCLM_onReal, hw₃]
    have hf1_eq : f₁_s.onReal = (S f).onReal := by
      funext ζ; dsimp only [f₁_s]; rw [scaleLineHolderCLM_onReal, scalePerturbationCLM_onReal, hf₁]
    obtain ⟨dVf₀₁, Af₁, hDV₁_eq, hAf₁_eq, hApprox₁⟩ := h5₁ (S w) hw1 w₃_s hw3_eq (S f) f₁_s hf1_eq
    let U0 : LineHolderProfile 0 σ →L[ℝ] LineHolderProfile 0 σ :=
      unscaleHolderCLM 0 hσ₀.le hσ₁.le hR
    refine ⟨U0 dVf₀₁, U0 Af₁, ?_, ?_, ?_⟩
    · funext z
      rw [unscaleHolderCLM_onReal, hDV₁_eq, fderiv_unscale_comp_scale U S V₁ w hAn f,
        unscaleVelocityCLM_onReal]
    · have hResc := lineMultiplier_cylinderAngularSymbol_rescale hR
        Af₁.contDiff.continuous Af₁.abs_apply_le
        f.val.contDiff.continuous f.val.abs_apply_le
        (by
          refine hAf₁_eq.trans (congrArg (lineMultiplier _) (congrArg Lp.toTemperedDistribution ?_))
          exact realProfileLInf_congr _ _ _ _ fun _ => rfl)
      refine (congrArg Lp.toTemperedDistribution ?_).trans hResc
      exact realProfileLInf_congr _ _ _ _ fun z => by
        rw [unscaleHolderCLM_onReal]
    · have hw₃_bd : ‖w₃_s‖ ≤ 96 * ‖w₃‖ := by
        have hN := norm_scaleLineHolderCLM_apply_le 3 hσ₀.le hσ₁.le hR w₃
        have hC : (((3 : ℕ) : ℝ) + 1) * (2 : ℝ) ^ (3 + 1) + (2 : ℝ) ^ (3 + 2) = 96 := by norm_num
        rw [hC] at hN
        exact hN
      have hf₁_bd : ‖f₁_s‖ ≤ 16 * ‖f₁‖ := by
        have hN := norm_scaleLineHolderCLM_apply_le 1 hσ₀.le hσ₁.le hR f₁
        have hC : (((1 : ℕ) : ℝ) + 1) * (2 : ℝ) ^ (1 + 1) + (2 : ℝ) ^ (1 + 2) = 16 := by norm_num
        rw [hC] at hN
        exact hN
      have hCoef_le : 8 * (96 * 16 : ℝ) ≤ 8 * (96 : ℝ) ^ (k + 2) := by
        have h3 : 3 ≤ k + 2 := by omega
        have h16 : (96 : ℝ) * 16 ≤ (96 : ℝ) ^ 3 := by norm_num
        have h96 : (96 : ℝ) ^ 3 ≤ (96 : ℝ) ^ (k + 2) := pow_le_pow_right₀ (by norm_num) h3
        linarith only [h16, h96]
      have hP2_nn : 0 ≤ Cstar₁ * ((2 : ℝ) ^ pstar₁ * (1 + M) ^ pstar₁) := by
        positivity
      have hR2 : 0 ≤ Cstar₁ * (2 : ℝ) ^ pstar₁ * (1 + M) ^ pstar₁ * ‖w₃‖ * ‖f₁‖ := by
        positivity
      have hU0 : ‖U0 (dVf₀₁ - Af₁)‖ ≤ 3 * ‖dVf₀₁ - Af₁‖ := by
        have hN := norm_unscaleHolderCLM_apply_le 0 hσ₀.le hσ₁.le hR (dVf₀₁ - Af₁)
        norm_num at hN
        exact hN
      calc
        ‖U0 dVf₀₁ - U0 Af₁‖ = ‖U0 (dVf₀₁ - Af₁)‖ := by rw [← map_sub]
        _ ≤ 3 * ‖dVf₀₁ - Af₁‖ := hU0
        _ ≤ 8 * ‖dVf₀₁ - Af₁‖ := by linarith only [norm_nonneg (dVf₀₁ - Af₁)]
        _ ≤ 8 * ((Cstar₁ * (1 + 2 * M) ^ pstar₁) * ‖w₃_s‖ * ‖f₁_s‖) :=
              mul_le_mul_of_nonneg_left hApprox₁ (by norm_num)
        _ ≤ 8 * ((Cstar₁ * ((2 : ℝ) ^ pstar₁ * (1 + M) ^ pstar₁)) * (96 * ‖w₃‖) * (16 * ‖f₁‖)) := by
              gcongr
        _ = (8 * (96 * 16 : ℝ)) * (Cstar₁ * (2 : ℝ) ^ pstar₁ * (1 + M) ^ pstar₁ * ‖w₃‖ * ‖f₁‖) := by ring
        _ ≤ (8 * (96 : ℝ) ^ (k + 2)) * (Cstar₁ * (2 : ℝ) ^ pstar₁ * (1 + M) ^ pstar₁ * ‖w₃‖ * ‖f₁‖) :=
              mul_le_mul_of_nonneg_right hCoef_le hR2
        _ = (Cstar * (1 + M) ^ pstar₁) * ‖w₃‖ * ‖f₁‖ := by dsimp only [Cstar]; ring
  · -- (6) Exponential remote decay bound on `Icc (a - d / 2) (a + d / 2)`
    intro w hw a d hd m hm1 hmk f ⟨i₀, hi₀⟩
    have hw1 := (hwScale_rad hw).1
    have hAn : AnalyticAt ℝ V₁ (S w) := h2₁ (S w) (mem_closedBall_zero_iff.mpr hw1)
    have hDerEq : (iteratedFDeriv ℝ m V w) f =
        U ((iteratedFDeriv ℝ m V₁ (S w)) (fun i => S (f i))) :=
      iteratedFDeriv_unscale_comp_scale U S V₁ w hAn m f
    rw [hDerEq]
    have hd' : 0 ≤ d / R := div_nonneg hd hRpos.le
    have hZero₁ : ∃ i, ∀ ζ ∈ Icc (a / R - d / R) (a / R + d / R), (S (f i)).onReal ζ = 0 := by
      refine ⟨i₀, fun ζ hζ => ?_⟩
      have hMemZ : R * ζ ∈ Icc (a - d) (a + d) := by
        rw [mem_Icc] at hζ ⊢
        constructor
        · have := (mul_le_mul_iff_right₀ hRpos).mpr hζ.1
          simpa only [mul_sub, mul_div_cancel₀ _ hRpos.ne'] using this
        · have := (mul_le_mul_iff_right₀ hRpos).mpr hζ.2
          simpa only [mul_add, mul_div_cancel₀ _ hRpos.ne'] using this
      dsimp only [S]
      rw [scalePerturbationCLM_onReal, hi₀ (R * ζ) hMemZ, mul_zero]
    have hB6 := h6₁ (S w) hw1 (a / R) (d / R) hd' m hm1 hmk (fun i => S (f i)) hZero₁
    have hUnsc := norm_restrictLineHolder_unscale_le
      (show a - d / 2 ≤ a + d / 2 by linarith only [hd]) hσ₀.le hσ₁.le hR
      ((iteratedFDeriv ℝ m V₁ (S w)) (fun i => S (f i)))
    have hDivEq : (a - d / 2) / R = a / R - d / R / 2 ∧ (a + d / 2) / R = a / R + d / R / 2 :=
      ⟨by ring, by ring⟩
    have hProd : ∏ i : Fin m, ‖S (f i)‖ ≤ (40 : ℝ) ^ m * ∏ i : Fin m, ‖f i‖ := by
      calc
        ∏ i : Fin m, ‖S (f i)‖
          ≤ ∏ i : Fin m, (40 * ‖f i‖) :=
              Finset.prod_le_prod (fun _ _ => norm_nonneg _)
                fun i _ => norm_scalePerturbationCLM_apply_le hσ₀.le hσ₁.le hR (f i)
        _ = (40 : ℝ) ^ m * ∏ i : Fin m, ‖f i‖ := by
              rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin]
    have hExpLe : Real.exp (-cstar₁ * (d / R)) ≤ Real.exp (-cstar * d) := by
      apply Real.exp_le_exp.mpr
      have hInv2 : 1 / 2 ≤ R⁻¹ := by simpa using inv_anti₀ hRpos hR.2
      have hMul : (1 / 2 : ℝ) * d ≤ d / R := by
        rw [div_eq_mul_inv d R, mul_comm d R⁻¹]
        exact mul_le_mul_of_nonneg_right hInv2 hd
      have : cstar * d ≤ cstar₁ * (d / R) := by
        dsimp only [cstar]
        nlinarith only [hcstar₁, hMul]
      linarith only [this]
    have h40Le : (40 : ℝ) ^ m ≤ (96 : ℝ) ^ (k + 2) :=
      (pow_le_pow_left₀ (by norm_num) (by norm_num : (40 : ℝ) ≤ 96) m).trans
        (pow_le_pow_right₀ (by norm_num) hmk)
    have h3Le8 : (3 : ℝ) * (40 : ℝ) ^ m ≤ 8 * (96 : ℝ) ^ (k + 2) := by
      calc
        (3 : ℝ) * (40 : ℝ) ^ m ≤ 8 * (40 : ℝ) ^ m := by linarith only [pow_pos (by norm_num : (0 : ℝ) < 40) m]
        _ ≤ 8 * (96 : ℝ) ^ (k + 2) := by gcongr
    have hProd_nn : 0 ≤ ∏ i : Fin m, ‖f i‖ := Finset.prod_nonneg fun _ _ => norm_nonneg _
    have hP1_nn : 0 ≤ Cstar₁ * (1 + 2 * M) ^ pstar₁ :=
      mul_nonneg hCstar₁.le (Real.rpow_nonneg (by linarith only [hM]) _)
    have hB6' : ‖restrictLineHolder
        (div_le_div_of_nonneg_right (show a - d / 2 ≤ a + d / 2 by linarith only [hd]) hRpos.le)
        hσ₀.le hσ₁.le ((iteratedFDeriv ℝ m V₁ (S w)) (fun i => S (f i)))‖ ≤
        (Cstar₁ * (1 + 2 * M) ^ pstar₁) * Real.exp (-cstar₁ * (d / R)) * ∏ i : Fin m, ‖S (f i)‖ := by
      convert hB6 using 2; simp only [hDivEq.1, hDivEq.2]
    calc
      ‖(restrictLineHolder (show a - d / 2 ≤ a + d / 2 by linarith only [hd]) hσ₀.le hσ₁.le)
          (U ((iteratedFDeriv ℝ m V₁ (S w)) (fun i => S (f i))))‖
        ≤ 3 * ‖restrictLineHolder
            (div_le_div_of_nonneg_right (show a - d / 2 ≤ a + d / 2 by linarith only [hd]) hRpos.le)
            hσ₀.le hσ₁.le ((iteratedFDeriv ℝ m V₁ (S w)) (fun i => S (f i)))‖ := hUnsc
      _ ≤ 3 * ((Cstar₁ * (1 + 2 * M) ^ pstar₁) * Real.exp (-cstar₁ * (d / R)) *
            ∏ i : Fin m, ‖S (f i)‖) := mul_le_mul_of_nonneg_left hB6' (by norm_num)
      _ ≤ 3 * ((Cstar₁ * (1 + 2 * M) ^ pstar₁) * Real.exp (-cstar * d) *
            ((40 : ℝ) ^ m * ∏ i : Fin m, ‖f i‖)) := by
            have hE_nn : 0 ≤ Real.exp (-cstar₁ * (d / R)) := (Real.exp_pos _).le
            gcongr
      _ = (3 * (40 : ℝ) ^ m) * (Cstar₁ * (1 + 2 * M) ^ pstar₁) * Real.exp (-cstar * d) *
            ∏ i : Fin m, ‖f i‖ := by ring
      _ ≤ (8 * (96 : ℝ) ^ (k + 2)) * (Cstar₁ * ((2 : ℝ) ^ pstar₁ * (1 + M) ^ pstar₁)) *
            Real.exp (-cstar * d) * ∏ i : Fin m, ‖f i‖ := by
            have hExp_nn : 0 ≤ Real.exp (-cstar * d) := (Real.exp_pos _).le
            gcongr
      _ = (Cstar * (1 + M) ^ pstar₁) * Real.exp (-cstar * d) * ∏ i : Fin m, ‖f i‖ := by
            dsimp only [Cstar]; ring

/-- Reduction of the full `Prop01Statement.statement` for general `R ∈ [1/2, 2]` to the `R = 1` statement `UnitProp01Statement`. -/
theorem prop01Statement_of_unit (hUnit : UnitProp01Statement) :
    Prop01Statement.statement := by
  intro K σ k hK hσ₀ hσ₁ hk
  exact prop01At_of_unitAt hK hσ₀ hσ₁ hk (hUnit (2 * K) σ k (by linarith only [hK]) hσ₀ hσ₁ hk)

end

end DropFormation.Manuscript.AppC.Prop01Rescaling
