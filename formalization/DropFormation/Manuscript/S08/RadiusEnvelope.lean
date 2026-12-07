import DropFormation.Manuscript.AppF.Prop01ProfileBounds
import Mathlib.Analysis.Normed.Group.AddCircle
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Radius lower bound near the singular volume label

The signed chart controls the neck. Outside it, the positive height
threshold and the half-period distance bound supply the lower estimate.
-/

namespace DropFormation.Manuscript.S08.RadiusEnvelope

open Filter

theorem eventually_radiusLower_of_signedChart {ι : Type*} {l : Filter ι}
    {δ S b A K M χ sStar : ℝ} {H shape : ι → ℝ → ℝ} {m ell centre : ι → ℝ}
    (hδ : 2 < δ) (hS : 0 < S) (hb : 0 < b) (hA : 0 ≤ A) (hK : 0 < K)
    (hM : 0 < M) (hχ : 0 < χ)
    (hScale : ∀ᶠ t in l, 0 < m t ∧ m t ≤ M ∧ 0 < ell t ∧ ell t ≤ K * m t ^ δ ∧
      |centre t - sStar| ≤ ell t)
    (hChart : ∀ᶠ t in l, ∀ s, H t s < b → ∃ y,
      (s : AddCircle S) = ((centre t + ell t * shape t y : ℝ) : AddCircle S) ∧
      |shape t y| ≤ A * |y| ∧ H t s = m t * Similarity.profile δ hδ y) :
    ∃ c > 0, ∀ᶠ t in l, ∀ s : ℝ,
      c * ((m t / χ) ^ δ + dist (s : AddCircle S) (sStar : AddCircle S)) ^ (1 / δ : ℝ) ≤
        H t s := by
  obtain ⟨p, _, hp, _, hProfile⟩ := AppF.profile_rpow_comparable δ hδ
  have hδ₀ : 0 < δ := zero_lt_two.trans hδ
  let D₁ := ((χ⁻¹) ^ δ + K * (1 + A)) / p
  let D₂ := ((M / χ) ^ δ + S / 2) / b ^ δ
  let D := max D₁ D₂
  have hD₁ : 0 < D₁ := by
    dsimp only [D₁]
    positivity
  have hD : 0 < D := hD₁.trans_le (le_max_left _ _)
  refine ⟨D⁻¹ ^ (1 / δ : ℝ), Real.rpow_pos_of_pos (inv_pos.mpr hD) _, ?_⟩
  filter_upwards [hScale, hChart] with t hs hchart s
  rcases hs with ⟨hm, hmMax, hell, hellMax, hShift⟩
  let d := dist (s : AddCircle S) (sStar : AddCircle S)
  have hBase : 0 ≤ (m t / χ) ^ δ + d := add_nonneg (Real.rpow_nonneg (div_nonneg hm.le hχ.le) _) dist_nonneg
  have hPower : 0 < H t s ∧ (m t / χ) ^ δ + d ≤ D * H t s ^ δ := by
    by_cases hNeck : H t s < b
    · obtain ⟨y, hCircle, hShape, hH⟩ := hchart s hNeck
      have hf : 0 < Similarity.profile δ hδ y := zero_lt_one.trans_le (Similarity.one_le_profile δ hδ y)
      have hPos : 0 < H t s := by rw [hH]; exact mul_pos hm hf
      have hDist₁ : d ≤ |centre t + ell t * shape t y - sStar| := by
        dsimp only [d]
        rw [hCircle, dist_eq_norm, ← AddCircle.coe_sub, ← Real.norm_eq_abs]
        exact QuotientAddGroup.norm_mk_le_norm
      have hDist₂ : |centre t + ell t * shape t y - sStar| ≤ ell t * (1 + A * |y|) := by
        rw [show centre t + ell t * shape t y - sStar = (centre t - sStar) + ell t * shape t y by ring]
        have hAdd := abs_add_le (centre t - sStar) (ell t * shape t y)
        rw [abs_mul, abs_of_pos hell] at hAdd
        calc
          _ ≤ _ := hAdd
          _ ≤ ell t + ell t * (A * |y|) := add_le_add hShift (mul_le_mul_of_nonneg_left hShape hell.le)
          _ = _ := by ring
      have hWeight : 1 + A * |y| ≤ (1 + A) * (1 + |y|) := by
        nlinarith only [hA, abs_nonneg y]
      have hUpper : d ≤ K * m t ^ δ * ((1 + A) * (1 + |y|)) :=
        (hDist₁.trans hDist₂).trans <| mul_le_mul hellMax hWeight (by positivity) (by positivity)
      have hFirst : (m t / χ) ^ δ ≤ m t ^ δ * (χ⁻¹) ^ δ * (1 + |y|) := by
        rw [div_eq_mul_inv, Real.mul_rpow hm.le (inv_nonneg.mpr hχ.le)]
        exact le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right (abs_nonneg y))
      have hHPow : m t ^ δ * (p * (1 + |y|)) ≤ H t s ^ δ := by
        rw [hH, Real.mul_rpow hm.le hf.le]
        exact mul_le_mul_of_nonneg_left (hProfile y).1 (Real.rpow_nonneg hm.le _)
      have hD₁Mul : ((χ⁻¹) ^ δ + K * (1 + A)) = D₁ * p :=
        (div_mul_cancel₀ _ hp.ne').symm
      refine ⟨hPos, ?_⟩
      calc
        _ ≤ m t ^ δ * (χ⁻¹) ^ δ * (1 + |y|) + K * m t ^ δ * ((1 + A) * (1 + |y|)) :=
          add_le_add hFirst hUpper
        _ = ((χ⁻¹) ^ δ + K * (1 + A)) * (m t ^ δ * (1 + |y|)) := by ring
        _ = D₁ * (m t ^ δ * (p * (1 + |y|))) := by rw [hD₁Mul]; ring
        _ ≤ D₁ * H t s ^ δ := mul_le_mul_of_nonneg_left hHPow hD₁.le
        _ ≤ D * H t s ^ δ := mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hPos.le _)
    · have hbH := le_of_not_gt hNeck
      have hPos : 0 < H t s := hb.trans_le hbH
      have hDist : d ≤ S / 2 := by
        dsimp only [d]
        rw [dist_eq_norm]
        simpa only [abs_of_pos hS] using AddCircle.norm_le_half_period S hS.ne'
      have hFirst := Real.rpow_le_rpow (div_nonneg hm.le hχ.le) (div_le_div_of_nonneg_right hmMax hχ.le) hδ₀.le
      have hD₂₀ : 0 ≤ D₂ := by dsimp only [D₂]; positivity
      refine ⟨hPos, ?_⟩
      calc
        _ ≤ (M / χ) ^ δ + S / 2 := add_le_add hFirst hDist
        _ = D₂ * b ^ δ := (div_mul_cancel₀ _ (Real.rpow_pos_of_pos hb δ).ne').symm
        _ ≤ D₂ * H t s ^ δ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hb.le hbH hδ₀.le) hD₂₀
        _ ≤ D * H t s ^ δ := mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hPos.le _)
  have hSmall : D⁻¹ * ((m t / χ) ^ δ + d) ≤ H t s ^ δ := by
    have h := mul_le_mul_of_nonneg_left hPower.2 (inv_nonneg.mpr hD.le)
    simpa only [← mul_assoc, inv_mul_cancel₀ hD.ne', one_mul] using h
  have h := Real.rpow_le_rpow (mul_nonneg (inv_nonneg.mpr hD.le) hBase) hSmall (by positivity : 0 ≤ 1 / δ)
  simpa only [one_div, Real.mul_rpow (inv_nonneg.mpr hD.le) hBase,
    Real.rpow_rpow_inv hPower.1.le hδ₀.ne'] using h

end DropFormation.Manuscript.S08.RadiusEnvelope
