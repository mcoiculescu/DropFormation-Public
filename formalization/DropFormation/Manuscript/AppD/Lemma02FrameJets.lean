import DropFormation.Manuscript.AppD.Lemma02FreezeAssemble
import DropFormation.Manuscript.AppF.FrameJet

/-!
# Higher derivatives on the frozen frame in Lemma D.2

The radius-frame identity from F.3 applies with the regularity of the chosen
derivative order. The graded hypothesis supplies the capped weight through
order seven after passage to the radius frame.
-/

namespace DropFormation.Manuscript.AppD.Lemma02FrameJets

open Set
open AppF.Lemma03 AppF.FrameJet
open Lemma02FreezeAssemble

/-- On the frame band the higher ordinary derivatives inherit the graded homogeneous bound. -/
theorem frameDerivative_le_of_gradedSize {h : ℝ → ℝ} {Z ρ κ W x : ℝ} {j : ℕ}
    (hh : ContDiff ℝ j h) (hρ : 0 < ρ) (hj : 1 ≤ j) (hκ : 0 < κ)
    (hHeight : (1 / 2 : ℝ) ≤ radiusFrame h Z ρ x)
    (hGrade : |jet h j (Z + ρ * x)| ^ (1 / min (j : ℝ) κ) ≤ W) :
    |iteratedDeriv j (radiusFrame h Z ρ) x| ≤ (2 : ℝ) ^ (j - 1) * W ^ min (j : ℝ) κ := by
  have hJet := jet_le_of_gradedSize hj hκ hGrade
  rw [← frame_jet_of_contDiff hh hρ hj x] at hJet
  exact frameDerivative_le_of_homogeneousJet hHeight hJet

/-- The orders from five through seven have the same capped exponent. -/
theorem frameDerivative_le_of_highGrade {h : ℝ → ℝ} {Z ρ κ W x : ℝ} {j : ℕ}
    (hh : ContDiff ℝ 7 h) (hρ : 0 < ρ) (hj : j ∈ Icc (5 : ℕ) 7)
    (hκ : 0 < κ) (hκ₅ : κ ≤ 5) (hHeight : (1 / 2 : ℝ) ≤ radiusFrame h Z ρ x)
    (hGrade : |jet h j (Z + ρ * x)| ^ (1 / κ) ≤ W) :
    |iteratedDeriv j (radiusFrame h Z ρ) x| ≤ 64 * W ^ κ := by
  have hκj : κ ≤ (j : ℝ) := hκ₅.trans (by exact_mod_cast hj.1)
  have h₁ : 1 ≤ j := (by norm_num : (1 : ℕ) ≤ 5).trans hj.1
  have hReg : ContDiff ℝ j h := hh.of_le (by exact_mod_cast hj.2)
  have h := frameDerivative_le_of_gradedSize hReg hρ h₁ hκ hHeight
    (by simpa only [min_eq_right hκj] using hGrade)
  rw [min_eq_right hκj] at h
  have hSize : (2 : ℝ) ^ (j - 1) ≤ 64 := by
    calc
      _ ≤ (2 : ℝ) ^ (6 : ℕ) := pow_le_pow_right₀ (by norm_num) (Nat.sub_le_sub_right hj.2 1)
      _ = _ := by norm_num
  have hW : 0 ≤ W := (Real.rpow_nonneg (abs_nonneg _) _).trans hGrade
  exact h.trans (mul_le_mul_of_nonneg_right hSize (Real.rpow_nonneg hW κ))

/-- In a frame of radius `ρ`, the exterior graded envelope can grow by at
most the `ω`-power of the normalized height above one. -/
theorem frameEnvelope_le {h : ℝ → ℝ} {A ω Z ρ x : ℝ} (hA : 0 ≤ A)
    (hω : 0 ≤ ω) (hρ : 0 < ρ) (hHeight : 0 ≤ h (Z + ρ * x)) :
    envelope A ω (h (Z + ρ * x)) ≤
      (max 1 (radiusFrame h Z ρ x)) ^ ω * envelope A ω ρ := by
  have hMax : 0 ≤ max 1 (radiusFrame h Z ρ x) :=
    zero_le_one.trans (le_max_left _ _)
  have hCap : min 1 (h (Z + ρ * x)) ≤ max 1 (radiusFrame h Z ρ x) * min 1 ρ := by
    rcases le_total ρ 1 with hSmall | hLarge
    · rw [min_eq_right hSmall]
      apply (min_le_right _ _).trans
      have hFH : h (Z + ρ * x) = ρ * radiusFrame h Z ρ x := frame_height hρ x
      rw [hFH, mul_comm ρ]
      exact mul_le_mul_of_nonneg_right (le_max_right _ _) hρ.le
    · rw [min_eq_left hLarge, mul_one]
      exact (min_le_left _ _).trans (le_max_left _ _)
  calc
    _ ≤ A * (max 1 (radiusFrame h Z ρ x) * min 1 ρ) ^ ω :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (le_min zero_le_one hHeight) hCap hω) hA
    _ = _ := by
      rw [Real.mul_rpow hMax (le_min zero_le_one hρ.le)]
      unfold envelope
      ring

/-- The globally graded fourth jet has precisely the normalized envelope
required for the polynomial bound on the screened tail. -/
theorem frameFourthJet_global_bound {h : ℝ → ℝ} {A ω Z ρ u C x : ℝ} (hh : ContDiff ℝ 4 h)
    (hA : 0 ≤ A) (hω : 0 ≤ ω) (hρ : 0 < ρ) (hC : 0 ≤ C)
    (hHeight : 0 ≤ h (Z + ρ * x)) (hScale : envelope A ω ρ ≤ u)
    (hGrade : |jet h 4 (Z + ρ * x)| ≤ C * envelope A ω (h (Z + ρ * x)) ^ (4 : ℕ)) :
    |jet (radiusFrame h Z ρ) 4 x| ≤ C * (u * (max 1 (radiusFrame h Z ρ x)) ^ ω) ^ (4 : ℕ) := by
  rw [frame_jet hh hρ 4 (by decide) (by decide) x]
  have hW : 0 ≤ envelope A ω (h (Z + ρ * x)) :=
    mul_nonneg hA (Real.rpow_nonneg (le_min zero_le_one hHeight) _)
  have hGrow := (frameEnvelope_le hA hω hρ hHeight).trans
    (mul_le_mul_of_nonneg_left hScale (Real.rpow_nonneg (by positivity) _))
  rw [mul_comm ((max 1 (radiusFrame h Z ρ x)) ^ ω)] at hGrow
  exact hGrade.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hW hGrow 4) hC)

/-- The global axial slope bound is unchanged by the radius-frame dilation. -/
theorem frameSlope_le_of_global_bound {h : ℝ → ℝ} {Z ρ A x : ℝ} (hh : ContDiff ℝ 4 h)
    (hρ : 0 < ρ) (hSlope : |jet h 1 (Z + ρ * x)| ≤ A) :
    |deriv (radiusFrame h Z ρ) x| ≤ A := by
  rw [← frame_jet hh hρ 1 (by decide) (by decide) x] at hSlope
  simpa only [jet, Nat.sub_self, pow_zero, one_mul, iteratedDeriv_one] using hSlope

/-- The global graded hypothesis gives the higher derivatives in D.2 once
the F.3 radius band bounds the local envelope. -/
theorem frameDerivative_high_on_band {h : ℝ → ℝ} {A ω Z ρ u C α x : ℝ} {j : ℕ}
    (hh : ContDiff ℝ 7 h) (hA : 0 ≤ A) (hω : ω ∈ Icc (0 : ℝ) 1)
    (hρ : 0 < ρ) (hC : 0 ≤ C) (hα : α ∈ Ioo (0 : ℝ) 1) (hj : j ∈ Icc (5 : ℕ) 7)
    (hPhysical : 0 ≤ h (Z + ρ * x))
    (hBand : radiusFrame h Z ρ x ∈ Icc (1 / 2 : ℝ) 2)
    (hScale : envelope A ω ρ ≤ u)
    (hGrade : |jet h j (Z + ρ * x)| ^ (1 / (4 + α)) ≤ C * envelope A ω (h (Z + ρ * x))) :
    |iteratedDeriv j (radiusFrame h Z ρ) x| ≤ (64 * (2 * C) ^ (4 + α)) * u ^ (4 + α) := by
  have hLocal : 0 ≤ envelope A ω (h (Z + ρ * x)) :=
    mul_nonneg hA (Real.rpow_nonneg (le_min zero_le_one hPhysical) _)
  have hCentral : 0 ≤ envelope A ω ρ :=
    mul_nonneg hA (Real.rpow_nonneg (le_min zero_le_one hρ.le) _)
  have hMax : (max 1 (radiusFrame h Z ρ x)) ^ ω ≤ 2 :=
    (Real.rpow_le_rpow_of_exponent_le (le_max_left _ _) hω.2).trans (by
      simpa only [Real.rpow_one] using max_le (by norm_num : (1 : ℝ) ≤ 2) hBand.2)
  have hW : C * envelope A ω (h (Z + ρ * x)) ≤ (2 * C) * u := calc
    _ ≤ C * ((max 1 (radiusFrame h Z ρ x)) ^ ω * envelope A ω ρ) :=
      mul_le_mul_of_nonneg_left (frameEnvelope_le hA hω.1 hρ hPhysical) hC
    _ ≤ C * (2 * envelope A ω ρ) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hMax hCentral) hC
    _ = 2 * C * envelope A ω ρ := by ring
    _ ≤ (2 * C) * u := mul_le_mul_of_nonneg_left hScale (by positivity)
  have hκ : 0 < 4 + α := by linarith only [hα.1]
  have hκ₅ : 4 + α ≤ 5 := by linarith only [hα.2]
  calc
    _ ≤ 64 * (C * envelope A ω (h (Z + ρ * x))) ^ (4 + α) :=
      frameDerivative_le_of_highGrade hh hρ hj hκ hκ₅ hBand.1 hGrade
    _ ≤ 64 * ((2 * C) * u) ^ (4 + α) :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (mul_nonneg hC hLocal) hW hκ.le) (by norm_num)
    _ = _ := by rw [Real.mul_rpow (by positivity) (hCentral.trans hScale), mul_assoc]

end DropFormation.Manuscript.AppD.Lemma02FrameJets
