import DropFormation.Manuscript.AppF.FrameJet
import DropFormation.Manuscript.AppF.Lemma04ScaleRatio

/-!
# Initial-face orders for the moving-window theorem

The initial data use one extra power at order five. On a sufficiently small
frame it implies the same capped estimate as orders six through eleven.
-/

namespace DropFormation.Manuscript.AppF.Lemma04InitialFace

open Set Lemma03

theorem initial_face_orders {h : ℝ → ℝ} {Z ρ M ε ω κ Cσ CD Bd : ℝ}
    (hh : ContDiff ℝ 11 h) (hpos : ∀ z, 0 < h z) (hρ : 0 < ρ) (hε : 0 < ε)
    (hω : 0 ≤ ω) (hω₁ : ω ≤ 1) (hκ : 0 < κ) (hκ₅ : κ ≤ 5)
    (hCσ : 1 ≤ Cσ) (hCD : 3 ≤ CD) (hBd : 0 ≤ Bd)
    (hData : ∀ z j, 5 ≤ j → j ≤ 11 →
      |jet h j z| ≤ Bd * (envelope ε ω (h z)) ^ (if j ≤ 5 then (j : ℝ) else κ))
    (hBand : ∀ x, |x| ≤ M → radiusFrame h Z ρ x ∈ Icc (1 / 2 : ℝ) 2) :
    let u := CD * envelope (Cσ * ε) ω ρ
    u ≤ 1 → ∀ x, |x| ≤ M → ∀ j : ℕ, 5 ≤ j → j ≤ 11 →
      |iteratedDeriv j (radiusFrame h Z ρ) x| ≤ (1024 * Bd) * u ^ κ := by
  let u := CD * envelope (Cσ * ε) ω ρ
  change u ≤ 1 → _
  intro hu₁ x hx j hj₅ hj₁₁
  have hpρ : 0 < (min 1 ρ) ^ ω := Real.rpow_pos_of_pos (lt_min zero_lt_one hρ) _
  have hCD₀ : 0 < CD := by linarith
  have hCσ₀ : 0 < Cσ := by linarith
  have hu : 0 < u := mul_pos hCD₀ (mul_pos (mul_pos hCσ₀ hε) hpρ)
  have hScale : (2 : ℝ) ^ ω ≤ CD * Cσ := by
    have hω₂ := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hω₁
    rw [Real.rpow_one] at hω₂
    calc
      _ ≤ 2 := hω₂
      _ ≤ CD := by linarith
      _ ≤ CD * Cσ := by simpa only [mul_one] using mul_le_mul_of_nonneg_left hCσ hCD₀.le
  let z := Z + ρ * x
  have hFrame : h z / ρ ∈ Icc (1 / 2 : ℝ) 2 := hBand x hx
  have hBase : envelope ε ω (h z) ≤ u := by
    calc
      _ ≤ (2 : ℝ) ^ ω * envelope ε ω ρ :=
        (Lemma04ScaleRatio.envelope_ratio_bounds hε.le hω hρ hFrame).2
      _ ≤ (CD * Cσ) * envelope ε ω ρ :=
        mul_le_mul_of_nonneg_right hScale (mul_nonneg hε.le hpρ.le)
      _ = u := by dsimp [u, envelope]; ring
  have hBase₀ : 0 ≤ envelope ε ω (h z) :=
    mul_nonneg hε.le (Real.rpow_nonneg (le_min zero_le_one (hpos z).le) _)
  let k : ℝ := if j ≤ 5 then (j : ℝ) else κ
  have hκk : κ ≤ k := by
    dsimp only [k]
    split
    · exact hκ₅.trans (by exact_mod_cast hj₅)
    · exact le_rfl
  have hPower : (envelope ε ω (h z)) ^ k ≤ u ^ κ :=
    (Real.rpow_le_rpow hBase₀ hBase (hκ.le.trans hκk)).trans
      (Real.rpow_le_rpow_of_exponent_ge hu hu₁ hκk)
  have hJet : |jet h j z| ≤ Bd * u ^ κ :=
    (hData z j hj₅ hj₁₁).trans (mul_le_mul_of_nonneg_left hPower hBd)
  have hj : 1 ≤ j := (by norm_num : (1 : ℕ) ≤ 5).trans hj₅
  have hReg : ContDiff ℝ j h := hh.of_le (by exact_mod_cast hj₁₁)
  rw [← FrameJet.frame_jet_of_contDiff hReg hρ hj x] at hJet
  have hCoeff : (2 : ℝ) ^ (j - 1) ≤ 1024 := by
    calc
      _ ≤ (2 : ℝ) ^ (10 : ℕ) := pow_le_pow_right₀ (by norm_num) (by omega)
      _ = _ := by norm_num
  calc
    _ ≤ (2 : ℝ) ^ (j - 1) * (Bd * u ^ κ) :=
      FrameJet.frameDerivative_le_of_jet (hBand x hx).1 hJet
    _ ≤ 1024 * (Bd * u ^ κ) :=
      mul_le_mul_of_nonneg_right hCoeff (mul_nonneg hBd (Real.rpow_nonneg hu.le _))
    _ = _ := by ring

end DropFormation.Manuscript.AppF.Lemma04InitialFace
