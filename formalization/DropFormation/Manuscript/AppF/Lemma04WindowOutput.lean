import DropFormation.Manuscript.AppF.FrameJet
import DropFormation.Manuscript.S05.Prop01WeightedClosure

/-!
# Graded size at the centre of a moving window

The central frame radius is one. The derivative estimates in Theorem 5.2
therefore give the capped Eulerian jet bounds in Lemma F.4 directly.
-/

namespace DropFormation.Manuscript.AppF.Lemma04WindowOutput

open Lemma03 S05.Prop01JetScale

theorem jetScale_le_of_jet_bounds {κ C u : ℝ} {k : ℕ} {a : ℕ → ℝ} (hκ : 1 ≤ κ)
    (hC : 1 ≤ C) (hu : 0 ≤ u) (hk : 1 ≤ k)
    (ha : ∀ j : ℕ, 1 ≤ j → j ≤ k → |a j| ≤ C * u ^ min (j : ℝ) κ) :
    jetScale κ k a ≤ C * u := by
  obtain ⟨j, hj, hjk, hRoot⟩ := exists_eq_jet_root κ hk a
  rw [hRoot]
  let q := min (j : ℝ) κ
  have hq : 1 ≤ q := le_min (by exact_mod_cast hj) hκ
  have hq₀ : 0 < q := zero_lt_one.trans_le hq
  have hqInv : 0 ≤ 1 / q := div_nonneg zero_le_one hq₀.le
  have hCoeff : C ^ (1 / q) ≤ C := by
    have hInv : 1 / q ≤ (1 : ℝ) := (div_le_iff₀ hq₀).mpr (by simpa only [one_mul] using hq)
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hC hInv
  calc
    |a j| ^ (1 / q) ≤ (C * u ^ q) ^ (1 / q) :=
      Real.rpow_le_rpow (abs_nonneg _) (ha j hj hjk) hqInv
    _ = C ^ (1 / q) * u := by
      rw [Real.mul_rpow (zero_le_one.trans hC) (Real.rpow_nonneg hu _),
        ← Real.rpow_mul hu, mul_one_div_cancel hq₀.ne', Real.rpow_one]
    _ ≤ C * u := mul_le_mul_of_nonneg_right hCoeff hu

/-- Theorem 5.2's centre estimate gives the F.4 graded size with the same
constant as the derivative estimate. -/
theorem center_jetScale_le {h : ℝ → ℝ} {Z ρ κ C u : ℝ} (hh : ContDiff ℝ 10 h)
    (hρ : 0 < ρ) (hCenter : h Z = ρ) (hκ : 1 ≤ κ) (hC : 1 ≤ C) (hu : 0 ≤ u)
    (hOut : ∀ j : ℕ, 1 ≤ j → j ≤ 10 →
      |iteratedDeriv j (radiusFrame h Z ρ) 0| ≤ C * u ^ min (j : ℝ) κ) :
    jetScale κ 10 (fun j => jet h j Z) ≤ C * u := by
  have hOne : radiusFrame h Z ρ 0 = 1 := by
    simp [radiusFrame, hCenter, hρ.ne']
  refine jetScale_le_of_jet_bounds hκ hC hu (by norm_num) ?_
  intro j hj hj₁₀
  have hReg : ContDiff ℝ j h := hh.of_le (by exact_mod_cast hj₁₀)
  have hJet := FrameJet.frame_jet_of_contDiff (Z := Z) hReg hρ hj 0
  simp only [mul_zero, add_zero] at hJet
  rw [← hJet]
  simpa only [jet, hOne, one_pow, one_mul] using hOut j hj hj₁₀

/-- The initial jet exponents also give the graded bound at time zero. -/
theorem initial_jetScale_le {κ Bd w₀ w : ℝ} {a : ℕ → ℝ} (hκ : 1 ≤ κ)
    (hBd : 0 ≤ Bd) (hw₀ : 0 ≤ w₀) (hw₀w : w₀ ≤ w) (hw : 0 < w) (hw₁ : w ≤ 1)
    (ha : ∀ j : ℕ, 1 ≤ j → j ≤ 10 →
      |a j| ≤ Bd * w₀ ^ (if j ≤ 5 then (j : ℝ) else κ)) :
    jetScale κ 10 a ≤ max 1 Bd * w := by
  refine jetScale_le_of_jet_bounds hκ (le_max_left _ _) hw.le (by norm_num) ?_
  intro j hj hj₁₀
  let q := min (j : ℝ) κ
  let b : ℝ := if j ≤ 5 then (j : ℝ) else κ
  have hq : 1 ≤ q := le_min (by exact_mod_cast hj) hκ
  have hqb : q ≤ b := by
    dsimp only [b]
    split
    · exact min_le_left _ _
    · exact min_le_right _ _
  have hCap : w₀ ^ b ≤ w ^ q :=
    (Real.rpow_le_rpow hw₀ hw₀w ((zero_le_one.trans hq).trans hqb)).trans
      (Real.rpow_le_rpow_of_exponent_ge hw hw₁ hqb)
  calc
    _ ≤ Bd * w₀ ^ b := ha j hj hj₁₀
    _ ≤ Bd * w ^ q := mul_le_mul_of_nonneg_left hCap hBd
    _ ≤ max 1 Bd * w ^ q := mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hw.le _)

end DropFormation.Manuscript.AppF.Lemma04WindowOutput
