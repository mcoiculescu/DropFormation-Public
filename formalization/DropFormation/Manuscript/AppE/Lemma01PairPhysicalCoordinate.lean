import DropFormation.Manuscript.AppE.Lemma01PairCoordinate
import DropFormation.Manuscript.AppF.Lemma03
import DropFormation.Manuscript.S02.Prop01Labels

/-!
# The frame integral in the actual volume label

At a fixed time the flux contribution to the Lagrangian label is constant in
the axial coordinate. Rescaling the area integral gives the frame map used
in the symmetric-kernel passage.
-/

namespace DropFormation.Manuscript.AppE.Lemma01PairPhysicalCoordinate

open MeasureTheory
open AppF.Lemma03 S02.Prop01Labels Lemma01PairCoordinate

theorem frameLabel_eq_rescaled_volumeLabel {h Q : ℝ → ℝ → ℝ}
    {z₀ t₀ t Z H Hstar s₁ w : ℝ} (hH : H ≠ 0) (hh : Continuous (fun z => h z t)) :
    let x := (volumeLabel h Q z₀ t₀ Z t - s₁) / Hstar ^ (3 : ℕ)
    frameLabel x ((H / Hstar) ^ (3 : ℕ)) (radiusFrame (fun z => h z t) Z H) w =
      (volumeLabel h Q z₀ t₀ (Z + H * w) t - s₁) / Hstar ^ (3 : ℕ) := by
  intro x
  let A (z : ℝ) := h z t ^ (2 : ℕ)
  have hA : Continuous A := hh.pow 2
  have hLabel : volumeLabel h Q z₀ t₀ (Z + H * w) t - volumeLabel h Q z₀ t₀ Z t =
      ∫ z in Z..Z + H * w, A z := by
    have hDiff := intervalIntegral.integral_interval_sub_left
      (hA.intervalIntegrable (μ := volume) z₀ (Z + H * w))
      (hA.intervalIntegrable (μ := volume) z₀ Z)
    rw [← hDiff]
    dsimp only [volumeLabel, A]
    ring
  have hFrame : H ^ (3 : ℕ) * (∫ v in 0..w, (radiusFrame (fun z => h z t) Z H v) ^ (2 : ℕ)) =
      ∫ z in Z..Z + H * w, A z := by
    simp only [radiusFrame, div_pow, intervalIntegral.integral_div]
    change H ^ (3 : ℕ) * ((∫ v in 0..w, A (Z + H * v)) / H ^ (2 : ℕ)) = _
    calc
      _ = H * ∫ v in 0..w, A (Z + H * v) := by
        field_simp [hH]
      _ = ∫ v in 0..H * w, A (Z + v) := by
        simpa only [smul_eq_mul, mul_zero] using intervalIntegral.smul_integral_comp_mul_left
          (f := fun v => A (Z + v)) (a := (0 : ℝ)) (b := w) H
      _ = _ := by rw [intervalIntegral.integral_comp_add_left, add_zero]
  rw [frameLabel, div_pow]
  dsimp only [x]
  rw [show (volumeLabel h Q z₀ t₀ (Z + H * w) t - s₁) =
      (volumeLabel h Q z₀ t₀ Z t - s₁) +
        (volumeLabel h Q z₀ t₀ (Z + H * w) t - volumeLabel h Q z₀ t₀ Z t) by ring,
    hLabel, ← hFrame, add_div]
  ring

end DropFormation.Manuscript.AppE.Lemma01PairPhysicalCoordinate
