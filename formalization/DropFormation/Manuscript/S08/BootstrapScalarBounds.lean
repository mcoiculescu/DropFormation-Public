import DropFormation.Definitions.PinchOff
import DropFormation.Manuscript.S03.Prop01
import DropFormation.Manuscript.S04.Lemma01Decay

/-!
# Scalar bounds at the start and on the bootstrap interval
-/

namespace DropFormation.Manuscript.S08.BootstrapScalarBounds

open S03.Prop01 (deltaZero deltaZero_bounds)

private noncomputable def χ : ℝ := Similarity.qOfDelta deltaZero - 1

private theorem selected_chi_bounds : 0.4255 ≤ χ ∧ χ ≤ 0.42559 := by
  have hδ₁ : 0 < deltaZero - 1 := by linarith only [deltaZero_bounds.1]
  have hDenom : 0 < 2 * (deltaZero - 1) := mul_pos (by norm_num) hδ₁
  have hχ : χ = 1 / (2 * (deltaZero - 1)) := by
    unfold χ Similarity.qOfDelta
    field_simp [hδ₁.ne']
    ring
  rw [hχ]
  exact ⟨(le_div_iff₀ hDenom).mpr (by linarith only [deltaZero_bounds.2]),
    (div_le_iff₀ hDenom).mpr (by linarith only [deltaZero_bounds.1])⟩

/-- The absolute bootstrap tolerances imply the rate and tension in §8. -/
theorem scalar_tension_and_rate {m τm p e q : ℝ}
    (hm : 0 < m) (hτ : τm = m / Similarity.chiMin deltaZero)
    (hp : |p| ≤ 3 / 200) (he : |e| ≤ 3 / 200)
    (hq : q / m = Similarity.qOfDelta deltaZero + p + e) :
    let slope := 1 + p / (Similarity.qOfDelta deltaZero - 1)
    0.9647 ≤ slope ∧ slope ≤ 1.0353 ∧ 1 ≤ q / m ∧ q / m < 3 / 2 ∧ q ≤ 0.10325 * τm := by
  obtain ⟨hχLo, hχHi⟩ := selected_chi_bounds
  have hχPos : 0 < χ := (by norm_num : (0 : ℝ) < 0.4255).trans_le hχLo
  have hChiMin : Similarity.chiMin deltaZero = χ / 6 := by
    have hδ₁ : 0 < deltaZero - 1 := by linarith only [deltaZero_bounds.1]
    unfold Similarity.chiMin χ Similarity.qOfDelta
    field_simp [hδ₁.ne']
    ring
  have hpLo : -(0.0353 : ℝ) ≤ p / χ := (le_div_iff₀ hχPos).mpr
    (by linarith only [hχLo, (abs_le.mp hp).1])
  have hpHi : p / χ ≤ 0.0353 := (div_le_iff₀ hχPos).mpr
    (by linarith only [hχLo, (abs_le.mp hp).2])
  have hqInf : Similarity.qOfDelta deltaZero = 1 + χ := by unfold χ; ring
  have hQlo : 1 ≤ q / m := by
    rw [hq, hqInf]
    linarith only [hχLo, (abs_le.mp hp).1, (abs_le.mp he).1]
  have hQhi : q / m ≤ 1.45559 := by
    rw [hq, hqInf]
    linarith only [hχHi, (abs_le.mp hp).2, (abs_le.mp he).2]
  have hScale : m ≤ (0.42559 / 6) * τm := by
    rw [hτ, hChiMin]
    have h := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hχHi (by norm_num : (0 : ℝ) ≤ 6))
      (div_nonneg hm.le (div_nonneg hχPos.le (by norm_num : (0 : ℝ) ≤ 6)))
    rw [mul_comm (χ / 6), div_mul_cancel₀ _ (div_ne_zero hχPos.ne' (by norm_num))] at h
    exact h
  change 0.9647 ≤ 1 + p / χ ∧ 1 + p / χ ≤ 1.0353 ∧ _
  refine ⟨by linarith only [hpLo], by linarith only [hpHi], hQlo,
    hQhi.trans_lt (by norm_num), ?_⟩
  calc
    q ≤ 1.45559 * m := (div_le_iff₀ hm).mp hQhi
    _ ≤ 1.45559 * (0.42559 / 6 * τm) := mul_le_mul_of_nonneg_left hScale (by norm_num)
    _ ≤ 0.10325 * τm := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (by norm_num) (by rw [hτ, hChiMin]; positivity)

/-- The exterior label rises at the definite speed used in the bootstrap. -/
theorem exterior_heightTime_lower {b τm q H e Ht : ℝ} (hb : 0 < b)
    (hτ : τm ≤ b / 4) (hH : b ≤ H) (hq : q ≤ 0.10325 * τm)
    (he : |e| ≤ 3 / 200) (hLaw : Ht = (1 / 6 : ℝ) * (1 - q / H + e)) :
    q / H < 1 / 8 ∧ 5 / 48 ≤ Ht := by
  have hp : 0 < H := hb.trans_le hH
  have hqUpper : q / H < 1 / 8 := (div_lt_iff₀ hp).mpr (by linarith only [hb, hτ, hH, hq])
  exact ⟨hqUpper, by linarith only [hqUpper, (abs_le.mp he).1, hLaw]⟩

/-- Initial period closure absorbs the relaxed error estimate. -/
theorem initial_tension_absorption {b eBound q q₀ qInfinity p eCentre η : ℝ}
    (hb : 0 ≤ b) (hbSmall : b ≤ 1 / 1000) (hbη : b ≤ η / 32)
    (hQ₀ : 0 ≤ q₀) (hQ₀Upper : q₀ < 3 / 2)
    (hError : eBound ≤ b * (1 + |q|)) (hPeriod : |q - q₀| ≤ q₀ * eBound)
    (hQInitial : |q₀ - qInfinity| < η / 4) (heCentre : |eCentre| ≤ eBound)
    (hp : p = q - qInfinity - eCentre) :
    |q| < 2 ∧ eBound ≤ 3 * b ∧ |p| < η / 2 := by
  have habsQ : |q| ≤ (q₀ + q₀ * b) + (q₀ * b) * |q| := by
    have hA := abs_add_le (q - q₀) q₀
    rw [sub_add_cancel, abs_of_nonneg hQ₀] at hA
    have hB := mul_le_mul_of_nonneg_left hError hQ₀
    linarith only [hA, hPeriod, hB, show q₀ * (b * (1 + |q|)) = q₀ * b + (q₀ * b) * |q| by ring]
  have hQb : q₀ * b ≤ 3 / 2000 :=
    (mul_le_mul hQ₀Upper.le hbSmall hb (by norm_num)).trans_eq (by norm_num)
  have hQbQ := mul_le_mul_of_nonneg_right hQb (abs_nonneg q)
  have hq : |q| < 2 := by linarith only [habsQ, hQb, hQbQ, hQ₀Upper]
  have he : eBound ≤ 3 * b := by
    calc
      _ ≤ b * (1 + |q|) := hError
      _ ≤ b * 3 := mul_le_mul_of_nonneg_left (by linarith only [hq]) hb
      _ = 3 * b := mul_comm _ _
  have hQDiff := mul_le_mul_of_nonneg_left he hQ₀
  have hQ₀b := mul_le_mul_of_nonneg_right hQ₀Upper.le (show 0 ≤ 3 * b by positivity)
  have hpAbs : |p| ≤ |q - q₀| + |q₀ - qInfinity| + |eCentre| := by
    have hP : |(q - qInfinity) - eCentre| ≤ |q - qInfinity| + |eCentre| := by
      simpa only [← sub_eq_add_neg, abs_neg] using abs_add_le (q - qInfinity) (-eCentre)
    have hQ := abs_sub_le q q₀ qInfinity
    rw [hp]
    exact hP.trans (add_le_add hQ le_rfl)
  exact ⟨hq, he, by linarith only [hpAbs, hQDiff, hQ₀b, hPeriod, heCentre, he, hQInitial, hbη, hb]⟩

end DropFormation.Manuscript.S08.BootstrapScalarBounds
