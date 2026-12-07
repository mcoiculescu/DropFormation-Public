import DropFormation.Manuscript.AppC.Lemma06CutoffJets

/-!
# The global cutoff graph for the C.2 decay theorem

After normalization by the central radius, the localized graph supplies the
global radius and slope bounds and agrees with the actual common tube.
-/

namespace DropFormation.Manuscript.AppC.Lemma06DecayGeometry

open Set
open scoped ContDiff
open Lemma02RampCancellation Lemma02RadiusSlab Lemma06Cutoff Lemma06CutoffJets

theorem exists_normalizedCutoff_decay_geometry :
    ∃ δ > (0 : ℝ), ∀ {M ε : ℝ} {b : ℝ → ℝ},
      20 < M → M * ε ≤ δ → ContDiff ℝ (4 : ℕ) b →
      (∀ z, |z| ≤ M → (1 / 2 : ℝ) ≤ b z ∧ b z ≤ 2) →
      (∀ z, |z| ≤ M → ∀ j, 1 ≤ j → j ≤ 4 → |iteratedDeriv j b z| ≤ ε ^ j) →
      let H := normalizedHeight (localizedRadius M b) 0
      let J := Icc (-((M / 2) / b 0)) ((M / 2) / b 0)
      ContDiff ℝ 1 H ∧ (∀ y, (9 / 10 : ℝ) ≤ H y ∧ H y ≤ 11 / 10) ∧
        (∀ y, |deriv H y| ≤ 1 / 40) ∧ EqOn H (normalizedHeight b 0) J ∧
        rampSlab H J = rampSlab (normalizedHeight b 0) J := by
  obtain ⟨C, hC, hJetBounds⟩ := exists_uniform_localizedRadiusJet_bounds
  refine ⟨min (1 / 20) ((1 / 40) / C), lt_min (by norm_num) (by positivity), ?_⟩
  intro M ε b hM hSmall hb hD1 hD2 H J
  have hMpos : 0 < M := by linarith only [hM]
  have hM₁ : 1 ≤ M := by linarith only [hM]
  have hZero : |(0 : ℝ)| ≤ M := by simpa only [abs_zero] using hMpos.le
  have hR : 0 < b 0 := by linarith only [(hD1 0 hZero).1]
  have hSlope (z : ℝ) (hz : z ∈ Icc (-M) M) : |deriv b z| ≤ ε := by
    simpa only [iteratedDeriv_one, pow_one] using hD2 z (abs_le.mpr hz) 1 le_rfl (by norm_num)
  have hε : 0 ≤ ε := (abs_nonneg _).trans (hSlope 0 (abs_le.mp hZero))
  have hSmall₀ : M * ε ≤ 1 / 20 := hSmall.trans (min_le_left _ _)
  have hε₁ : ε ≤ 1 := by
    have hMul := mul_le_mul_of_nonneg_right hM₁ hε
    linarith only [hMul, hSmall₀]
  obtain ⟨hw, hJets⟩ := hJetBounds hM₁ hε hε₁ hb hD2
  have hSharp : ContDiff ℝ (4 : ℕ) (localizedRadius M b) := by
    simpa only [sub_add_cancel] using hw.add (contDiff_const (c := b 0))
  have hPositiveSharp : 0 < localizedRadius M b 0 := by rwa [localizedRadius_zero]
  have hSlopeSmall : C * M * ε ≤ 1 / 40 := by
    have h := mul_le_mul_of_nonneg_left (hSmall.trans (min_le_right _ _)) hC.le
    rw [mul_comm C ((1 / 40) / C), div_mul_cancel₀ _ hC.ne', ← mul_assoc] at h
    exact h
  have hC0 := (localizedRadius_c0_bounds hMpos (fun z _ => hb.differentiable (by norm_num) z) hSlope).1
  have hNear (y : ℝ) : |H y - 1| ≤ 1 / 10 := by
    have hEq : H y - 1 = (localizedRadius M b (b 0 * y) - b 0) / b 0 := by
      dsimp only [H, normalizedHeight]
      rw [localizedRadius_zero, zero_add, sub_div, div_self hR.ne']
    rw [hEq, abs_div, abs_of_pos hR, div_le_iff₀ hR]
    calc
      _ ≤ M * ε := hC0 (b 0 * y)
      _ ≤ 1 / 20 := hSmall₀
      _ ≤ (1 / 10 : ℝ) * b 0 := by linarith only [(hD1 0 hZero).1]
  have hEq : EqOn H (normalizedHeight b 0) J := by
    intro y hy
    have hy' : |y| ≤ (M / 2) / b 0 := abs_le.mpr hy
    have hPhysical : |b 0 * y| ≤ M / 2 := by
      rw [abs_mul, abs_of_pos hR, mul_comm]
      exact (le_div_iff₀ hR).1 hy'
    dsimp only [H, normalizedHeight]
    rw [localizedRadius_zero, zero_add, localizedRadius_eq_inner hMpos b hPhysical]
  refine ⟨contDiff_normalizedHeight (hSharp.of_le (by norm_num)) 0,
    fun y => ⟨by linarith only [(abs_le.mp (hNear y)).1], by linarith only [(abs_le.mp (hNear y)).2]⟩,
    ?_, hEq, ?_⟩
  · intro y
    change |deriv (normalizedHeight (localizedRadius M b) 0) y| ≤ 1 / 40
    rw [deriv_normalizedHeight hPositiveSharp.ne' (hSharp.differentiable (by norm_num))]
    have h := hJets 1 (by norm_num) (0 + localizedRadius M b 0 * y)
    rw [iteratedDeriv_one, deriv_sub_const] at h
    exact h.trans hSlopeSmall
  · ext p
    change (p 2 ∈ J ∧ ‖(WithLp.toLp 2 ![p 0, p 1] : Transverse)‖ < H (p 2)) ↔
      (p 2 ∈ J ∧ ‖(WithLp.toLp 2 ![p 0, p 1] : Transverse)‖ < normalizedHeight b 0 (p 2))
    by_cases hp : p 2 ∈ J
    · rw [hEq hp]
    · simp [hp]

end DropFormation.Manuscript.AppC.Lemma06DecayGeometry
