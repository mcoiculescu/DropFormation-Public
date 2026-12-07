import DropFormation.Manuscript.AppC.Lemma06DecayGeometry

/-!
# Curvature smallness for the C.6 decay cutoff
-/

namespace DropFormation.Manuscript.AppC.Lemma06DecayRegularity

open Set
open Lemma02RampCancellation Lemma02RadiusSlab Lemma06Cutoff Lemma06CutoffJets Lemma06DecayGeometry

/-- A smaller cutoff threshold also controls the normalized curvature required
by the homogeneous decay theorem. -/
theorem exists_normalizedCutoff_decay_regularity :
    ∃ δ > (0 : ℝ), ∀ {M ε : ℝ} {b : ℝ → ℝ},
      20 < M → M * ε ≤ δ → ContDiff ℝ (4 : ℕ) b →
      (∀ z, |z| ≤ M → (1 / 2 : ℝ) ≤ b z ∧ b z ≤ 2) →
      (∀ z, |z| ≤ M → ∀ j, 1 ≤ j → j ≤ 4 → |iteratedDeriv j b z| ≤ ε ^ j) →
      let H := normalizedHeight (localizedRadius M b) 0
      let J := Icc (-((M / 2) / b 0)) ((M / 2) / b 0)
      ContDiff ℝ 2 H ∧ (∀ y, (9 / 10 : ℝ) ≤ H y ∧ H y ≤ 11 / 10) ∧
        (∀ y, |deriv H y| ≤ 1 / 40) ∧ (∀ y, |H y * deriv (deriv H) y| ≤ 1 / 40) ∧
        EqOn H (normalizedHeight b 0) J ∧ rampSlab H J = rampSlab (normalizedHeight b 0) J := by
  obtain ⟨δ, hδ, hGeom⟩ := exists_normalizedCutoff_decay_geometry
  obtain ⟨C, hC, hJetBounds⟩ := exists_uniform_localizedRadiusJet_bounds
  refine ⟨min δ (min (1 / 20) ((1 / 100) / C)), lt_min hδ (lt_min (by norm_num) (by positivity)), ?_⟩
  intro M ε b hM hSmall hb hRadius hData H J
  obtain ⟨_, hRange, hSlope, hEq, hEqSlab⟩ :=
    hGeom hM (hSmall.trans (min_le_left _ _)) hb hRadius hData
  have hSmall' := hSmall.trans (min_le_right _ _)
  have hM₁ : 1 ≤ M := by linarith only [hM]
  have hM₀ : |(0 : ℝ)| ≤ M := by simpa only [abs_zero] using (by linarith only [hM] : 0 ≤ M)
  have hε : 0 ≤ ε := (abs_nonneg _).trans (by
    simpa only [iteratedDeriv_one, pow_one] using hData 0 hM₀ 1 le_rfl (by norm_num))
  have hε₁ : ε ≤ 1 := by
    have hMul := mul_le_mul_of_nonneg_right hM₁ hε
    have hεSmall := hSmall'.trans (min_le_left _ _)
    linarith only [hMul, hεSmall]
  obtain ⟨hC4, hJets⟩ := hJetBounds hM₁ hε hε₁ hb hData
  let h := localizedRadius M b
  have hh4 : ContDiff ℝ (4 : ℕ) h := by
    simpa only [sub_add_cancel] using hC4.add (contDiff_const (c := b 0))
  have hh2 : ContDiff ℝ 2 h := hh4.of_le (by norm_num)
  have hR : 0 < h 0 := by
    change 0 < localizedRadius M b 0
    rw [localizedRadius_zero]
    linarith only [(hRadius 0 hM₀).1]
  have hRUpper : h 0 ≤ 2 := by simpa only [h, localizedRadius_zero] using (hRadius 0 hM₀).2
  have hBound : C * M * ε ≤ 1 / 100 := by
    have h' := mul_le_mul_of_nonneg_left (hSmall'.trans (min_le_right _ _)) hC.le
    rw [mul_comm C ((1 / 100) / C), div_mul_cancel₀ _ hC.ne', ← mul_assoc] at h'
    exact h'
  have hSecond (x : ℝ) : |deriv (deriv h) x| ≤ 1 / 100 := by
    have hIn := hJets 2 (by norm_num) x
    change |iteratedDeriv (1 + 1) (fun z => h z - b 0) x| ≤ C * M * ε at hIn
    rw [iteratedDeriv_succ, iteratedDeriv_one, show deriv (fun z => h z - b 0) = deriv h from
      funext fun z => deriv_sub_const (b 0)] at hIn
    exact hIn.trans hBound
  refine ⟨contDiff_normalizedHeight hh2 0, hRange, hSlope, ?_, hEq, hEqSlab⟩
  intro y
  change |H y * deriv (deriv (normalizedHeight h 0)) y| ≤ 1 / 40
  rw [second_deriv_normalizedHeight hR.ne' (hh2.differentiable (by norm_num))
    hh2.differentiable_deriv_two, abs_mul, abs_mul, abs_of_nonneg ((by norm_num : (0 : ℝ) ≤ 9 / 10).trans
      (hRange y).1), abs_of_pos hR]
  calc
    _ ≤ (11 / 10 : ℝ) * (2 * (1 / 100)) := mul_le_mul (hRange y).2
      (mul_le_mul hRUpper (hSecond _) (abs_nonneg _) (by norm_num)) (by positivity) (by norm_num)
    _ ≤ _ := by norm_num

end DropFormation.Manuscript.AppC.Lemma06DecayRegularity
