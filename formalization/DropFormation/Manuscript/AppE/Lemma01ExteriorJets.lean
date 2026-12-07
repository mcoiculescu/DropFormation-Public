import DropFormation.Manuscript.AppE.Lemma01ExteriorJetBound
import DropFormation.Manuscript.AppE.Lemma01ExteriorJetIntegral
import DropFormation.Manuscript.AppF.Lemma03

/-!
# Exterior pointwise improvement before Lemma E.1

At one fixed exterior label, the provisional global jets and the graded
closure in F.4 bound the material time derivatives up to order four. The
time integration is in scalar time, namely physical time divided by six.
-/

namespace DropFormation.Manuscript.AppE.Lemma01ExteriorJets

open Set Lemma01ExteriorMaterial AppF.Lemma03

private theorem envelope_bounds {A ω H : ℝ} (hA : 0 ≤ A) (hω : 0 ≤ ω)
    (hH : 0 ≤ H) : 0 ≤ envelope A ω H ∧ envelope A ω H ≤ A := by
  have hBase : 0 ≤ min 1 H := le_min zero_le_one hH
  exact ⟨mul_nonneg hA (Real.rpow_nonneg hBase _),
    mul_le_of_le_one_right hA (Real.rpow_le_one hBase (min_le_left _ _) hω)⟩

/-- The exterior bound `far:outer-threshold` with the material equations and
the F.4 bounds on the natural closure derivatives written explicitly.
The same `P` controls the four material rates before the stage restriction
on the initial mass is imposed. -/
theorem exists_exterior_jet_improvement {B Bd C Cσ ω α : ℝ}
    (hBd : 0 ≤ Bd) (hC : 0 ≤ C) (hCσ : 1 ≤ Cσ) (hω : 0 ≤ ω) (hα : 0 ≤ α) :
    ∃ P > (0 : ℝ), ∀ (H T : ℝ → ℝ) (a aTime E : ℕ → ℝ → ℝ)
      (t c₀ m₀ χ η₀ ε : ℝ),
      let w := fun u => envelope (Cσ * ε) ω (H u)
      0 ≤ t → 0 < c₀ → 0 < ε → Cσ * ε ≤ 1 →
      (∀ u ∈ Icc 0 t, c₀ ≤ H u) →
      (∀ u ∈ Icc 0 t, 0 < T u / H u ∧ T u / H u < 3 / 2) →
      (∀ u ∈ Icc 0 t, ∀ i : ℕ, i ≤ 4 →
        |E i u| ≤ C * (w u) ^ min (2 + (i : ℝ)) (4 + α)) →
      (∀ u ∈ Icc 0 t, ∀ i : ℕ, 1 ≤ i → i ≤ 4 → |a i u| ≤ 2 * B * ε ^ i) →
      (∀ u ∈ Icc 0 t, ∀ j : ℕ, 1 ≤ j → j ≤ 4 →
        H u * aTime j u = materialJet (T u / H u) (fun i => E i u) (fun i => a i u) j) →
      (∀ j : ℕ, 1 ≤ j → j ≤ 4 → ∀ u ∈ Icc 0 t, |H u * aTime j u| ≤ P * ε ^ j) ∧
      (0 < χ - η₀ → t ≤ m₀ / (χ - η₀) → m₀ * P ≤ c₀ * (χ - η₀) →
        (∀ j : ℕ, 1 ≤ j → j ≤ 4 → |a j 0| ≤ Bd * (envelope ε ω (H 0)) ^ j) →
        (∀ j : ℕ, 1 ≤ j → j ≤ 4 → ∀ u ∈ Icc 0 t,
          HasDerivWithinAt (a j) (aTime j u) (Icc 0 t) u) →
        ∀ j : ℕ, 1 ≤ j → j ≤ 4 → |a j t| ≤ (Bd + 1) * ε ^ j) := by
  obtain ⟨P, hP, hBound⟩ := Lemma01ExteriorJetBound.exists_exterior_material_bound
    (B := B) hC hCσ hα
  refine ⟨P, hP, ?_⟩
  intro H T a aTime E t c₀ m₀ χ η₀ ε
  dsimp only
  intro ht hc₀ hε hSmall hHeight hT hE ha hMaterial
  have hA : 0 ≤ Cσ * ε := mul_nonneg (zero_le_one.trans hCσ) hε.le
  have hRate (j : ℕ) (hj₁ : 1 ≤ j) (hj₄ : j ≤ 4) (u : ℝ) (hu : u ∈ Icc 0 t) :
      |H u * aTime j u| ≤ P * ε ^ j := by
    have hw := envelope_bounds hA hω (hc₀.le.trans (hHeight u hu))
    have hθ : |T u / H u| ≤ 3 / 2 := by
      rw [abs_of_pos (hT u hu).1]
      exact (hT u hu).2.le
    rw [hMaterial u hu j hj₁ hj₄]
    exact hBound ε (envelope (Cσ * ε) ω (H u)) (T u / H u) (fun i => E i u)
      (fun i => a i u) hε hw.1 (hw.2.trans hSmall) hw.2 hθ (hE u hu) (ha u hu) j hj₁ hj₄
  refine ⟨hRate, ?_⟩
  intro hGap hTime hStage hInit hDeriv
  have h0 : (0 : ℝ) ∈ Icc 0 t := ⟨le_rfl, ht⟩
  obtain ⟨hw₀, hwε⟩ := envelope_bounds hε.le hω (hc₀.le.trans (hHeight 0 h0))
  have hInitial (j : ℕ) (hj₁ : 1 ≤ j) (hj₄ : j ≤ 4) : |a j 0| ≤ Bd * ε ^ j :=
    (hInit j hj₁ hj₄).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hw₀ hwε j) hBd)
  exact Lemma01ExteriorJetIntegral.exterior_jets_le (q := fun j u => H u * aTime j u)
    ht hc₀ hGap hP.le hε.le hTime hStage hHeight hInitial hDeriv (fun _ _ _ _ _ => rfl) hRate

end DropFormation.Manuscript.AppE.Lemma01ExteriorJets
