import DropFormation.Manuscript.AppE.Lemma01ExteriorJets
import DropFormation.Manuscript.S08.BootstrapScalarTimeStage

/-!
# Exterior jet improvement in the bootstrap

The minimum law supplies the time allowance for integrating the exterior
material equations at a fixed label.
-/

namespace DropFormation.Manuscript.S08.BootstrapExteriorJets

open Set AppE.Lemma01ExteriorMaterial AppF.Lemma03

/-- The off-neck part of the pointwise improvement in Proposition 8.1.
All time derivatives are at fixed label in scalar time. -/
theorem exists_exterior_jet_improvement {B Bd C Cσ ω α : ℝ}
    (hBd : 0 ≤ Bd) (hC : 0 ≤ C) (hCσ : 1 ≤ Cσ) (hω : 0 ≤ ω) (hα : 0 ≤ α) :
    ∃ P > (0 : ℝ), ∀ (H T m p : ℝ → ℝ) (a aTime E : ℕ → ℝ → ℝ)
      (t c₀ χ η₀ ε : ℝ),
      let w := fun u => envelope (Cσ * ε) ω (H u)
      0 ≤ t → 0 < c₀ → 0 < ε → Cσ * ε ≤ 1 → η₀ < χ →
      (∀ u ∈ Icc 0 t, c₀ ≤ H u) →
      (∀ u ∈ Icc 0 t, 0 < T u / H u ∧ T u / H u < 3 / 2) →
      (∀ u ∈ Icc 0 t, ∀ i : ℕ, i ≤ 4 →
        |E i u| ≤ C * (w u) ^ min (2 + (i : ℝ)) (4 + α)) →
      (∀ u ∈ Icc 0 t, ∀ i : ℕ, 1 ≤ i → i ≤ 4 → |a i u| ≤ 2 * B * ε ^ i) →
      (∀ u ∈ Icc 0 t, ∀ j : ℕ, 1 ≤ j → j ≤ 4 →
        H u * aTime j u = materialJet (T u / H u) (fun i => E i u) (fun i => a i u) j) →
      (∀ j : ℕ, 1 ≤ j → j ≤ 4 → |a j 0| ≤ Bd * (envelope ε ω (H 0)) ^ j) →
      (∀ j : ℕ, 1 ≤ j → j ≤ 4 → ∀ u ∈ Icc 0 t,
        HasDerivWithinAt (a j) (aTime j u) (Icc 0 t) u) →
      0 < m t → ContinuousOn m (Icc 0 t) →
      (∀ u ∈ Ioo 0 t, HasDerivAt m (-(χ + p u)) u) →
      (∀ u ∈ Ioo 0 t, -η₀ ≤ p u) →
      m 0 * P ≤ c₀ * (χ - η₀) →
      ∀ j : ℕ, 1 ≤ j → j ≤ 4 → |a j t| ≤ (Bd + 1) * ε ^ j := by
  obtain ⟨P, hP, hExterior⟩ := AppE.Lemma01ExteriorJets.exists_exterior_jet_improvement
    (B := B) hBd hC hCσ hω hα
  refine ⟨P, hP, ?_⟩
  intro H T m p a aTime E t c₀ χ η₀ ε
  dsimp only
  intro ht hc₀ hε hSmall hηχ hH hT hE ha hMat hInit hDeriv hm hmc hMd hp hStage
  have hGap : 0 < χ - η₀ := sub_pos.mpr hηχ
  have hTime : t ≤ m 0 / (χ - η₀) := by
    rcases ht.eq_or_lt with rfl | ht'
    · exact (div_pos hm hGap).le
    · exact (BootstrapScalarTimeStage.scalar_time_lt ht' hηχ hm hmc hMd hp).le
  exact (hExterior H T a aTime E t c₀ (m 0) χ η₀ ε ht hc₀ hε hSmall hH hT hE ha hMat).2
    hGap hTime hStage hInit hDeriv

end DropFormation.Manuscript.S08.BootstrapExteriorJets
