import DropFormation.Manuscript.AppA.Lemma01DivergenceInverse
import DropFormation.Manuscript.AppA.Lemma01SmoothJetDensity
import DropFormation.Manuscript.AppA.Lemma02WeakKorn

/-!
# The divergence inverse used by the weak Korn estimate

Restrict the completed zero-trace jet to the domain and turn its matrix of
entries into a continuous linear derivative field. The trace and the bound
are retained, and smooth jet density supplies the test-gradient closure.
-/

open Bornology Filter MeasureTheory Set

namespace DropFormation.Manuscript.AppA.Lemma02DivergenceAdapter

open Lemma01DivergenceInverse Lemma01JetIdentity Lemma01LiftExtension Lemma01LpRestriction Lemma01MeanZeroInverse
  Lemma01SmoothJetDensity Lemma01ZeroTraceGraph Lemma02WeakKorn Lemma02ZeroTrace

/-- The operator-valued gradient and the Frobenius gradient have the same trace on the cut domain. -/
theorem divergenceLp_operatorGradientOn_eq_restriction {Ω : Set Cartesian} (w : zeroTraceGraph Ω) :
    divergenceLp Ω (operatorGradientOn Ω w) = restrictionLp Ω (divergenceClass Ω w) := by
  have hGlobal := ae_mono (μ := (volume : Measure Cartesian).restrict Ω) (ν := volume)
    Measure.restrict_le_self (coeFn_divergenceClass w)
  have hTrace := (restrictionLp_coeFn Ω (divergenceClass Ω w)).trans hGlobal
  have hTrace' : restrictionLp Ω (divergenceClass Ω w) =ᵐ[volume.restrict Ω]
      (fun x => ∑ i : Fin 3, (w : SobolevJet).snd x (i, i)) := by
    simpa only [gradientTrace_apply] using hTrace
  exact Lp.ext ((divergenceLp_operatorGradientOn_ae Ω w).trans hTrace'.symm)

/-- A right inverse in the Frobenius zero-trace Sobolev graph supplies the exact Korn hypothesis. -/
theorem hasZeroTraceDivergenceLift_of_restricted_inverse {Ω : Set Cartesian}
    [IsFiniteMeasure (volume.restrict Ω)] (hΩ : IsOpen Ω) (hΩb : IsBounded Ω)
    (B : meanZeroL2 Ω hΩb →L[ℝ] zeroTraceGraph Ω) {C : ℝ}
    (hDiv : ∀ q, restrictionLp Ω (divergenceClass Ω (B q)) = (q : ScalarLp Ω))
    (hBound : ∀ q, ‖gradientComponent Ω (B q)‖ ≤ C * ‖q‖) :
    HasZeroTraceDivergenceLift Ω C := by
  intro q hq
  let q₀ : meanZeroL2 Ω hΩb := ⟨q, (mem_meanZeroL2_iff hΩb q).2 hq⟩
  let w := B q₀
  refine ⟨operatorGradientOn Ω w, operatorGradientOn_mem_closure_smoothTestGradients hΩ w,
    (divergenceLp_operatorGradientOn_eq_restriction w).trans (hDiv q₀), ?_⟩
  have h := norm_operatorGradientOn_le Ω (w : SobolevJet)
  change ‖operatorGradientOn Ω w‖ ≤ ‖gradientComponent Ω w‖ at h
  exact h.trans (hBound q₀)

/-- The normalized star-shaped divergence inverse supplies the weak Korn estimate's
zero-trace lift hypothesis with the same diameter-ratio factor. -/
theorem exists_normalized_KornDivergenceLift :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {Ω : Set Cartesian} [IsFiniteMeasure (volume.restrict Ω)],
      IsOpen Ω → IsBounded Ω → (∀ z ∈ Metric.ball (0 : Cartesian) 1, StarConvex ℝ z Ω) →
      ∀ {D : ℝ}, 1 ≤ D → Ω ⊆ Metric.closedBall 0 D →
        HasZeroTraceDivergenceLift Ω (Real.sqrt (C * D ^ 5)) := by
  obtain ⟨C, hC, h⟩ := exists_normalized_meanZeroDivergenceLift
  refine ⟨C, hC, ?_⟩
  intro Ω _ hΩ hΩb hStar D hD hBall
  obtain ⟨B, _, hDiv, hBound⟩ := h hΩ hΩb hStar hD hBall
  exact hasZeroTraceDivergenceLift_of_restricted_inverse hΩ hΩb B hDiv hBound

/-- The physical cut-domain divergence inverse supplies the weak Korn test
with the same diameter-to-star-ball ratio. -/
theorem exists_KornDivergenceLift :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {Ω : Set Cartesian} [IsFiniteMeasure (volume.restrict Ω)],
      IsOpen Ω → IsBounded Ω → Ω.Nonempty → ∀ (c : Cartesian) {ρ : ℝ}, 0 < ρ →
      (∀ z ∈ Metric.ball c ρ, StarConvex ℝ z Ω) →
      HasZeroTraceDivergenceLift Ω (K * (Metric.diam Ω / ρ) ^ (5 / 2 : ℝ)) := by
  obtain ⟨K, hK, h⟩ := exists_meanZeroDivergenceLift_gradient_bound
  refine ⟨K, hK, ?_⟩
  intro Ω _ hΩ hΩb hNE c ρ hρ hStar
  obtain ⟨B, hDiv, hBound⟩ := h hΩ hΩb hNE c hρ hStar
  exact hasZeroTraceDivergenceLift_of_restricted_inverse hΩ hΩb B hDiv hBound

end DropFormation.Manuscript.AppA.Lemma02DivergenceAdapter
