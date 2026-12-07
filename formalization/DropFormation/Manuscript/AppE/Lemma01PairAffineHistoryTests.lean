import DropFormation.Manuscript.AppE.Lemma01PairInteriorTests
import DropFormation.Manuscript.AppE.Lemma01PairCompactSpatialTest

/-!
# The compact tests for the finite affine history equations

The normalizing reaction and tension are independent of position. A
compact time test inside an original history therefore gives separate
time integrals for the two basis kernels and the residual.
-/

namespace DropFormation.Manuscript.AppE.Lemma01PairAffineHistoryTests

open Filter MeasureTheory Set Function
open scoped ENNReal ContDiff
open Lemma01PairInteriorTests Lemma01PairCompactSpatialTest

private theorem integrable_bounded_real_smul {μ : Measure ℝ} {a : ℝ → ℝ} {f : ℝ → ℂ} {B : ℝ}
    (ha : AEStronglyMeasurable a μ) (hB : ∀ᵐ t ∂μ, ‖a t‖ ≤ B) (hf : Integrable f μ) :
    Integrable (fun t => a t • f t) μ :=
  (hf.norm.const_mul B).mono' (ha.smul hf.aestronglyMeasurable) <| hB.mono fun t ht => by
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_right ht (norm_nonneg _)

/-- The exact right-hand side of the finite rescaled equation after
collecting the spatially constant reaction and the affine kernel terms. -/
noncomputable def affineHistoryRate (c θ : ℝ → ℝ) (V F₀ F₁ E : ℝ × ℝ → ℂ) (t x : ℝ) : ℂ :=
  c t • V (t, x) + F₀ (t, x) + θ t • F₁ (t, x) + E (t, x)

/-- The finite history equation tested on the fixed limiting time
interval. The time test support is contained in both open intervals. -/
theorem compact_test_of_affine_interiorDerivative {a s : ℝ} (ha : a ≤ 0)
    {c θ : ℝ → ℝ} {V F₀ F₁ E : ℝ × ℝ → ℂ} {ψ : ℝ → ℝ} {g : ℝ → ℂ} {B : ℝ}
    (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ)
    (hPast : tsupport ψ ⊆ Ioo a 0) (hLimitPast : tsupport ψ ⊆ Ioo s 0)
    (hg : Continuous g) (hgc : HasCompactSupport g)
    (hV : ContinuousOn V (Ioo a 0 ×ˢ univ))
    (hQ : ContinuousOn (fun p : ℝ × ℝ => affineHistoryRate c θ V F₀ F₁ E p.1 p.2) (Ioo a 0 ×ˢ univ))
    (h₀ : ContinuousOn F₀ (tsupport ψ ×ˢ tsupport g))
    (h₁ : ContinuousOn F₁ (tsupport ψ ×ˢ tsupport g))
    (hE : ContinuousOn E (tsupport ψ ×ˢ tsupport g))
    (hc : AEStronglyMeasurable c (volume.restrict (Ioo s 0)))
    (hθ : AEStronglyMeasurable θ (volume.restrict (Ioo s 0)))
    (hcB : ∀ᵐ t ∂volume.restrict (Ioo s 0), ‖c t‖ ≤ B)
    (hθB : ∀ᵐ t ∂volume.restrict (Ioo s 0), ‖θ t‖ ≤ B)
    (hDerivative : ∀ x t, t ∈ Ioo a 0 →
      HasDerivAt (fun u => V (u, x)) (affineHistoryRate c θ V F₀ F₁ E t x) t) :
    let Pair := fun f : ℝ × ℝ → ℂ => fun t : ℝ => ∫ x, g x * f (t, x)
    (∫ t in Ioo s 0, deriv ψ t • Pair V t) =
      -((∫ t in Ioo s 0, c t • (ψ t • Pair V t)) + (∫ t in Ioo s 0, ψ t • Pair F₀ t) +
        (∫ t in Ioo s 0, θ t • (ψ t • Pair F₁ t)) + ∫ t in Ioo s 0, ψ t • Pair E t) := by
  intro Pair
  let Q (p : ℝ × ℝ) := affineHistoryRate c θ V F₀ F₁ E p.1 p.2
  have hOnTest : ContinuousOn V (tsupport ψ ×ˢ tsupport g) :=
    hV.mono fun _ h => ⟨hPast h.1, mem_univ _⟩
  have hRev (f : ℝ × ℝ → ℂ) (hf : ContinuousOn f (Ioo a 0 ×ˢ univ)) :
      ContinuousOn (fun p : ℝ × ℝ => f (p.2, p.1)) (univ ×ˢ Ioo a 0) :=
    hf.comp (continuous_snd.prodMk continuous_fst).continuousOn (fun p hp => ⟨hp.2, hp.1⟩)
  have hTest := compact_spacetime_test_of_continuous_interiorDerivative ha hψ hψc hPast hg hgc
    (hRev V hV) (hRev Q hQ) hDerivative
  have hFixed := compact_time_test_on_commonSupport hPast hLimitPast hTest
  have hTime : (∫ u in Ioo s 0, deriv ψ u • Pair V u) = -(∫ u in Ioo s 0, ψ u • Pair Q u) := by
    simpa only [Pair, Q, mul_comm] using hFixed
  have hPair (t : ℝ) (ht : t ∈ tsupport ψ) :
      Pair Q t = c t • Pair V t + Pair F₀ t + θ t • Pair F₁ t + Pair E t := by
    have hIV := integrable_compactSpatialPairing_at hg hgc hOnTest ht
    have hI₀ := integrable_compactSpatialPairing_at hg hgc h₀ ht
    have hI₁ := integrable_compactSpatialPairing_at hg hgc h₁ ht
    have hIE := integrable_compactSpatialPairing_at hg hgc hE ht
    have hPoint (x : ℝ) : g x * Q (t, x) = c t • (g x * V (t, x)) + g x * F₀ (t, x) +
        θ t • (g x * F₁ (t, x)) + g x * E (t, x) := by
      simp only [Q, affineHistoryRate, mul_add, mul_smul_comm]
    simp only [Pair, hPoint]
    have hIVs : Integrable (fun x => c t • (g x * V (t, x))) := hIV.smul (c t)
    have hI₁s : Integrable (fun x => θ t • (g x * F₁ (t, x))) := hI₁.smul (θ t)
    have h1 : Integrable (fun x => c t • (g x * V (t, x)) + g x * F₀ (t, x)) := hIVs.add hI₀
    have h2 : Integrable (fun x => c t • (g x * V (t, x)) + g x * F₀ (t, x) +
        θ t • (g x * F₁ (t, x))) := h1.add hI₁s
    rw [integral_add h2 hIE, integral_add h1 hI₁s, integral_add hIVs hI₀,
      integral_smul, integral_smul]
  have hWeighted : (∫ u in Ioo s 0, ψ u • Pair Q u) =
      ∫ u in Ioo s 0, c u • (ψ u • Pair V u) + ψ u • Pair F₀ u +
        θ u • (ψ u • Pair F₁ u) + ψ u • Pair E u := by
    apply integral_congr_ae
    refine Eventually.of_forall fun t => ?_
    by_cases ht : t ∈ tsupport ψ
    · dsimp only
      rw [hPair t ht]
      simp only [smul_add, smul_comm (ψ t) (c t), smul_comm (ψ t) (θ t)]
    · simp only [image_eq_zero_of_notMem_tsupport ht, zero_smul, smul_zero, add_zero]
  let μ := (volume : Measure ℝ).restrict (Ioo s 0)
  have hVT : Integrable (fun t => ψ t • Pair V t) μ :=
    integrable_compactTimeSpatialPairing hψ.continuous hψc hg hgc hOnTest
  have h₀T : Integrable (fun t => ψ t • Pair F₀ t) μ :=
    integrable_compactTimeSpatialPairing hψ.continuous hψc hg hgc h₀
  have h₁T : Integrable (fun t => ψ t • Pair F₁ t) μ :=
    integrable_compactTimeSpatialPairing hψ.continuous hψc hg hgc h₁
  have hET : Integrable (fun t => ψ t • Pair E t) μ :=
    integrable_compactTimeSpatialPairing hψ.continuous hψc hg hgc hE
  have hCT := integrable_bounded_real_smul hc hcB hVT
  have hθT := integrable_bounded_real_smul hθ hθB h₁T
  have hT1 : Integrable (fun t => c t • (ψ t • Pair V t) + ψ t • Pair F₀ t)
      (volume.restrict (Ioo s 0)) := hCT.add h₀T
  have hT2 : Integrable (fun t => c t • (ψ t • Pair V t) + ψ t • Pair F₀ t +
      θ t • (ψ t • Pair F₁ t)) (volume.restrict (Ioo s 0)) := hT1.add hθT
  rw [hTime, hWeighted, integral_add hT2 hET, integral_add hT1 hθT, integral_add hCT h₀T]

end DropFormation.Manuscript.AppE.Lemma01PairAffineHistoryTests
