import DropFormation.Manuscript.AppC.Lemma05CylinderKernel
import DropFormation.Manuscript.S05.WindowBackwardTest

/-!
# Schwartz tests for the dilated cylinder equation

Propagation by the dilated cylinder preserves the compact frequency
support. The C.5 low-cutoff estimate gives a uniform bound for the
spatial `L¹` norms of the resulting tests.
-/

namespace DropFormation.Manuscript.S05.WindowBackwardKernel

open Filter MeasureTheory Set
open scoped ContDiff FourierTransform SchwartzMap
open AppC.Lemma05CylinderAnalytic AppC.Lemma05CylinderKernel
open AppC.Lemma05CylinderPropagator AppC.Lemma05CylinderSymbol AppC.Lemma05TimeMultiplier
open WindowBackwardTest

theorem exists_propagatedFrequencySchwartz {R e scale : ℝ → ℝ} {s t K lo : ℝ}
    (hst : s ≤ t) (hlo : 0 < lo) (hR : Measurable R) (he : Measurable e)
    (hScale : Measurable scale)
    (hParams : ∀ r ∈ Icc s t, R r ∈ Icc (1 / 2 : ℝ) 2 ∧ |e r| ≤ K ∧ lo ≤ scale r)
    (φ : 𝓢(ℝ, ℂ)) (hφ : HasCompactSupport (φ : ℝ → ℂ)) :
    ∃ p : 𝓢(ℝ, ℂ), (p : ℝ → ℂ) = fun ξ =>
      cylindricalWindowPropagator R e scale s t (2 * Real.pi * ξ) * φ ξ := by
  let μ := volume.restrict (Ioc s t)
  have : IsFiniteMeasure μ := isFiniteMeasure_restrict.2
    (lt_of_le_of_lt (measure_mono Ioc_subset_Icc_self) isCompact_Icc.measure_lt_top).ne
  let a (r k : ℝ) := dilatedSymbol (R r) (e r) (scale r) k
  have hBounds : ∀ᵐ r ∂μ, R r ∈ Icc (1 / 2 : ℝ) 2 ∧ |e r| ≤ K ∧ lo ≤ scale r :=
    (ae_restrict_mem measurableSet_Ioc).mono fun r hr => hParams r (Ioc_subset_Icc_self hr)
  have hReg := contDiff_timeMultiplier_dilatedSymbol hlo hR.aemeasurable he.aemeasurable
    hScale.aemeasurable hBounds (↑(⊤ : ℕ∞))
  have hEq (k : ℝ) : cylindricalWindowPropagator R e scale s t k = timeMultiplier μ a k := by
    simp only [cylindricalWindowPropagator, timeMultiplier, integratedSymbol, μ, a,
      intervalIntegral.integral_of_le hst]
  let m (ξ : ℝ) := cylindricalWindowPropagator R e scale s t (2 * Real.pi * ξ)
  have hm : ContDiff ℝ (↑(⊤ : ℕ∞)) m := by
    have hArg : ContDiff ℝ (↑(⊤ : ℕ∞)) (fun ξ : ℝ => 2 * Real.pi * ξ) := by fun_prop
    dsimp only [m]
    simp_rw [hEq]
    exact hReg.comp hArg
  have hComp : HasCompactSupport (fun ξ => m ξ * φ ξ) := hφ.mul_left
  exact ⟨hComp.toSchwartzMap (hm.mul (φ.smooth ⊤)), rfl⟩

/-- The family of backward tests has a common integrable norm on the
closed time window. This applies to the forward Fourier convention at
the reflected spatial point used in the bilinear test. -/
theorem exists_backwardTest_L1_bound {K lo hi Q : ℝ} (hK : 0 ≤ K) (hlo : 0 < lo) (hhi : 0 < hi)
    (φ : 𝓢(ℝ, ℂ)) (hφ : HasCompactSupport (φ : ℝ → ℂ))
    (hSupport : tsupport (φ : ℝ → ℂ) ⊆ Icc (-Q) Q) :
    ∃ C > (0 : ℝ), ∀ {R e scale : ℝ → ℝ} {s t : ℝ}, s ≤ t → t - s ≤ 1 →
      Measurable R → Measurable e → Measurable scale →
      (∀ r ∈ Icc s t, R r ∈ Icc (1 / 2 : ℝ) 2 ∧ |e r| ≤ K ∧ scale r ∈ Icc lo hi) →
      ∀ r ∈ Icc s t, Integrable (fun x => backwardTest R e scale t φ r (-x)) ∧
        (∫ x, ‖backwardTest R e scale t φ r (-x)‖) ≤ C := by
  obtain ⟨C, hC, hTest⟩ := cylindricalWindow_lowCutoffKernel_L1 hK hlo hhi φ hφ hSupport
  refine ⟨C, hC, ?_⟩
  intro R e scale s t hst hLen hR he hScale hParams r hr
  have hParams' : ∀ᵐ q ∂volume.restrict (Ioc r t),
      R q ∈ Icc (1 / 2 : ℝ) 2 ∧ |e q| ≤ K ∧ scale q ∈ Icc lo hi :=
    (ae_restrict_mem measurableSet_Ioc).mono fun q hq => hParams q ⟨hr.1.trans hq.1.le, hq.2⟩
  obtain ⟨hI, hB⟩ := hTest hr.2 (by linarith only [hr.1, hLen]) hR.aemeasurable he.aemeasurable
    hScale.aemeasurable hParams'
  have hEq : (𝓕⁻ (fun ξ : ℝ => φ ξ * cylindricalWindowPropagator R e scale r t (2 * Real.pi * ξ))) =
      backwardTest R e scale t φ r := by rw [backwardTest]; congr 1; funext ξ; exact mul_comm _ _
  rw [hEq] at hI hB
  have hNeg := Measure.measurePreserving_neg (volume : Measure ℝ)
  refine ⟨hNeg.integrable_comp_of_integrable hI, ?_⟩
  have hNorm := hNeg.integral_comp (Homeomorph.neg ℝ).measurableEmbedding
    (fun x => ‖backwardTest R e scale t φ r x‖)
  exact hNorm.trans_le hB

end DropFormation.Manuscript.S05.WindowBackwardKernel
