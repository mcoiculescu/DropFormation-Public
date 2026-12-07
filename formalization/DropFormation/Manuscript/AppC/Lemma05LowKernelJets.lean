import DropFormation.Manuscript.AppC.Lemma05KernelJets

/-!
# Spatial derivatives of the low moving-window kernel

The angular-frequency factor for each spatial derivative preserves the
support of the enlarged low cutoff. The fixed-cutoff kernel bound thus
controls each derivative uniformly on the backward window.
-/

namespace DropFormation.Manuscript.AppC.Lemma05LowKernelJets

open Filter MeasureTheory Set
open scoped ContDiff FourierTransform SchwartzMap
open Lemma04DyadicMultiplier Lemma05CylinderAnalytic Lemma05CylinderKernel
open Lemma05CylinderPropagator Lemma05CylinderSymbol Lemma05KernelJets Lemma05TimeMultiplier

noncomputable section

/-- The exact low-frequency kernel and its spatial derivatives on the backward window. -/
theorem cylindricalWindowLowKernel_jet_bound {K lo hi : ℝ}
    (hK : 0 ≤ K) (hlo : 0 < lo) (hhi : 0 < hi) (j : ℕ) :
    ∃ C > 0, ∀ {R e scale : ℝ → ℝ} {s t : ℝ}, s ≤ t → t - s ≤ 1 →
      let μ := volume.restrict (Ioc s t)
      AEMeasurable R μ → AEMeasurable e μ → AEMeasurable scale μ →
      (∀ᵐ r ∂μ, R r ∈ Icc (1 / 2 : ℝ) 2 ∧ |e r| ≤ K ∧ scale r ∈ Icc lo hi) →
      let k := cylindricalWindowLowKernel R e scale s t
      ∃ κ : 𝓢(ℝ, ℂ), (κ : ℝ → ℂ) = k ∧ Integrable (iteratedDeriv j k) ∧
        (∫ x : ℝ, ‖iteratedDeriv j k x‖) ≤ C ∧
        iteratedDeriv j k =
          𝓕⁻ (fun ξ : ℝ => (2 * (Real.pi : ℂ) * Complex.I * (ξ : ℂ)) ^ j *
            (lineEnlargedLowCutoff ξ * cylindricalWindowPropagator R e scale s t
              (2 * Real.pi * ξ))) := by
  let χ := lineEnlargedLowCutoff
  let χj := frequencyJet χ j
  have hχs : tsupport (χ : ℝ → ℂ) ⊆ Icc (-4) 4 := lineEnlargedLowCutoff_support
  have hχjs : tsupport (χj : ℝ → ℂ) ⊆ Icc (-4) 4 :=
    (frequencyJet_tsupport_subset χ j).trans hχs
  have hχc : HasCompactSupport (χ : ℝ → ℂ) :=
    isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) hχs
  have hχjc : HasCompactSupport (χj : ℝ → ℂ) :=
    isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) hχjs
  obtain ⟨C, hC, hBound⟩ := cylindricalWindow_lowCutoffKernel_L1 hK hlo hhi χj hχjc hχjs
  refine ⟨C, hC, ?_⟩
  intro R e scale s t hst hLength
  dsimp only
  intro hR he hDilation hParams
  let μ := volume.restrict (Ioc s t)
  let p := cylindricalWindowPropagator R e scale s t
  have hpEq : p = timeMultiplier μ (fun r => dilatedSymbol (R r) (e r) (scale r)) := by
    funext k
    simp only [p, cylindricalWindowPropagator, timeMultiplier, integratedSymbol, μ,
      intervalIntegral.integral_of_le hst]
  have hp : ContDiff ℝ ∞ p := by
    rw [hpEq]
    exact contDiff_timeMultiplier_dilatedSymbol hlo hR he hDilation
      (hParams.mono fun _ hr => ⟨hr.1, hr.2.1, hr.2.2.1⟩) _
  have hComp : HasCompactSupport (fun ξ : ℝ => χ ξ * p (2 * Real.pi * ξ)) := hχc.mul_right
  have hSmooth : ContDiff ℝ ∞ (fun ξ : ℝ => χ ξ * p (2 * Real.pi * ξ)) :=
    (χ.smooth ⊤).mul (hp.comp (contDiff_const.mul contDiff_id))
  let q := hComp.toSchwartzMap hSmooth
  have hq : (q : ℝ → ℂ) = fun ξ => χ ξ * p (2 * Real.pi * ξ) := rfl
  let κ : 𝓢(ℝ, ℂ) := 𝓕⁻ q
  have hκ : (κ : ℝ → ℂ) = cylindricalWindowLowKernel R e scale s t := by
    change ((𝓕⁻ q : 𝓢(ℝ, ℂ)) : ℝ → ℂ) = 𝓕⁻ (fun ξ : ℝ => χ ξ * p (2 * Real.pi * ξ))
    rw [SchwartzMap.fourierInv_coe, hq]
  have hFourier : iteratedDeriv j (cylindricalWindowLowKernel R e scale s t) =
      𝓕⁻ (fun ξ : ℝ => (2 * (Real.pi : ℂ) * Complex.I * (ξ : ℂ)) ^ j *
        (lineEnlargedLowCutoff ξ * cylindricalWindowPropagator R e scale s t
          (2 * Real.pi * ξ))) := by
    rw [← hκ]
    change iteratedDeriv j ((𝓕⁻ q : 𝓢(ℝ, ℂ)) : ℝ → ℂ) = _
    rw [SchwartzMap.fourierInv_coe, iteratedDeriv_fourierInv_eq, hq]
  have hWeighted : (fun ξ : ℝ => χj ξ * p (2 * Real.pi * ξ)) =
      fun ξ : ℝ => (2 * (Real.pi : ℂ) * Complex.I * (ξ : ℂ)) ^ j *
        (lineEnlargedLowCutoff ξ * cylindricalWindowPropagator R e scale s t
          (2 * Real.pi * ξ)) := by
    funext ξ
    change frequencyJet χ j ξ * p (2 * Real.pi * ξ) = _
    rw [frequencyJet_apply, mul_assoc]
  obtain ⟨hInt, hL1⟩ := hBound hst hLength hR he hDilation hParams
  refine ⟨κ, hκ, ?_, ?_, hFourier⟩
  · rw [hFourier, ← hWeighted]
    exact hInt
  · rw [hFourier, ← hWeighted]
    exact hL1

end

end DropFormation.Manuscript.AppC.Lemma05LowKernelJets
