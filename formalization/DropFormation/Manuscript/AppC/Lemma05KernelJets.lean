import DropFormation.Manuscript.AppC.Lemma04LineBernstein
import DropFormation.Manuscript.AppC.Lemma05CylinderKernel
import Mathlib.Analysis.Fourier.FourierTransformDeriv

/-!
# Spatial derivatives of the high moving-window kernel

A derivative multiplies the frequency cutoff by its angular frequency.
The fixed cutoff absorbs this weight after dilation, leaving one power
of the block scale for each derivative.
-/

namespace DropFormation.Manuscript.AppC.Lemma05KernelJets

open Filter MeasureTheory Set
open scoped ContDiff ENNReal FourierTransform SchwartzMap
open AppD.Lemma01Convolution
open Lemma04DyadicMultiplier Lemma04LineBernstein Lemma05CylinderAnalytic
open Lemma05CylinderKernel Lemma05CylinderPropagator Lemma05CylinderSymbol
open Lemma05TimeConvolution Lemma05TimeMultiplier S07.Lemma03DyadicCutoff

noncomputable section

/-- The cutoff weighted by the Fourier symbol of the spatial derivative. -/
def frequencyJet (q : 𝓢(ℝ, ℂ)) (j : ℕ) : 𝓢(ℝ, ℂ) :=
  𝓕 (kernelJet (𝓕⁻ q) j)

theorem frequencyJet_apply (q : 𝓢(ℝ, ℂ)) (j : ℕ) (ξ : ℝ) :
    frequencyJet q j ξ = (2 * (Real.pi : ℂ) * Complex.I * (ξ : ℂ)) ^ j * q ξ := by
  let k : 𝓢(ℝ, ℂ) := 𝓕⁻ q
  have hInt (n : ℕ) (_ : (n : ℕ∞) ≤ j) : Integrable (iteratedDeriv n (k : ℝ → ℂ)) := by
    rw [← kernelJet_coe]
    exact (kernelJet k n).integrable
  have hDeriv : 𝓕 (iteratedDeriv j (k : ℝ → ℂ)) =
      fun x : ℝ => (2 * (Real.pi : ℂ) * Complex.I * (x : ℂ)) ^ j •
        𝓕 (k : ℝ → ℂ) x :=
    Real.fourier_iteratedDeriv (k.smooth j) hInt le_rfl
  change (𝓕 (kernelJet k j) : 𝓢(ℝ, ℂ)) ξ = _
  rw [SchwartzMap.fourier_coe, kernelJet_coe, hDeriv]
  change (2 * (Real.pi : ℂ) * Complex.I * (ξ : ℂ)) ^ j • 𝓕 (k : ℝ → ℂ) ξ = _
  rw [← SchwartzMap.fourier_coe]
  dsimp only [k]
  rw [FourierTransform.fourier_fourierInv_eq, smul_eq_mul]

/-- The exact inverse-Fourier formula for a spatial derivative. -/
theorem iteratedDeriv_fourierInv_eq (q : 𝓢(ℝ, ℂ)) (j : ℕ) :
    iteratedDeriv j (𝓕⁻ (q : ℝ → ℂ)) =
      𝓕⁻ (fun ξ : ℝ => (2 * (Real.pi : ℂ) * Complex.I * (ξ : ℂ)) ^ j * q ξ) := by
  calc
    _ = (kernelJet (𝓕⁻ q) j : ℝ → ℂ) := by
      rw [kernelJet_coe, SchwartzMap.fourierInv_coe]
    _ = ((𝓕⁻ (frequencyJet q j) : 𝓢(ℝ, ℂ)) : ℝ → ℂ) := by
      rw [frequencyJet, FourierTransform.fourierInv_fourier_eq]
    _ = _ := by
      rw [SchwartzMap.fourierInv_coe,
        show (frequencyJet q j : ℝ → ℂ) = _ from funext (frequencyJet_apply q j)]

theorem frequencyJet_tsupport_subset (q : 𝓢(ℝ, ℂ)) (j : ℕ) :
    tsupport (frequencyJet q j : ℝ → ℂ) ⊆ tsupport (q : ℝ → ℂ) := by
  rw [show (frequencyJet q j : ℝ → ℂ) =
      fun ξ : ℝ => (2 * (Real.pi : ℂ) * Complex.I * (ξ : ℂ)) ^ j * q ξ from
    funext (frequencyJet_apply q j)]
  exact tsupport_mul_subset_right

private theorem exists_scaledFrequencyProduct (χ : 𝓢(ℝ, ℂ))
    (hs : tsupport (χ : ℝ → ℂ) ⊆ Icc (-5) 5)
    {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) {N : ℝ} (hN : 0 < N) :
    ∃ q : 𝓢(ℝ, ℂ), (q : ℝ → ℂ) = fun ξ => χ (ξ / N) * f ξ := by
  have hχ : HasCompactSupport (fun ξ : ℝ => χ (ξ / N)) := by
    apply HasCompactSupport.of_support_subset_isCompact
      (K := Icc (-(5 * N)) (5 * N)) isCompact_Icc
    intro ξ hξ
    have hMem : ξ / N ∈ Function.support (χ : ℝ → ℂ) := hξ
    have hb : |ξ / N| ≤ 5 := abs_le.mpr (hs (subset_tsupport _ hMem))
    rw [abs_div, abs_of_pos hN] at hb
    exact abs_le.mp ((div_le_iff₀ hN).mp hb)
  have hCompact : HasCompactSupport (fun ξ : ℝ => χ (ξ / N) * f ξ) := hχ.mul_right
  exact ⟨hCompact.toSchwartzMap (((χ.smooth ⊤).comp (contDiff_id.div_const N)).mul hf), rfl⟩

/-- With cutoff argument ξ/N, the jth spatial derivative contributes N^j. -/
theorem kernelJet_inverse_of_scaledCutoff {N : ℝ} (hN : 0 < N) (j : ℕ)
    (χ q qj : 𝓢(ℝ, ℂ)) {f : ℝ → ℂ}
    (hq : ∀ ξ : ℝ, q ξ = χ (ξ / N) * f ξ)
    (hqj : ∀ ξ : ℝ, qj ξ = frequencyJet χ j (ξ / N) * f ξ) :
    kernelJet (𝓕⁻ q) j = (N ^ j : ℝ) • (𝓕⁻ qj : 𝓢(ℝ, ℂ)) := by
  have hFreq : frequencyJet q j = (N ^ j : ℝ) • qj := by
    ext ξ
    change frequencyJet q j ξ = (N ^ j : ℝ) • qj ξ
    rw [frequencyJet_apply, hq, hqj, frequencyJet_apply, Complex.real_smul,
      Complex.ofReal_pow]
    have hScale : (N : ℂ) * ((ξ / N : ℝ) : ℂ) = (ξ : ℂ) := by
      rw [← Complex.ofReal_mul, mul_div_cancel₀ _ hN.ne']
    have hAngular : 2 * (Real.pi : ℂ) * Complex.I * (ξ : ℂ) =
        (N : ℂ) * (2 * (Real.pi : ℂ) * Complex.I * ((ξ / N : ℝ) : ℂ)) := by
      rw [← hScale]
      ring
    rw [hAngular, mul_pow]
    ring
  have hInv := congrArg (fun p : 𝓢(ℝ, ℂ) => (𝓕⁻ p : 𝓢(ℝ, ℂ))) hFreq
  simpa only [frequencyJet, FourierTransform.fourierInv_fourier_eq,
    FourierTransform.fourierInv_smul] using hInv

/-- The actual enlarged high kernel has Schwartz jets with the C.5 time envelope. -/
theorem cylindricalWindowHighKernel_jet_bound {K lo hi : ℝ}
    (hK : 0 ≤ K) (hlo : 0 < lo) (hhi : 0 < hi) (j : ℕ) :
    ∃ C > 0, ∃ c > 0, ∀ {R e scale : ℝ → ℝ} {s t : ℝ}, s ≤ t → t - s ≤ 1 →
      let μ := volume.restrict (Ioc s t)
      AEMeasurable R μ → AEMeasurable e μ → AEMeasurable scale μ →
      (∀ᵐ r ∂μ, R r ∈ Icc (1 / 2 : ℝ) 2 ∧ |e r| ≤ K ∧ scale r ∈ Icc lo hi) →
      ∀ N : ℝ, 0 < N →
        let k := cylindricalWindowHighKernel R e scale s t N
        ∃ κ : 𝓢(ℝ, ℂ), (κ : ℝ → ℂ) = k ∧ Integrable (iteratedDeriv j k) ∧
          (∫ x : ℝ, ‖iteratedDeriv j k x‖) ≤ C * N ^ j * annularTimeWeight c N (t - s) ∧
          iteratedDeriv j k =
            𝓕⁻ (fun ξ : ℝ => (2 * (Real.pi : ℂ) * Complex.I * (ξ : ℂ)) ^ j *
              ((enlarged (ξ / N) : ℂ) * cylindricalWindowPropagator R e scale s t
                (2 * Real.pi * ξ))) := by
  let χ := lineEnlargedHighCutoff 1 one_pos
  let χj := frequencyJet χ j
  have hχs := lineEnlargedHighCutoff_support
  have hχjs := (frequencyJet_tsupport_subset χ j).trans hχs
  have hχI : tsupport (χ : ℝ → ℂ) ⊆ Icc (-5) 5 :=
    fun _ hx => abs_le.mp (hχs hx).2
  have hχjI : tsupport (χj : ℝ → ℂ) ⊆ Icc (-5) 5 :=
    (frequencyJet_tsupport_subset χ j).trans hχI
  have hχjc : HasCompactSupport (χj : ℝ → ℂ) :=
    isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) hχjI
  obtain ⟨C, hC, c, hc, hBound⟩ := cylindricalWindow_annularKernel_L1 hK hlo hhi χj hχjc hχjs
  refine ⟨C, hC, c, hc, ?_⟩
  intro R e scale s t hst hLength
  dsimp only
  intro hR he hDilation hParams N hN
  let μ := volume.restrict (Ioc s t)
  let p := cylindricalWindowPropagator R e scale s t
  let f (ξ : ℝ) := p (2 * Real.pi * ξ)
  have hpEq : p = timeMultiplier μ (fun r => dilatedSymbol (R r) (e r) (scale r)) := by
    funext k
    simp only [p, cylindricalWindowPropagator, timeMultiplier, integratedSymbol, μ,
      intervalIntegral.integral_of_le hst]
  have hp : ContDiff ℝ ∞ p := by
    rw [hpEq]
    exact contDiff_timeMultiplier_dilatedSymbol hlo hR he hDilation
      (hParams.mono fun _ hr => ⟨hr.1, hr.2.1, hr.2.2.1⟩) _
  have hf : ContDiff ℝ ∞ f := hp.comp (contDiff_const.mul contDiff_id)
  obtain ⟨q, hq⟩ := exists_scaledFrequencyProduct χ hχI hf hN
  obtain ⟨qj, hqj⟩ := exists_scaledFrequencyProduct χj hχjI hf hN
  let κ : 𝓢(ℝ, ℂ) := 𝓕⁻ q
  have hPhysicalFrequency : (q : ℝ → ℂ) =
      fun ξ : ℝ => (enlarged (ξ / N) : ℂ) *
        cylindricalWindowPropagator R e scale s t (2 * Real.pi * ξ) := by
    have hCut : ∀ x : ℝ, χ x = (enlarged x : ℂ) := by
      intro x
      change (enlarged (x / 1) : ℂ) = _
      rw [div_one]
    rw [hq]
    simp only [hCut, f, p]
  have hκ : (κ : ℝ → ℂ) = cylindricalWindowHighKernel R e scale s t N := by
    dsimp only [κ]
    rw [SchwartzMap.fourierInv_coe, hPhysicalFrequency, cylindricalWindowHighKernel]
  have hJet : kernelJet κ j = (N ^ j : ℝ) • (𝓕⁻ qj : 𝓢(ℝ, ℂ)) :=
    kernelJet_inverse_of_scaledCutoff hN j χ q qj (congrFun hq) (congrFun hqj)
  obtain ⟨_, hNorm⟩ := hBound hst hLength hR he hDilation hParams N hN
  have hKernelNorm : (∫ x : ℝ, ‖(𝓕⁻ qj : 𝓢(ℝ, ℂ)) x‖) ≤
      C * annularTimeWeight c N (t - s) := by
    simpa only [SchwartzMap.fourierInv_coe, hqj, f, p] using hNorm
  refine ⟨κ, hκ, ?_, ?_, ?_⟩
  · rw [← hκ, ← kernelJet_coe]
    exact (kernelJet κ j).integrable
  · rw [← hκ, ← kernelJet_coe]
    simp only [hJet, smul_apply, norm_smul,
      Real.norm_of_nonneg (pow_nonneg hN.le j), integral_const_mul]
    exact (mul_le_mul_of_nonneg_left hKernelNorm (pow_nonneg hN.le j)).trans_eq (by ring)
  · rw [← hκ]
    dsimp only [κ]
    rw [SchwartzMap.fourierInv_coe, iteratedDeriv_fourierInv_eq, hPhysicalFrequency]

/-- The homogeneous propagator preserves the high-block bound for each spatial jet. -/
theorem cylindricalWindowHighConvolution_jet_le {K lo hi : ℝ}
    (hK : 0 ≤ K) (hlo : 0 < lo) (hhi : 0 < hi) (j : ℕ) :
    ∃ C > 0, ∀ {R e scale : ℝ → ℝ} {s t : ℝ}, s ≤ t → t - s ≤ 1 →
      let μ := volume.restrict (Ioc s t)
      AEMeasurable R μ → AEMeasurable e μ → AEMeasurable scale μ →
      (∀ᵐ r ∂μ, R r ∈ Icc (1 / 2 : ℝ) 2 ∧ |e r| ≤ K ∧ scale r ∈ Icc lo hi) →
      ∀ {f : ℝ → ℂ}, MemLp f ∞ volume → ∀ N : ℝ, 0 < N → ∀ x : ℝ,
        ‖iteratedDeriv j (convolve (cylindricalWindowHighKernel R e scale s t N) f) x‖ ≤
          C * N ^ j * lpNorm f ∞ volume := by
  obtain ⟨B, hB, c, hc, hJet⟩ := cylindricalWindowHighKernel_jet_bound hK hlo hhi j
  refine ⟨B * (1 + 1 / c), by positivity, ?_⟩
  intro R e scale s t hst hLength
  dsimp only
  intro hR he hScale hParams f hf N hN x
  let k := cylindricalWindowHighKernel R e scale s t N
  obtain ⟨κ, hκ, hI, hNorm, _⟩ := hJet hst hLength hR he hScale hParams N hN
  let g := hf.toLp f
  have hEq (Q : ℝ → ℂ) : convolve Q g = convolve Q f :=
    convolution_congr (ContinuousLinearMap.mul ℂ ℂ) EventuallyEq.rfl hf.coeFn_toLp
  have hDiff : iteratedDeriv j (convolve k f) = convolve (iteratedDeriv j k) f := by
    have h := iteratedDeriv_convolve_schwartz κ g j
    rw [kernelJet_coe, hκ, hEq, hEq] at h
    exact h
  rw [hDiff]
  have hEnvelope := annularTimeWeight_le_uniform hc hN.le (sub_nonneg.mpr hst)
  calc
    _ ≤ (∫ y, ‖iteratedDeriv j k y‖) * lpNorm f ∞ volume :=
      (convolution_exists_and_point_bound hI hf x).2
    _ ≤ ((B * N ^ j) * (1 + 1 / c)) * lpNorm f ∞ volume :=
      mul_le_mul_of_nonneg_right
        (hNorm.trans (mul_le_mul_of_nonneg_left hEnvelope (mul_nonneg hB.le (pow_nonneg hN.le _))))
        lpNorm_nonneg
    _ = _ := by ring

end

end DropFormation.Manuscript.AppC.Lemma05KernelJets
