import DropFormation.Manuscript.AppC.Lemma05ForcingInput
import DropFormation.Manuscript.AppC.Lemma05LowKernelJets
import DropFormation.Manuscript.S07.Lemma03RealLineSynthesis
import Mathlib.Tactic.IntervalCases

/-!
# The low-frequency Duhamel term of Lemma C.5

The fixed low cutoff bounds all spatial kernel derivatives uniformly.
Measurability and the bounded interval justify taking these derivatives
inside the time integral.
-/

namespace DropFormation.Manuscript.AppC.Lemma05LowDuhamel

open Filter MeasureTheory Set
open scoped ContDiff ENNReal FourierTransform SchwartzMap
open AppD.Lemma01Convolution Lemma04DyadicMultiplier Lemma04LineBernstein Lemma05CylinderKernel
open Lemma05CylinderPropagator Lemma05ForcingInput Lemma05LowKernelJets
open Lemma05TimeMultiplier Lemma05WindowMeasurable
open S07.Lemma03RealLineSynthesis

noncomputable section

/-- The jth derivative kernel of the actual cylindrical low block. -/
def lowDerivativeKernel (R e scale : ℝ → ℝ) (s t : ℝ) (j : ℕ) : ℝ → ℂ :=
  𝓕⁻ (fun ξ : ℝ => (2 * (Real.pi : ℂ) * Complex.I * (ξ : ℂ)) ^ j *
    (lineEnlargedLowCutoff ξ * cylindricalWindowPropagator R e scale s t (2 * Real.pi * ξ)))

/-- The differentiated low forcing integral. -/
def lowDuhamelDerivative (R e scale : ℝ → ℝ) (s t : ℝ) (F : ℝ → ℝ → ℂ) (j : ℕ) (x : ℝ) : ℂ :=
  ∫ r in s..t, convolve (lowDerivativeKernel R e scale r t j) (F r) x

theorem lowDerivativeKernel_zero (R e scale : ℝ → ℝ) (s t : ℝ) :
    lowDerivativeKernel R e scale s t 0 = cylindricalWindowLowKernel R e scale s t := by
  simp only [lowDerivativeKernel, cylindricalWindowLowKernel, pow_zero, one_mul]

theorem measurable_lowDerivativeKernel {R e scale : ℝ → ℝ}
    (hR : Measurable R) (he : Measurable e) (hScale : Measurable scale) (t : ℝ) (j : ℕ) :
    Measurable (fun p : ℝ × ℝ => lowDerivativeKernel R e scale p.1 t j p.2) := by
  let χ (ξ : ℝ) := (2 * (Real.pi : ℂ) * Complex.I * (ξ : ℂ)) ^ j * lineEnlargedLowCutoff ξ
  have hχ : Continuous χ := by
    unfold χ
    exact ((continuous_const.mul Complex.continuous_ofReal).pow j).mul lineEnlargedLowCutoff.continuous
  unfold lowDerivativeKernel
  simpa only [χ, mul_assoc] using! measurable_cylindricalWindowCutoffKernel hR he hScale t hχ.measurable

/-- The low-frequency time integral and its next spatial derivative are bounded uniformly. -/
theorem exists_lowDuhamelDerivative_bound {K lo hi : ℝ}
    (hK : 0 ≤ K) (hlo : 0 < lo) (hhi : 0 < hi) (j : ℕ) :
    ∃ C > 0, ∀ {R e scale : ℝ → ℝ} {s t M : ℝ}, s ≤ t → t - s ≤ 1 → 0 ≤ M →
      Measurable R → Measurable e → Measurable scale →
      (∀ r ∈ Icc s t, R r ∈ Icc (1 / 2 : ℝ) 2 ∧ |e r| ≤ K ∧ scale r ∈ Icc lo hi) →
      ∀ {F : ℝ → ℝ → ℂ},
      Measurable (fun p : ℝ × ℝ => F p.1 p.2) →
      (∀ r ∈ Ioc s t, MemLp (F r) ∞ volume ∧ lpNorm (F r) ∞ volume ≤ M) →
      ∀ x : ℝ, HasDerivAt (lowDuhamelDerivative R e scale s t F j)
        (lowDuhamelDerivative R e scale s t F (j + 1) x) x ∧
        ‖lowDuhamelDerivative R e scale s t F j x‖ ≤ C * M := by
  obtain ⟨C, hC, hKernel⟩ := cylindricalWindowLowKernel_jet_bound hK hlo hhi j
  obtain ⟨C', hC', hKernel'⟩ := cylindricalWindowLowKernel_jet_bound hK hlo hhi (j + 1)
  refine ⟨C, hC, ?_⟩
  intro R e scale s t M hst hLength hM hR he hScale hParams F hF hBound x
  let μ := volume.restrict (Ioc s t)
  let J (i : ℕ) (r y : ℝ) := convolve (lowDerivativeKernel R e scale r t i) (F r) y
  have hMeas (i : ℕ) (y : ℝ) : AEStronglyMeasurable (fun r => J i r y) μ := by
    have hJoint : Measurable (fun p : ℝ × ℝ => J i p.1 p.2) :=
      measurable_windowConvolution (U := fun r => lowDerivativeKernel R e scale r t i)
        (F := F) (measurable_lowDerivativeKernel hR he hScale t i) hF
    have hFixed : Measurable (fun r : ℝ => (r, y)) := measurable_id.prodMk measurable_const
    exact (hJoint.comp hFixed).aestronglyMeasurable
  have hWindow {r : ℝ} (hr : r ∈ Ioc s t) :
      ∀ᵐ q ∂volume.restrict (Ioc r t), R q ∈ Icc (1 / 2 : ℝ) 2 ∧ |e q| ≤ K ∧ scale q ∈ Icc lo hi :=
    (ae_restrict_mem measurableSet_Ioc).mono fun q hq => hParams q ⟨hr.1.le.trans hq.1.le, hq.2⟩
  have hDt {r : ℝ} (hr : r ∈ Ioc s t) : t - r ≤ 1 := by linarith only [hLength, hr.1]
  have hPoint {i : ℕ} {B : ℝ} (hB : 0 ≤ B) {r : ℝ} (hr : r ∈ Ioc s t) (y : ℝ)
      (hI : Integrable (lowDerivativeKernel R e scale r t i))
      (hN : (∫ z : ℝ, ‖lowDerivativeKernel R e scale r t i z‖) ≤ B) :
      ‖J i r y‖ ≤ B * M := by
    obtain ⟨hMem, hNorm⟩ := hBound r hr
    exact (convolution_exists_and_point_bound hI hMem y).2.trans
      (mul_le_mul hN hNorm lpNorm_nonneg hB)
  have hDerivBounds : ∀ᵐ r ∂μ, ∀ y, HasDerivAt (J j r) (J (j + 1) r y) y ∧
      ‖J j r y‖ ≤ C * M ∧ ‖J (j + 1) r y‖ ≤ C' * M := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    intro y
    obtain ⟨κ, hκ, hI, hN, hEq⟩ := hKernel hr.2 (hDt hr)
      hR.aemeasurable he.aemeasurable hScale.aemeasurable (hWindow hr)
    obtain ⟨_, _, hI', hN', hEq'⟩ := hKernel' hr.2 (hDt hr)
      hR.aemeasurable he.aemeasurable hScale.aemeasurable (hWindow hr)
    change _ = lowDerivativeKernel R e scale r t j at hEq
    change _ = lowDerivativeKernel R e scale r t (j + 1) at hEq'
    have hκj : (kernelJet κ j : ℝ → ℂ) = lowDerivativeKernel R e scale r t j := by
      rw [kernelJet_coe, hκ, hEq]
    have hκj' : (kernelJet κ (j + 1) : ℝ → ℂ) = lowDerivativeKernel R e scale r t (j + 1) := by
      rw [kernelJet_coe, hκ, hEq']
    let f := (hBound r hr).1.toLp (F r)
    have hf : (f : ℝ → ℂ) =ᵐ[volume] F r := (hBound r hr).1.coeFn_toLp
    have hConv (Q : ℝ → ℂ) : convolve Q f = convolve Q (F r) :=
      convolution_congr (ContinuousLinearMap.mul ℂ ℂ) EventuallyEq.rfl hf
    have h := hasDerivAt_convolve_schwartz (kernelJet κ j) f y
    change HasDerivAt (convolve (kernelJet κ j : ℝ → ℂ) f)
      (convolve (kernelJet κ (j + 1) : ℝ → ℂ) f y) y at h
    simp only [hκj, hκj', hConv] at h
    rw [hEq] at hI hN
    rw [hEq'] at hI' hN'
    exact ⟨h, hPoint hC.le hr y hI hN, hPoint hC'.le hr y hI' hN'⟩
  have hd := (integratedSymbol_hasDerivAt (hMeas j)
    (fun y => ⟨C * M, hDerivBounds.mono fun _ hr => (hr y).2.1⟩)
    (hMeas (j + 1)) (hDerivBounds.mono fun _ hr y => (hr y).1)
    (hDerivBounds.mono fun _ hr y => (hr y).2.2) x).2
  have hLen : μ.real univ = t - s := by
    dsimp only [μ]
    rw [measureReal_restrict_apply_univ, Real.volume_real_Ioc_of_le hst]
  unfold lowDuhamelDerivative
  simp only [intervalIntegral.integral_of_le hst]
  refine ⟨hd, ?_⟩
  calc
    _ ≤ (C * M) * μ.real univ :=
      norm_integral_le_of_norm_le_const (hDerivBounds.mono fun _ hr => (hr x).2.1)
    _ ≤ _ := mul_le_of_le_one_right (mul_nonneg hC.le hM) (hLen.trans_le hLength)

/-- The physical low Duhamel term, with the input localized by the fixed low cutoff. -/
def cylindricalWindowLowDuhamel (R e scale : ℝ → ℝ) (s t : ℝ) (F : ℝ → ℝ → ℝ) : ℝ → ℂ :=
  fun x => ∫ r in s..t, convolve (cylindricalWindowLowKernel R e scale r t) (lineLowBlock (F r)) x

/-- The actual low Duhamel block has the same C^(1+σ) bound as the high sum. -/
theorem cylindricalWindowLowDuhamel_holder {K lo hi σ : ℝ}
    (hK : 0 ≤ K) (hlo : 0 < lo) (hhi : 0 < hi) (hσ : 0 < σ) (hσ₁ : σ < 1) :
    ∃ C > 0, ∀ {R e scale : ℝ → ℝ} {s t : ℝ}, s ≤ t → t - s ≤ 1 →
      Measurable R → Measurable e → Measurable scale →
      (∀ r ∈ Icc s t, R r ∈ Icc (1 / 2 : ℝ) 2 ∧ |e r| ≤ K ∧ scale r ∈ Icc lo hi) →
      ∀ {F : ℝ → ℝ → ℝ} {H : ℝ}, 0 ≤ H →
      (∀ x, Measurable (fun r => F r x)) →
      (∀ r x, |F r x| ≤ H) → (∀ r x y, |F r x - F r y| ≤ H * |x - y| ^ σ) →
      let u := cylindricalWindowLowDuhamel R e scale s t F
      ContDiff ℝ 1 u ∧ (∀ j ≤ (1 : ℕ), ∀ x, ‖iteratedDeriv j u x‖ ≤ C * H) ∧
        (∀ x y, ‖deriv u x - deriv u y‖ ≤ (C * H) * |x - y| ^ σ) := by
  obtain ⟨C₀, hC₀, hEst₀⟩ := exists_lowDuhamelDerivative_bound hK hlo hhi 0
  obtain ⟨C₁, _, hEst₁⟩ := exists_lowDuhamelDerivative_bound hK hlo hhi 1
  obtain ⟨C₂, _, hEst₂⟩ := exists_lowDuhamelDerivative_bound hK hlo hhi 2
  let B₀ := max C₀ (max C₁ C₂)
  let L := ∫ y : ℝ, ‖𝓕⁻ (lineLowCutoff : ℝ → ℂ) y‖
  have hB₀ : 0 < B₀ := hC₀.trans_le (le_max_left _ _)
  have hL : 0 ≤ L := integral_nonneg fun _ => norm_nonneg _
  let C := 1 + 2 * B₀ * L
  refine ⟨C, by dsimp only [C]; positivity, ?_⟩
  intro R e scale s t hst hLength hR he hScale hParams F H hH hTime hBound hHolder
  let f (r : ℝ) := lineLowBlock (F r)
  let g (j : ℕ) := lowDuhamelDerivative R e scale s t f j
  let u := cylindricalWindowLowDuhamel R e scale s t F
  let M := L * H
  let B := B₀ * M
  have hM : 0 ≤ M := mul_nonneg hL hH
  have hB : 0 ≤ B := mul_nonneg hB₀.le hM
  have hSpace (r : ℝ) : Continuous (F r) := continuous_of_spatialHolder hσ hH (hHolder r)
  have hf := measurable_lineLowBlock hSpace hTime
  have hF : ∀ r ∈ Ioc s t, MemLp (f r) ∞ volume ∧ lpNorm (f r) ∞ volume ≤ M := by
    intro r _
    obtain ⟨hMem, hNorm, _⟩ := lineLowBlock_bounds (hSpace r) hH (hBound r)
    exact ⟨hMem, hNorm⟩
  have hG (x : ℝ) : HasDerivAt (g 0) (g 1 x) x ∧ ‖g 0 x‖ ≤ C₀ * M :=
    hEst₀ hst hLength hM hR he hScale hParams hf hF x
  have hG' (x : ℝ) : HasDerivAt (g 1) (g 2 x) x ∧ ‖g 1 x‖ ≤ C₁ * M :=
    hEst₁ hst hLength hM hR he hScale hParams hf hF x
  have hG'' (x : ℝ) : ‖g 2 x‖ ≤ C₂ * M :=
    (hEst₂ hst hLength hM hR he hScale hParams hf hF x).2
  have hU : g 0 = u := by
    funext x
    simp only [g, lowDuhamelDerivative, lowDerivativeKernel_zero, u, cylindricalWindowLowDuhamel, f]
  have hD (x : ℝ) : HasDerivAt u (g 1 x) x := by rw [← hU]; exact (hG x).1
  have hDeriv : deriv u = g 1 := funext fun x => (hD x).deriv
  have hG'able : Differentiable ℝ (g 1) := fun x => (hG' x).1.differentiableAt
  have hCont : ContDiff ℝ 1 u := contDiff_one_iff_deriv.2
    ⟨fun x => (hD x).differentiableAt, by rw [hDeriv]; exact hG'able.continuous⟩
  have hFirst (x : ℝ) : ‖g 1 x‖ ≤ B := (hG' x).2.trans
    (mul_le_mul_of_nonneg_right ((le_max_left C₁ C₂).trans (le_max_right C₀ _)) hM)
  have hSlope (x : ℝ) : ‖deriv (g 1) x‖ ≤ B * 1 := by
    rw [(hG' x).1.deriv, mul_one]
    exact (hG'' x).trans (mul_le_mul_of_nonneg_right ((le_max_right C₁ C₂).trans (le_max_right C₀ _)) hM)
  have hLimit : 2 * B ≤ C * H := by dsimp only [B, M, C]; nlinarith only [hH]
  refine ⟨hCont, ?_, ?_⟩
  · intro j hj x
    apply le_trans _ ((show B ≤ 2 * B by linarith).trans hLimit)
    interval_cases j
    · rw [iteratedDeriv_zero]
      change ‖u x‖ ≤ B
      rw [← hU]
      exact (hG x).2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hM)
    · rw [iteratedDeriv_one, hDeriv]
      exact hFirst x
  · intro x y
    rw [hDeriv]
    have hMin : min 1 |x - y| ≤ |x - y| ^ σ := by
      by_cases hxy : |x - y| ≤ 1
      · exact (min_le_right _ _).trans (Real.self_le_rpow_of_le_one (abs_nonneg _) hxy hσ₁.le)
      · exact (min_le_left _ _).trans (Real.one_le_rpow (le_of_not_ge hxy) hσ.le)
    calc
      _ ≤ (2 * B) * min 1 |x - y| := by
        simpa only [one_mul] using norm_sub_le_dyadic_of_jet_and_slope hB zero_le_one hG'able hFirst hSlope x y
      _ ≤ (2 * B) * |x - y| ^ σ := mul_le_mul_of_nonneg_left hMin (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_right hLimit (Real.rpow_nonneg (abs_nonneg _) _)

end

end DropFormation.Manuscript.AppC.Lemma05LowDuhamel
