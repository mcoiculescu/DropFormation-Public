import DropFormation.Manuscript.AppC.Lemma04LineHolderReconstruction
import DropFormation.Manuscript.AppC.Lemma05Homogeneous
import DropFormation.Manuscript.AppC.Lemma05Duhamel
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Reconstructing the window evolution from compact frequency tests

A dyadic block of the terminal profile is determined by testing against the
corresponding compactly supported frequency cutoff. In that test, the two
convolution kernels contribute their exact product symbol. Summing the blocks
recovers the homogeneous profile and the time-integrated forcing of Lemma C.5.
-/

namespace DropFormation.Manuscript.S05.WindowBackwardSynthesis

open Filter MeasureTheory Set
open scoped ContDiff Convolution ENNReal FourierTransform Interval SchwartzMap
open AppC.Lemma04DyadicMultiplier AppC.Lemma04LineHolderReconstruction
open AppC.Lemma04LineReconstruction AppC.Lemma05CylinderAnalytic
open AppC.Lemma05CylinderKernel AppC.Lemma05CylinderPropagator
open AppC.Lemma05Duhamel AppC.Lemma05ForcingInput AppC.Lemma05HighSynthesis
open AppC.Lemma05Homogeneous AppC.Lemma05HomogeneousHigh AppC.Lemma05HomogeneousLow
open AppC.Lemma05LowDuhamel AppC.Lemma05TimeMultiplier AppC.Lemma05WindowMeasurable
open AppD.Lemma01Convolution AppD.Lemma01ConvolutionPairing
open S07.Lemma03DyadicCutoff S07.Lemma03DyadicHolder S07.Lemma03LineDyadicHolder

noncomputable section

/-- Frequencies for the real-line Fourier transform carry the angular
conversion in the cylinder symbol. -/
def windowFrequency (R e scale : ℝ → ℝ) (r t ξ : ℝ) : ℂ :=
  cylindricalWindowPropagator R e scale r t (2 * Real.pi * ξ)

private theorem windowFrequency_contDiff {K lo : ℝ} {R e scale : ℝ → ℝ} {r t : ℝ}
    (hlo : 0 < lo) (hrt : r ≤ t) (hR : Measurable R) (he : Measurable e)
    (hscale : Measurable scale)
    (hParams : ∀ u ∈ Icc r t, R u ∈ Icc (1 / 2 : ℝ) 2 ∧ |e u| ≤ K ∧ lo ≤ scale u) :
    ContDiff ℝ ∞ (windowFrequency R e scale r t) := by
  let μ := (volume : Measure ℝ).restrict (Ioc r t)
  have hPar : ∀ᵐ u ∂μ, R u ∈ Icc (1 / 2 : ℝ) 2 ∧ |e u| ≤ K ∧ lo ≤ scale u :=
    (ae_restrict_mem measurableSet_Ioc).mono fun u hu => hParams u ⟨hu.1.le, hu.2⟩
  have hP := contDiff_timeMultiplier_dilatedSymbol hlo hR.aemeasurable he.aemeasurable
    hscale.aemeasurable hPar ∞
  have hEq : windowFrequency R e scale r t =
      (timeMultiplier μ (fun u => AppC.Lemma05CylinderSymbol.dilatedSymbol (R u) (e u) (scale u))) ∘
        (fun ξ : ℝ => (2 * Real.pi) * ξ) := by
    funext ξ
    simp only [windowFrequency, cylindricalWindowPropagator, Function.comp_apply,
      timeMultiplier, integratedSymbol, μ, intervalIntegral.integral_of_le hrt]
  rw [hEq]
  exact hP.comp (contDiff_const.mul contDiff_id)

private theorem dyadicCutoff_hasCompactSupport (n : ℕ) :
    HasCompactSupport (lineDyadicCutoff n : ℝ → ℂ) := by
  cases n with
  | zero =>
      apply HasCompactSupport.of_support_subset_isCompact (K := Icc (-2 : ℝ) 2) isCompact_Icc
      intro ξ hξ
      apply abs_le.mp
      by_contra! h
      apply hξ
      change (low (ξ / 1) : ℂ) = 0
      simp [low_eq_zero h.le]
  | succ n =>
      let N : ℝ := 2 ^ n
      have hN : 0 < N := by dsimp only [N]; positivity
      apply HasCompactSupport.of_support_subset_isCompact (K := Icc (-(4 * N)) (4 * N)) isCompact_Icc
      intro ξ hξ
      apply abs_le.mp
      by_contra! h
      have hξ' : 4 ≤ |ξ / N| := by
        rw [abs_div, abs_of_pos hN]
        exact (le_div_iff₀ hN).2 h.le
      apply hξ
      change (high (ξ / N) : ℂ) = 0
      simp [high_eq_zero_of_ge hξ']

private theorem enlarged_hasCompactSupport (n : ℕ) :
    HasCompactSupport (lineDyadicEnlargedCutoff n : ℝ → ℂ) := by
  cases n with
  | zero =>
      exact isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) lineEnlargedLowCutoff_support
  | succ n =>
      let N : ℝ := 2 ^ n
      have hN : 0 < N := by dsimp only [N]; positivity
      apply HasCompactSupport.of_support_subset_isCompact (K := Icc (-(5 * N)) (5 * N)) isCompact_Icc
      intro ξ hξ
      apply abs_le.mp
      by_contra! h
      have hz : 5 ≤ |ξ / N| := by
        rw [abs_div, abs_of_pos hN]
        exact (le_div_iff₀ hN).2 h.le
      apply hξ
      change (enlarged (ξ / N) : ℂ) = 0
      rcases le_abs.mp hz with hh | hh
      · simp [enlarged, positiveCutoff_eq_zero_of_ge hh,
          positiveCutoff_eq_zero_of_le (show -(ξ / N) ≤ 1 / 2 by linarith only [hh])]
      · simp [enlarged, positiveCutoff_eq_zero_of_ge hh,
          positiveCutoff_eq_zero_of_le (show ξ / N ≤ 1 / 2 by linarith only [hh])]

private def dyadicTest (n : ℕ) (φ : 𝓢(ℝ, ℂ)) : 𝓢(ℝ, ℂ) :=
  SchwartzMap.smulLeftCLM ℂ (lineDyadicCutoff n : ℝ → ℂ) φ

private theorem dyadicTest_apply (n : ℕ) (φ : 𝓢(ℝ, ℂ)) (ξ : ℝ) :
    dyadicTest n φ ξ = lineDyadicCutoff n ξ * φ ξ := by
  rw [dyadicTest, SchwartzMap.smulLeftCLM_apply_apply (lineDyadicCutoff n).hasTemperateGrowth,
    smul_eq_mul]

private theorem dyadicTest_hasCompactSupport (n : ℕ) (φ : 𝓢(ℝ, ℂ)) :
    HasCompactSupport (dyadicTest n φ : ℝ → ℂ) := by
  rw [show (dyadicTest n φ : ℝ → ℂ) = (lineDyadicCutoff n : ℝ → ℂ) * (φ : ℝ → ℂ) from
    funext (dyadicTest_apply n φ)]
  exact (dyadicCutoff_hasCompactSupport n).mul_right

private def windowCutoffSymbol (R e scale : ℝ → ℝ) (r t : ℝ) (n : ℕ) : ℝ → ℂ :=
  (lineDyadicEnlargedCutoff n : ℝ → ℂ) * windowFrequency R e scale r t

private def windowCutoffKernel (R e scale : ℝ → ℝ) (r t : ℝ) (n : ℕ) : ℝ → ℂ :=
  𝓕⁻ (windowCutoffSymbol R e scale r t n)

private def windowCutoffInput (n : ℕ) (f : ℝ → ℝ) : ℝ → ℂ :=
  convolve (𝓕⁻ (lineDyadicCutoff n : ℝ → ℂ)) (fun x => (f x : ℂ))

private theorem windowCutoffInput_succ (n : ℕ) (f : ℝ → ℝ) :
    windowCutoffInput (n + 1) f = lineHighBlock ((2 : ℝ) ^ n) f := by
  funext x
  exact (lineHighBlock_eq_inverseFourier_convolution (N := (2 : ℝ) ^ n) (by positivity) f x).symm

/-- One block of the physical C.5 convolution at the given time lag. -/
def windowEvolutionBlock (R e scale : ℝ → ℝ) (r t : ℝ) (f : ℝ → ℝ) (n : ℕ) : ℝ → ℂ :=
  convolve (windowCutoffKernel R e scale r t n) (windowCutoffInput n f)

@[simp] theorem windowEvolutionBlock_zero (R e scale : ℝ → ℝ) (r t : ℝ) (f : ℝ → ℝ) :
    windowEvolutionBlock R e scale r t f 0 =
      convolve (cylindricalWindowLowKernel R e scale r t) (lineLowBlock f) := rfl

@[simp] theorem windowEvolutionBlock_succ (R e scale : ℝ → ℝ) (r t : ℝ) (f : ℝ → ℝ) (n : ℕ) :
    windowEvolutionBlock R e scale r t f (n + 1) =
      convolve (cylindricalWindowHighKernel R e scale r t ((2 : ℝ) ^ n)) (lineHighBlock ((2 : ℝ) ^ n) f) := by
  calc
    _ = convolve (windowCutoffKernel R e scale r t (n + 1)) (lineHighBlock ((2 : ℝ) ^ n) f) :=
      congrArg (convolve (windowCutoffKernel R e scale r t (n + 1))) (windowCutoffInput_succ n f)
    _ = _ := rfl

private theorem inverse_schwartz_integrable (q : 𝓢(ℝ, ℂ)) :
    Integrable (𝓕⁻ (q : ℝ → ℂ)) volume := by
  rw [← SchwartzMap.fourierInv_coe]
  exact (𝓕⁻ q).integrable

private theorem pair_convolve_inverse_schwartz {f : ℝ → ℂ} (hf : MemLp f ∞ volume)
    (q φ : 𝓢(ℝ, ℂ)) :
    (∫ x : ℝ, convolve (𝓕⁻ (q : ℝ → ℂ)) f x * 𝓕 (φ : ℝ → ℂ) x) =
      ∫ x : ℝ, f x * 𝓕 (fun ξ : ℝ => q ξ * φ ξ) x := by
  have hφ : Integrable (𝓕 (φ : ℝ → ℂ)) volume := by
    rw [← SchwartzMap.fourier_coe]
    exact (𝓕 φ).integrable
  have hK : 𝓕 (𝓕⁻ (q : ℝ → ℂ)) = (q : ℝ → ℂ) := by
    rw [← SchwartzMap.fourierInv_coe, ← SchwartzMap.fourier_coe,
      FourierTransform.fourier_fourierInv_eq]
  rw [integral_convolve_fourier_test (inverse_schwartz_integrable q) hf φ.integrable hφ, hK]

/-- The physical block acts on the frequency test by the actual window
multiplier and the dyadic cutoff. The physical input only needs to be bounded. -/
theorem integral_windowEvolutionBlock {R e scale : ℝ → ℝ} {r t : ℝ} {f : ℝ → ℝ}
    (hp : ContDiff ℝ ∞ (windowFrequency R e scale r t))
    (hf : MemLp (fun x => (f x : ℂ)) ∞ volume) (n : ℕ) (φ : 𝓢(ℝ, ℂ)) :
    (∫ x : ℝ, windowEvolutionBlock R e scale r t f n x * 𝓕 (φ : ℝ → ℂ) x) =
      ∫ x : ℝ, (f x : ℂ) * 𝓕 (fun ξ : ℝ => windowFrequency R e scale r t ξ * dyadicTest n φ ξ) x := by
  let b := lineDyadicCutoff n
  let p := windowFrequency R e scale r t
  let a : 𝓢(ℝ, ℂ) := ((enlarged_hasCompactSupport n).mul_right (f' := p)).toSchwartzMap
    (((lineDyadicEnlargedCutoff n).smooth ⊤).mul hp)
  let ψ := SchwartzMap.smulLeftCLM ℂ (a : ℝ → ℂ) φ
  have ha : (a : ℝ → ℂ) = windowCutoffSymbol R e scale r t n := rfl
  have hψ : (ψ : ℝ → ℂ) = fun ξ => a ξ * φ ξ := by
    funext ξ
    rw [SchwartzMap.smulLeftCLM_apply_apply a.hasTemperateGrowth, smul_eq_mul]
  have hb : MemLp (windowCutoffInput n f) ∞ volume :=
    memLp_convolve (inverse_schwartz_integrable b) hf
  calc
    _ = ∫ x : ℝ, windowCutoffInput n f x * 𝓕 (ψ : ℝ → ℂ) x := by
      rw [windowEvolutionBlock, windowCutoffKernel, ← ha, hψ]
      exact pair_convolve_inverse_schwartz hb a φ
    _ = ∫ x : ℝ, (f x : ℂ) * 𝓕 (fun ξ : ℝ => b ξ * ψ ξ) x :=
      pair_convolve_inverse_schwartz hf b ψ
    _ = _ := by
      have heq : (fun ξ : ℝ => b ξ * ψ ξ) = fun ξ => p ξ * dyadicTest n φ ξ := by
        funext ξ
        have hCut : b ξ * lineDyadicEnlargedCutoff n ξ = b ξ :=
          congrFun (lineDyadicCutoff_mul_enlarged n) ξ
        rw [dyadicTest_apply, show ψ ξ = a ξ * φ ξ from congrFun hψ ξ,
          show a ξ = lineDyadicEnlargedCutoff n ξ * p ξ from congrFun ha ξ]
        calc
          _ = (b ξ * lineDyadicEnlargedCutoff n ξ) * (p ξ * φ ξ) := by ring
          _ = _ := by rw [hCut]; ring
      rw [heq]

private theorem memLp_of_abs_le {f : ℝ → ℝ} {H : ℝ} (hf : Continuous f)
    (hbound : ∀ x, |f x| ≤ H) : MemLp (fun x => (f x : ℂ)) ∞ volume := by
  refine memLp_top_of_bound (Complex.continuous_ofReal.comp hf).aestronglyMeasurable H
    (Eventually.of_forall fun x => ?_)
  simpa only [Complex.norm_real, Real.norm_eq_abs] using hbound x

private theorem measurable_windowEvolutionBlock {R e scale : ℝ → ℝ} {t : ℝ}
    (hR : Measurable R) (he : Measurable e) (hscale : Measurable scale)
    {F : ℝ → ℝ → ℝ} (hSpace : ∀ r, Continuous (F r))
    (hTime : ∀ x, Measurable (fun r => F r x)) (n : ℕ) :
    Measurable (fun p : ℝ × ℝ => windowEvolutionBlock R e scale p.1 t (F p.1) n p.2) := by
  have hKernel : Measurable (fun p : ℝ × ℝ => windowCutoffKernel R e scale p.1 t n p.2) :=
    measurable_cylindricalWindowCutoffKernel hR he hscale t
      (lineDyadicEnlargedCutoff n).continuous.measurable
  have hInput : Measurable (fun p : ℝ × ℝ => windowCutoffInput n (F p.1) p.2) := by
    cases n with
    | zero => exact measurable_lineLowBlock hSpace hTime
    | succ n =>
        simp only [windowCutoffInput_succ]
        exact measurable_lineHighBlock ((2 : ℝ) ^ n) hSpace hTime
  exact measurable_windowConvolution (U := fun r => windowCutoffKernel R e scale r t n)
    (F := fun r => windowCutoffInput n (F r)) hKernel hInput

private theorem exists_windowCutoffKernel_bound {K lo hi : ℝ}
    (hK : 0 ≤ K) (hlo : 0 < lo) (hhi : 0 < hi) :
    ∃ C > 0, ∀ {R e scale : ℝ → ℝ} {r t : ℝ}, r ≤ t → t - r ≤ 1 →
      Measurable R → Measurable e → Measurable scale →
      (∀ u ∈ Icc r t, R u ∈ Icc (1 / 2 : ℝ) 2 ∧ |e u| ≤ K ∧ scale u ∈ Icc lo hi) →
      ∀ n, Integrable (windowCutoffKernel R e scale r t n) volume ∧
        (∫ x : ℝ, ‖windowCutoffKernel R e scale r t n x‖) ≤ C := by
  obtain ⟨A, hA, hLow⟩ := cylindricalWindow_lowKernel_L1 hK hlo hhi
  obtain ⟨B, hB, c, hc, hHigh⟩ := cylindricalWindowHighKernel_bound hK hlo hhi
  let C := A + B * (1 + 1 / c)
  refine ⟨C, by dsimp only [C]; positivity, ?_⟩
  intro R e scale r t hrt hLength hR he hscale hP n
  have hP' : ∀ᵐ u ∂volume.restrict (Ioc r t),
      R u ∈ Icc (1 / 2 : ℝ) 2 ∧ |e u| ≤ K ∧ scale u ∈ Icc lo hi :=
    (ae_restrict_mem measurableSet_Ioc).mono fun u hu => hP u ⟨hu.1.le, hu.2⟩
  cases n with
  | zero =>
      obtain ⟨hI, hBnd⟩ := hLow hrt hLength hR.aemeasurable he.aemeasurable hscale.aemeasurable hP'
      exact ⟨hI, hBnd.trans (le_add_of_nonneg_right (by positivity))⟩
  | succ n =>
      let N : ℝ := 2 ^ n
      have hN : 0 < N := by dsimp only [N]; positivity
      obtain ⟨hI, hBnd⟩ := hHigh hrt hLength hR.aemeasurable he.aemeasurable hscale.aemeasurable hP' N hN
      have hCap := annularTimeWeight_le_uniform hc hN.le (sub_nonneg.mpr hrt)
      exact ⟨hI, hBnd.trans ((mul_le_mul_of_nonneg_left hCap hB.le).trans
        (le_add_of_nonneg_left hA.le))⟩

private theorem exists_windowEvolutionBlock_bound {K lo hi σ H : ℝ}
    (hK : 0 ≤ K) (hlo : 0 < lo) (hhi : 0 < hi) (hσ : 0 < σ) (hH : 0 ≤ H) :
    ∃ W : ℕ → ℝ, Summable W ∧ ∀ {R e scale : ℝ → ℝ} {r t : ℝ}, r ≤ t → t - r ≤ 1 →
      Measurable R → Measurable e → Measurable scale →
      (∀ u ∈ Icc r t, R u ∈ Icc (1 / 2 : ℝ) 2 ∧ |e u| ≤ K ∧ scale u ∈ Icc lo hi) →
      ∀ {f : ℝ → ℝ}, (∀ x, |f x| ≤ H) →
        (∀ x y, |f x - f y| ≤ H * |x - y| ^ σ) →
      ∀ n, Continuous (windowEvolutionBlock R e scale r t f n) ∧
        ∀ x, ‖windowEvolutionBlock R e scale r t f n x‖ ≤ W n := by
  obtain ⟨C, hC, hKernel⟩ := exists_windowCutoffKernel_bound hK hlo hhi
  let q : ℝ := (2 : ℝ) ^ (-σ)
  let L := ∫ x : ℝ, ‖𝓕⁻ (lineLowCutoff : ℝ → ℂ) x‖
  let W : ℕ → ℝ
    | 0 => C * (L * H)
    | n + 1 => C * ((highKernelMoment σ * H) * q ^ n)
  have hq₀ : 0 ≤ q := Real.rpow_nonneg (by norm_num) _
  have hq₁ : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_neg_of_pos hσ)
  have hW : Summable W := (summable_nat_add_iff 1).mp
    (((summable_geometric_of_lt_one hq₀ hq₁).mul_left (highKernelMoment σ * H)).mul_left C)
  refine ⟨W, hW, ?_⟩
  intro R e scale r t hrt hLength hR he hscale hP f hf hInc n
  have hCont := continuous_of_spatialHolder hσ hH hInc
  obtain ⟨hI, hKbound⟩ := hKernel hrt hLength hR he hscale hP n
  have hInput : Continuous (windowCutoffInput n f) ∧
      MemLp (windowCutoffInput n f) ∞ volume ∧
      C * lpNorm (windowCutoffInput n f) ∞ volume ≤ W n := by
    cases n with
    | zero =>
        obtain ⟨hM, hL, _⟩ := lineLowBlock_bounds hCont hH hf
        exact ⟨continuous_lineLowBlock hCont hf, hM, mul_le_mul_of_nonneg_left hL hC.le⟩
    | succ n =>
        let N : ℝ := 2 ^ n
        have hN : 0 < N := by dsimp only [N]; positivity
        rw [windowCutoffInput_succ]
        obtain ⟨hM, hWeighted⟩ := memLp_and_scaled_lpNorm_lineHighBlock hN hσ hH hf hInc
        have hQ : N ^ (-σ) = q ^ n := by
          dsimp only [N, q]
          rw [← Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 2), mul_comm (n : ℝ),
            Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2)]
        have hNorm : lpNorm (lineHighBlock N f) ∞ volume ≤ (highKernelMoment σ * H) * q ^ n := by
          rw [← hQ, Real.rpow_neg hN.le, ← div_eq_mul_inv]
          exact (le_div_iff₀ (Real.rpow_pos_of_pos hN _)).2
            (by simpa only [mul_comm] using hWeighted)
        exact ⟨continuous_lineHighBlock hN hCont hf, hM, mul_le_mul_of_nonneg_left hNorm hC.le⟩
  obtain ⟨hCInput, hMem, hInBound⟩ := hInput
  have hBdd : BddAbove (range fun x : ℝ => ‖windowCutoffInput n f x‖) := by
    exact ⟨(∫ y, ‖𝓕⁻ (lineDyadicCutoff n : ℝ → ℂ) y‖) * lpNorm (fun x => (f x : ℂ)) ∞ volume,
      fun _ ⟨x, hx⟩ => hx ▸ (convolution_exists_and_point_bound
        (inverse_schwartz_integrable (lineDyadicCutoff n)) (memLp_of_abs_le hCont hf) x).2⟩
  refine ⟨?_, fun x => ?_⟩
  · unfold windowEvolutionBlock convolve
    rw [← convolution_flip]
    exact BddAbove.continuous_convolution_left_of_integrable
      (L := (ContinuousLinearMap.mul ℂ ℂ).flip) hBdd hCInput hI
  · exact ((convolution_exists_and_point_bound hI hMem x).2.trans
      (mul_le_mul_of_nonneg_right hKbound lpNorm_nonneg)).trans hInBound

private theorem integral_intervalWindowBlock_pair {s t B : ℝ} {G : ℝ → ℝ → ℂ}
    (hst : s ≤ t) (hMeas : Measurable (fun p : ℝ × ℝ => G p.1 p.2))
    (hBound : ∀ r ∈ Ioc s t, ∀ x, ‖G r x‖ ≤ B) (φ : 𝓢(ℝ, ℂ)) :
    (∫ x : ℝ, (∫ r in s..t, G r x) * 𝓕 (φ : ℝ → ℂ) x) =
      ∫ r in s..t, ∫ x : ℝ, G r x * 𝓕 (φ : ℝ → ℂ) x := by
  let μ := (volume : Measure ℝ).restrict (Ioc s t)
  let ψ : 𝓢(ℝ, ℂ) := 𝓕 φ
  have hEnv : Integrable (fun q : ℝ × ℝ => B * ‖ψ q.2‖) (μ.prod volume) :=
    (integrable_const B : Integrable (fun _ : ℝ => B) μ).mul_prod ψ.integrable.norm
  have hA : ∀ᵐ q : ℝ × ℝ ∂μ.prod volume, q.1 ∈ Ioc s t :=
    Measure.quasiMeasurePreserving_fst.tendsto_ae.eventually (ae_restrict_mem measurableSet_Ioc)
  have hI : Integrable (Function.uncurry fun r x => G r x * ψ x) (μ.prod volume) := by
    refine hEnv.mono' (hMeas.mul (ψ.continuous.measurable.comp measurable_snd)).aestronglyMeasurable ?_
    filter_upwards [hA] with q hq
    change ‖G q.1 q.2 * ψ q.2‖ ≤ B * ‖ψ q.2‖
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hBound q.1 hq q.2) (norm_nonneg _)
  have hSwap := integral_integral_swap hI
  rw [← SchwartzMap.fourier_coe]
  simp_rw [intervalIntegral.integral_of_le hst, ← integral_mul_const]
  exact hSwap.symm

private theorem continuous_intervalWindowBlock {s t B : ℝ} {G : ℝ → ℝ → ℂ}
    (hst : s ≤ t) (hMeas : Measurable (fun p : ℝ × ℝ => G p.1 p.2))
    (hBound : ∀ r ∈ Ioc s t, ∀ x, ‖G r x‖ ≤ B)
    (hContinuous : ∀ r ∈ Ioc s t, Continuous (G r)) :
    Continuous (fun x : ℝ => ∫ r in s..t, G r x) := by
  refine intervalIntegral.continuous_of_dominated_interval (bound := fun _ => B) ?_ ?_
    ((continuous_const : Continuous (fun _ : ℝ => B)).intervalIntegrable s t) ?_
  · intro x
    exact (hMeas.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
  · exact fun x => Eventually.of_forall fun r hr => hBound r ((uIoc_of_le hst) ▸ hr) x
  · exact Eventually.of_forall fun r hr => hContinuous r ((uIoc_of_le hst) ▸ hr)

private theorem fourierPair_of_toLp {g : ℝ → ℂ} (hg : MemLp g ∞ volume) (φ : 𝓢(ℝ, ℂ)) :
    (𝓕 (Lp.toTemperedDistribution (hg.toLp g))) φ = ∫ x : ℝ, g x * 𝓕 (φ : ℝ → ℂ) x := by
  rw [TemperedDistribution.fourier_apply, Lp.toTemperedDistribution_apply]
  apply integral_congr_ae
  filter_upwards [hg.coeFn_toLp] with x hx
  simp only [hx, smul_eq_mul, SchwartzMap.fourier_coe, mul_comm]

private theorem integrable_fourierPair {g : ℝ → ℂ} {B : ℝ} (hg : Continuous g)
    (hBound : ∀ x, ‖g x‖ ≤ B) (φ : 𝓢(ℝ, ℂ)) :
    Integrable (fun x : ℝ => g x * 𝓕 (φ : ℝ → ℂ) x) volume := by
  rw [← SchwartzMap.fourier_coe]
  refine ((𝓕 φ).integrable.norm.const_mul B).mono'
    ((hg.mul (𝓕 φ).continuous).aestronglyMeasurable) (Eventually.of_forall fun x => ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (hBound x) (norm_nonneg _)

/-- The tested backward evolution determines the actual homogeneous and
inhomogeneous profiles of Lemma C.5 at the terminal time. The forcing enters
through its pairing with a compactly supported frequency test. -/
theorem endpoint_eq_of_compact_frequency_tests {K lo hi σ H Zbound : ℝ}
    (hK : 0 ≤ K) (hlo : 0 < lo) (hhi : 0 < hi) (hσ : 0 < σ) (hH : 0 ≤ H)
    {R e scale : ℝ → ℝ} {s t : ℝ} (hst : s ≤ t) (hLength : t - s ≤ 1)
    (hR : Measurable R) (he : Measurable e) (hscale : Measurable scale)
    (hParams : ∀ r ∈ Icc s t, R r ∈ Icc (1 / 2 : ℝ) 2 ∧ |e r| ≤ K ∧ scale r ∈ Icc lo hi)
    {initial terminal : ℝ → ℝ} {F : ℝ → ℝ → ℝ}
    (hInitial : ∀ x, |initial x| ≤ H)
    (hInitialInc : ∀ x y, |initial x - initial y| ≤ H * |x - y| ^ σ)
    (hTerminal : Continuous terminal) (hTerminalBound : ∀ x, |terminal x| ≤ Zbound)
    (hTime : ∀ x, Measurable (fun r => F r x)) (hF : ∀ r x, |F r x| ≤ H)
    (hFInc : ∀ r x y, |F r x - F r y| ≤ H * |x - y| ^ σ)
    (hTests : ∀ φ : 𝓢(ℝ, ℂ), HasCompactSupport φ →
      (∫ x : ℝ, (terminal x : ℂ) * 𝓕 (φ : ℝ → ℂ) x) =
        (∫ x : ℝ, (initial x : ℂ) * 𝓕 (fun ξ : ℝ => windowFrequency R e scale s t ξ * φ ξ) x) +
        ∫ r in s..t, ∫ x : ℝ, (F r x : ℂ) *
          𝓕 (fun ξ : ℝ => windowFrequency R e scale r t ξ * φ ξ) x) :
    (fun x => (terminal x : ℂ)) = cylindricalWindowHomogeneous R e scale s t initial +
      cylindricalWindowDuhamel R e scale s t F := by
  obtain ⟨W, hW, hBlockBound⟩ := exists_windowEvolutionBlock_bound hK hlo hhi hσ hH
  let I (n : ℕ) := windowEvolutionBlock R e scale s t initial n
  let G (n : ℕ) (r : ℝ) := windowEvolutionBlock R e scale r t (F r) n
  let D (n : ℕ) (x : ℝ) := ∫ r in s..t, G n r x
  let u (n : ℕ) := I n + D n
  have hInit (n : ℕ) : Continuous (I n) ∧ ∀ x, ‖I n x‖ ≤ W n :=
    hBlockBound hst hLength hR he hscale hParams hInitial hInitialInc n
  have hW₀ (n : ℕ) : 0 ≤ W n := (norm_nonneg _).trans ((hInit n).2 0)
  have hSub (r : ℝ) (hr : r ∈ Icc s t) (v : ℝ) (hv : v ∈ Icc r t) :
      R v ∈ Icc (1 / 2 : ℝ) 2 ∧ |e v| ≤ K ∧ scale v ∈ Icc lo hi :=
    hParams v ⟨hr.1.trans hv.1, hv.2⟩
  have hG (n : ℕ) (r : ℝ) (hr : r ∈ Ioc s t) : Continuous (G n r) ∧ ∀ x, ‖G n r x‖ ≤ W n :=
    hBlockBound hr.2 (by linarith only [hr.1, hLength]) hR he hscale
      (hSub r ⟨hr.1.le, hr.2⟩) (hF r) (hFInc r) n
  have hSpace (r : ℝ) : Continuous (F r) := continuous_of_spatialHolder hσ hH (hFInc r)
  have hGMeas (n : ℕ) : Measurable (fun p : ℝ × ℝ => G n p.1 p.2) :=
    measurable_windowEvolutionBlock hR he hscale hSpace hTime n
  have hD (n : ℕ) : Continuous (D n) ∧ ∀ x, ‖D n x‖ ≤ W n := by
    refine ⟨continuous_intervalWindowBlock hst (hGMeas n) (fun r hr => (hG n r hr).2)
      (fun r hr => (hG n r hr).1), fun x => ?_⟩
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := s) (b := t)
      (fun r hr => (hG n r ((uIoc_of_le hst) ▸ hr)).2 x)
    rw [abs_of_nonneg (sub_nonneg.mpr hst)] at h
    exact h.trans (mul_le_of_le_one_right (hW₀ n) hLength)
  have hu (n : ℕ) : Continuous (u n) := (hInit n).1.add (hD n).1
  have hUsup (n : ℕ) (x : ℝ) : ‖u n x‖ ≤ W n + W n :=
    (norm_add_le _ _).trans (add_le_add ((hInit n).2 x) ((hD n).2 x))
  have hULp (n : ℕ) : MemLp (u n) ∞ volume :=
    memLp_top_of_bound (hu n).aestronglyMeasurable (W n + W n) (Eventually.of_forall (hUsup n))
  let g (n : ℕ) := (hULp n).toLp (u n)
  let z : ℝ → ℂ := fun x => (terminal x : ℂ)
  have hz : MemLp z ∞ volume := memLp_of_abs_le hTerminal hTerminalBound
  let Z := Lp.toTemperedDistribution (hz.toLp z)
  have hp (r : ℝ) (hr : r ∈ Icc s t) : ContDiff ℝ ∞ (windowFrequency R e scale r t) :=
    windowFrequency_contDiff hlo hr.2 hR he hscale fun v hv =>
      ⟨(hSub r hr v hv).1, (hSub r hr v hv).2.1, (hSub r hr v hv).2.2.1⟩
  have hiLp : MemLp (fun x => (initial x : ℂ)) ∞ volume :=
    memLp_of_abs_le (continuous_of_spatialHolder hσ hH hInitialInc) hInitial
  have hPair (n : ℕ) (φ : 𝓢(ℝ, ℂ)) :
      (∫ x : ℝ, z x * 𝓕 (dyadicTest n φ : ℝ → ℂ) x) =
        ∫ x : ℝ, u n x * 𝓕 (φ : ℝ → ℂ) x := by
    have hTest := hTests (dyadicTest n φ) (dyadicTest_hasCompactSupport n φ)
    rw [← integral_windowEvolutionBlock (hp s ⟨le_rfl, hst⟩) hiLp n φ] at hTest
    have hTimePair :
        (∫ r in s..t, ∫ x : ℝ, (F r x : ℂ) *
          𝓕 (fun ξ : ℝ => windowFrequency R e scale r t ξ * dyadicTest n φ ξ) x) =
        ∫ x : ℝ, D n x * 𝓕 (φ : ℝ → ℂ) x := by
      rw [integral_intervalWindowBlock_pair hst (hGMeas n) (fun r hr => (hG n r hr).2) φ]
      apply intervalIntegral.integral_congr
      intro r hr
      have hr' : r ∈ Icc s t := (uIcc_of_le hst) ▸ hr
      exact (integral_windowEvolutionBlock (hp r hr')
        (memLp_of_abs_le (hSpace r) (hF r)) n φ).symm
    rw [hTimePair] at hTest
    have hIInt := integrable_fourierPair (hInit n).1 (hInit n).2 φ
    have hDInt := integrable_fourierPair (hD n).1 (hD n).2 φ
    simpa only [u, Pi.add_apply, add_mul, integral_add hIInt hDInt] using hTest
  have hTD (n : ℕ) : lineMultiplier (lineDyadicCutoff n) Z = Lp.toTemperedDistribution (g n) := by
    apply (FourierTransform.fourierEquiv ℂ (𝓢'(ℝ, ℂ))).injective
    ext1 φ
    simp only [FourierTransform.fourierEquiv_apply, lineMultiplier,
      FourierTransform.fourier_fourierInv_eq, TemperedDistribution.smulLeftCLM_apply_apply]
    exact (fourierPair_of_toLp hz (dyadicTest n φ)).trans
      ((hPair n φ).trans (fourierPair_of_toLp (hULp n) φ).symm)
  obtain ⟨hMem, hDist⟩ := exists_memLp_tsum_eq_lineDyadic_reconstruction Z g u
    hu (hW.add hW) hUsup (fun n => (hULp n).coeFn_toLp) hTD
  have hClass : hMem.toLp (fun x => ∑' n, u n x) = hz.toLp z :=
    LinearMap.ker_eq_bot.mp (Lp.ker_toTemperedDistributionCLM_eq_bot (F := ℂ)
      (μ := (volume : Measure ℝ)) (p := ∞)) hDist
  have hAE := hMem.coeFn_toLp
  rw [hClass] at hAE
  have hPoints : (fun x => ∑' n, u n x) = z :=
    Measure.eq_of_ae_eq (hAE.symm.trans hz.coeFn_toLp) (continuous_tsum hu (hW.add hW) hUsup)
      (Complex.continuous_ofReal.comp hTerminal)
  funext x
  have hIS : Summable (fun n => I n x) :=
    (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => (hInit n).2 x) hW).of_norm
  have hDS : Summable (fun n => D n x) :=
    (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => (hD n).2 x) hW).of_norm
  calc
    _ = ∑' n, u n x := (congrFun hPoints x).symm
    _ = (∑' n, I n x) + ∑' n, D n x := hIS.tsum_add hDS
    _ = _ := by
      rw [hIS.tsum_eq_zero_add, hDS.tsum_eq_zero_add]
      simp only [I, D, G, windowEvolutionBlock_zero, windowEvolutionBlock_succ,
        cylindricalWindowHomogeneous, cylindricalWindowLowHomogeneous, cylindricalWindowHighHomogeneous,
        cylindricalWindowDuhamel, cylindricalWindowLowDuhamel, cylindricalWindowHighDuhamel, Pi.add_apply]

end

end DropFormation.Manuscript.S05.WindowBackwardSynthesis
