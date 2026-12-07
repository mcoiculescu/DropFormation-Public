import DropFormation.Manuscript.AppC.Lemma04LineHolderReconstruction
import DropFormation.Manuscript.AppC.Lemma05ForcingInput

/-!
# Fourier realization of the moving-window blocks in Lemma C.5

The product of the propagator and its enlarged cutoff is Schwartz.
The enlarged cutoff equals one on the active band, so the two physical
convolutions have the exact Fourier symbol of the propagator on that band.
-/

namespace DropFormation.Manuscript.AppC.Lemma05BandSymbol

open MeasureTheory Set
open scoped ContDiff ENNReal FourierTransform SchwartzMap
open Lemma04DyadicMultiplier Lemma04LineHolderReconstruction Lemma04LineReconstruction
open Lemma05CylinderKernel Lemma05CylinderPropagator Lemma05ForcingInput
open AppD.Lemma01Convolution S07.Lemma03DyadicCutoff S07.Lemma03LineDyadicHolder

noncomputable section

/-- Multiplying a smooth symbol by a compactly supported Schwartz cutoff gives a
Schwartz multiplier. -/
def compactCutoffSchwartz (χ : 𝓢(ℝ, ℂ)) (hχ : HasCompactSupport (χ : ℝ → ℂ))
    {p : ℝ → ℂ} (hp : ContDiff ℝ ∞ p) : 𝓢(ℝ, ℂ) :=
  (hχ.mul_right (f' := p)).toSchwartzMap ((χ.smooth ⊤).mul hp)

@[simp] theorem compactCutoffSchwartz_apply (χ : 𝓢(ℝ, ℂ))
    (hχ : HasCompactSupport (χ : ℝ → ℂ)) {p : ℝ → ℂ} (hp : ContDiff ℝ ∞ p) (ξ : ℝ) :
    compactCutoffSchwartz χ hχ hp ξ = χ ξ * p ξ := rfl

/-- The Schwartz product of the outer multiplier and the input cutoff. -/
def schwartzBandProduct (a b : 𝓢(ℝ, ℂ)) : 𝓢(ℝ, ℂ) :=
  SchwartzMap.smulLeftCLM ℂ (a : ℝ → ℂ) b

@[simp] theorem schwartzBandProduct_apply (a b : 𝓢(ℝ, ℂ)) (ξ : ℝ) :
    schwartzBandProduct a b ξ = a ξ * b ξ := by
  rw [schwartzBandProduct, SchwartzMap.smulLeftCLM_apply_apply a.hasTemperateGrowth, smul_eq_mul]

/-- The inverse Fourier kernel of a Schwartz multiplier is integrable. -/
theorem integrable_inverseSchwartz (q : 𝓢(ℝ, ℂ)) :
    Integrable (𝓕⁻ (q : ℝ → ℂ)) volume := by
  rw [← SchwartzMap.fourierInv_coe]
  exact (𝓕⁻ q).integrable

private theorem convolveLInf_eq_toLp_convolve (Q : ℝ → ℂ) (hQ : Integrable Q volume)
    {f : ℝ → ℂ} (hf : MemLp f ∞ volume) :
    convolveLInf Q hQ (hf.toLp f) = (memLp_convolve hQ hf).toLp (convolve Q f) := by
  change convolveToLp Q hQ (hf.toLp f) = _
  apply Lp.ext
  have hRep : convolve Q (hf.toLp f) = convolve Q f :=
    convolution_congr (ContinuousLinearMap.mul ℂ ℂ) Filter.EventuallyEq.rfl hf.coeFn_toLp
  have hLeft := coeFn_convolveToLp Q hQ (hf.toLp f)
  rw [hRep] at hLeft
  exact hLeft.trans (memLp_convolve hQ hf).coeFn_toLp.symm

/-- Two inverse Fourier convolutions with Schwartz symbols give the multiplier
with their product symbol on bounded functions. -/
theorem lineMultiplier_schwartzBandProduct_eq_convolution (a b : 𝓢(ℝ, ℂ))
    {f : ℝ → ℂ} (hf : MemLp f ∞ volume) :
    lineMultiplier (schwartzBandProduct a b) (Lp.toTemperedDistribution (hf.toLp f)) =
      Lp.toTemperedDistribution
        ((memLp_convolve (integrable_inverseSchwartz a)
          (memLp_convolve (integrable_inverseSchwartz b) hf)).toLp
          (convolve (𝓕⁻ (a : ℝ → ℂ)) (convolve (𝓕⁻ (b : ℝ → ℂ)) f))) := by
  have hProduct : (schwartzBandProduct a b : ℝ → ℂ) = (b : ℝ → ℂ) * (a : ℝ → ℂ) := by
    funext ξ
    rw [schwartzBandProduct_apply, Pi.mul_apply, mul_comm]
  rw [hProduct, ← lineMultiplier_compose b.hasTemperateGrowth a.hasTemperateGrowth,
    lineMultiplier_schwartz_eq_convolution b, lineMultiplier_schwartz_eq_convolution a,
    convolveLInf_eq_toLp_convolve _ (integrable_inverseSchwartz b) hf,
    convolveLInf_eq_toLp_convolve _ (integrable_inverseSchwartz a)
      (memLp_convolve (integrable_inverseSchwartz b) hf)]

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

/-- The actual propagator symbol at the frequency of the real-line Fourier transform. -/
def cylindricalBandFrequency (R e scale : ℝ → ℝ) (r t ξ : ℝ) : ℂ :=
  cylindricalWindowPropagator R e scale r t (2 * Real.pi * ξ)

/-- The enlarged symbol of the outer convolution on the given band. -/
def cylindricalBandEnlargedSymbol (R e scale : ℝ → ℝ) (r t : ℝ) (n : ℕ)
    (hp : ContDiff ℝ ∞ (cylindricalBandFrequency R e scale r t)) : 𝓢(ℝ, ℂ) :=
  compactCutoffSchwartz (lineDyadicEnlargedCutoff n) (enlarged_hasCompactSupport n) hp

/-- The effective Schwartz symbol of both convolutions on the given band. -/
def cylindricalBandSymbol (R e scale : ℝ → ℝ) (r t : ℝ) (n : ℕ)
    (hp : ContDiff ℝ ∞ (cylindricalBandFrequency R e scale r t)) : 𝓢(ℝ, ℂ) :=
  schwartzBandProduct (cylindricalBandEnlargedSymbol R e scale r t n hp) (lineDyadicCutoff n)

@[simp] theorem cylindricalBandSymbol_apply (R e scale : ℝ → ℝ) (r t : ℝ) (n : ℕ)
    (hp : ContDiff ℝ ∞ (cylindricalBandFrequency R e scale r t)) (ξ : ℝ) :
    cylindricalBandSymbol R e scale r t n hp ξ =
      cylindricalBandFrequency R e scale r t ξ * lineDyadicCutoff n ξ := by
  have hCut : lineDyadicCutoff n ξ * lineDyadicEnlargedCutoff n ξ = lineDyadicCutoff n ξ :=
    congrFun (lineDyadicCutoff_mul_enlarged n) ξ
  simp only [cylindricalBandSymbol, schwartzBandProduct_apply, cylindricalBandEnlargedSymbol,
    compactCutoffSchwartz_apply]
  calc
    _ = cylindricalBandFrequency R e scale r t ξ *
        (lineDyadicCutoff n ξ * lineDyadicEnlargedCutoff n ξ) := by ring
    _ = _ := by rw [hCut]

/-- The physical outer kernel on the given band. -/
def cylindricalBandKernel (R e scale : ℝ → ℝ) (r t : ℝ) (n : ℕ) : ℝ → ℂ :=
  𝓕⁻ (fun ξ : ℝ => lineDyadicEnlargedCutoff n ξ * cylindricalBandFrequency R e scale r t ξ)

theorem integrable_cylindricalBandKernel {R e scale : ℝ → ℝ} {r t : ℝ}
    (hp : ContDiff ℝ ∞ (cylindricalBandFrequency R e scale r t)) (n : ℕ) :
    Integrable (cylindricalBandKernel R e scale r t n) volume :=
  integrable_inverseSchwartz (cylindricalBandEnlargedSymbol R e scale r t n hp)

private def cylindricalBandInput (n : ℕ) (f : ℝ → ℝ) : ℝ → ℂ :=
  convolve (𝓕⁻ (lineDyadicCutoff n : ℝ → ℂ)) (fun x => (f x : ℂ))

private theorem cylindricalBandInput_succ (n : ℕ) (f : ℝ → ℝ) :
    cylindricalBandInput (n + 1) f = lineHighBlock ((2 : ℝ) ^ n) f := by
  funext x
  exact (lineHighBlock_eq_inverseFourier_convolution (N := (2 : ℝ) ^ n) (by positivity) f x).symm

/-- One physical block of propagation by the actual window multiplier. -/
def cylindricalBandConvolution (R e scale : ℝ → ℝ) (r t : ℝ) (f : ℝ → ℝ) (n : ℕ) : ℝ → ℂ :=
  convolve (cylindricalBandKernel R e scale r t n) (cylindricalBandInput n f)

@[simp] theorem cylindricalBandConvolution_zero (R e scale : ℝ → ℝ) (r t : ℝ) (f : ℝ → ℝ) :
    cylindricalBandConvolution R e scale r t f 0 =
      convolve (cylindricalWindowLowKernel R e scale r t) (lineLowBlock f) := rfl

@[simp] theorem cylindricalBandConvolution_succ (R e scale : ℝ → ℝ) (r t : ℝ)
    (f : ℝ → ℝ) (n : ℕ) :
    cylindricalBandConvolution R e scale r t f (n + 1) =
      convolve (cylindricalWindowHighKernel R e scale r t ((2 : ℝ) ^ n))
        (lineHighBlock ((2 : ℝ) ^ n) f) := by
  calc
    _ = convolve (cylindricalBandKernel R e scale r t (n + 1)) (lineHighBlock ((2 : ℝ) ^ n) f) :=
      congrArg (convolve (cylindricalBandKernel R e scale r t (n + 1))) (cylindricalBandInput_succ n f)
    _ = _ := rfl

theorem memLp_cylindricalBandConvolution {R e scale : ℝ → ℝ} {r t : ℝ} {f : ℝ → ℝ}
    (hp : ContDiff ℝ ∞ (cylindricalBandFrequency R e scale r t))
    (hf : MemLp (fun x => (f x : ℂ)) ∞ volume) (n : ℕ) :
    MemLp (cylindricalBandConvolution R e scale r t f n) ∞ volume :=
  memLp_convolve (integrable_cylindricalBandKernel hp n)
    (memLp_convolve (integrable_inverseSchwartz (lineDyadicCutoff n)) hf)

/-- The physical block represents the exact band multiplier as a tempered distribution. -/
theorem lineMultiplier_cylindricalBandSymbol_eq_convolution
    {R e scale : ℝ → ℝ} {r t : ℝ} {f : ℝ → ℝ}
    (hp : ContDiff ℝ ∞ (cylindricalBandFrequency R e scale r t))
    (hf : MemLp (fun x => (f x : ℂ)) ∞ volume) (n : ℕ) :
    lineMultiplier (cylindricalBandSymbol R e scale r t n hp)
        (Lp.toTemperedDistribution (hf.toLp (fun x => (f x : ℂ)))) =
      Lp.toTemperedDistribution ((memLp_cylindricalBandConvolution hp hf n).toLp
        (cylindricalBandConvolution R e scale r t f n)) :=
  lineMultiplier_schwartzBandProduct_eq_convolution
    (cylindricalBandEnlargedSymbol R e scale r t n hp) (lineDyadicCutoff n) hf

end

end DropFormation.Manuscript.AppC.Lemma05BandSymbol
