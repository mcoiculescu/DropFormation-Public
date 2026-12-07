import DropFormation.Manuscript.S07.Lemma03FrozenFourier

/-!
# The order-one multiplier on periodic annuli

The enlarged cutoff separates the two signs of the frequency. Its product
with the angular frequency modulus is a smooth compactly supported symbol.
Dilation and periodization give the uniform order-one kernel bound used in
Lemma 7.3.
-/

open Set MeasureTheory
open scoped ContDiff FourierTransform

namespace DropFormation.Manuscript.S07.Lemma03FrozenAbsD

open Lemma03Bernstein Lemma03Convolution Lemma03DyadicCutoff Lemma03FrozenFourier
open Lemma03FrozenMode Lemma03PeriodizedKernel

private noncomputable def normalizedAbsDFactor (ξ : ℝ) : ℂ :=
  ((2 * Real.pi * ξ * (positiveCutoff ξ - positiveCutoff (-ξ)) : ℝ) : ℂ)

private theorem contDiff_normalizedAbsDFactor : ContDiff ℝ ∞ normalizedAbsDFactor :=
  Complex.ofRealCLM.contDiff.comp ((contDiff_const.mul contDiff_id).mul
    (contDiff_positiveCutoff.sub (contDiff_positiveCutoff.comp contDiff_id.neg)))

private theorem hasCompactSupport_normalizedAbsDFactor : HasCompactSupport normalizedAbsDFactor := by
  apply HasCompactSupport.of_support_subset_isCompact (K := Icc (-5) 5) isCompact_Icc
  intro ξ hξ
  by_contra h
  change normalizedAbsDFactor ξ ≠ 0 at hξ
  apply hξ
  by_cases hξ₀ : 0 ≤ ξ
  · have hRight : 5 ≤ ξ := le_of_not_gt fun hlt => h ⟨by linarith, hlt.le⟩
    have hNeg : -ξ ≤ 1 / 2 := by linarith
    simp [normalizedAbsDFactor, positiveCutoff_eq_zero_of_ge hRight,
      positiveCutoff_eq_zero_of_le hNeg]
  · have hLeft : ξ ≤ -5 := le_of_not_gt fun hlt => h ⟨hlt.le, by linarith⟩
    have hPos : ξ ≤ 1 / 2 := by linarith
    have hNeg : 5 ≤ -ξ := by linarith
    simp [normalizedAbsDFactor, positiveCutoff_eq_zero_of_le hPos,
      positiveCutoff_eq_zero_of_ge hNeg]

private noncomputable def normalizedAbsDSymbol : SchwartzMap ℝ ℂ :=
  hasCompactSupport_normalizedAbsDFactor.toSchwartzMap contDiff_normalizedAbsDFactor

private theorem normalizedAbsDSymbol_apply (ξ : ℝ) :
    normalizedAbsDSymbol ξ = ((2 * Real.pi * |ξ| * enlarged ξ : ℝ) : ℂ) := by
  change normalizedAbsDFactor ξ = _
  by_cases hξ : 0 ≤ ξ
  · have hNeg : -ξ ≤ 1 / 2 := by linarith
    simp only [normalizedAbsDFactor, enlarged, abs_of_nonneg hξ,
      positiveCutoff_eq_zero_of_le hNeg, sub_zero, add_zero]
  · have hPos : ξ ≤ 1 / 2 := by linarith
    simp only [normalizedAbsDFactor, enlarged, abs_of_nonpos (le_of_not_ge hξ),
      positiveCutoff_eq_zero_of_le hPos, zero_sub, zero_add]
    congr 1
    ring

private noncomputable def dilatedAbsDSymbol (N : ℝ) (hN : 0 < N) : SchwartzMap ℝ ℂ :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
    (ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 N⁻¹ (inv_ne_zero hN.ne')))
    normalizedAbsDSymbol

private theorem dilatedAbsDSymbol_apply (N : ℝ) (hN : 0 < N) (ξ : ℝ) :
    dilatedAbsDSymbol N hN ξ = normalizedAbsDSymbol (N⁻¹ * ξ) := by
  simp [dilatedAbsDSymbol, mul_comm]

variable {L : ℝ} [Fact (0 < L)]

/-- The periodized inverse kernel for the localized angular frequency modulus. -/
noncomputable def absDAnnularKernel (L : ℝ) [Fact (0 < L)] (N : ℝ) (hN : 0 < N) :
    C(AddCircle L, ℂ) :=
  (N : ℂ) • periodizedKernel L (𝓕⁻ (dilatedAbsDSymbol N hN))

theorem fourierCoeff_absDAnnularKernel (N : ℝ) (hN : 0 < N) (k : ℤ) :
    fourierCoeff (absDAnnularKernel L N hN) k =
      ((|waveNumber L k| * enlarged ((k : ℝ) / L / N) : ℝ) : ℂ) := by
  change fourierCoeff
      (fun z : AddCircle L => (N : ℂ) * periodizedKernel L (𝓕⁻ (dilatedAbsDSymbol N hN)) z) k = _
  rw [fourierCoeff.const_mul, fourierCoeff_periodizedInverse, dilatedAbsDSymbol_apply,
    mul_comm N⁻¹, ← div_eq_mul_inv, normalizedAbsDSymbol_apply, ← Complex.ofReal_mul]
  congr 1
  have hWave : |waveNumber L k| = 2 * Real.pi * |(k : ℝ) / L| := by
    rw [waveNumber, mul_div_assoc, abs_mul, abs_of_pos (mul_pos two_pos Real.pi_pos)]
  have hScale : N * |(k : ℝ) / L / N| = |(k : ℝ) / L| := by
    rw [abs_div, abs_of_pos hN, mul_comm N, div_mul_cancel₀ _ hN.ne']
  rw [hWave]
  calc
    _ = (2 * Real.pi) * (N * |(k : ℝ) / L / N|) * enlarged ((k : ℝ) / L / N) := by ring
    _ = _ := by rw [hScale]

private noncomputable def absDUnitKernelBound : ℝ :=
  Real.sqrt Real.pi * Real.sqrt
    (‖normalizedAbsDSymbol.toLp 2‖ ^ 2 +
      (‖(SchwartzMap.derivCLM ℂ ℂ normalizedAbsDSymbol).toLp 2‖ / (2 * Real.pi)) ^ 2)

private theorem absDUnitKernelBound_nonneg : 0 ≤ absDUnitKernelBound := by
  unfold absDUnitKernelBound
  positivity

private theorem absDAnnularKernel_L1_le (N : ℝ) (hN : 0 < N) :
    (∫ x : AddCircle L, ‖absDAnnularKernel L N hN x‖ ∂AddCircle.haarAddCircle) ≤
      N * absDUnitKernelBound := by
  have hP :
      (∫ x : AddCircle L, ‖periodizedKernel L (𝓕⁻ (dilatedAbsDSymbol N hN)) x‖
        ∂AddCircle.haarAddCircle) ≤ ‖(𝓕⁻ normalizedAbsDSymbol).toLp 1‖ := by
    refine (periodizedKernel_L1_le L _).trans ?_
    apply le_of_eq
    rw [SchwartzMap.norm_toLp_one]
    simp only [SchwartzMap.fourierInv_coe]
    rw [show ((dilatedAbsDSymbol N hN) : ℝ → ℂ) =
        (fun ξ : ℝ => normalizedAbsDSymbol (N⁻¹ * ξ)) from
      funext (dilatedAbsDSymbol_apply N hN),
      AppD.Lemma01FourierScaling.integral_norm_inverseFourier_dilate _ (inv_pos.mpr hN)]
  change (∫ x : AddCircle L,
    ‖(N : ℂ) * periodizedKernel L (𝓕⁻ (dilatedAbsDSymbol N hN)) x‖
      ∂AddCircle.haarAddCircle) ≤ _
  simp_rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hN.le]
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left
    (hP.trans (Lemma03Kernel.inverse_fourier_L1_le_H1 normalizedAbsDSymbol)) hN.le

private theorem integrable_absDAnnularKernel (N : ℝ) (hN : 0 < N) :
    Integrable (absDAnnularKernel L N hN) AddCircle.haarAddCircle :=
  (absDAnnularKernel L N hN).continuous.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

/-- Convolution with the localized order-one kernel as a continuous periodic map. -/
noncomputable def absDAnnularConvolution (N : ℝ) (hN : 0 < N) (f : C(AddCircle L, ℂ)) :
    C(AddCircle L, ℂ) :=
  ⟨haarConvolution (absDAnnularKernel L N hN) f,
    continuous_haarConvolution (integrable_absDAnnularKernel N hN) f.continuous⟩

theorem finiteAbsD_eq_annularConvolution (N : ℝ) (hN : 0 < N) (S : Finset ℤ) (c : ℤ → ℂ)
    (hBand : ∀ k ∈ S, c k ≠ 0 → |(k : ℝ) / L / N| ∈ Icc 1 4) :
    finiteAbsD (L := L) S c = absDAnnularConvolution N hN (trigPolynomial L S c) := by
  apply DFunLike.coe_injective
  apply eq_of_fourierCoeff_eq (finiteAbsD (L := L) S c).continuous
    (absDAnnularConvolution N hN (trigPolynomial L S c)).continuous
  intro k
  change fourierCoeff (trigPolynomial L S (fun m => ((|waveNumber L m| : ℝ) : ℂ) * c m)) k =
    fourierCoeff (haarConvolution (absDAnnularKernel L N hN) (trigPolynomial L S c)) k
  simp only [fourierCoeff_haarConvolution (absDAnnularKernel L N hN).continuous
      (trigPolynomial L S c).continuous, fourierCoeff_absDAnnularKernel,
    fourierCoeff_trigPolynomial]
  by_cases hk : k ∈ S
  · by_cases hc : c k = 0
    · simp only [hk, ite_true, hc, mul_zero]
    · simp only [ite_eq_left hk, enlarged_eq_one (hBand k hk hc), mul_one]
  · simp only [hk, ite_false, mul_zero]

/-- The order-one annular bound is uniform in the period and positive scale. -/
theorem norm_finiteAbsD_annulus_le :
    ∃ C > 0, ∀ (L : ℝ) [Fact (0 < L)] (S : Finset ℤ) (c : ℤ → ℂ) (N : ℝ),
      0 < N → (∀ k ∈ S, c k ≠ 0 → |(k : ℝ) / L / N| ∈ Icc 1 4) →
      ‖finiteAbsD (L := L) S c‖ ≤ C * N * ‖trigPolynomial L S c‖ := by
  refine ⟨1 + absDUnitKernelBound, add_pos_of_pos_of_nonneg zero_lt_one absDUnitKernelBound_nonneg, ?_⟩
  intro L' hL' S c N hN hBand
  let P := trigPolynomial L' S c
  rw [finiteAbsD_eq_annularConvolution N hN S c hBand]
  calc
    _ ≤ ‖P‖ * ∫ x : AddCircle L', ‖absDAnnularKernel L' N hN x‖ ∂AddCircle.haarAddCircle :=
      norm_haarConvolution_continuousMap_le (integrable_absDAnnularKernel N hN) P
    _ ≤ ‖P‖ * (N * absDUnitKernelBound) :=
      mul_le_mul_of_nonneg_left (absDAnnularKernel_L1_le N hN) (norm_nonneg _)
    _ = absDUnitKernelBound * N * ‖P‖ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) hN.le) (norm_nonneg _)

/-- On the dyadic high annulus, the order-one multiplier costs one power of the scale. -/
theorem norm_finiteAbsD_highAnnulus_le :
    ∃ C > 0, ∀ (L : ℝ) [Fact (0 < L)] (j : ℕ) (S : Finset ℤ) (c : ℤ → ℂ),
      (∀ k ∈ S, c k ≠ 0 → |(k : ℝ) / L / (2 : ℝ) ^ j| ∈ Icc 1 4) →
      ‖finiteAbsD (L := L) S c‖ ≤ C * (2 : ℝ) ^ j * ‖trigPolynomial L S c‖ := by
  obtain ⟨C, hC, h⟩ := norm_finiteAbsD_annulus_le
  refine ⟨C, hC, ?_⟩
  intro L' hL' j S c hBand
  exact h L' S c (2 ^ j) (by positivity) hBand

end DropFormation.Manuscript.S07.Lemma03FrozenAbsD
