import DropFormation.Manuscript.AppC.Lemma04AnnularH1
import DropFormation.Manuscript.AppC.Lemma04DyadicMultiplier
import DropFormation.Manuscript.AppD.Lemma01FourierScaling
import DropFormation.Manuscript.S07.Lemma03Kernel

/-!
# Line kernel bounds for the cylinder multiplier and its derivative

The rescaled cutoff H¹ bounds give inverse-kernel L¹ bounds. Dilation
preserves the latter norm and restores the scale factor for the order-one
symbol.
-/

set_option autoImplicit false

namespace DropFormation.Manuscript.AppC.Lemma04DyadicMultiplier

open MeasureTheory Set
open scoped FourierTransform SchwartzMap
open DropFormation.Manuscript.AppC.Lemma04HolderSymbol
open DropFormation.Manuscript.AppC.Lemma04OffZeroKernel
open DropFormation.Manuscript.AppD.Lemma01FourierScaling
open DropFormation.Manuscript.S07.Lemma03DyadicCutoff
open DropFormation.Manuscript.S07.Lemma03Kernel

noncomputable section

/-- Integral norm of the real-line inverse Fourier kernel of a Schwartz symbol. -/
def inverseKernelL1 (q : 𝓢(ℝ, ℂ)) : ℝ :=
  ∫ x : ℝ, ‖(𝓕⁻ q) x‖

private theorem inverseKernelL1_le_of_H1 (q : 𝓢(ℝ, ℂ)) {M : ℝ}
    (h : ‖q.toLp 2‖ + ‖(SchwartzMap.derivCLM ℂ ℂ q).toLp 2‖ ≤ M) :
    inverseKernelL1 q ≤ Real.sqrt Real.pi * Real.sqrt (M ^ 2 + (M / (2 * Real.pi)) ^ 2) := by
  unfold inverseKernelL1
  rw [← SchwartzMap.norm_toLp_one]
  refine (inverse_fourier_L1_le_H1 q).trans ?_
  apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
  apply Real.sqrt_le_sqrt
  let a : ℝ := ‖q.toLp 2‖
  let b : ℝ := ‖(SchwartzMap.derivCLM ℂ ℂ q).toLp 2‖
  have ha₀ : 0 ≤ a := norm_nonneg _
  have hb₀ : 0 ≤ b := norm_nonneg _
  have hsum : a + b ≤ M := h
  have ha : a ≤ M := by linarith only [hsum, hb₀]
  have hb : b ≤ M := by linarith only [hsum, ha₀]
  change a ^ 2 + (b / (2 * Real.pi)) ^ 2 ≤ M ^ 2 + (M / (2 * Real.pi)) ^ 2
  apply add_le_add (pow_le_pow_left₀ ha₀ ha 2)
  exact pow_le_pow_left₀ (by positivity)
    (div_le_div_of_nonneg_right hb (by positivity)) 2

private def frequencyDilate (N : ℝ) (hN : 0 < N) (q : 𝓢(ℝ, ℂ)) : 𝓢(ℝ, ℂ) :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
    (ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 N⁻¹ (inv_ne_zero hN.ne'))) q

private theorem frequencyDilate_apply (N : ℝ) (hN : 0 < N) (q : 𝓢(ℝ, ℂ)) (x : ℝ) :
    frequencyDilate N hN q x = q (x / N) := by
  simp [frequencyDilate, div_eq_mul_inv]

private theorem inverseKernelL1_frequencyDilate (N : ℝ) (hN : 0 < N) (q : 𝓢(ℝ, ℂ)) :
    inverseKernelL1 (frequencyDilate N hN q) = inverseKernelL1 q := by
  unfold inverseKernelL1
  simp only [SchwartzMap.fourierInv_coe]
  have hfun : (frequencyDilate N hN q : ℝ → ℂ) = fun x : ℝ => q (N⁻¹ * x) :=
    funext fun x => by rw [frequencyDilate_apply, div_eq_mul_inv, mul_comm x]
  rw [hfun, integral_norm_inverseFourier_dilate _ (inv_pos.mpr hN)]

private theorem inverseKernelL1_smul (a : ℂ) (q : 𝓢(ℝ, ℂ)) :
    inverseKernelL1 (a • q) = ‖a‖ * inverseKernelL1 q := by
  simp [inverseKernelL1, FourierTransform.fourierInv_smul, integral_const_mul]

private theorem kernelCutoff_compact {χ : 𝓢(ℝ, ℂ)} {b : ℝ}
    (hχ : tsupport (χ : ℝ → ℂ) ⊆ Icc (-b) b) : HasCompactSupport (χ : ℝ → ℂ) :=
  HasCompactSupport.of_support_subset_isCompact isCompact_Icc ((subset_tsupport _).trans hχ)

/-- On a high block the fixed-force symbol has inverse kernel L¹ norm at
most (CN), while its first frequency derivative has L¹ norm at most (C). -/
theorem cylinderEnlargedHighKernel_L1 {K : ℝ} (hK : 0 ≤ K) :
    ∃ C > 0, ∀ R ∈ Icc (1 / 2 : ℝ) 2, ∀ e : ℝ, |e| ≤ K → ∀ N : ℝ, 1 ≤ N →
      ∀ hN : 0 < N,
        let m := cylinderWeighted R e 0
        let χ := lineEnlargedHighCutoff N hN
        inverseKernelL1 (SchwartzMap.smulLeftCLM ℂ m χ) ≤ C * N ∧
        inverseKernelL1 (SchwartzMap.smulLeftCLM ℂ (deriv m) χ) ≤ C := by
  let χ := lineEnlargedHighCutoff 1 one_pos
  have hχs := lineEnlargedHighCutoff_support
  have hχc : HasCompactSupport (χ : ℝ → ℂ) := kernelCutoff_compact
    (fun _ hx => abs_le.mp (hχs hx).2)
  obtain ⟨M, hM, h⟩ := cylinderRealSymbol_annular_H1 hK
    (show 0 < (1 / 2 : ℝ) by norm_num) χ hχc hχs
  let C := Real.sqrt Real.pi * Real.sqrt (M ^ 2 + (M / (2 * Real.pi)) ^ 2)
  refine ⟨C, by dsimp [C]; positivity, fun R hR e he N hN₁ hN => ?_⟩
  obtain ⟨p₁, p₀, eq₁, eq₀, hp₁, hp₀⟩ := h R hR e he N hN₁
  let m := cylinderWeighted R e 0
  let χN := lineEnlargedHighCutoff N hN
  have hm : m.HasTemperateGrowth := cylinderWeighted_temperate hK hR he 0
  have hd : (deriv m).HasTemperateGrowth := by
    simpa only [iteratedDeriv_one] using iteratedDeriv_temperate hm 1
  have hfun (x : ℝ) : N * (x / N) = x := by field_simp [hN.ne']
  have h₁ : SchwartzMap.smulLeftCLM ℂ m χN =
      (N : ℂ) • frequencyDilate N hN p₁ := by
    ext x
    rw [SchwartzMap.smulLeftCLM_apply_apply hm, smul_eq_mul, smul_apply,
      smul_eq_mul, frequencyDilate_apply, eq₁, hfun]
    change m x * (enlarged (x / N) : ℂ) =
      (N : ℂ) * ((enlarged ((x / N) / 1) : ℂ) * (m x / (N : ℂ)))
    rw [div_one]
    field_simp [Complex.ofReal_ne_zero.mpr hN.ne']
  have h₀ : SchwartzMap.smulLeftCLM ℂ (deriv m) χN = frequencyDilate N hN p₀ := by
    ext x
    rw [SchwartzMap.smulLeftCLM_apply_apply hd, smul_eq_mul, frequencyDilate_apply, eq₀, hfun]
    change deriv m x * (enlarged (x / N) : ℂ) =
      (enlarged ((x / N) / 1) : ℂ) * deriv m x
    rw [div_one, mul_comm]
  change inverseKernelL1 (SchwartzMap.smulLeftCLM ℂ m χN) ≤ C * N ∧
    inverseKernelL1 (SchwartzMap.smulLeftCLM ℂ (deriv m) χN) ≤ C
  rw [h₁, h₀, inverseKernelL1_smul, inverseKernelL1_frequencyDilate,
    inverseKernelL1_frequencyDilate, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hN, mul_comm C N]
  exact ⟨mul_le_mul_of_nonneg_left (inverseKernelL1_le_of_H1 p₁ hp₁) hN.le,
    inverseKernelL1_le_of_H1 p₀ hp₀⟩

/-- The enlarged low block kernels of the fixed-force symbol and of its
frequency derivative are uniformly integrable without a dilation factor. -/
theorem cylinderEnlargedLowKernel_L1 {K : ℝ} (hK : 0 ≤ K) :
    ∃ C > 0, ∀ R ∈ Icc (1 / 2 : ℝ) 2, ∀ e : ℝ, |e| ≤ K →
      let m := cylinderWeighted R e 0
      inverseKernelL1 (SchwartzMap.smulLeftCLM ℂ m lineEnlargedLowCutoff) ≤ C ∧
      inverseKernelL1 (SchwartzMap.smulLeftCLM ℂ (deriv m) lineEnlargedLowCutoff) ≤ C := by
  let χ := lineEnlargedLowCutoff
  obtain ⟨M, hM, h⟩ := cylinderRealSymbol_low_H1 hK χ
    (kernelCutoff_compact lineEnlargedLowCutoff_support) lineEnlargedLowCutoff_support
  let C := Real.sqrt Real.pi * Real.sqrt (M ^ 2 + (M / (2 * Real.pi)) ^ 2)
  refine ⟨C, by dsimp [C]; positivity, fun R hR e he => ?_⟩
  obtain ⟨p₁, p₀, eq₁, eq₀, hp₁, hp₀⟩ := h R hR e he
  let m := cylinderWeighted R e 0
  have hm : m.HasTemperateGrowth := cylinderWeighted_temperate hK hR he 0
  have hd : (deriv m).HasTemperateGrowth := by
    simpa only [iteratedDeriv_one] using iteratedDeriv_temperate hm 1
  have h₁ : SchwartzMap.smulLeftCLM ℂ m χ = p₁ := by
    ext x
    rw [SchwartzMap.smulLeftCLM_apply_apply hm, smul_eq_mul, eq₁, mul_comm]
  have h₀ : SchwartzMap.smulLeftCLM ℂ (deriv m) χ = p₀ := by
    ext x
    rw [SchwartzMap.smulLeftCLM_apply_apply hd, smul_eq_mul, eq₀, mul_comm]
  change inverseKernelL1 (SchwartzMap.smulLeftCLM ℂ m χ) ≤ C ∧
    inverseKernelL1 (SchwartzMap.smulLeftCLM ℂ (deriv m) χ) ≤ C
  rw [h₁, h₀]
  exact ⟨inverseKernelL1_le_of_H1 p₁ hp₁, inverseKernelL1_le_of_H1 p₀ hp₀⟩

end

end DropFormation.Manuscript.AppC.Lemma04DyadicMultiplier
