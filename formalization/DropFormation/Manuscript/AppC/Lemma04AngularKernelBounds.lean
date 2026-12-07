import DropFormation.Manuscript.AppC.Lemma04DyadicKernelBounds
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Inverse-kernel bounds using angular frequency in the cylinder symbol

Mathlib parametrizes the real-line Fourier transform by the frequency in
cycles per unit length. The cylinder symbol uses angular frequency. Its
localized kernel estimates therefore use the argument `2 * π * ξ`.
-/

set_option autoImplicit false

namespace DropFormation.Manuscript.AppC.Lemma04AngularKernelBounds

open MeasureTheory Set
open scoped FourierTransform SchwartzMap
open DropFormation.Manuscript.AppC.Lemma04DyadicMultiplier
open DropFormation.Manuscript.AppC.Lemma04HolderSymbol
open DropFormation.Manuscript.AppC.Lemma04OffZeroKernel
open DropFormation.Manuscript.AppD.Lemma01FourierScaling
open DropFormation.Manuscript.S07.Lemma03DyadicCutoff
open DropFormation.Manuscript.S07.Lemma03Kernel

noncomputable section

private abbrev angularScale : ℝ := 2 * Real.pi

private theorem angularScale_pos : 0 < angularScale :=
  mul_pos (by norm_num) Real.pi_pos

private theorem angularScale_one_le : 1 ≤ angularScale := by
  change 1 ≤ 2 * Real.pi
  linarith [Real.pi_gt_three]

private theorem angularScale_temperate :
    (fun ξ : ℝ => angularScale * ξ).HasTemperateGrowth :=
  (ContinuousLinearMap.mul ℝ ℝ angularScale).hasTemperateGrowth

/-- The cylinder symbol evaluated at the angular frequency `2 * π * ξ`. -/
def cylinderAngularSymbol (R e : ℝ) (ξ : ℝ) : ℂ :=
  cylinderWeighted R e 0 ((2 * Real.pi) * ξ)

/-- The derivative with respect to angular frequency, evaluated at `2 * π * ξ`. -/
def cylinderAngularDerivativeSymbol (R e : ℝ) (ξ : ℝ) : ℂ :=
  deriv (cylinderWeighted R e 0) ((2 * Real.pi) * ξ)

theorem cylinderAngularSymbol_temperate {K R e : ℝ} (hK : 0 ≤ K)
    (hR : R ∈ Icc (1 / 2 : ℝ) 2) (he : |e| ≤ K) :
    (cylinderAngularSymbol R e).HasTemperateGrowth :=
  (cylinderWeighted_temperate hK hR he 0).comp angularScale_temperate

private theorem cylinderAngular_raw_derivative_temperate {K R e : ℝ} (hK : 0 ≤ K)
    (hR : R ∈ Icc (1 / 2 : ℝ) 2) (he : |e| ≤ K) :
    (deriv (cylinderWeighted R e 0)).HasTemperateGrowth := by
  simpa only [iteratedDeriv_one] using iteratedDeriv_temperate
    (cylinderWeighted_temperate hK hR he 0) 1

theorem cylinderAngularDerivativeSymbol_temperate {K R e : ℝ} (hK : 0 ≤ K)
    (hR : R ∈ Icc (1 / 2 : ℝ) 2) (he : |e| ≤ K) :
    (cylinderAngularDerivativeSymbol R e).HasTemperateGrowth :=
  (cylinderAngular_raw_derivative_temperate hK hR he).comp angularScale_temperate

private theorem inverseKernelL1_pullback {g : ℝ → ℂ} (hg : g.HasTemperateGrowth)
    (χ χphys : 𝓢(ℝ, ℂ)) (hχ : ∀ ξ : ℝ, χ ξ = χphys (angularScale * ξ)) :
    inverseKernelL1 (SchwartzMap.smulLeftCLM ℂ
      (g ∘ (fun ξ : ℝ => angularScale * ξ)) χ) =
      inverseKernelL1 (SchwartzMap.smulLeftCLM ℂ g χphys) := by
  let q := SchwartzMap.smulLeftCLM ℂ g χphys
  let Q := SchwartzMap.smulLeftCLM ℂ (g ∘ (fun ξ : ℝ => angularScale * ξ)) χ
  have hQ : (Q : ℝ → ℂ) = fun ξ : ℝ => q (angularScale * ξ) := by
    funext ξ
    dsimp only [Q, q]
    rw [SchwartzMap.smulLeftCLM_apply_apply (hg.comp angularScale_temperate),
      SchwartzMap.smulLeftCLM_apply_apply hg, Function.comp_apply, hχ ξ]
  change inverseKernelL1 Q = inverseKernelL1 q
  unfold inverseKernelL1
  simp only [SchwartzMap.fourierInv_coe]
  rw [hQ, integral_norm_inverseFourier_dilate (q : ℝ → ℂ) angularScale_pos]

private theorem highCutoff_pullback {N : ℝ} (hN : 0 < N) (ξ : ℝ) :
    lineEnlargedHighCutoff N hN ξ =
      lineEnlargedHighCutoff (angularScale * N) (mul_pos angularScale_pos hN)
        (angularScale * ξ) := by
  change (enlarged (ξ / N) : ℂ) =
    (enlarged ((angularScale * ξ) / (angularScale * N)) : ℂ)
  rw [mul_div_mul_left ξ N angularScale_pos.ne']

/-- The enlarged high kernels have order one for the angular symbol and
order zero for its angular derivative, uniformly in the cylinder parameters. -/
theorem cylinderAngularEnlargedHighKernel_L1 {K : ℝ} (hK : 0 ≤ K) :
    ∃ C > 0, ∀ R ∈ Icc (1 / 2 : ℝ) 2, ∀ e : ℝ, |e| ≤ K → ∀ N : ℝ, 1 ≤ N →
      ∀ hN : 0 < N,
        let m := cylinderAngularSymbol R e
        let m' := cylinderAngularDerivativeSymbol R e
        let χ := lineEnlargedHighCutoff N hN
        inverseKernelL1 (SchwartzMap.smulLeftCLM ℂ m χ) ≤ C * N ∧
        inverseKernelL1 (SchwartzMap.smulLeftCLM ℂ m' χ) ≤ C := by
  obtain ⟨A, hA, hraw⟩ := cylinderEnlargedHighKernel_L1 hK
  refine ⟨A * angularScale, mul_pos hA angularScale_pos, fun R hR e he N hN₁ hN => ?_⟩
  let m := cylinderWeighted R e 0
  let χ := lineEnlargedHighCutoff N hN
  let χphys := lineEnlargedHighCutoff (angularScale * N) (mul_pos angularScale_pos hN)
  have hm : m.HasTemperateGrowth := cylinderWeighted_temperate hK hR he 0
  have hmd : (deriv m).HasTemperateGrowth := cylinderAngular_raw_derivative_temperate hK hR he
  have hχ (ξ : ℝ) : χ ξ = χphys (angularScale * ξ) := highCutoff_pullback hN ξ
  have hrawN := hraw R hR e he (angularScale * N)
    (one_le_mul_of_one_le_of_one_le angularScale_one_le hN₁) (mul_pos angularScale_pos hN)
  change inverseKernelL1
      (SchwartzMap.smulLeftCLM ℂ (m ∘ (fun ξ : ℝ => angularScale * ξ)) χ) ≤
      (A * angularScale) * N ∧
    inverseKernelL1
      (SchwartzMap.smulLeftCLM ℂ (deriv m ∘ (fun ξ : ℝ => angularScale * ξ)) χ) ≤
      A * angularScale
  rw [inverseKernelL1_pullback hm χ χphys hχ, inverseKernelL1_pullback hmd χ χphys hχ]
  exact ⟨hrawN.1.trans_eq (mul_assoc A angularScale N).symm,
    hrawN.2.trans (le_mul_of_one_le_right hA.le angularScale_one_le)⟩

private def lowPhysicalCutoff : 𝓢(ℝ, ℂ) :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
    (ContinuousLinearEquiv.unitsEquivAut ℝ
      (Units.mk0 angularScale⁻¹ (inv_ne_zero angularScale_pos.ne'))) lineEnlargedLowCutoff

private theorem lowPhysicalCutoff_apply (ξ : ℝ) :
    lowPhysicalCutoff ξ = lineEnlargedLowCutoff (ξ / angularScale) := by
  simp [lowPhysicalCutoff, div_eq_mul_inv]

private theorem lowPhysicalCutoff_support :
    tsupport (lowPhysicalCutoff : ℝ → ℂ) ⊆ Icc (-(4 * angularScale)) (4 * angularScale) := by
  apply closure_minimal _ isClosed_Icc
  intro ξ hξ
  change lowPhysicalCutoff ξ ≠ 0 at hξ
  rw [lowPhysicalCutoff_apply] at hξ
  have h := abs_le.mpr (lineEnlargedLowCutoff_support (subset_tsupport _ hξ))
  rw [abs_div, abs_of_pos angularScale_pos, div_le_iff₀ angularScale_pos] at h
  exact abs_le.mp h

private theorem lowCutoff_pullback (ξ : ℝ) :
    lineEnlargedLowCutoff ξ = lowPhysicalCutoff (angularScale * ξ) := by
  rw [lowPhysicalCutoff_apply, mul_div_cancel_left₀ ξ angularScale_pos.ne']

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

/-- The enlarged low kernels for the angular symbol and its angular
derivative are uniformly integrable. -/
theorem cylinderAngularEnlargedLowKernel_L1 {K : ℝ} (hK : 0 ≤ K) :
    ∃ C > 0, ∀ R ∈ Icc (1 / 2 : ℝ) 2, ∀ e : ℝ, |e| ≤ K →
      let m := cylinderAngularSymbol R e
      let m' := cylinderAngularDerivativeSymbol R e
      inverseKernelL1 (SchwartzMap.smulLeftCLM ℂ m lineEnlargedLowCutoff) ≤ C ∧
        inverseKernelL1 (SchwartzMap.smulLeftCLM ℂ m' lineEnlargedLowCutoff) ≤ C := by
  have hc : HasCompactSupport (lowPhysicalCutoff : ℝ → ℂ) :=
    HasCompactSupport.of_support_subset_isCompact isCompact_Icc
      ((subset_tsupport _).trans lowPhysicalCutoff_support)
  obtain ⟨M, hM, hraw⟩ := cylinderRealSymbol_low_H1 hK lowPhysicalCutoff hc
    lowPhysicalCutoff_support
  let C := Real.sqrt Real.pi * Real.sqrt (M ^ 2 + (M / (2 * Real.pi)) ^ 2)
  refine ⟨C, by dsimp [C]; positivity, fun R hR e he => ?_⟩
  obtain ⟨q₁, q₀, eq₁, eq₀, hq₁, hq₀⟩ := hraw R hR e he
  let m := cylinderWeighted R e 0
  have hm : m.HasTemperateGrowth := cylinderWeighted_temperate hK hR he 0
  have hmd : (deriv m).HasTemperateGrowth := cylinderAngular_raw_derivative_temperate hK hR he
  have h₁ : SchwartzMap.smulLeftCLM ℂ m lowPhysicalCutoff = q₁ := by
    ext ξ
    rw [SchwartzMap.smulLeftCLM_apply_apply hm, smul_eq_mul, eq₁, mul_comm]
  have h₀ : SchwartzMap.smulLeftCLM ℂ (deriv m) lowPhysicalCutoff = q₀ := by
    ext ξ
    rw [SchwartzMap.smulLeftCLM_apply_apply hmd, smul_eq_mul, eq₀, mul_comm]
  change inverseKernelL1 (SchwartzMap.smulLeftCLM ℂ
      (m ∘ (fun ξ : ℝ => angularScale * ξ)) lineEnlargedLowCutoff) ≤ C ∧
    inverseKernelL1 (SchwartzMap.smulLeftCLM ℂ
      (deriv m ∘ (fun ξ : ℝ => angularScale * ξ)) lineEnlargedLowCutoff) ≤ C
  rw [inverseKernelL1_pullback hm lineEnlargedLowCutoff lowPhysicalCutoff lowCutoff_pullback,
    inverseKernelL1_pullback hmd lineEnlargedLowCutoff lowPhysicalCutoff lowCutoff_pullback, h₁, h₀]
  exact ⟨inverseKernelL1_le_of_H1 q₁ hq₁, inverseKernelL1_le_of_H1 q₀ hq₀⟩

end

end DropFormation.Manuscript.AppC.Lemma04AngularKernelBounds
