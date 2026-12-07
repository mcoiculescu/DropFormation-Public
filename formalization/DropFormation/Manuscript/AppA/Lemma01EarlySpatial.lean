import DropFormation.Manuscript.AppA.Lemma01EarlyFourier
import DropFormation.Manuscript.AppA.Lemma01FourierBridge
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier

/-!
# The short-time spatial derivative estimate in Lemma A.1

Plancherel transports the uniform Fourier estimate to the actual
spatial Bogovskiĭ derivative on (\varepsilon<t\leq 1/2).
-/

namespace DropFormation.Manuscript.AppA.Lemma01EarlySpatial

open MeasureTheory Set
open scoped ENNReal FourierTransform NNReal SchwartzMap

open DropFormation.Manuscript.AppA.Lemma01EarlyFourier
open DropFormation.Manuscript.AppA.Lemma01FourierBridge
open DropFormation.Manuscript.AppD.Lemma01FourierL2

noncomputable section

/-- The actual derivative of the truncated short-time component. -/
def earlySpatialDerivative (g : Cartesian → ℂ) (φ : 𝓢(Cartesian, ℂ))
    (j : Fin 3) (ε : ℝ) : Cartesian → ℂ :=
  truncatedDerivativeKernel (Ioc ε (1 / 2 : ℝ)) g
    (fun z ↦ fderiv ℝ φ z (EuclideanSpace.single j 1))

private theorem ofReal_integral_sq_norm {f : Cartesian → ℂ} (hf : MemLp f 2 volume) :
    ENNReal.ofReal (∫ x, ‖f x‖ ^ 2) = ∫⁻ x, ‖f x‖ₑ ^ 2 := by
  have hf₂ := (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).1 hf
  rw [ofReal_integral_eq_lintegral_ofReal hf₂ (ae_of_all _ fun _ ↦ sq_nonneg _)]
  simp_rw [ENNReal.ofReal_pow (norm_nonneg _) 2, ofReal_norm]

private theorem fourier_sq_norm {g : Cartesian → ℂ} (hg₁ : Integrable g)
    (hg₂ : MemLp g 2 volume) : (∫⁻ ξ, ‖𝓕 g ξ‖ₑ ^ 2) = ∫⁻ x, ‖g x‖ₑ ^ 2 := by
  have h (f : Cartesian → ℂ) : eLpNorm f 2 volume ^ (2 : ℕ) = ∫⁻ x, ‖f x‖ₑ ^ 2 := by
    simpa only [NNReal.coe_ofNat, ENNReal.coe_ofNat, ENNReal.rpow_two] using
      (eLpNorm_nnreal_pow_eq_lintegral (f := f) (μ := volume) (show (2 : ℝ≥0) ≠ 0 by norm_num))
  rw [← h, integral_fourier_eLpNorm_two hg₁ hg₂, h]

/-- A radial Fourier bound controls the ordinary spatial square integral,
uniformly over all positive lower truncations. -/
theorem earlySpatialDerivative_L2_of_rayBound {g : Cartesian → ℂ}
    (hg : Measurable g) (hg₁ : Integrable g) (hg₂ : MemLp g 2 volume)
    (φ : 𝓢(Cartesian, ℂ)) (M : ℝ≥0)
    (hM : ∀ ξ : Cartesian, (∫⁻ s in Ioi 0, rayWeight (𝓕 (φ : Cartesian → ℂ)) s ξ) ≤ M)
    (j : Fin 3) {ε : ℝ} (hε : 0 < ε) :
    MemLp (earlySpatialDerivative g φ j ε) 2 volume ∧
      (∫ x, ‖earlySpatialDerivative g φ j ε x‖ ^ 2) ≤
        ((2 * Real.pi) ^ 2 * (4 * (M : ℝ) ^ 2)) * ∫ x, ‖g x‖ ^ 2 := by
  let s := Ioc ε (1 / 2 : ℝ)
  let v : Cartesian := EuclideanSpace.single j 1
  let ρ : 𝓢(Cartesian, ℂ) :=
    SchwartzMap.evalCLM ℝ Cartesian ℂ v (SchwartzMap.fderivCLM ℝ Cartesian ℂ φ)
  have hs : MeasurableSet s := measurableSet_Ioc
  have hsfin : volume s ≠ ∞ :=
    ((measure_mono Ioc_subset_Icc_self).trans_lt isCompact_Icc.measure_lt_top).ne
  have hsLower (t : ℝ) (ht : t ∈ s) : ε ≤ t := ht.1.le
  have hD : MemLp (earlySpatialDerivative g φ j ε) 2 volume :=
    memLp_two_truncatedDerivativeKernel hs hsfin hε hsLower hg hg₁
      ρ.continuous.measurable ρ.integrable (SchwartzMap.norm_le_seminorm ℝ ρ)
  have hφF : Measurable (𝓕 (φ : Cartesian → ℂ)) := (𝓕 φ).continuous.measurable
  have hgF : Measurable (𝓕 g) :=
    (VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (innerSL ℝ).continuous₂ hg₁).measurable
  have hEarly := lintegral_earlyFourierComponent_sq_le hφF hgF M hM j hε.le
  have hPhysical := lintegral_sq_truncatedDerivativeKernel_schwartz hs hsfin hε hsLower
    hg hg₁ φ j
  change (∫⁻ x, ‖earlySpatialDerivative g φ j ε x‖ₑ ^ (2 : ℕ)) =
    ‖((2 * Real.pi : ℝ) : ℂ)‖ₑ ^ (2 : ℕ) *
      ∫⁻ ξ, ‖earlyFourierComponent (𝓕 (φ : Cartesian → ℂ)) (𝓕 g) j ε ξ‖ₑ ^ (2 : ℕ)
    at hPhysical
  have hBound := hPhysical.le.trans
    (mul_le_mul_right hEarly (‖((2 * Real.pi : ℝ) : ℂ)‖ₑ ^ (2 : ℕ)))
  have hPi : 0 ≤ 2 * Real.pi := by positivity
  have hCoeff : ‖((2 * Real.pi : ℝ) : ℂ)‖ₑ ^ (2 : ℕ) =
      ENNReal.ofReal ((2 * Real.pi) ^ (2 : ℕ)) := by
    rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg hPi, ENNReal.ofReal_pow hPi]
  have hMcast : 4 * (M : ℝ≥0∞) ^ (2 : ℕ) = ENNReal.ofReal (4 * (M : ℝ) ^ (2 : ℕ)) := by
    rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_pow M.coe_nonneg,
      ENNReal.ofReal_ofNat, ENNReal.ofReal_coe_nnreal]
  rw [← ofReal_integral_sq_norm hD, hCoeff, hMcast, fourier_sq_norm hg₁ hg₂,
    ← ofReal_integral_sq_norm hg₂, ← mul_assoc, ← ENNReal.ofReal_mul (sq_nonneg _),
    ← ENNReal.ofReal_mul (by positivity)] at hBound
  exact ⟨hD, (ENNReal.ofReal_le_ofReal_iff (by
    exact mul_nonneg (by positivity) (integral_nonneg fun _ ↦ sq_nonneg _))).1 hBound⟩

/-- Every Schwartz bump admits a constant for the uniform truncated
short-time spatial estimate. -/
theorem exists_earlySpatialDerivative_L2 (φ : 𝓢(Cartesian, ℂ)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {g : Cartesian → ℂ}, Measurable g → Integrable g →
      MemLp g 2 volume → ∀ (j : Fin 3) {ε : ℝ}, 0 < ε →
      MemLp (earlySpatialDerivative g φ j ε) 2 volume ∧
        (∫ x, ‖earlySpatialDerivative g φ j ε x‖ ^ 2) ≤ C * ∫ x, ‖g x‖ ^ 2 := by
  obtain ⟨M, hM⟩ := exists_schwartz_ray_bound (𝓕 φ)
  refine ⟨(2 * Real.pi) ^ 2 * (4 * (M : ℝ) ^ 2), by positivity, ?_⟩
  intro g hg hg₁ hg₂ j ε hε
  exact earlySpatialDerivative_L2_of_rayBound hg hg₁ hg₂ φ M hM j hε

end

end DropFormation.Manuscript.AppA.Lemma01EarlySpatial
