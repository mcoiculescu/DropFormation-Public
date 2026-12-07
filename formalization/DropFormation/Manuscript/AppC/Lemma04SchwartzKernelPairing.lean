import DropFormation.Manuscript.AppC.Lemma04KernelRealization

/-!
# Testing the inverse multiplier at a spatial point

Reflecting and translating a Schwartz test identifies the usual
Schwartz multiplier with pairing against its tempered inverse kernel.
-/

set_option autoImplicit false

namespace DropFormation.Manuscript.AppC.Lemma04OffZeroKernel

open MeasureTheory Filter
open scoped FourierTransform RealInnerProductSpace SchwartzMap

noncomputable section

private theorem reflectedTranslate_antilipschitz (x : ℝ) :
    AntilipschitzWith 1 (fun z : ℝ => x - z) := by
  intro y z
  simp only [ENNReal.coe_one, one_mul, edist_dist, Real.dist_eq]
  rw [show (x - y) - (x - z) = -(y - z) by ring, abs_neg]

/-- The Schwartz test (z mapsto f(x-z)) for kernel evaluation at (x). -/
def kernelTestAt (x : ℝ) (f : 𝓢(ℝ, ℂ)) : 𝓢(ℝ, ℂ) :=
  SchwartzMap.compCLMOfAntilipschitz ℂ (g := fun z : ℝ => x - z)
    (by fun_prop) (reflectedTranslate_antilipschitz x) f

@[simp]
theorem kernelTestAt_apply (x z : ℝ) (f : 𝓢(ℝ, ℂ)) : kernelTestAt x f z = f (x - z) := rfl

private theorem inverseFourier_kernelTestAt (f : 𝓢(ℝ, ℂ)) (x ξ : ℝ) :
    𝓕⁻ (kernelTestAt x f : ℝ → ℂ) ξ =
      Complex.exp ((↑(2 * Real.pi * x * ξ) : ℂ) * Complex.I) * 𝓕 (f : ℝ → ℂ) ξ := by
  rw [Real.fourierInv_eq', Real.fourier_eq', ← integral_const_mul]
  let F := fun z : ℝ => Complex.exp ((↑(2 * Real.pi * inner ℝ z ξ) : ℂ) * Complex.I) *
    f (x - z)
  change (∫ z : ℝ, F z) = _
  rw [← (volume.measurePreserving_sub_left x).integral_comp (measurableEmbedding_subLeft x) F]
  apply integral_congr_ae
  filter_upwards with z
  change Complex.exp ((↑(2 * Real.pi * inner ℝ (x - z) ξ) : ℂ) * Complex.I) *
      f (x - (x - z)) =
    Complex.exp ((↑(2 * Real.pi * x * ξ) : ℂ) * Complex.I) *
      (Complex.exp ((↑(-2 * Real.pi * inner ℝ z ξ) : ℂ) * Complex.I) • f z)
  rw [sub_sub_cancel, smul_eq_mul, ← mul_assoc, ← Complex.exp_add]
  congr 2
  simp only [Real.inner_apply]
  push_cast
  ring

/-- The multiplier with a temperate symbol, acting on a Schwartz input. -/
def schwartzLineMultiplier (m : ℝ → ℂ) (f : 𝓢(ℝ, ℂ)) : 𝓢(ℝ, ℂ) :=
  𝓕⁻ (SchwartzMap.smulLeftCLM ℂ m (𝓕 f))

/-- The Fourier multiplier on Schwartz functions equals evaluation of the
inverse distribution kernel at the reflected translated test. -/
theorem schwartzLineMultiplier_eq_kernelPairing {m : ℝ → ℂ}
    (hm : m.HasTemperateGrowth) (f : 𝓢(ℝ, ℂ)) (x : ℝ) :
    schwartzLineMultiplier m f x =
      (𝓕⁻ (regularDistribution m hm)) (kernelTestAt x f) := by
  rw [TemperedDistribution.fourierInv_apply, regularDistribution_apply]
  unfold schwartzLineMultiplier
  rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq']
  apply integral_congr_ae
  filter_upwards with ξ
  simp only [SchwartzMap.smulLeftCLM_apply_apply hm, smul_eq_mul, SchwartzMap.fourierInv_coe,
    SchwartzMap.fourier_coe, inverseFourier_kernelTestAt]
  have hphase : 2 * Real.pi * inner ℝ ξ x = 2 * Real.pi * x * ξ := by
    rw [Real.inner_apply]
    ring
  rw [hphase]
  ring

end

end DropFormation.Manuscript.AppC.Lemma04OffZeroKernel
