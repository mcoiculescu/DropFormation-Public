import DropFormation.Manuscript.AppC.Lemma04RemainderTemperate
import DropFormation.Manuscript.AppC.Lemma04SchwartzKernelPairing
import DropFormation.Manuscript.AppC.Lemma04AngularQuadraticKernel
import DropFormation.Manuscript.AppC.Lemma04AngularHolderMapping

/-!
# The cylinder commutator identity on Schwartz functions

The cutoff difference splits into its linear part and quadratic Taylor
remainder inside the exact inverse distribution kernel pairing.
-/

set_option autoImplicit false

namespace DropFormation.Manuscript.AppC.Lemma04OffZeroKernel

open MeasureTheory Set
open scoped ContDiff FourierTransform SchwartzMap
open DropFormation.Manuscript.AppC.Lemma04AngularKernelBounds
open DropFormation.Manuscript.AppC.Lemma04AngularHolderMapping
open DropFormation.Manuscript.AppC.Lemma04TaylorRemainder

noncomputable section

/-- The physical angular fixed-force cylinder commutator on Schwartz functions. -/
theorem cylinderAngularSchwartzCommutator_eq {K R e : ℝ} (hK : 0 ≤ K)
    (hR : R ∈ Icc (1 / 2 : ℝ) 2) (he : |e| ≤ K)
    (χ : 𝓢(ℝ, ℝ)) (f : 𝓢(ℝ, ℂ)) (x : ℝ) :
    let m := cylinderAngularSymbol R e
    let χC := fun z : ℝ => (χ z : ℂ)
    (χ x : ℂ) * schwartzLineMultiplier m f x -
        schwartzLineMultiplier m (SchwartzMap.smulLeftCLM ℂ χC f) x =
      (Complex.ofReal (deriv χ x)) * schwartzLineMultiplier (cylinderAngularLinearSymbol R e) f x +
        ∫ z : ℝ, cylinderAngularQuadraticKernel R e z *
          ((cutoffTaylorRemainder χ x z : ℂ) * f (x - z)) := by
  let m := cylinderAngularSymbol R e
  let hm := cylinderAngularSymbol_temperate hK hR he
  let χC := fun z : ℝ => (χ z : ℂ)
  let rC := fun z : ℝ => (cutoffTaylorRemainder χ x z : ℂ)
  let zC := fun z : ℝ => (z : ℂ)
  let zzC := fun z : ℝ => (z : ℂ) ^ 2
  let U : 𝓢'(ℝ, ℂ) := 𝓕⁻ (regularDistribution m hm)
  let F := kernelTestAt x f
  let G := kernelTestAt x (SchwartzMap.smulLeftCLM ℂ χC f)
  let Q := SchwartzMap.smulLeftCLM ℂ rC F
  have hχC : χC.HasTemperateGrowth := Complex.ofRealCLM.hasTemperateGrowth.comp χ.hasTemperateGrowth
  have hrC : rC.HasTemperateGrowth := Complex.ofRealCLM.hasTemperateGrowth.comp
    (cutoffTaylorRemainder_temperate χ x)
  have hzC : zC.HasTemperateGrowth := by dsimp only [zC]; fun_prop
  have hzzC : zzC.HasTemperateGrowth := by dsimp only [zzC]; fun_prop
  have hχ2 : ContDiff ℝ 2 χ := (χ.smooth ⊤).of_le (by simp)
  have hTest :
      (χ x : ℂ) • F - G = (Complex.ofReal (deriv χ x)) • SchwartzMap.smulLeftCLM ℂ zC F +
        SchwartzMap.smulLeftCLM ℂ zzC Q := by
    ext1 z
    simp only [sub_apply, add_apply, smul_apply, smul_eq_mul,
      SchwartzMap.smulLeftCLM_apply_apply hzC, SchwartzMap.smulLeftCLM_apply_apply hzzC,
      SchwartzMap.smulLeftCLM_apply_apply hrC, SchwartzMap.smulLeftCLM_apply_apply hχC,
      F, G, Q, kernelTestAt_apply, χC, zC, zzC, rC]
    have hTaylor := congrArg Complex.ofReal (cutoff_difference_eq_linear_quadratic hχ2 x z)
    push_cast at hTaylor
    calc
      _ = ((χ x : ℂ) - (χ (x - z) : ℂ)) * f (x - z) := by ring
      _ = _ := by rw [hTaylor]; ring
  have hdm := cylinderAngularLinearSymbol_temperate hK hR he
  have hLinear :
      (TemperedDistribution.smulLeftCLM ℂ zC U) F =
        schwartzLineMultiplier (cylinderAngularLinearSymbol R e) f x := by
    change (TemperedDistribution.smulLeftCLM ℂ zC
      (𝓕⁻ (regularDistribution m hm))) F = _
    rw [cylinderAngularLinearKernel_eq hK hR he]
    change (𝓕⁻ (regularDistribution (cylinderAngularLinearSymbol R e) hdm)) F = _
    rw [schwartzLineMultiplier_eq_kernelPairing hdm]
  have hQuad : (TemperedDistribution.smulLeftCLM ℂ zzC U) Q =
      ∫ z : ℝ, cylinderAngularQuadraticKernel R e z *
        ((cutoffTaylorRemainder χ x z : ℂ) * f (x - z)) := by
    change TemperedDistribution.smulLeftCLM ℂ zzC
      (𝓕⁻ (regularDistribution m hm)) Q = _
    rw [cylinderAngularQuadraticKernel_represents hK hR he]
    simp only [Q, SchwartzMap.smulLeftCLM_apply_apply hrC, smul_eq_mul, F, kernelTestAt_apply, rC]
  change (χ x : ℂ) * schwartzLineMultiplier m f x -
      schwartzLineMultiplier m (SchwartzMap.smulLeftCLM ℂ χC f) x = _
  calc
    _ = U ((χ x : ℂ) • F - G) := by
      rw [schwartzLineMultiplier_eq_kernelPairing hm, schwartzLineMultiplier_eq_kernelPairing hm]
      simp only [U, m, F, G, map_sub, map_smul, smul_eq_mul]
    _ = (Complex.ofReal (deriv χ x)) * (TemperedDistribution.smulLeftCLM ℂ zC U) F +
        (TemperedDistribution.smulLeftCLM ℂ zzC U) Q := by
      rw [hTest]
      simp only [map_add, map_smul, smul_eq_mul, TemperedDistribution.smulLeftCLM_apply_apply]
    _ = _ := by rw [hLinear, hQuad]

end

end DropFormation.Manuscript.AppC.Lemma04OffZeroKernel
