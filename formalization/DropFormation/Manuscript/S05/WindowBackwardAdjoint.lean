import DropFormation.Manuscript.AppC.Lemma04AngularKernelBounds
import DropFormation.Manuscript.AppC.Lemma04DyadicMultiplier
import DropFormation.Manuscript.AppC.Lemma04HolderInput
import DropFormation.Manuscript.AppC.Lemma05CylinderSymbol
import DropFormation.Manuscript.S05.WindowBackwardPairing

/-!
# The dilated cylinder symbol in the backward pairing

The Fourier transform of a frequency test pairs the cylinder multiplier
with multiplication of that test by the very same symbol. This is a
bilinear pairing, with the Fourier signs fixed by the definition of the
line multiplier on tempered distributions.
-/

namespace DropFormation.Manuscript.S05.WindowBackwardAdjoint

open Filter MeasureTheory Set
open scoped FourierTransform SchwartzMap TemperedDistribution
open AppC.Lemma04AngularKernelBounds AppC.Lemma04DyadicMultiplier
open AppC.Lemma04HolderInput AppC.Lemma04OffZeroKernel AppC.Lemma04Strip AppC.Lemma05CylinderSymbol
open WindowBackwardPairing

/-- Pointwise division of frequency by the dilation preserves tempered
growth of the cylinder symbol. -/
theorem dilatedAngularSymbol_temperate {K R e : ℝ} (hK : 0 ≤ K)
    (hR : R ∈ Icc (1 / 2 : ℝ) 2) (he : |e| ≤ K) (scale : ℝ) :
    (fun ξ : ℝ => dilatedSymbol R e scale (2 * Real.pi * ξ)).HasTemperateGrowth := by
  have h := (cylinderAngularSymbol_temperate hK hR he).comp
    (ContinuousLinearMap.mul ℝ ℝ scale⁻¹).hasTemperateGrowth
  change (fun ξ : ℝ => cylinderAngularSymbol R e (scale⁻¹ * ξ)).HasTemperateGrowth at h
  simpa only [← div_eq_inv_mul, cylinderAngularSymbol, cylinderWeighted, pow_zero, one_mul,
    dilatedSymbol, mul_div_assoc] using h

/-- The exact bilinear adjoint identity at a Schwartz frequency test. -/
theorem lineMultiplier_apply_fourierTest (m : ℝ → ℂ) (U : 𝓢'(ℝ, ℂ)) (q : 𝓢(ℝ, ℂ)) :
    lineMultiplier m U (𝓕 q) = U (𝓕 (SchwartzMap.smulLeftCLM ℂ m q)) := by
  simp only [lineMultiplier, TemperedDistribution.fourierInv_apply,
    TemperedDistribution.smulLeftCLM_apply_apply, TemperedDistribution.fourier_apply,
    FourierTransform.fourierInv_fourier_eq]

/-- The cylinder action on the real cutoff state pairs with the
propagated frequency test in the exact convention needed by C.5. -/
theorem spatialPairing_dilatedCylinder_adjoint {K R e scale B : ℝ} {z Az : ℝ → ℝ}
    (hK : 0 ≤ K) (hR : R ∈ Icc (1 / 2 : ℝ) 2) (he : |e| ≤ K)
    (hz : Continuous z) (hB : ∀ x, |z x| ≤ B) (q : 𝓢(ℝ, ℂ))
    (hAction : ∀ χ : 𝓢(ℝ, ℂ),
      lineMultiplier (fun ξ => dilatedSymbol R e scale (2 * Real.pi * ξ))
          (Lp.toTemperedDistribution (realProfileLInf hz hB)) χ =
        ∫ x, (Az x : ℂ) * χ x) :
    spatialPairing (fun x => (Az x : ℂ)) (𝓕 (q : ℝ → ℂ)) =
      spatialPairing (fun x => (z x : ℂ))
        (𝓕 (fun ξ => dilatedSymbol R e scale (2 * Real.pi * ξ) * q ξ)) := by
  let m (ξ : ℝ) := dilatedSymbol R e scale (2 * Real.pi * ξ)
  let U := Lp.toTemperedDistribution (realProfileLInf hz hB)
  let Q := SchwartzMap.smulLeftCLM ℂ m q
  have hQ : (Q : ℝ → ℂ) = fun ξ => m ξ * q ξ := by
    funext ξ
    exact SchwartzMap.smulLeftCLM_apply_apply (dilatedAngularSymbol_temperate hK hR he scale) q ξ
  rw [spatialPairing, spatialPairing, ← SchwartzMap.fourier_coe, ← hAction,
    show (fun ξ => dilatedSymbol R e scale (2 * Real.pi * ξ) * q ξ) = (Q : ℝ → ℂ) from hQ.symm,
    ← SchwartzMap.fourier_coe]
  change lineMultiplier m U (𝓕 q) = ∫ x, (z x : ℂ) * (𝓕 Q) x
  rw [lineMultiplier_apply_fourierTest, Lp.toTemperedDistribution_apply]
  apply integral_congr_ae
  filter_upwards [realProfileLInf_ae hz hB] with x hx
  simp only [smul_eq_mul, hx, mul_comm, Q]

end DropFormation.Manuscript.S05.WindowBackwardAdjoint
