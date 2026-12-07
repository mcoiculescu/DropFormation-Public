import DropFormation.Manuscript.AppC.Lemma04CommutatorExtension
import DropFormation.Manuscript.AppC.Lemma05DilationConjugation

/-!
# Spatial dilation on tempered distributions

The moving-window change of variables conjugates the physical cylinder
multiplier and its cutoff commutator on the full Schwartz dual. The
change of variables in the test pairing also applies to bounded data.
-/

set_option autoImplicit false

namespace DropFormation.Manuscript.AppC.Lemma05DistributionDilation

open MeasureTheory Set
open scoped FourierTransform SchwartzMap
open AppD.Lemma01FourierScaling
open Lemma04AngularKernelBounds Lemma04CommutatorExtension Lemma04DyadicMultiplier
open Lemma04HolderInput Lemma04OffZeroKernel Lemma04SchwartzApproximation
open Lemma05CylinderSymbol Lemma05DilationConjugation

noncomputable section

private def dilationEquiv (a : ℝ) (ha : 0 < a) : ℝ ≃L[ℝ] ℝ :=
  ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 a ha.ne')

private def dilateTestCLM (a : ℝ) (ha : 0 < a) : 𝓢(ℝ, ℂ) →L[ℂ] 𝓢(ℝ, ℂ) :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (dilationEquiv a ha)

/-- Positive spatial dilation of a Schwartz test function. -/
def dilateTest (a : ℝ) (ha : 0 < a) (φ : 𝓢(ℝ, ℂ)) : 𝓢(ℝ, ℂ) :=
  dilateTestCLM a ha φ

@[simp] theorem dilateTest_apply (a : ℝ) (ha : 0 < a) (φ : 𝓢(ℝ, ℂ)) (x : ℝ) :
    dilateTest a ha φ x = φ (a * x) := by
  simp [dilateTest, dilateTestCLM, dilationEquiv, mul_comm]

/-- The scaled-coordinate cutoff expressed in the physical coordinate. -/
def dilateCutoff (a : ℝ) (ha : 0 < a) (χ : 𝓢(ℝ, ℝ)) : 𝓢(ℝ, ℝ) :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℝ (dilationEquiv a⁻¹ (inv_pos.mpr ha)) χ

@[simp] theorem dilateCutoff_apply (a : ℝ) (ha : 0 < a) (χ : 𝓢(ℝ, ℝ)) (x : ℝ) :
    dilateCutoff a ha χ x = χ (a⁻¹ * x) := by
  simp [dilateCutoff, dilationEquiv, mul_comm]

/-- The dual extension of `f ↦ fun x => f (a * x)`, with the Jacobian in the test. -/
def dilateDistribution (a : ℝ) (ha : 0 < a) (U : 𝓢'(ℝ, ℂ)) : 𝓢'(ℝ, ℂ) :=
  (a : ℂ)⁻¹ • PointwiseConvergenceCLM.precomp ℂ (dilateTestCLM a⁻¹ (inv_pos.mpr ha)) U

@[simp] theorem dilateDistribution_apply (a : ℝ) (ha : 0 < a) (U : 𝓢'(ℝ, ℂ))
    (φ : 𝓢(ℝ, ℂ)) :
    dilateDistribution a ha U φ = (a : ℂ)⁻¹ • U (dilateTest a⁻¹ (inv_pos.mpr ha) φ) := rfl

/-- A distribution pairing with a function becomes the pairing with its dilation. -/
theorem dilateDistribution_pairing (a : ℝ) (ha : 0 < a) {U : 𝓢'(ℝ, ℂ)} {f : ℝ → ℂ}
    (hPair : ∀ φ : 𝓢(ℝ, ℂ), U φ = ∫ x : ℝ, φ x * f x) (φ : 𝓢(ℝ, ℂ)) :
    dilateDistribution a ha U φ = ∫ x : ℝ, φ x * f (a * x) := by
  rw [dilateDistribution_apply, hPair]
  let G (x : ℝ) : ℂ := φ (a⁻¹ * x) * f x
  calc
    _ = (a : ℂ)⁻¹ • (∫ x : ℝ, G x) := by simp only [G, dilateTest_apply]
    _ = ∫ x : ℝ, G (a * x) := by
      simpa only [abs_of_pos (inv_pos.mpr ha), Complex.real_smul, Complex.ofReal_inv, smul_eq_mul]
        using (Measure.integral_comp_mul_left G a).symm
    _ = _ := by
      have hx (x : ℝ) : a⁻¹ * (a * x) = x := by
        rw [← mul_assoc, inv_mul_cancel₀ ha.ne', one_mul]
      simp only [G, hx]

/-- Dilation commutes with the distribution embedding of bounded continuous real data. -/
theorem dilateDistribution_realProfile (a : ℝ) (ha : 0 < a) {f : ℝ → ℝ} {B : ℝ}
    (hf : Continuous f) (hB : ∀ x : ℝ, |f x| ≤ B) :
    dilateDistribution a ha (Lp.toTemperedDistribution (realProfileLInf hf hB)) =
      Lp.toTemperedDistribution
        (realProfileLInf (f := fun x => f (a * x))
          (hf.comp (continuous_const.mul continuous_id)) (fun x => hB (a * x))) := by
  have hPair {g : ℝ → ℝ} (hg : Continuous g) (hgB : ∀ x : ℝ, |g x| ≤ B) (φ : 𝓢(ℝ, ℂ)) :
      (Lp.toTemperedDistribution (realProfileLInf hg hgB)) φ = ∫ x : ℝ, φ x * (g x : ℂ) := by
    rw [Lp.toTemperedDistribution_apply]
    apply integral_congr_ae
    filter_upwards [realProfileLInf_ae hg hgB] with x hx
    rw [smul_eq_mul, hx]
  ext1 φ
  rw [dilateDistribution_pairing a ha (hPair hf hB) φ, hPair]

private theorem fourier_dilateTest (a : ℝ) (ha : 0 < a) (φ : 𝓢(ℝ, ℂ)) :
    𝓕 (dilateTest a ha φ) = (a : ℂ)⁻¹ • dilateTest a⁻¹ (inv_pos.mpr ha) (𝓕 φ) := by
  apply SchwartzMap.ext
  intro x
  have hφ : (dilateTest a ha φ : ℝ → ℂ) = fun y : ℝ => φ (a * y) :=
    funext (dilateTest_apply a ha φ)
  rw [SchwartzMap.fourier_coe, hφ, fourier_dilate (φ : ℝ → ℂ) ha,
    ← SchwartzMap.fourier_coe]
  simp only [smul_apply, dilateTest_apply, Complex.real_smul, Complex.ofReal_inv,
    smul_eq_mul, div_eq_inv_mul]

private theorem inverseFourier_dilateTest (a : ℝ) (ha : 0 < a) (φ : 𝓢(ℝ, ℂ)) :
    𝓕⁻ (dilateTest a ha φ) = (a : ℂ)⁻¹ • dilateTest a⁻¹ (inv_pos.mpr ha) (𝓕⁻ φ) := by
  apply SchwartzMap.ext
  intro x
  have hφ : (dilateTest a ha φ : ℝ → ℂ) = fun y : ℝ => φ (a * y) :=
    funext (dilateTest_apply a ha φ)
  rw [SchwartzMap.fourierInv_coe, hφ, inverseFourier_dilate (φ : ℝ → ℂ) ha,
    ← SchwartzMap.fourierInv_coe]
  simp only [smul_apply, dilateTest_apply, Complex.real_smul, Complex.ofReal_inv,
    smul_eq_mul, div_eq_inv_mul]

private theorem temperate_comp_mul {m : ℝ → ℂ} (hm : m.HasTemperateGrowth) (a : ℝ) :
    (fun x : ℝ => m (a * x)).HasTemperateGrowth :=
  hm.comp (ContinuousLinearMap.mul ℝ ℝ a).hasTemperateGrowth

/-- Under dilation the operator's symbol is evaluated at frequency `ξ/a`. -/
theorem dilateDistribution_lineMultiplier (a : ℝ) (ha : 0 < a) {m : ℝ → ℂ}
    (hm : m.HasTemperateGrowth) (U : 𝓢'(ℝ, ℂ)) :
    dilateDistribution a ha (lineMultiplier m U) =
      lineMultiplier (fun ξ => m (ξ / a)) (dilateDistribution a ha U) := by
  let ma (ξ : ℝ) := m (ξ / a)
  have hma : ma.HasTemperateGrowth := by
    simpa only [ma, div_eq_inv_mul] using temperate_comp_mul hm a⁻¹
  ext1 φ
  have hInv : 𝓕⁻ (dilateTest a⁻¹ (inv_pos.mpr ha) φ) =
      (a : ℂ) • dilateTest a ha (𝓕⁻ φ) := by
    simpa only [Complex.ofReal_inv, inv_inv] using
      inverseFourier_dilateTest a⁻¹ (inv_pos.mpr ha) φ
  have hProduct : SchwartzMap.smulLeftCLM ℂ m (𝓕⁻ (dilateTest a⁻¹ (inv_pos.mpr ha) φ)) =
      (a : ℂ) • dilateTest a ha (SchwartzMap.smulLeftCLM ℂ ma (𝓕⁻ φ)) := by
    rw [hInv, map_smul]
    congr 1
    apply SchwartzMap.ext
    intro x
    simp only [SchwartzMap.smulLeftCLM_apply_apply hm, dilateTest_apply,
      SchwartzMap.smulLeftCLM_apply_apply hma, ma, mul_div_cancel_left₀ _ ha.ne']
  have hTest : 𝓕 (SchwartzMap.smulLeftCLM ℂ m (𝓕⁻ (dilateTest a⁻¹ (inv_pos.mpr ha) φ))) =
      dilateTest a⁻¹ (inv_pos.mpr ha) (𝓕 (SchwartzMap.smulLeftCLM ℂ ma (𝓕⁻ φ))) := by
    rw [hProduct, FourierTransform.fourier_smul, fourier_dilateTest, smul_smul,
      mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr ha.ne'), one_smul]
  simp only [lineMultiplier, dilateDistribution_apply, TemperedDistribution.fourierInv_apply,
    TemperedDistribution.smulLeftCLM_apply_apply, TemperedDistribution.fourier_apply, hTest, ma]

/-- Physical multiplication is pulled back in the same spatial coordinate. -/
theorem dilateDistribution_smulLeftCLM (a : ℝ) (ha : 0 < a) {χ : ℝ → ℂ}
    (hχ : χ.HasTemperateGrowth) (U : 𝓢'(ℝ, ℂ)) :
    dilateDistribution a ha (TemperedDistribution.smulLeftCLM ℂ χ U) =
      TemperedDistribution.smulLeftCLM ℂ (fun x => χ (a * x)) (dilateDistribution a ha U) := by
  have hχa := temperate_comp_mul hχ a
  ext1 φ
  have hTest : SchwartzMap.smulLeftCLM ℂ χ (dilateTest a⁻¹ (inv_pos.mpr ha) φ) =
      dilateTest a⁻¹ (inv_pos.mpr ha) (SchwartzMap.smulLeftCLM ℂ (fun x => χ (a * x)) φ) := by
    apply SchwartzMap.ext
    intro x
    have hx : a * (a⁻¹ * x) = x := by rw [← mul_assoc, mul_inv_cancel₀ ha.ne', one_mul]
    simp only [SchwartzMap.smulLeftCLM_apply_apply hχ, dilateTest_apply,
      SchwartzMap.smulLeftCLM_apply_apply hχa, hx]
  simp only [dilateDistribution_apply, TemperedDistribution.smulLeftCLM_apply_apply, hTest]

private theorem dilateDistribution_sub (a : ℝ) (ha : 0 < a) (U V : 𝓢'(ℝ, ℂ)) :
    dilateDistribution a ha (U - V) = dilateDistribution a ha U - dilateDistribution a ha V := by
  ext1 φ
  simp only [dilateDistribution_apply, sub_apply, smul_sub]

private theorem cylinderAngularSymbol_dilate (R e a : ℝ) :
    (fun ξ : ℝ => cylinderAngularSymbol R e (ξ / a)) =
      fun ξ : ℝ => dilatedSymbol R e a (2 * Real.pi * ξ) := by
  funext ξ
  simp only [cylinderAngularSymbol, cylinderWeighted, pow_zero, one_mul, dilatedSymbol, mul_div_assoc]

/-- The physical angular cylinder multiplier conjugates to the symbol in Lemma C.5. -/
theorem dilateDistribution_cylinderMultiplier {K R e : ℝ} (hK : 0 ≤ K)
    (hR : R ∈ Icc (1 / 2 : ℝ) 2) (he : |e| ≤ K) (a : ℝ) (ha : 0 < a) (U : 𝓢'(ℝ, ℂ)) :
    dilateDistribution a ha (lineMultiplier (cylinderAngularSymbol R e) U) =
      lineMultiplier (fun ξ : ℝ => dilatedSymbol R e a (2 * Real.pi * ξ))
        (dilateDistribution a ha U) := by
  rw [dilateDistribution_lineMultiplier a ha (cylinderAngularSymbol_temperate hK hR he),
    cylinderAngularSymbol_dilate]

/-- The cutoff commutator with the scaled symbol of Lemma C.5. -/
def dilatedCylinderCommutator (R e a : ℝ) (χ : 𝓢(ℝ, ℝ)) (U : 𝓢'(ℝ, ℂ)) : 𝓢'(ℝ, ℂ) :=
  let m := fun ξ : ℝ => dilatedSymbol R e a (2 * Real.pi * ξ)
  let χC := fun x : ℝ => (χ x : ℂ)
  TemperedDistribution.smulLeftCLM ℂ χC (lineMultiplier m U) -
    lineMultiplier m (TemperedDistribution.smulLeftCLM ℂ χC U)

/-- Dilation identifies the physical cutoff commutator with the one in the moving window. -/
theorem dilateDistribution_cylinderAngularCommutator {K R e : ℝ} (hK : 0 ≤ K)
    (hR : R ∈ Icc (1 / 2 : ℝ) 2) (he : |e| ≤ K)
    (a : ℝ) (ha : 0 < a) (χ : 𝓢(ℝ, ℝ)) (U : 𝓢'(ℝ, ℂ)) :
    dilateDistribution a ha (cylinderAngularCommutator R e (dilateCutoff a ha χ) U) =
      dilatedCylinderCommutator R e a χ (dilateDistribution a ha U) := by
  let χa := dilateCutoff a ha χ
  let χC := fun x : ℝ => (χa x : ℂ)
  have hχa : (fun x : ℝ => (χa x : ℂ)).HasTemperateGrowth :=
    (complexSchwartz χa).hasTemperateGrowth
  have hχ (x : ℝ) : χC (a * x) = (χ x : ℂ) := by
    change (χa (a * x) : ℂ) = (χ x : ℂ)
    rw [show χa (a * x) = χ (a⁻¹ * (a * x)) from dilateCutoff_apply a ha χ (a * x),
      ← mul_assoc, inv_mul_cancel₀ ha.ne', one_mul]
  change dilateDistribution a ha
    (TemperedDistribution.smulLeftCLM ℂ χC (lineMultiplier (cylinderAngularSymbol R e) U) -
      lineMultiplier (cylinderAngularSymbol R e) (TemperedDistribution.smulLeftCLM ℂ χC U)) = _
  simp only [dilatedCylinderCommutator, dilateDistribution_sub,
    dilateDistribution_smulLeftCLM a ha (show χC.HasTemperateGrowth from hχa),
    dilateDistribution_cylinderMultiplier hK hR he a ha, hχ]

end

end DropFormation.Manuscript.AppC.Lemma05DistributionDilation
