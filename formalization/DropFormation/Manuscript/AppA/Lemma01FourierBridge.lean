import DropFormation.Definitions.Geometry
import DropFormation.Manuscript.AppD.Lemma01FourierL2
import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv
import Mathlib.Analysis.Fourier.FourierTransformDeriv
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Fourier transform of the truncated Bogovskiĭ kernel

On a time set bounded away from zero, the derivative kernel is absolutely
integrable. Changing variables in space gives the Fourier dilation factors
in Appendix A.1. With Mathlib's Fourier convention the directional
derivative contributes a factor of (2\pi i).
-/

namespace DropFormation.Manuscript.AppA.Lemma01FourierBridge

open Filter Function MeasureTheory Set
open scoped ENNReal FourierTransform InnerProductSpace SchwartzMap

noncomputable section

/-- The spatial derivative kernel evaluated at a time and source point. -/
def kernelIntegrand (g ρ : Cartesian → ℂ) (p : ℝ × Cartesian) (x : Cartesian) : ℂ :=
  g p.2 * ↑((p.1 ^ 4)⁻¹) * ρ (p.1⁻¹ • (x - (1 - p.1) • p.2))

/-- The derivative kernel integrated over the source and the truncated
time set. -/
def truncatedDerivativeKernel (s : Set ℝ) (g ρ : Cartesian → ℂ) (x : Cartesian) : ℂ :=
  ∫ p, kernelIntegrand g ρ p x ∂((volume.restrict s).prod volume)

private def phase (ξ x : Cartesian) : ℂ :=
  (Real.fourierChar (-⟪x, ξ⟫_ℝ) : ℂ)

private theorem fourier_eq_integral_phase (f : Cartesian → ℂ) (ξ : Cartesian) :
    𝓕 f ξ = ∫ x, phase ξ x * f x := by
  simp only [Real.fourier_eq, phase, Circle.smul_def, smul_eq_mul]

private theorem phase_add (ξ x y : Cartesian) :
    phase ξ (x + y) = phase ξ x * phase ξ y := by
  simp only [phase, inner_add_left, neg_add, AddChar.map_add_eq_mul, Circle.coe_mul]

private theorem phase_smul (t : ℝ) (ξ x : Cartesian) :
    phase ξ (t • x) = phase (t • ξ) x := by
  simp only [phase, real_inner_smul_left, real_inner_smul_right]

private theorem phase_measurable (ξ : Cartesian) : Measurable (phase ξ) := by
  apply Continuous.measurable
  exact continuous_subtype_val.comp (Real.continuous_fourierChar.comp
    ((continuous_id.inner continuous_const).neg))

private theorem phase_norm (ξ x : Cartesian) : ‖phase ξ x‖ = 1 := by
  exact Circle.norm_coe _

private theorem integral_affine_inv_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : Cartesian → E) {t : ℝ} (ht : 0 ≤ t) (a : Cartesian) :
    (∫ x : Cartesian, f (t⁻¹ • (x - a))) = t ^ 3 • ∫ x : Cartesian, f x := by
  rw [integral_sub_right_eq_self (fun x : Cartesian ↦ f (t⁻¹ • x)),
    Measure.integral_comp_inv_smul_of_nonneg volume f ht, finrank_euclideanSpace_fin]

private theorem inv_pow_four_mul_pow_three {t : ℝ} (ht : 0 < t) :
    (t ^ 4)⁻¹ * t ^ 3 = t⁻¹ := by
  field_simp

private theorem kernelIntegrand_measurable {g ρ : Cartesian → ℂ}
    (hg : Measurable g) (hρ : Measurable ρ) :
    Measurable (fun z : (ℝ × Cartesian) × Cartesian ↦ kernelIntegrand g ρ z.1 z.2) := by
  unfold kernelIntegrand
  fun_prop

private theorem integrable_kernelIntegrand_at_time {ρ : Cartesian → ℂ} (hρ : Integrable ρ)
    (g : Cartesian → ℂ) {t : ℝ} (ht : 0 < t) (y : Cartesian) :
    Integrable (kernelIntegrand g ρ (t, y)) := by
  exact ((hρ.comp_smul (inv_ne_zero ht.ne')).comp_sub_right ((1 - t) • y)).const_mul
    (g y * ↑((t ^ 4)⁻¹))

private theorem integral_norm_kernelIntegrand (g ρ : Cartesian → ℂ) {t : ℝ} (ht : 0 < t)
    (y : Cartesian) :
    (∫ x, ‖kernelIntegrand g ρ (t, y) x‖) = t⁻¹ * ‖g y‖ * (∫ x, ‖ρ x‖) := by
  simp only [kernelIntegrand, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (show 0 ≤ (t ^ 4)⁻¹ by positivity)]
  rw [integral_const_mul, integral_affine_inv_smul (fun x : Cartesian ↦ ‖ρ x‖) ht.le
    ((1 - t) • y), smul_eq_mul]
  calc
    _ = ((t ^ 4)⁻¹ * t ^ 3) * ‖g y‖ * (∫ x, ‖ρ x‖) := by ring
    _ = _ := by rw [inv_pow_four_mul_pow_three ht]

private theorem ae_time_mem {s : Set ℝ} (hs : MeasurableSet s) :
    ∀ᵐ p : ℝ × Cartesian ∂((volume.restrict s).prod volume), p.1 ∈ s := by
  apply (Measure.ae_prod_iff_ae_ae (measurable_fst hs)).2
  exact (ae_restrict_mem hs).mono fun _ ht ↦ Eventually.of_forall fun _ ↦ ht

private theorem integrable_sourceNorm {s : Set ℝ} (hsfin : volume s ≠ ∞)
    {g : Cartesian → ℂ} (hg₁ : Integrable g) :
    Integrable (fun p : ℝ × Cartesian ↦ ‖g p.2‖) ((volume.restrict s).prod volume) := by
  let τ : Measure ℝ := volume.restrict s
  let _ : IsFiniteMeasure τ := ⟨by
    rw [show τ univ = volume s by simp [τ]]
    exact hsfin.lt_top⟩
  have h₁ : Integrable (fun _ : ℝ ↦ (1 : ℝ)) τ := integrable_const _
  simpa only [one_mul, τ] using h₁.mul_prod hg₁.norm

private theorem integrable_kernelIntegrand {s : Set ℝ} (hs : MeasurableSet s)
    (hsfin : volume s ≠ ∞) {ε : ℝ} (hε : 0 < ε) (hLower : ∀ t ∈ s, ε ≤ t)
    {g ρ : Cartesian → ℂ} (hg : Measurable g) (hg₁ : Integrable g)
    (hρ : Measurable ρ) (hρ₁ : Integrable ρ) :
    Integrable (fun z : (ℝ × Cartesian) × Cartesian ↦ kernelIntegrand g ρ z.1 z.2)
      (((volume.restrict s).prod volume).prod volume) := by
  let τ : Measure ℝ := volume.restrict s
  let μ : Measure (ℝ × Cartesian) := τ.prod volume
  have hGm := kernelIntegrand_measurable hg hρ
  have hA : 0 ≤ ∫ x, ‖ρ x‖ := integral_nonneg (fun _ ↦ norm_nonneg _)
  have hWeighted : Integrable (fun p : ℝ × Cartesian ↦ (ε⁻¹ * (∫ x, ‖ρ x‖)) * ‖g p.2‖) μ :=
    (integrable_sourceNorm hsfin hg₁).const_mul _
  refine (integrable_prod_iff hGm.aestronglyMeasurable).2 ⟨?_, ?_⟩
  · filter_upwards [ae_time_mem hs] with p hp
    exact integrable_kernelIntegrand_at_time hρ₁ g (hε.trans_le (hLower p.1 hp)) p.2
  · have hM := hGm.stronglyMeasurable.norm.integral_prod_right' (ν := (volume : Measure Cartesian))
    refine hWeighted.mono' hM.aestronglyMeasurable ?_
    filter_upwards [ae_time_mem hs] with p hp
    rw [Real.norm_of_nonneg (integral_nonneg (fun _ ↦ norm_nonneg _))]
    change (∫ x, ‖kernelIntegrand g ρ (p.1, p.2) x‖) ≤ _
    rw [integral_norm_kernelIntegrand g ρ (hε.trans_le (hLower p.1 hp)) p.2]
    calc
      _ ≤ ε⁻¹ * ‖g p.2‖ * (∫ x, ‖ρ x‖) := by
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          ((inv_le_inv₀ (hε.trans_le (hLower p.1 hp)) hε).2 (hLower p.1 hp)) (norm_nonneg _)) hA
      _ = _ := by ring

/-- The truncated operator is absolutely integrable in the spatial variable. -/
theorem integrable_truncatedDerivativeKernel {s : Set ℝ} (hs : MeasurableSet s)
    (hsfin : volume s ≠ ∞) {ε : ℝ} (hε : 0 < ε) (hLower : ∀ t ∈ s, ε ≤ t)
    {g ρ : Cartesian → ℂ} (hg : Measurable g) (hg₁ : Integrable g)
    (hρ : Measurable ρ) (hρ₁ : Integrable ρ) :
    Integrable (truncatedDerivativeKernel s g ρ) :=
  (integrable_kernelIntegrand hs hsfin hε hLower hg hg₁ hρ hρ₁).swap.integral_prod_left

/-- A positive truncation and a bounded bump give an (L^2) spatial kernel
when the source and the bump are integrable. -/
theorem memLp_two_truncatedDerivativeKernel {s : Set ℝ} (hs : MeasurableSet s)
    (hsfin : volume s ≠ ∞) {ε : ℝ} (hε : 0 < ε) (hLower : ∀ t ∈ s, ε ≤ t)
    {g ρ : Cartesian → ℂ} (hg : Measurable g) (hg₁ : Integrable g)
    (hρ : Measurable ρ) (hρ₁ : Integrable ρ) {B : ℝ}
    (hBound : ∀ z, ‖ρ z‖ ≤ B) : MemLp (truncatedDerivativeKernel s g ρ) 2 volume := by
  let μ : Measure (ℝ × Cartesian) := (volume.restrict s).prod volume
  let D := truncatedDerivativeKernel s g ρ
  let M : ℝ × Cartesian → ℝ := fun p ↦ ((ε ^ 4)⁻¹ * B) * ‖g p.2‖
  let C := ∫ p, M p ∂μ
  have hM : Integrable M μ := (integrable_sourceNorm hsfin hg₁).const_mul _
  have hD₁ : Integrable D := integrable_truncatedDerivativeKernel hs hsfin hε hLower hg hg₁ hρ hρ₁
  have hDm : Measurable D := by
    have hm := ((kernelIntegrand_measurable hg hρ).comp measurable_swap).stronglyMeasurable
    exact (hm.integral_prod_right' (ν := μ)).measurable
  have hD_bound (x : Cartesian) : ‖D x‖ ≤ C := by
    apply norm_integral_le_of_norm_le hM
    filter_upwards [ae_time_mem hs] with p hp
    have ht := hε.trans_le (hLower p.1 hp)
    have hScale := inv_anti₀ (pow_pos hε 4) (pow_le_pow_left₀ hε.le (hLower p.1 hp) 4)
    simp only [kernelIntegrand, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (show 0 ≤ (p.1 ^ 4)⁻¹ by positivity)]
    calc
      _ ≤ (‖g p.2‖ * (ε ^ 4)⁻¹) * B :=
        mul_le_mul (mul_le_mul_of_nonneg_left hScale (norm_nonneg _))
          (hBound _) (norm_nonneg _) (mul_nonneg (norm_nonneg _) (by positivity))
      _ = M p := by dsimp only [M]; ring
  apply (memLp_two_iff_integrable_sq_norm hDm.aestronglyMeasurable).2
  refine (hD₁.norm.const_mul C).mono' (hDm.norm.pow_const 2).aestronglyMeasurable ?_
  exact Eventually.of_forall fun x ↦ by
    rw [Real.norm_of_nonneg (sq_nonneg _), sq]
    exact mul_le_mul_of_nonneg_right (hD_bound x) (norm_nonneg _)

private theorem integral_phase_kernelIntegrand (g ρ : Cartesian → ℂ)
    {t : ℝ} (ht : 0 < t) (y ξ : Cartesian) :
    (∫ x, phase ξ x * kernelIntegrand g ρ (t, y) x) =
      ↑(t⁻¹) * 𝓕 ρ (t • ξ) * (phase ((1 - t) • ξ) y * g y) := by
  let a : Cartesian := (1 - t) • y
  let f := fun z : Cartesian ↦ phase ξ (a + t • z) * ρ z
  have hArg (x : Cartesian) : a + t • (t⁻¹ • (x - a)) = x := by
    rw [smul_smul, mul_inv_cancel₀ ht.ne', one_smul]
    abel
  have hF : (∫ z, f z) = phase ξ a * 𝓕 ρ (t • ξ) := by
    simp only [f, phase_add, phase_smul, mul_assoc, integral_const_mul, fourier_eq_integral_phase]
  have hScale : (↑((t ^ 4)⁻¹) : ℂ) * ↑(t ^ 3) = ↑(t⁻¹) := by
    exact_mod_cast inv_pow_four_mul_pow_three ht
  calc
    (∫ x, phase ξ x * kernelIntegrand g ρ (t, y) x) =
        (g y * ↑((t ^ 4)⁻¹)) * ∫ x : Cartesian, f (t⁻¹ • (x - a)) := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      exact Eventually.of_forall fun x ↦ by
        dsimp only [kernelIntegrand, Prod.fst, Prod.snd, f]
        rw [hArg]
        ring
    _ = (g y * ↑((t ^ 4)⁻¹)) * ((t ^ 3) • (phase ξ a * 𝓕 ρ (t • ξ))) := by
      rw [integral_affine_inv_smul f ht.le a, hF]
    _ = _ := by
      rw [Complex.real_smul]
      calc
        _ = (↑((t ^ 4)⁻¹) * ↑(t ^ 3)) * 𝓕 ρ (t • ξ) * (phase ξ a * g y) := by ring
        _ = _ := by rw [hScale, show phase ξ a = phase ((1 - t) • ξ) y from phase_smul _ _ _]

/-- The actual Fourier integral of the truncated derivative kernel. -/
theorem fourier_truncatedDerivativeKernel {s : Set ℝ} (hs : MeasurableSet s)
    (hsfin : volume s ≠ ∞) {ε : ℝ} (hε : 0 < ε) (hLower : ∀ t ∈ s, ε ≤ t)
    {g ρ : Cartesian → ℂ} (hg : Measurable g) (hg₁ : Integrable g)
    (hρ : Measurable ρ) (hρ₁ : Integrable ρ) (ξ : Cartesian) :
    𝓕 (truncatedDerivativeKernel s g ρ) ξ =
      ∫ t in s, ↑(t⁻¹) * 𝓕 ρ (t • ξ) * 𝓕 g ((1 - t) • ξ) := by
  let μ : Measure (ℝ × Cartesian) := (volume.restrict s).prod volume
  let F := fun p : ℝ × Cartesian ↦ fun x : Cartesian ↦ phase ξ x * kernelIntegrand g ρ p x
  have hG := integrable_kernelIntegrand hs hsfin hε hLower hg hg₁ hρ hρ₁
  have hFm : Measurable (uncurry F) :=
    ((phase_measurable ξ).comp measurable_snd).mul (kernelIntegrand_measurable hg hρ)
  have hF : Integrable (uncurry F) (μ.prod volume) := by
    refine hG.norm.mono' hFm.aestronglyMeasurable ?_
    exact Eventually.of_forall fun z ↦ by simp only [uncurry, F, norm_mul, phase_norm, one_mul, le_refl]
  calc
    𝓕 (truncatedDerivativeKernel s g ρ) ξ =
        ∫ x, ∫ p, F p x ∂μ := by
      simp only [fourier_eq_integral_phase, truncatedDerivativeKernel, F, μ, integral_const_mul]
    _ = ∫ p, (∫ x, F p x) ∂μ := (integral_integral_swap hF).symm
    _ = ∫ t in s, ∫ y, ∫ x, F (t, y) x := integral_prod _ hF.integral_prod_left
    _ = _ := by
      apply setIntegral_congr_fun hs
      intro t ht
      simp only [F, integral_phase_kernelIntegrand g ρ (hε.trans_le (hLower t ht)),
        integral_const_mul, ← fourier_eq_integral_phase]

/-- The Fourier multiplier of a Cartesian derivative of the smooth bump. -/
theorem fourier_schwartz_directionalDerivative (φ : 𝓢(Cartesian, ℂ)) (v ξ : Cartesian) :
    𝓕 (fun x ↦ fderiv ℝ φ x v) ξ =
      (2 * (Real.pi : ℂ) * Complex.I * ↑⟪ξ, v⟫_ℝ) * 𝓕 (φ : Cartesian → ℂ) ξ := by
  have hD : Integrable (fderiv ℝ φ) := (SchwartzMap.fderivCLM ℝ Cartesian ℂ φ).integrable
  rw [← Real.fourier_continuousLinearMap_apply hD,
    Real.fourier_fderiv φ.integrable φ.differentiable hD]
  simp only [VectorFourier.fourierSMulRight_apply, neg_apply,
    innerSL_apply_apply ℝ, Complex.real_smul, smul_eq_mul, Complex.ofReal_neg,
    neg_mul, mul_neg, neg_neg, mul_assoc]

/-- The truncated derivative of a Cartesian component has the Fourier
integrand from Appendix A.1, with Mathlib's factor (2\pi). -/
theorem fourier_truncatedDerivativeKernel_schwartz {s : Set ℝ} (hs : MeasurableSet s)
    (hsfin : volume s ≠ ∞) {ε : ℝ} (hε : 0 < ε) (hLower : ∀ t ∈ s, ε ≤ t)
    {g : Cartesian → ℂ} (hg : Measurable g) (hg₁ : Integrable g)
    (φ : 𝓢(Cartesian, ℂ)) (j : Fin 3) (ξ : Cartesian) :
    𝓕 (truncatedDerivativeKernel s g
      (fun x ↦ fderiv ℝ φ x (EuclideanSpace.single j 1))) ξ =
      ↑(2 * Real.pi) * ∫ t in s,
        (Complex.I * (ξ j : ℂ)) * 𝓕 (φ : Cartesian → ℂ) (t • ξ) * 𝓕 g ((1 - t) • ξ) := by
  let v : Cartesian := EuclideanSpace.single j 1
  let ρ : 𝓢(Cartesian, ℂ) :=
    SchwartzMap.evalCLM ℝ Cartesian ℂ v (SchwartzMap.fderivCLM ℝ Cartesian ℂ φ)
  have hρ : (ρ : Cartesian → ℂ) = fun x ↦ fderiv ℝ φ x v := rfl
  change 𝓕 (truncatedDerivativeKernel s g (fun x ↦ fderiv ℝ φ x v)) ξ = _
  rw [← hρ, fourier_truncatedDerivativeKernel hs hsfin hε hLower hg hg₁
    ρ.continuous.measurable ρ.integrable, ← integral_const_mul]
  apply setIntegral_congr_fun hs
  intro t ht
  have ht₀ := hε.trans_le (hLower t ht)
  have hScale : (↑(t⁻¹) : ℂ) * (t : ℂ) = 1 := by
    exact_mod_cast inv_mul_cancel₀ ht₀.ne'
  have hInner : ⟪ξ, v⟫_ℝ = ξ j := by simp [v, EuclideanSpace.inner_single_right]
  change ↑(t⁻¹) * 𝓕 (ρ : Cartesian → ℂ) (t • ξ) * 𝓕 g ((1 - t) • ξ) = _
  rw [hρ, fourier_schwartz_directionalDerivative, real_inner_smul_left, hInner,
    Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_ofNat]
  linear_combination ((2 : ℂ) * ↑Real.pi * Complex.I * (ξ j : ℂ) *
    𝓕 (φ : Cartesian → ℂ) (t • ξ) * 𝓕 g ((1 - t) • ξ)) * hScale

private theorem eLpNorm_two_sq (f : Cartesian → ℂ) :
    eLpNorm f 2 volume ^ (2 : ℕ) = ∫⁻ x, ‖f x‖ₑ ^ (2 : ℕ) := by
  simpa only [NNReal.coe_ofNat, ENNReal.coe_ofNat, ENNReal.rpow_two] using
    (eLpNorm_nnreal_pow_eq_lintegral (f := f) (μ := volume)
      (show (2 : NNReal) ≠ 0 by norm_num))

/-- Plancherel transfers the early Fourier square estimate to the actual
truncated spatial derivative. -/
theorem lintegral_sq_truncatedDerivativeKernel_schwartz {s : Set ℝ} (hs : MeasurableSet s)
    (hsfin : volume s ≠ ∞) {ε : ℝ} (hε : 0 < ε) (hLower : ∀ t ∈ s, ε ≤ t)
    {g : Cartesian → ℂ} (hg : Measurable g) (hg₁ : Integrable g)
    (φ : 𝓢(Cartesian, ℂ)) (j : Fin 3) :
    (∫⁻ x, ‖truncatedDerivativeKernel s g
      (fun z ↦ fderiv ℝ φ z (EuclideanSpace.single j 1)) x‖ₑ ^ 2) =
      ‖((2 * Real.pi : ℝ) : ℂ)‖ₑ ^ 2 *
        ∫⁻ ξ, ‖∫ t in s,
          (Complex.I * (ξ j : ℂ)) * 𝓕 (φ : Cartesian → ℂ) (t • ξ) * 𝓕 g ((1 - t) • ξ)‖ₑ ^ 2 := by
  let v : Cartesian := EuclideanSpace.single j 1
  let ρ : 𝓢(Cartesian, ℂ) :=
    SchwartzMap.evalCLM ℝ Cartesian ℂ v (SchwartzMap.fderivCLM ℝ Cartesian ℂ φ)
  let D := truncatedDerivativeKernel s g ρ
  have hD₁ : Integrable D :=
    integrable_truncatedDerivativeKernel hs hsfin hε hLower hg hg₁ ρ.continuous.measurable ρ.integrable
  have hD₂ : MemLp D 2 volume :=
    memLp_two_truncatedDerivativeKernel hs hsfin hε hLower hg hg₁ ρ.continuous.measurable ρ.integrable
      (SchwartzMap.norm_le_seminorm ℝ ρ)
  have hF (ξ : Cartesian) : 𝓕 D ξ =
      ↑(2 * Real.pi) * ∫ t in s,
        (Complex.I * (ξ j : ℂ)) * 𝓕 (φ : Cartesian → ℂ) (t • ξ) * 𝓕 g ((1 - t) • ξ) :=
    fourier_truncatedDerivativeKernel_schwartz hs hsfin hε hLower hg hg₁ φ j ξ
  change (∫⁻ x, ‖D x‖ₑ ^ (2 : ℕ)) = _
  rw [← eLpNorm_two_sq,
    ← DropFormation.Manuscript.AppD.Lemma01FourierL2.integral_fourier_eLpNorm_two hD₁ hD₂,
    eLpNorm_two_sq]
  simp only [hF, enorm_mul, mul_pow]
  exact lintegral_const_mul' _ _ (by finiteness)

end

end DropFormation.Manuscript.AppA.Lemma01FourierBridge
