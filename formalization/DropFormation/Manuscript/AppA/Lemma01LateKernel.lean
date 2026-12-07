import DropFormation.Definitions.Geometry
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# The physical kernel estimate in Lemma A.1

For (tin[1/2,1]), integrate first in the centre variable of the
Bogovskiĭ segment formula. The differentiated kernel is a translate and
dilate of the differentiated bump. Its squared (L^2) norm scales by
(t^{-5}) in dimension three. Weighted Cauchy–Schwarz and Fubini then
bound the squared norm of the averaged kernel by the squared (L^1) norm
of the source.
-/

namespace DropFormation.Manuscript.AppA.Lemma01LateKernel

open Filter Function MeasureTheory Set
open scoped ENNReal

noncomputable section

section Averaging

variable {P X : Type*} [MeasurableSpace P] [MeasurableSpace X]
  {μ : Measure P} {ν : Measure X}

/-- Cauchy–Schwarz with the absolute value of a signed density as the
weight. -/
theorem sq_integral_mul_le_weighted {g k : P → ℝ}
    (hg : Measurable g) (hk : Measurable k) (hg₁ : Integrable g μ)
    (hg₂ : Integrable (fun p ↦ |g p| * (k p) ^ 2) μ) :
    (∫ p, g p * k p ∂μ) ^ 2 ≤ (∫ p, |g p| ∂μ) * (∫ p, |g p| * (k p) ^ 2 ∂μ) := by
  let f := fun p ↦ Real.sqrt |g p|
  let h := fun p ↦ Real.sqrt |g p| * |k p|
  have hfm : Measurable f := Real.continuous_sqrt.measurable.comp (continuous_abs.measurable.comp hg)
  have hhm : Measurable h := hfm.mul (continuous_abs.measurable.comp hk)
  have hf₂ (p : P) : f p ^ 2 = |g p| := Real.sq_sqrt (abs_nonneg _)
  have hh₂ (p : P) : h p ^ 2 = |g p| * (k p) ^ 2 := by
    simp only [h, mul_pow, Real.sq_sqrt (abs_nonneg _), sq_abs]
  have hProd (p : P) : f p * h p = |g p * k p| := by
    rw [abs_mul, ← hf₂ p]
    dsimp only [f, h]
    ring
  have hf : MemLp f 2 μ := (memLp_two_iff_integrable_sq hfm.aestronglyMeasurable).2
    (by simp_rw [hf₂]; exact hg₁.abs)
  have hh : MemLp h 2 μ := (memLp_two_iff_integrable_sq hhm.aestronglyMeasurable).2
    (by simpa only [hh₂] using hg₂)
  have hpf : (2 : ℝ).HolderConjugate 2 := by norm_num [Real.holderConjugate_iff]
  have he : ENNReal.ofReal (2 : ℝ) = 2 := by norm_num
  have hCS : (∫ p, f p * h p ∂μ) ≤
      (∫ p, f p ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ)) *
        (∫ p, h p ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ)) :=
    integral_mul_le_Lp_mul_Lq_of_nonneg hpf
    (Eventually.of_forall fun p ↦ Real.sqrt_nonneg |g p|)
    (Eventually.of_forall fun p ↦ mul_nonneg (Real.sqrt_nonneg |g p|) (abs_nonneg (k p)))
    (show MemLp f (ENNReal.ofReal (2 : ℝ)) μ by rwa [he])
    (show MemLp h (ENNReal.ofReal (2 : ℝ)) μ by rwa [he])
  have hCS' : (∫ p, |g p * k p| ∂μ) ≤
      Real.sqrt (∫ p, |g p| ∂μ) * Real.sqrt (∫ p, |g p| * (k p) ^ 2 ∂μ) := by
    simpa only [Real.rpow_two, hf₂, hh₂, hProd, ← Real.sqrt_eq_rpow] using hCS
  have hA : 0 ≤ ∫ p, |g p| ∂μ := integral_nonneg fun _ ↦ abs_nonneg _
  have hB : 0 ≤ ∫ p, |g p| * (k p) ^ 2 ∂μ := integral_nonneg fun _ ↦ mul_nonneg (abs_nonneg _) (sq_nonneg _)
  have hBound := (abs_integral_le_integral_abs (f := fun p ↦ g p * k p)).trans hCS'
  have hSq := (sq_le_sq₀ (abs_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))).2 hBound
  rw [sq_abs, mul_pow, Real.sq_sqrt hA, Real.sq_sqrt hB] at hSq
  exact hSq

/-- An integrable signed density averages a family of uniformly (L^2)
bounded kernels. The estimate retains the integrability of the average. -/
theorem average_kernel_L2 [SFinite μ] [SFinite ν]
    {g : P → ℝ} (hg : Measurable g) (hg₁ : Integrable g μ)
    {K : P × X → ℝ} (hK : Measurable K) {C : ℝ}
    (hSec : ∀ᵐ p ∂μ, Integrable (fun x ↦ K (p, x) ^ 2) ν ∧ (∫ x, K (p, x) ^ 2 ∂ν) ≤ C) :
    MemLp (fun x ↦ ∫ p, g p * K (p, x) ∂μ) 2 ν ∧
      (∫ x, (∫ p, g p * K (p, x) ∂μ) ^ 2 ∂ν) ≤ C * (∫ p, |g p| ∂μ) ^ 2 := by
  let A := ∫ p, |g p| ∂μ
  let E := fun z : P × X ↦ |g z.1| * K z ^ 2
  let Ebar := fun x ↦ ∫ p, E (p, x) ∂μ
  let v := fun x ↦ ∫ p, g p * K (p, x) ∂μ
  have hA : 0 ≤ A := integral_nonneg fun _ ↦ abs_nonneg _
  have hEm : Measurable E := ((continuous_abs.measurable.comp hg).comp measurable_fst).mul
    (hK.pow_const 2)
  have hE₀ (z : P × X) : 0 ≤ E z := mul_nonneg (abs_nonneg _) (sq_nonneg _)
  have hFubiniBound : ∀ᵐ p ∂μ, (∫ x, E (p, x) ∂ν) ≤ C * |g p| := by
    filter_upwards [hSec] with p hp
    change (∫ x, |g p| * K (p, x) ^ 2 ∂ν) ≤ C * |g p|
    rw [integral_const_mul, mul_comm C]
    exact mul_le_mul_of_nonneg_left hp.2 (abs_nonneg _)
  have hEI : Integrable E (μ.prod ν) := by
    refine (integrable_prod_iff hEm.aestronglyMeasurable).2 ⟨?_, ?_⟩
    · exact hSec.mono fun p hp ↦ hp.1.const_mul |g p|
    · have hInner := hEm.stronglyMeasurable.norm.integral_prod_right' (ν := ν)
      refine (hg₁.abs.const_mul C).mono' hInner.aestronglyMeasurable ?_
      filter_upwards [hFubiniBound] with p hp
      rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
      simpa only [Real.norm_of_nonneg (hE₀ _)] using hp
  have hEbarI : Integrable Ebar ν := hEI.swap.integral_prod_left
  have hvMeas : Measurable v := by
    let Kswap := fun z : X × P ↦ g z.2 * K (z.2, z.1)
    have hSwap : Measurable Kswap := (hg.comp measurable_snd).mul (hK.comp measurable_swap)
    exact (hSwap.stronglyMeasurable.integral_prod_right' (ν := μ)).measurable
  have hvBound : ∀ᵐ x ∂ν, v x ^ 2 ≤ A * Ebar x := by
    filter_upwards [hEI.prod_left_ae] with x hx
    exact sq_integral_mul_le_weighted hg (hK.comp measurable_prodMk_right) hg₁ hx
  have hvI : Integrable (fun x ↦ v x ^ 2) ν := by
    refine (hEbarI.const_mul A).mono' (hvMeas.pow_const 2).aestronglyMeasurable ?_
    simpa only [Real.norm_of_nonneg (sq_nonneg _)] using hvBound
  refine ⟨(memLp_two_iff_integrable_sq hvMeas.aestronglyMeasurable).2 hvI, ?_⟩
  have hEint : (∫ x, Ebar x ∂ν) ≤ C * A := by
    have hOuter := integral_mono_ae hEI.integral_prod_left (hg₁.abs.const_mul C) hFubiniBound
    rw [integral_const_mul] at hOuter
    exact (integral_prod_symm E hEI).symm.le.trans ((integral_prod E hEI).le.trans hOuter)
  calc
    _ ≤ ∫ x, A * Ebar x ∂ν := integral_mono_ae hvI (hEbarI.const_mul A) hvBound
    _ = A * ∫ x, Ebar x ∂ν := integral_const_mul A Ebar
    _ ≤ A * (C * A) := mul_le_mul_of_nonneg_left hEint hA
    _ = _ := by dsimp only [A]; ring

end Averaging

/-- The rescaled derivative of the bump in the (z)-first formula. -/
def derivativeKernel (ρ : Cartesian → ℝ) (t : ℝ) (x y : Cartesian) : ℝ :=
  (t ^ 4)⁻¹ * ρ (t⁻¹ • (x - (1 - t) • y))

theorem integral_sq_derivativeKernel (ρ : Cartesian → ℝ) {t : ℝ} (ht : 0 < t)
    (y : Cartesian) :
    (∫ x : Cartesian, derivativeKernel ρ t x y ^ 2) =
      (t ^ 5)⁻¹ * ∫ x : Cartesian, ρ x ^ 2 := by
  let f := fun x : Cartesian ↦ ρ x ^ 2
  simp only [derivativeKernel, mul_pow, integral_const_mul]
  change ((t ^ 4)⁻¹) ^ 2 * (∫ x : Cartesian, f (t⁻¹ • (x - (1 - t) • y))) =
    (t ^ 5)⁻¹ * ∫ x : Cartesian, f x
  have hShift : (∫ x : Cartesian, f (t⁻¹ • (x - (1 - t) • y))) =
      ∫ x : Cartesian, f (t⁻¹ • x) := by
    simpa only [sub_eq_add_neg] using
      (integral_add_right_eq_self (fun x : Cartesian ↦ f (t⁻¹ • x)) (-((1 - t) • y)) (μ := volume))
  rw [hShift,
    Measure.integral_comp_inv_smul_of_nonneg volume f (R := t) ht.le,
    finrank_euclideanSpace_fin, smul_eq_mul]
  field_simp

private theorem integrable_sq_derivativeKernel {ρ : Cartesian → ℝ}
    (hρ : Integrable fun x ↦ ρ x ^ 2) {t : ℝ} (ht : 0 < t) (y : Cartesian) :
    Integrable (fun x ↦ derivativeKernel ρ t x y ^ 2) := by
  simpa only [derivativeKernel, mul_pow, sub_eq_add_neg] using
    (((hρ.comp_smul (inv_ne_zero ht.ne')).comp_add_right (-((1 - t) • y))).const_mul (((t ^ 4)⁻¹) ^ 2))

/-- The late contribution to the derivative in the segment formula. -/
def lateDerivative (g ρ : Cartesian → ℝ) (x : Cartesian) : ℝ :=
  ∫ p, g p.2 * derivativeKernel ρ p.1 x p.2
    ∂((volume.restrict (Icc (1 / 2 : ℝ) 1)).prod volume)

set_option maxHeartbeats 400000 in
/-- The derivative operator for $t \geq 1/2$ maps $L^1$ sources to $L^2$.
The squared bound keeps the exact dilation power and the length of the
time interval. -/
theorem lateDerivative_L2 {g ρ : Cartesian → ℝ}
    (hg : Measurable g) (hg₁ : Integrable g)
    (hρ : Measurable ρ) (hρ₂ : MemLp ρ 2) :
    MemLp (lateDerivative g ρ) 2 ∧
      (∫ x : Cartesian, lateDerivative g ρ x ^ 2) ≤
        8 * (∫ y : Cartesian, |g y|) ^ 2 * (∫ z : Cartesian, ρ z ^ 2) := by
  let T := Icc (1 / 2 : ℝ) 1
  let τ := (volume : Measure ℝ).restrict T
  let μ := τ.prod (volume : Measure Cartesian)
  let G := fun p : ℝ × Cartesian ↦ g p.2
  let K := fun z : (ℝ × Cartesian) × Cartesian ↦ derivativeKernel ρ z.1.1 z.2 z.1.2
  let B := ∫ z : Cartesian, ρ z ^ 2
  have hB : 0 ≤ B := integral_nonneg fun _ ↦ sq_nonneg _
  have hT : Integrable (fun _ : ℝ ↦ (1 : ℝ)) τ := by
    let : IsFiniteMeasure τ := ⟨by rw [Measure.restrict_apply_univ]; exact isCompact_Icc.measure_lt_top⟩
    exact integrable_const _
  have hG : Integrable G μ := by simpa only [G, one_mul] using hT.mul_prod hg₁
  have hKm : Measurable K := by
    dsimp only [K, derivativeKernel]
    have ht : Measurable (fun z : (ℝ × Cartesian) × Cartesian ↦ z.1.1) :=
      measurable_fst.comp measurable_fst
    have hy : Measurable (fun z : (ℝ × Cartesian) × Cartesian ↦ z.1.2) :=
      measurable_snd.comp measurable_fst
    exact (ht.pow_const 4).inv.mul (hρ.comp (ht.inv.smul (measurable_snd.sub
      ((measurable_const.sub ht).smul hy))))
  have hρI : Integrable (fun x : Cartesian ↦ ρ x ^ 2) :=
    (memLp_two_iff_integrable_sq hρ₂.aestronglyMeasurable).1 hρ₂
  have hSec : ∀ᵐ p ∂μ, Integrable (fun x : Cartesian ↦ K (p, x) ^ 2) ∧
      (∫ x : Cartesian, K (p, x) ^ 2) ≤ 32 * B := by
    have hTime : ∀ᵐ p ∂μ, p.1 ∈ T := by
      apply (Measure.ae_prod_iff_ae_ae (measurable_fst measurableSet_Icc)).2
      exact (ae_restrict_mem measurableSet_Icc).mono fun t ht ↦ Eventually.of_forall fun _ ↦ ht
    filter_upwards [hTime] with p hp
    have ht₀ : 0 < p.1 := lt_of_lt_of_le (by norm_num) hp.1
    refine ⟨show Integrable (fun x : Cartesian ↦ K (p, x) ^ 2) from
      integrable_sq_derivativeKernel hρI ht₀ p.2, ?_⟩
    rw [show (∫ x : Cartesian, K (p, x) ^ 2) = (p.1 ^ 5)⁻¹ * B from
      integral_sq_derivativeKernel ρ ht₀ p.2]
    refine mul_le_mul_of_nonneg_right ?_ hB
    calc
      (p.1 ^ 5)⁻¹ ≤ ((1 / 2 : ℝ) ^ 5)⁻¹ :=
        (inv_le_inv₀ (pow_pos ht₀ _) (by norm_num)).2 (pow_le_pow_left₀ (by norm_num) hp.1 5)
      _ = 32 := by norm_num
  obtain ⟨hMem, hNorm⟩ := average_kernel_L2 (μ := μ) (ν := volume) (K := K)
    (hg.comp measurable_snd) hG hKm hSec
  have hIntegral : (∫ p, |G p| ∂μ) = (1 / 2) * ∫ y : Cartesian, |g y| := by
    rw [integral_prod _ hG.abs]
    simp only [G, integral_const, smul_eq_mul, measureReal_def, τ, T,
      Measure.restrict_apply_univ, Real.volume_Icc]
    norm_num
  change MemLp (lateDerivative g ρ) 2 at hMem
  refine ⟨hMem, ?_⟩
  change (∫ x : Cartesian, lateDerivative g ρ x ^ 2) ≤ 32 * B * (∫ p, |G p| ∂μ) ^ 2 at hNorm
  rw [hIntegral] at hNorm
  exact hNorm.trans_eq (by dsimp only [B]; ring)

end

end DropFormation.Manuscript.AppA.Lemma01LateKernel
