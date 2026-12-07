import DropFormation.Manuscript.AppC.Lemma04ClassicalKernel
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Integrated tails of the cylinder kernel

For a support gap (d), integrating the real kernel bound costs
(d^{-j-1}) for the spatial derivative of order (j). In particular the
kernel and its first derivative give the (1+d^{-2}) distant bound.
-/

set_option autoImplicit false

namespace DropFormation.Manuscript.AppC.Lemma04OffZeroKernel

open MeasureTheory Set
open scoped FourierTransform RealInnerProductSpace

noncomputable section

private theorem integrable_comp_abs_of_Ioi {f : ℝ → ℝ}
    (hf : IntegrableOn f (Ioi 0)) : Integrable (fun x => f |x|) := by
  have hpos : IntegrableOn (fun x : ℝ => f |x|) (Ioi 0) := hf.congr_fun
    (fun _ hx => by rw [abs_of_pos (mem_Ioi.mp hx)]) measurableSet_Ioi
  have hneg : IntegrableOn (fun x : ℝ => f |x|) (Iic 0) := by
    rw [← Measure.map_neg_eq_self (volume : Measure ℝ)]
    let m : MeasurableEmbedding (fun x : ℝ => -x) := (Homeomorph.neg ℝ).measurableEmbedding
    rw [m.integrableOn_map_iff]
    simp_rw [Function.comp_def, abs_neg, neg_preimage, neg_Iic, neg_zero]
    exact (integrableOn_Ici_iff_integrableOn_Ioi (by finiteness)).mpr hpos
  simpa only [Iic_union_Ioi, integrableOn_univ] using hneg.union hpos

/-- Integrating the exponential inverse-power estimate removes one inverse
power of the distance. -/
private theorem tail_integral_of_pointwise {f : ℝ → ℂ} (hf : Measurable f)
    {c C d : ℝ} (hc : 0 < c) (hC : 0 ≤ C) (hd : 0 < d) (j : ℕ)
    (hbound : ∀ x : ℝ, x ≠ 0 → ‖f x‖ ≤ C * Real.exp (-c * |x|) / |x| ^ (j + 2)) :
    IntegrableOn f {x : ℝ | d < |x|} ∧
      (∫ x : ℝ in {x : ℝ | d < |x|}, ‖f x‖) ≤
        (2 * C / ((j : ℝ) + 1)) * Real.exp (-c * d) / d ^ (j + 1) := by
  let a : ℝ := -((j : ℝ) + 2)
  let U : Set ℝ := {x : ℝ | d < |x|}
  let P := fun t : ℝ => C * Real.exp (-c * d) * t ^ a
  let G := (Ioi d).indicator P
  have ha : a < -1 := by dsimp [a]; linarith [Nat.cast_nonneg (α := ℝ) j]
  have hP : IntegrableOn P (Ioi d) :=
    (integrableOn_Ioi_rpow_of_lt ha hd).const_mul _
  have hG : Integrable G := (integrable_indicator_iff measurableSet_Ioi).mpr hP
  have hGabs : Integrable (fun x : ℝ => G |x|) :=
    integrable_comp_abs_of_Ioi hG.integrableOn
  have hU : MeasurableSet U := measurableSet_lt continuous_const.measurable continuous_abs.measurable
  have hpoint (x : ℝ) : ‖U.indicator f x‖ ≤ G |x| := by
    by_cases hx : x ∈ U
    · have hx' : d < |x| := hx
      have hx0 : x ≠ 0 := abs_ne_zero.mp (ne_of_gt (hd.trans hx'))
      rw [indicator_of_mem hx,
        show G |x| = P |x| from indicator_of_mem (show |x| ∈ Ioi d from hx') P]
      have hExp : Real.exp (-c * |x|) ≤ Real.exp (-c * d) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hx'.le (by linarith))
      refine (hbound x hx0).trans ?_
      change C * Real.exp (-c * |x|) / |x| ^ (j + 2) ≤ C * Real.exp (-c * d) * |x| ^ a
      rw [show a = -((j + 2 : ℕ) : ℝ) by simp [a, Nat.cast_add],
        Real.rpow_neg (abs_nonneg _), Real.rpow_natCast, ← div_eq_mul_inv]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hExp hC) (by positivity)
    · have hx' : |x| ∉ Ioi d := hx
      simp only [indicator_of_notMem hx, show G |x| = 0 from indicator_of_notMem hx' P,
        norm_zero, le_refl]
  have hi : Integrable (U.indicator f) :=
    hGabs.mono' (hf.indicator hU).aestronglyMeasurable (Filter.Eventually.of_forall hpoint)
  refine ⟨(integrable_indicator_iff hU).mp hi, ?_⟩
  have hNorm : U.indicator (fun x : ℝ => ‖f x‖) = fun x : ℝ => ‖U.indicator f x‖ := by
    funext x
    by_cases hx : x ∈ U
    · simp [indicator_of_mem hx]
    · simp [indicator_of_notMem hx]
  change (∫ x : ℝ in U, ‖f x‖) ≤ _
  rw [← integral_indicator hU, hNorm]
  refine (integral_mono hi.norm hGabs hpoint).trans_eq ?_
  rw [integral_comp_abs]
  have hI : Ioi (0 : ℝ) ∩ Ioi d = Ioi d := inter_eq_right.mpr (Ioi_subset_Ioi hd.le)
  rw [show G = (Ioi d).indicator P from rfl, setIntegral_indicator measurableSet_Ioi, hI]
  dsimp only [P]
  rw [integral_const_mul, integral_Ioi_rpow_of_lt ha hd]
  have ha' : a + 1 = -((j + 1 : ℕ) : ℝ) := by dsimp [a]; push_cast; ring
  rw [ha', Real.rpow_neg hd.le, Real.rpow_natCast]
  have hj : ((j : ℝ) + 1) ≠ 0 := by positivity
  push_cast
  field_simp [hj, hd.ne']

private theorem measurable_cylinderOffZero {K R e : ℝ} (hK : 0 ≤ K)
    (hR : R ∈ Icc (1 / 2 : ℝ) 2) (he : |e| ≤ K) (j : ℕ) :
    Measurable (cylinderOffZero R e j) := by
  have hF : Continuous (cylinderWeightedInverse R e j) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (-(innerSL ℝ)).continuous₂ (integrable_iteratedDeriv_cylinderWeighted hK hR he j)
  have hW : Continuous inverseWeight := by unfold inverseWeight; fun_prop
  exact hF.measurable.div (hW.measurable.pow_const _)

/-- Integrated tails of every classical derivative of the actual cylinder
kernel, uniformly in the fixed-force parameters and in positive support gap. -/
theorem cylinderKernel_uniform_tailIntegral {K : ℝ} (hK : 0 ≤ K) :
    ∃ c > 0, ∀ j : ℕ, ∃ C ≥ 0,
      ∀ R ∈ Icc (1 / 2 : ℝ) 2, ∀ e : ℝ, |e| ≤ K → ∀ d : ℝ, 0 < d →
        IntegrableOn (iteratedDeriv j (cylinderOffZero R e 0)) {x : ℝ | d < |x|} ∧
          (∫ x : ℝ in {x : ℝ | d < |x|}, ‖iteratedDeriv j (cylinderOffZero R e 0) x‖) ≤
            C * Real.exp (-c * d) / d ^ (j + 1) := by
  obtain ⟨c, hc, h⟩ := iteratedDeriv_cylinderOffZero_decay hK
  refine ⟨c, hc, fun j => ?_⟩
  obtain ⟨C, hj⟩ := h j
  let D := max 0 C
  refine ⟨2 * D / ((j : ℝ) + 1), by dsimp [D]; positivity,
    fun R hR e he d hd => ?_⟩
  let U : Set ℝ := {x : ℝ | d < |x|}
  have hU : MeasurableSet U := measurableSet_lt continuous_const.measurable continuous_abs.measurable
  have heq (x : ℝ) (hx : x ∈ U) :
      iteratedDeriv j (cylinderOffZero R e 0) x = classicalCylinderKernelDeriv R e j x :=
    iteratedDeriv_cylinderOffZero hK hR he j (abs_ne_zero.mp (ne_of_gt (hd.trans hx)))
  have hmeas : Measurable (classicalCylinderKernelDeriv R e j) :=
    measurable_const.mul (measurable_cylinderOffZero hK hR he j)
  have hTail := tail_integral_of_pointwise hmeas hc (le_max_left (0 : ℝ) C) hd j
    (fun x hx => by
      rw [← iteratedDeriv_cylinderOffZero hK hR he j hx]
      exact (hj R hR e he x hx).trans
        (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_max_right (0 : ℝ) C) (Real.exp_nonneg _)) (by positivity)))
  exact ⟨hTail.1.congr_fun (fun x hx => (heq x hx).symm) hU,
    (setIntegral_congr_fun hU (fun x hx => congrArg norm (heq x hx))).trans_le hTail.2⟩

/-- The kernel and first derivative have the common integrated tail used
when the source and cutoff supports are separated. -/
theorem cylinderKernel_uniform_firstTail {K : ℝ} (hK : 0 ≤ K) :
    ∃ c > 0, ∃ C ≥ 0, ∀ R ∈ Icc (1 / 2 : ℝ) 2, ∀ e : ℝ, |e| ≤ K →
      ∀ d : ℝ, 0 < d →
        (∫ x : ℝ in {x : ℝ | d < |x|}, ‖cylinderOffZero R e 0 x‖) +
          (∫ x : ℝ in {x : ℝ | d < |x|}, ‖deriv (cylinderOffZero R e 0) x‖) ≤
          C * (1 + d⁻¹ ^ 2) * Real.exp (-c * d) := by
  obtain ⟨c, hc, h⟩ := cylinderKernel_uniform_tailIntegral hK
  obtain ⟨C₀, hC₀, h₀⟩ := h 0
  obtain ⟨C₁, hC₁, h₁⟩ := h 1
  refine ⟨c, hc, C₀ + C₁, add_nonneg hC₀ hC₁, fun R hR e he d hd => ?_⟩
  have h0 := (h₀ R hR e he d hd).2
  have h1 := (h₁ R hR e he d hd).2
  simp only [iteratedDeriv_zero, zero_add, pow_one] at h0
  simp only [iteratedDeriv_one] at h1
  have hFirst : d⁻¹ ≤ 1 + d⁻¹ ^ 2 := by
    nlinarith [sq_nonneg (d⁻¹ - 1 / 2)]
  have hSecond : d⁻¹ ^ 2 ≤ 1 + d⁻¹ ^ 2 := by linarith
  have ha := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hFirst hC₀)
    (Real.exp_nonneg (-c * d))
  have hb := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hSecond hC₁)
    (Real.exp_nonneg (-c * d))
  refine (add_le_add h0 h1).trans ?_
  norm_num [div_eq_mul_inv, ← inv_pow] at *
  nlinarith only [ha, hb]

end

end DropFormation.Manuscript.AppC.Lemma04OffZeroKernel
