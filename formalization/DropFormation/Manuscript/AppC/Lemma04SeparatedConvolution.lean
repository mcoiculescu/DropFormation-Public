import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Tactic

/-!
# Differentiation of a kernel integral off its source

A positive distance to the source supplies an integrable majorant for
nearby derivatives. The actual value and derivative use the integrated
kernel tails at the given point.
-/

set_option autoImplicit false

namespace DropFormation.Manuscript.AppC.Lemma04SeparatedConvolution

open MeasureTheory Set Filter
open scoped Topology

noncomputable section

/-- Kernel integral with the source variable held fixed. -/
def separatedKernelIntegral (k : ℝ → ℂ) (f : ℝ → ℝ) (x : ℝ) : ℂ :=
  ∫ y : ℝ, k (x - y) * (f y : ℂ)

theorem separatedIntegrand_integrable_and_bound {k : ℝ → ℂ} {f : ℝ → ℝ}
    {x d D B : ℝ} (hd : D < d) (hk : Measurable k) (hf : Continuous f)
    (hTail : IntegrableOn k {z : ℝ | D < |z|})
    (hB : ∀ y, |f y| ≤ B) (hgap : ∀ y, |x - y| < d → f y = 0) :
    Integrable (fun y : ℝ => k (x - y) * (f y : ℂ)) ∧
      ‖separatedKernelIntegral k f x‖ ≤
        (∫ z : ℝ in {z : ℝ | D < |z|}, ‖k z‖) * B := by
  let V : Set ℝ := {z : ℝ | D < |z|}
  let p := V.indicator (fun z : ℝ => ‖k z‖ * B)
  have hV : MeasurableSet V := measurableSet_lt continuous_const.measurable continuous_abs.measurable
  have hp : Integrable p := (integrable_indicator_iff hV).2 (hTail.norm.mul_const B)
  have hpoint (z : ℝ) : ‖k z * (f (x - z) : ℂ)‖ ≤ p z := by
    by_cases hz : z ∈ V
    · rw [show p z = ‖k z‖ * B from indicator_of_mem hz _, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (hB _) (norm_nonneg _)
    · have hzd : |z| < d := (le_of_not_gt hz).trans_lt hd
      have heq : f (x - z) = 0 := hgap _ (by simpa only [sub_sub_cancel] using hzd)
      simp [heq, p, indicator_of_notMem hz]
  have hmeas : AEStronglyMeasurable (fun z : ℝ => k z * (f (x - z) : ℂ)) volume :=
    hk.aestronglyMeasurable.mul
      ((Complex.continuous_ofReal.comp (hf.comp (continuous_const.sub continuous_id))).aestronglyMeasurable)
  have hi := hp.mono' hmeas (.of_forall hpoint)
  have hshift := (volume.measurePreserving_sub_left x).integrable_comp_of_integrable hi
  refine ⟨?_, ?_⟩
  · simpa only [Function.comp_def, sub_sub_cancel] using hshift
  · unfold separatedKernelIntegral
    rw [← (volume.measurePreserving_sub_left x).integral_comp (measurableEmbedding_subLeft x)]
    simp only [sub_sub_cancel]
    refine (norm_integral_le_of_norm_le hp (.of_forall hpoint)).trans_eq ?_
    rw [show p = V.indicator (fun z : ℝ => ‖k z‖ * B) from rfl,
      integral_indicator hV, integral_mul_const]

private theorem integrable_abs_exponential {c : ℝ} (hc : 0 < c) :
    Integrable (fun t : ℝ => Real.exp (-c * |t|)) volume := by
  have hleft : IntegrableOn (fun t : ℝ => Real.exp (-c * |t|)) (Iic 0) :=
    (integrableOn_exp_mul_Iic hc 0).congr_fun
      (fun _ ht => by rw [abs_of_nonpos (mem_Iic.mp ht), neg_mul_neg]) measurableSet_Iic
  have hright : IntegrableOn (fun t : ℝ => Real.exp (-c * |t|)) (Ioi 0) :=
    (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hc) 0).congr_fun
      (fun _ ht => by rw [abs_of_pos (mem_Ioi.mp ht)]) measurableSet_Ioi
  simpa only [Iic_union_Ioi, integrableOn_univ] using hleft.union hright

/-- The derivative at a separated point is the integral against the first
kernel derivative. -/
theorem hasDerivAt_separatedKernelIntegral {k k' : ℝ → ℂ} {f : ℝ → ℝ}
    {x d B c C : ℝ} (hd : 0 < d) (hc : 0 < c) (hC : 0 ≤ C)
    (hk : Measurable k) (hk' : Measurable k') (hf : Continuous f)
    (hTail : IntegrableOn k {z : ℝ | d / 2 < |z|})
    (hB : ∀ y, |f y| ≤ B) (hgap : ∀ y, |x - y| < d → f y = 0)
    (hDer : ∀ z ≠ 0, HasDerivAt k (k' z) z)
    (hDecay : ∀ z ≠ 0, ‖k' z‖ ≤ C * Real.exp (-c * |z|) / |z| ^ 3) :
    HasDerivAt (separatedKernelIntegral k f) (separatedKernelIntegral k' f x) x := by
  let F := fun s y : ℝ => k (s - y) * (f y : ℂ)
  let G := fun s y : ℝ => k' (s - y) * (f y : ℂ)
  let envelope := fun y : ℝ => (C / (d / 2) ^ 3 * B) * Real.exp (-(c / 2) * |x - y|)
  have hB₀ : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  have hSmall : 0 < d / 2 := half_pos hd
  have henv : Integrable envelope := by
    have h := (volume.measurePreserving_sub_left x).integrable_comp_of_integrable
      (integrable_abs_exponential (half_pos hc))
    exact h.const_mul _
  have hFmeas (s : ℝ) : AEStronglyMeasurable (F s) volume :=
    (hk.comp (continuous_const.sub continuous_id).measurable).aestronglyMeasurable.mul
      (Complex.continuous_ofReal.comp hf).aestronglyMeasurable
  have hGmeas : AEStronglyMeasurable (G x) volume :=
    (hk'.comp (continuous_const.sub continuous_id).measurable).aestronglyMeasurable.mul
      (Complex.continuous_ofReal.comp hf).aestronglyMeasurable
  have hFi : Integrable (F x) :=
    (separatedIntegrand_integrable_and_bound (half_lt_self hd) hk hf hTail hB hgap).1
  have hNear {y s : ℝ} (hs : s ∈ Metric.ball x (d / 2)) (hy : f y ≠ 0) :
      d / 2 ≤ |s - y| ∧ |x - y| / 2 ≤ |s - y| := by
    have hx : d ≤ |x - y| := le_of_not_gt fun h => hy (hgap y h)
    have hxs : |x - s| < d / 2 := by
      simpa only [Metric.mem_ball, Real.dist_eq, abs_sub_comm] using hs
    have ht : |x - y| ≤ |x - s| + |s - y| := by
      simpa only [sub_add_sub_cancel] using (abs_add_le (x - s) (s - y))
    exact ⟨by linarith, by linarith⟩
  apply (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := F) (F' := G) (bound := envelope) (s := Metric.ball x (d / 2))
    (Metric.ball_mem_nhds x hSmall) (.of_forall hFmeas) hFi hGmeas
    ?_ henv ?_).2
  · refine Eventually.of_forall fun y s hs => ?_
    by_cases hy : f y = 0
    · simp only [G, hy, Complex.ofReal_zero, mul_zero, norm_zero]
      dsimp only [envelope]
      positivity
    · obtain ⟨hDist, hFar⟩ := hNear hs hy
      have hz : s - y ≠ 0 := abs_ne_zero.mp (ne_of_gt (hSmall.trans_le hDist))
      have hExp : Real.exp (-c * |s - y|) ≤ Real.exp (-(c / 2) * |x - y|) :=
        Real.exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_left hFar hc.le])
      have hpow := pow_le_pow_left₀ hSmall.le hDist 3
      have hbound : ‖k' (s - y)‖ ≤ C * Real.exp (-(c / 2) * |x - y|) / (d / 2) ^ 3 :=
        (hDecay _ hz).trans (div_le_div₀ (by positivity)
          (mul_le_mul_of_nonneg_left hExp hC) (by positivity) hpow)
      rw [show G s y = k' (s - y) * (f y : ℂ) from rfl, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact (mul_le_mul hbound (hB y) (abs_nonneg _) (by positivity)).trans_eq (by
        dsimp only [envelope]
        ring)
  · refine Eventually.of_forall fun y s hs => ?_
    by_cases hy : f y = 0
    · simpa only [F, G, hy, Complex.ofReal_zero, mul_zero] using
        (hasDerivAt_const s (0 : ℂ))
    · have hz : s - y ≠ 0 := abs_ne_zero.mp (ne_of_gt (hSmall.trans_le (hNear hs hy).1))
      have hi : HasDerivAt (fun t : ℝ => t - y) 1 s := (hasDerivAt_id s).sub_const y
      simpa only [F, G, Function.comp_def, one_smul] using
        (((hDer _ hz).scomp s hi).mul_const (f y : ℂ))

end

end DropFormation.Manuscript.AppC.Lemma04SeparatedConvolution
