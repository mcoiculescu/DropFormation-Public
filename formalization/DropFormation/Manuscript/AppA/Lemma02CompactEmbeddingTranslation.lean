import DropFormation.Manuscript.AppA.Lemma03MollifierConvergence
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
The uniform translation estimate for the whole-space compactness argument in
Lemma A.2. First integrate the derivative along straight line segments and
apply Cauchy–Schwarz and Tonelli. Then mollify both entries of the weak
derivative graph and pass to the limit in `L²`.
-/

open Filter Function MeasureTheory Metric Set
open scoped ENNReal NNReal Topology

namespace DropFormation.Manuscript.AppA.Lemma02CompactEmbeddingTranslation

open Lemma03LocalMollify Lemma03MollifierConvergence Lemma03Translation

variable {G F : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
variable [MeasurableSpace G] [BorelSpace G]
variable [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
variable (μ : Measure G)

omit [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G] [BorelSpace G]
  [NormedSpace ℝ F] [CompleteSpace F] in
private theorem eLpNorm_two_rpow {u : G → F} :
    eLpNorm u 2 μ ^ (2 : ℝ) = ∫⁻ x, ‖u x‖ₑ ^ (2 : ℝ) ∂μ := by
  simpa using eLpNorm_nnreal_pow_eq_lintegral (p := (2 : ℝ≥0)) (f := u)
    (μ := μ) (by norm_num)

omit [FiniteDimensional ℝ G] [MeasurableSpace G] [BorelSpace G] in
private theorem enorm_translate_pow_le {u : G → F} (hu : ContDiff ℝ 1 u) (x h : G) :
    ‖u (x + h) - u x‖ₑ ^ (2 : ℝ) ≤ ∫⁻ t in Ioc (0 : ℝ) 1,
      ‖h‖ₑ ^ (2 : ℝ) * ‖fderiv ℝ u (x + t • h)‖ₑ ^ (2 : ℝ) := by
  let v : ℝ → F := fun t => fderiv ℝ u (x + t • h) h
  have hv : Continuous v :=
    ((hu.continuous_fderiv one_ne_zero).comp (continuous_const.add
      (continuous_id.smul continuous_const))).clm_apply continuous_const
  have hd (t : ℝ) : HasDerivAt (fun s => u (x + s • h)) (v t) t := by
    have hline : HasDerivAt (fun s : ℝ => x + s • h) h t := by
      simpa using ((hasDerivAt_id t).smul_const h).const_add x
    exact (hu.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt t hline
  have havg : (∫ t in Ioc (0 : ℝ) 1, v t) = u (x + h) - u x := by
    simpa only [intervalIntegral.integral_of_le zero_le_one, one_smul, zero_smul, add_zero]
      using intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
        (hv.intervalIntegrable 0 1)
  let ν := (volume : Measure ℝ).restrict (Ioc (0 : ℝ) 1)
  have hν : ν univ = 1 := by simp [ν, Real.volume_Ioc]
  have hcs := ENNReal.lintegral_mul_le_Lp_mul_Lq ν Real.HolderConjugate.two_two
    (f := fun t => ‖v t‖ₑ) (g := fun _ => (1 : ℝ≥0∞))
    hv.enorm.measurable.aemeasurable aemeasurable_const
  have hpoint : ‖u (x + h) - u x‖ₑ ^ (2 : ℝ) ≤ ∫⁻ t, ‖v t‖ₑ ^ (2 : ℝ) ∂ν := by
    rw [← havg]
    apply (ENNReal.le_rpow_inv_iff (z := (2 : ℝ)) (by norm_num)).mp
    exact (enorm_integral_le_lintegral_enorm _).trans (by
      simpa only [Pi.mul_apply, mul_one, ENNReal.one_rpow, lintegral_one, hν, one_div] using hcs)
  refine hpoint.trans (lintegral_mono fun t => ?_)
  rw [← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]
  apply ENNReal.rpow_le_rpow _ (by norm_num)
  rw [← ofReal_norm, ← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg h), mul_comm]
  exact ENNReal.ofReal_le_ofReal ((fderiv ℝ u (x + t • h)).le_opNorm h)

variable [μ.IsAddHaarMeasure]

/-- Translation of a continuously differentiable field is controlled by its
full derivative in `L²`. -/
theorem eLpNorm_translate_sub_le_of_contDiff {u : G → F} (hu : ContDiff ℝ 1 u) (h : G) :
    eLpNorm (fun x => u (x + h) - u x) 2 μ ≤ ‖h‖ₑ * eLpNorm (fderiv ℝ u) 2 μ := by
  let ν := (volume : Measure ℝ).restrict (Ioc (0 : ℝ) 1)
  have hν : ν univ = 1 := by simp [ν, Real.volume_Ioc]
  have hD := hu.continuous_fderiv one_ne_zero
  have hDsq : Continuous (fun x => ‖fderiv ℝ u x‖ₑ ^ (2 : ℝ)) :=
    ENNReal.continuous_rpow_const.comp hD.enorm
  have hshift : Continuous (fun p : G × ℝ => p.1 + p.2 • h) :=
    continuous_fst.add (continuous_snd.smul continuous_const)
  have hjoint : AEMeasurable (uncurry fun x (t : ℝ) =>
      ‖h‖ₑ ^ (2 : ℝ) * ‖fderiv ℝ u (x + t • h)‖ₑ ^ (2 : ℝ)) (μ.prod ν) :=
    (measurable_const.mul (hDsq.comp hshift).measurable).aemeasurable
  have htrans (t : ℝ) : (∫⁻ x, ‖fderiv ℝ u (x + t • h)‖ₑ ^ (2 : ℝ) ∂μ) =
      ∫⁻ x, ‖fderiv ℝ u x‖ₑ ^ (2 : ℝ) ∂μ :=
    (measurePreserving_add_right μ (t • h)).lintegral_comp hDsq.measurable
  have hinner (t : ℝ) : (∫⁻ x, ‖h‖ₑ ^ (2 : ℝ) * ‖fderiv ℝ u (x + t • h)‖ₑ ^ (2 : ℝ) ∂μ) =
      ‖h‖ₑ ^ (2 : ℝ) * ∫⁻ x, ‖fderiv ℝ u x‖ₑ ^ (2 : ℝ) ∂μ := by
    have hm : Measurable (fun x : G => ‖fderiv ℝ u (x + t • h)‖ₑ ^ (2 : ℝ)) :=
      (hDsq.comp (continuous_id.add continuous_const)).measurable
    rw [lintegral_const_mul _ hm, htrans]
  apply (ENNReal.rpow_le_rpow_iff (z := (2 : ℝ)) (by norm_num)).mp
  rw [eLpNorm_two_rpow μ, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), eLpNorm_two_rpow μ]
  calc
    (∫⁻ x, ‖u (x + h) - u x‖ₑ ^ (2 : ℝ) ∂μ)
        ≤ ∫⁻ x, ∫⁻ t, ‖h‖ₑ ^ (2 : ℝ) * ‖fderiv ℝ u (x + t • h)‖ₑ ^ (2 : ℝ) ∂ν ∂μ :=
          lintegral_mono fun x => enorm_translate_pow_le hu x h
    _ = ∫⁻ t, ∫⁻ x, ‖h‖ₑ ^ (2 : ℝ) * ‖fderiv ℝ u (x + t • h)‖ₑ ^ (2 : ℝ) ∂μ ∂ν :=
      lintegral_lintegral_swap hjoint
    _ = ‖h‖ₑ ^ (2 : ℝ) * ∫⁻ x, ‖fderiv ℝ u x‖ₑ ^ (2 : ℝ) ∂μ := by
      simp_rw [hinner, lintegral_const, hν, mul_one]

omit [NormedSpace ℝ F] [CompleteSpace F] in
private theorem tendsto_eLpNorm_subtranslate {f : G → F} (hf : MemLp f 2 μ) :
    Tendsto (fun t : G => eLpNorm (fun x => f (x - t) - f x) 2 μ) (𝓝 0) (𝓝 0) := by
  have hn : Tendsto (fun t : G => -t) (𝓝 0) (𝓝 0) := by
    simpa only [neg_zero] using continuous_neg.tendsto (0 : G)
  simpa only [comp_def, sub_eq_add_neg] using
    (tendsto_eLpNorm_translate_sub μ (by norm_num) hf).comp hn

private theorem exists_mollifier_with_small_errors {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℝ H] [CompleteSpace H] {u : G → F} {D : G → H} (hu : MemLp u 2 μ)
    (hD : MemLp D 2 μ) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ K : G → ℝ, ∃ a : ℝ, ContDiff ℝ (⊤ : ℕ∞) K ∧ HasCompactSupport K ∧
      tsupport K ⊆ closedBall 0 a ∧ eLpNorm (mollify μ K u - u) 2 μ ≤ ε ∧
      eLpNorm (mollify μ K D - D) 2 μ ≤ ε := by
  obtain ⟨a, ha, hsmall⟩ := Metric.eventually_nhds_iff_ball.1
    ((ENNReal.tendsto_nhds_zero.1 (tendsto_eLpNorm_subtranslate μ hu) _ hε).and
      (ENNReal.tendsto_nhds_zero.1 (tendsto_eLpNorm_subtranslate μ hD) _ hε))
  let b : ContDiffBump (0 : G) := ⟨a / 2, a, half_pos ha, half_lt_self ha⟩
  have hball (t : G) (ht : t ∈ support (b.normed μ)) : t ∈ ball (0 : G) a := by
    rw [b.support_normed_eq] at ht
    exact ht
  refine ⟨b.normed μ, a, b.contDiff_normed, b.hasCompactSupport_normed, ?_, ?_, ?_⟩
  · rw [b.tsupport_normed_eq]
  · exact eLpNorm_mollify_sub_le μ b.continuous_normed b.hasCompactSupport_normed
      b.nonneg_normed b.integral_normed hu (fun t ht => (hsmall t (hball t ht)).1)
  · exact eLpNorm_mollify_sub_le μ b.continuous_normed b.hasCompactSupport_normed
      b.nonneg_normed b.integral_normed hD (fun t ht => (hsmall t (hball t ht)).2)

set_option maxHeartbeats 1000000 in
/-- Translation of a whole-space weak `H¹` field is controlled by the
`L²` norm of its distributional derivative. -/
theorem eLpNorm_translate_sub_le {u : G → F} {D : G → G →L[ℝ] F}
    (hu : MemLp u 2 μ) (hD : MemLp D 2 μ) (hweak : WeakDerivative μ univ u D) (h : G) :
    eLpNorm (fun x => u (x + h) - u x) 2 μ ≤ ‖h‖ₑ * eLpNorm D 2 μ := by
  apply ENNReal.le_of_forall_pos_le_add
  intro η hη _
  let ε : ℝ := (η : ℝ) / (2 + ‖h‖)
  have hd : 0 < 2 + ‖h‖ := by positivity
  have hε : 0 < ε := div_pos (by exact_mod_cast hη) hd
  have hsum : ENNReal.ofReal ε + ENNReal.ofReal ε + ‖h‖ₑ * ENNReal.ofReal ε = η := by
    rw [← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg h),
      ← ENNReal.ofReal_add hε.le hε.le,
      ← ENNReal.ofReal_add (add_nonneg hε.le hε.le) (mul_nonneg (norm_nonneg h) hε.le),
      ← ENNReal.ofReal_coe_nnreal]
    congr 1
    rw [show ε + ε + ‖h‖ * ε = ε * (2 + ‖h‖) by ring]
    exact div_mul_cancel₀ _ hd.ne'
  obtain ⟨K, a, hK, hKc, hKa, hKu, hKD⟩ := exists_mollifier_with_small_errors μ hu hD
    (ENNReal.ofReal_pos.2 hε)
  let v := mollify μ K u
  let W := mollify μ K D
  have hgrad : fderiv ℝ v = W := funext fun _ => fderiv_mollify_eq μ hK hKc
    (hu.locallyIntegrable (by norm_num)) (hD.locallyIntegrable (by norm_num))
    hKa (subset_univ _) hweak
  have hv : ContDiff ℝ 1 v := contDiff_mollify μ (hK.of_le (by simp)) hKc
    (hu.locallyIntegrable (by norm_num))
  have hW : AEStronglyMeasurable W μ := by
    rw [← hgrad]
    exact (hv.continuous_fderiv one_ne_zero).aestronglyMeasurable
  have hWbound : eLpNorm W 2 μ ≤ eLpNorm D 2 μ + ENNReal.ofReal ε := by
    rw [show W = D + (W - D) by abel]
    exact (eLpNorm_add_le hD.aestronglyMeasurable (hW.sub hD.aestronglyMeasurable)
      (by norm_num)).trans (add_le_add le_rfl hKD)
  let w : G → G := fun x => x + h
  have hw : MeasurePreserving w μ μ := measurePreserving_add_right μ h
  have hvm := hv.continuous.aestronglyMeasurable (μ := μ)
  have hum := hu.aestronglyMeasurable
  have hev : eLpNorm (u - v) 2 μ ≤ ENNReal.ofReal ε := by
    rw [show u - v = -(v - u) by abel, eLpNorm_neg]
    exact hKu
  have herr : eLpNorm (((u - v) ∘ w) + (v - u)) 2 μ ≤
      ENNReal.ofReal ε + ENNReal.ofReal ε := by
    refine (eLpNorm_add_le ((hum.sub hvm).comp_measurePreserving hw)
      (hvm.sub hum) (by norm_num)).trans ?_
    rw [eLpNorm_comp_measurePreserving (hum.sub hvm) hw]
    exact add_le_add hev hKu
  have hVbound : eLpNorm (v ∘ w - v) 2 μ ≤
      ‖h‖ₑ * (eLpNorm D 2 μ + ENNReal.ofReal ε) := by
    have hb := eLpNorm_translate_sub_le_of_contDiff μ hv h
    rw [hgrad] at hb
    exact hb.trans (mul_le_mul' le_rfl hWbound)
  change eLpNorm (u ∘ w - u) 2 μ ≤ _
  rw [show u ∘ w - u = (v ∘ w - v) + (((u - v) ∘ w) + (v - u)) by
    ext x
    simp only [Pi.add_apply, Pi.sub_apply, comp_apply]
    abel]
  calc
    _ ≤ eLpNorm (v ∘ w - v) 2 μ + eLpNorm (((u - v) ∘ w) + (v - u)) 2 μ :=
      eLpNorm_add_le ((hvm.comp_measurePreserving hw).sub hvm)
        (((hum.sub hvm).comp_measurePreserving hw).add (hvm.sub hum)) (by norm_num)
    _ ≤ ‖h‖ₑ * (eLpNorm D 2 μ + ENNReal.ofReal ε) +
          (ENNReal.ofReal ε + ENNReal.ofReal ε) := add_le_add hVbound herr
    _ = ‖h‖ₑ * eLpNorm D 2 μ + η := by
      rw [mul_add, add_assoc, add_comm (‖h‖ₑ * ENNReal.ofReal ε), hsum]

end DropFormation.Manuscript.AppA.Lemma02CompactEmbeddingTranslation
