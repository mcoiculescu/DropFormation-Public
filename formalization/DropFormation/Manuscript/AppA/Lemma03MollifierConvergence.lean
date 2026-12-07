import DropFormation.Manuscript.AppA.Lemma03LocalMollify
import DropFormation.Manuscript.AppA.Lemma03Translation
import Mathlib.MeasureTheory.Integral.MeanInequalities

/-!
Whole-space mollification in the density argument of Lemma A.3. The proof uses
the probability-kernel argument in Armstrong, Kuusi, and Loher,
`PDEFoundation/Measure/ProbabilityConvolutionLp.lean`, from the Apache-2.0
`scottnarmstrong/EllipticRegularityLean` repository at commit
`1e29da02bcc6e3c2359a5b8e0559e76d02ec4002`. Here Cauchy–Schwarz and Tonelli
apply directly to Banach-valued translation differences.
-/

open Filter Function MeasureTheory Set
open scoped Convolution ENNReal NNReal Topology

namespace DropFormation.Manuscript.AppA.Lemma03MollifierConvergence

open Lemma03LocalMollify Lemma03Translation

variable {G F : Type*} [MeasurableSpace G] [NormedAddCommGroup F]

private theorem eLpNorm_two_rpow (μ : Measure G) (g : G → F) :
    eLpNorm g 2 μ ^ (2 : ℝ) = ∫⁻ x, ‖g x‖ₑ ^ (2 : ℝ) ∂μ := by
  simpa using (eLpNorm_nnreal_pow_eq_lintegral (p := (2 : ℝ≥0)) (f := g)
    (μ := μ) (by norm_num))

variable [NormedAddCommGroup G] [SecondCountableTopology G] [BorelSpace G]
variable [NormedSpace ℝ F] [CompleteSpace F]
variable (μ : Measure G) [SFinite μ] [IsLocallyFiniteMeasure μ]
variable [μ.IsAddLeftInvariant] [μ.IsAddRightInvariant] [μ.IsNegInvariant]

omit [SecondCountableTopology G] [SFinite μ] [μ.IsAddRightInvariant] in
private theorem mollify_sub_eq_integral {K : G → ℝ} {f : G → F}
    (hK : Continuous K) (hKc : HasCompactSupport K) (hKone : ∫ t, K t ∂μ = 1)
    (hf : MemLp f 2 μ) (x : G) :
    mollify μ K f x - f x = ∫ t, K t • (f (x - t) - f x) ∂μ := by
  have hKint := integrable_of_integral_eq_one hKone
  have hInt : Integrable (fun t => K t • f (x - t)) μ :=
    (hKc.convolutionExists_left (ContinuousLinearMap.lsmul ℝ ℝ) hK
      (hf.locallyIntegrable (by norm_num)) x).integrable
  have hconv : mollify μ K f x = ∫ t, K t • f (x - t) ∂μ := by
    calc
      mollify μ K f x = (K ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] f) x :=
        convolution_lsmul_swap.symm
      _ = _ := rfl
  calc
    mollify μ K f x - f x =
        (∫ t, K t • f (x - t) ∂μ) - (∫ t, K t • f x ∂μ) := by
      rw [hconv, integral_smul_const, hKone, one_smul]
    _ = ∫ t, K t • (f (x - t) - f x) ∂μ := by
      rw [← integral_sub hInt (hKint.smul_const (f x))]
      simp_rw [smul_sub]

/-- The error of mollification is bounded by a uniform bound on the `L²`
translation errors for shifts in the support of the scalar kernel. -/
theorem eLpNorm_mollify_sub_le {K : G → ℝ} {f : G → F} {B : ℝ≥0∞}
    (hK : Continuous K) (hKc : HasCompactSupport K) (hKnonneg : ∀ t, 0 ≤ K t)
    (hKone : ∫ t, K t ∂μ = 1) (hf : MemLp f 2 μ)
    (hbound : ∀ t ∈ support K, eLpNorm (fun x => f (x - t) - f x) 2 μ ≤ B) :
    eLpNorm (fun x => mollify μ K f x - f x) 2 μ ≤ B := by
  let ρ : G → ℝ≥0 := fun t => (K t).toNNReal
  let ν : Measure G := μ.withDensity fun t => (ρ t : ℝ≥0∞)
  have hρ : Measurable ρ := hK.measurable.real_toNNReal
  have hν : ν univ = 1 := by
    change (μ.withDensity fun t => ENNReal.ofReal (K t)) univ = 1
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal (integrable_of_integral_eq_one hKone)
        (ae_of_all μ hKnonneg), hKone, ENNReal.ofReal_one]
  let : IsProbabilityMeasure ν := ⟨hν⟩
  let v : G → G → F := fun x t => f (x - t) - f x
  have havg (x : G) : mollify μ K f x - f x = ∫ t, v x t ∂ν := by
    rw [mollify_sub_eq_integral μ hK hKc hKone hf]
    dsimp only [ν]
    rw [integral_withDensity_eq_integral_smul hρ]
    simp only [v, ρ, NNReal.smul_def, Real.coe_toNNReal _ (hKnonneg _)]
  have hpoint (x : G) :
      ‖mollify μ K f x - f x‖ₑ ^ (2 : ℝ) ≤ ∫⁻ t, ‖v x t‖ₑ ^ (2 : ℝ) ∂ν := by
    have hv : AEStronglyMeasurable (v x) ν := by
      have hshift := hf.aestronglyMeasurable.comp_quasiMeasurePreserving
        (μ.measurePreserving_sub_left x).quasiMeasurePreserving
      exact (hshift.sub aestronglyMeasurable_const).mono_ac (withDensity_absolutelyContinuous μ _)
    have hcs := ENNReal.lintegral_mul_le_Lp_mul_Lq ν Real.HolderConjugate.two_two
      (g := fun _ => (1 : ℝ≥0∞)) hv.enorm aemeasurable_const
    rw [havg x]
    apply (ENNReal.le_rpow_inv_iff (z := (2 : ℝ)) (by norm_num)).mp
    exact (enorm_integral_le_lintegral_enorm _).trans (by
      simpa only [Pi.mul_apply, mul_one, ENNReal.one_rpow, lintegral_one, hν, one_div] using hcs)
  have hjoint : AEMeasurable (uncurry fun x t => ‖v x t‖ₑ ^ (2 : ℝ)) (μ.prod ν) := by
    have hshift := hf.aestronglyMeasurable.comp_quasiMeasurePreserving
      (quasiMeasurePreserving_sub_of_right_invariant μ ν)
    have hbase : AEStronglyMeasurable (fun p : G × G => f p.1) (μ.prod ν) :=
      hf.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst
    exact (hshift.sub hbase).enorm.pow_const _
  have hboundAE : ∀ᵐ t ∂ν, (∫⁻ x, ‖v x t‖ₑ ^ (2 : ℝ) ∂μ) ≤ B ^ (2 : ℝ) := by
    refine (ae_withDensity_iff hρ.coe_nnreal_ennreal).2 (ae_of_all μ fun t ht => ?_)
    rw [← eLpNorm_two_rpow μ]
    apply ENNReal.rpow_le_rpow _ (by norm_num)
    apply hbound t
    intro hz
    exact ht (by simp [ρ, hz])
  apply (ENNReal.rpow_le_rpow_iff (z := (2 : ℝ)) (by norm_num)).mp
  rw [eLpNorm_two_rpow μ]
  calc
    (∫⁻ x, ‖mollify μ K f x - f x‖ₑ ^ (2 : ℝ) ∂μ)
        ≤ ∫⁻ x, ∫⁻ t, ‖v x t‖ₑ ^ (2 : ℝ) ∂ν ∂μ := lintegral_mono hpoint
    _ = ∫⁻ t, ∫⁻ x, ‖v x t‖ₑ ^ (2 : ℝ) ∂μ ∂ν := lintegral_lintegral_swap hjoint
    _ ≤ B ^ (2 : ℝ) := by
      simpa only [lintegral_const, hν, mul_one] using lintegral_mono_ae hboundAE

variable [μ.InnerRegularCompactLTTop]

/-- Normalized nonnegative scalar kernels whose supports shrink to the origin
converge to the identity in whole-space `L²`. -/
theorem tendsto_eLpNorm_mollify_sub {ι : Type*} {l : Filter ι} {K : ι → G → ℝ} {f : G → F}
    (hf : MemLp f 2 μ) (hK : ∀ i, Continuous (K i))
    (hKc : ∀ i, HasCompactSupport (K i)) (hKnonneg : ∀ i t, 0 ≤ K i t)
    (hKone : ∀ i, ∫ t, K i t ∂μ = 1)
    (hsmall : Tendsto (fun i => support (K i)) l (𝓝 (0 : G)).smallSets) :
    Tendsto (fun i => eLpNorm (fun x => mollify μ (K i) f x - f x) 2 μ) l (𝓝 0) := by
  let : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  have hneg : Tendsto (fun t : G => -t) (𝓝 0) (𝓝 0) := by
    simpa only [neg_zero] using (continuous_neg.tendsto (0 : G))
  have hshift : Tendsto (fun t : G => eLpNorm (fun x => f (x - t) - f x) 2 μ)
      (𝓝 0) (𝓝 0) := by
    simpa only [Function.comp_def, sub_eq_add_neg] using
      (tendsto_eLpNorm_translate_sub μ (by simp) hf).comp hneg
  refine ENNReal.tendsto_nhds_zero.2 fun B hB => ?_
  obtain ⟨δ, hδ, hlocal⟩ := Metric.eventually_nhds_iff_ball.1
    (ENNReal.tendsto_nhds_zero.1 hshift B hB)
  filter_upwards [(tendsto_smallSets_iff.1 hsmall) _ (Metric.ball_mem_nhds _ hδ)] with i hi
  exact eLpNorm_mollify_sub_le μ (hK i) (hKc i) (hKnonneg i) (hKone i) hf
    (fun t ht => hlocal t (hi ht))

end DropFormation.Manuscript.AppA.Lemma03MollifierConvergence
