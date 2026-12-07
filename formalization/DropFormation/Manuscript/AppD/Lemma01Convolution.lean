import Mathlib.Analysis.Convolution
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-!
# The L¹ to L∞ convolution operator in Lemma D.1

Translation and reflection preserve null sets on the real line. Hence
the pointwise convolution formula gives the same function for any
representatives of the kernel and the essentially bounded input.
-/

open MeasureTheory Filter
open scoped ENNReal Convolution
open ContinuousLinearMap

namespace DropFormation.Manuscript.AppD.Lemma01Convolution

noncomputable abbrev convolve (K f : ℝ → ℂ) : ℝ → ℂ :=
  K ⋆[ContinuousLinearMap.mul ℂ ℂ, (volume : Measure ℝ)] f

theorem convolution_exists_and_point_bound {K f : ℝ → ℂ} (hK : Integrable K volume)
    (hf : MemLp f ∞ volume) (x : ℝ) :
    ConvolutionExistsAt K f x (ContinuousLinearMap.mul ℂ ℂ) volume ∧
    ‖convolve K f x‖ ≤ (∫ y, ‖K y‖) * lpNorm f ∞ volume := by
  have hfb := ae_le_lpNorm_exponent_top hf
  have hfb_shift : ∀ᵐ y : ℝ, ‖f (x - y)‖ ≤ lpNorm f ∞ volume :=
    (quasiMeasurePreserving_sub_left_of_right_invariant volume x).tendsto_ae.eventually hfb
  have hibound : ∀ᵐ y : ℝ, ‖K y * f (x - y)‖ ≤ ‖K y‖ * lpNorm f ∞ volume := by
    filter_upwards [hfb_shift] with y hy
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left hy (norm_nonneg _)
  have henv : Integrable (fun y : ℝ => ‖K y‖ * lpNorm f ∞ volume) volume :=
    hK.norm.mul_const _
  have hmeas := hK.aestronglyMeasurable.convolution_integrand_snd
    (ContinuousLinearMap.mul ℂ ℂ) hf.aestronglyMeasurable x
  constructor
  · exact henv.mono' hmeas hibound
  change ‖∫ y : ℝ, K y * f (x - y)‖ ≤ (∫ y, ‖K y‖) * lpNorm f ∞ volume
  rw [← integral_mul_const]
  exact norm_integral_le_of_norm_le henv hibound

theorem aestronglyMeasurable_convolve {K f : ℝ → ℂ} (hK : Integrable K volume)
    (hf : MemLp f ∞ volume) :
    AEStronglyMeasurable (convolve K f) volume := by
  exact (hK.aestronglyMeasurable.convolution_integrand
    (ContinuousLinearMap.mul ℂ ℂ) hf.aestronglyMeasurable).integral_prod_right'

theorem memLp_convolve {K f : ℝ → ℂ} (hK : Integrable K volume)
    (hf : MemLp f ∞ volume) : MemLp (convolve K f) ∞ volume := by
  refine ⟨aestronglyMeasurable_convolve hK hf, ?_⟩
  rw [eLpNorm_exponent_top]
  exact (eLpNormEssSup_le_of_ae_bound
    (.of_forall fun x => (convolution_exists_and_point_bound hK hf x).2)).trans_lt
      ENNReal.ofReal_lt_top

theorem lpNorm_convolve_le {K f : ℝ → ℂ} (hK : Integrable K volume)
    (hf : MemLp f ∞ volume) :
    lpNorm (convolve K f) ∞ volume ≤ (∫ y, ‖K y‖) * lpNorm f ∞ volume := by
  rw [← toReal_eLpNorm (aestronglyMeasurable_convolve hK hf), eLpNorm_exponent_top]
  have hbound : 0 ≤ (∫ y, ‖K y‖) * lpNorm f ∞ volume :=
    mul_nonneg (integral_nonneg fun _ => norm_nonneg _) lpNorm_nonneg
  exact ENNReal.toReal_le_of_le_ofReal hbound
    (eLpNormEssSup_le_of_ae_bound
      (.of_forall fun x => (convolution_exists_and_point_bound hK hf x).2))

noncomputable abbrev LInf := Lp ℂ ∞ (volume : Measure ℝ)

noncomputable def convolveToLp (K : ℝ → ℂ) (hK : Integrable K volume) (f : LInf) : LInf :=
  (memLp_convolve hK (Lp.memLp f)).toLp (convolve K f)

theorem coeFn_convolveToLp (K : ℝ → ℂ) (hK : Integrable K volume) (f : LInf) :
    ⇑(convolveToLp K hK f) =ᵐ[volume] convolve K f :=
  (memLp_convolve hK (Lp.memLp f)).coeFn_toLp

noncomputable def convolveLInfLinear (K : ℝ → ℂ) (hK : Integrable K volume) :
    LInf →ₗ[ℂ] LInf where
  toFun := convolveToLp K hK
  map_add' f g := by
    apply Lp.ext
    have hcf : ConvolutionExists K (⇑f) (ContinuousLinearMap.mul ℂ ℂ) volume :=
      fun x => (convolution_exists_and_point_bound hK (Lp.memLp f) x).1
    have hcg : ConvolutionExists K (⇑g) (ContinuousLinearMap.mul ℂ ℂ) volume :=
      fun x => (convolution_exists_and_point_bound hK (Lp.memLp g) x).1
    have hadd : convolve K (⇑(f + g)) = convolve K f + convolve K g :=
      (convolution_congr _ Filter.EventuallyEq.rfl (Lp.coeFn_add f g)).trans (hcf.distrib_add hcg)
    filter_upwards [coeFn_convolveToLp K hK (f + g), coeFn_convolveToLp K hK f,
      coeFn_convolveToLp K hK g, Lp.coeFn_add (convolveToLp K hK f) (convolveToLp K hK g)]
      with x hfg hf hg hsum
    rw [hfg, hsum, Pi.add_apply, hf, hg]
    exact congrFun hadd x
  map_smul' c f := by
    apply Lp.ext
    have hcongr : convolve K (⇑(c • f)) = convolve K (c • (⇑f)) :=
      convolution_congr _ Filter.EventuallyEq.rfl (Lp.coeFn_smul c f)
    have hsmul : c • convolve K f = convolve K (c • (⇑f)) := convolution_smul.symm
    filter_upwards [coeFn_convolveToLp K hK (c • f), coeFn_convolveToLp K hK f,
      Lp.coeFn_smul c (convolveToLp K hK f)] with x hcf hf hout
    rw [RingHom.id_apply, hcf, hout, Pi.smul_apply, hf]
    exact congrFun (hcongr.trans hsmul.symm) x

theorem convolveLInfLinear_bound (K : ℝ → ℂ) (hK : Integrable K volume) (f : LInf) :
    ‖convolveLInfLinear K hK f‖ ≤ (∫ y, ‖K y‖) * ‖f‖ := by
  change ‖(memLp_convolve hK (Lp.memLp f)).toLp (convolve K f)‖ ≤ (∫ y, ‖K y‖) * ‖f‖
  rw [Lp.norm_toLp, toReal_eLpNorm (aestronglyMeasurable_convolve hK (Lp.memLp f)),
    Lp.norm_def f, toReal_eLpNorm (Lp.memLp f).aestronglyMeasurable]
  exact lpNorm_convolve_le hK (Lp.memLp f)

noncomputable def convolveLInf (K : ℝ → ℂ) (hK : Integrable K volume) :
    LInf →L[ℂ] LInf :=
  (convolveLInfLinear K hK).mkContinuous _ (convolveLInfLinear_bound K hK)

theorem norm_convolveLInf_le (K : ℝ → ℂ) (hK : Integrable K volume) :
    ‖convolveLInf K hK‖ ≤ ∫ y, ‖K y‖ :=
  LinearMap.mkContinuous_norm_le _ (integral_nonneg fun _ => norm_nonneg _)
    (convolveLInfLinear_bound K hK)

end DropFormation.Manuscript.AppD.Lemma01Convolution
