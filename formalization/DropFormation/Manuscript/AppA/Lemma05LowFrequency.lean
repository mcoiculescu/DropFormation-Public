import DropFormation.Manuscript.AppA.Lemma05AnnularFourierConvention
import Mathlib.Analysis.Convolution
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-!
# Low annular traction data in Lemma A.5

The convolution kernel of a planar cutoff at scale `a` is
`a^2 K(a • x)`. Its `L^6` norm is `a^(5/3)` times the fixed kernel
norm, giving the low block estimate against `L^(6/5)` traction data.
-/

open MeasureTheory Filter
open scoped Convolution ENNReal FourierTransform

namespace DropFormation.Manuscript.AppA.Lemma05LowFrequency

noncomputable section

open Lemma05AnnularKernel Lemma05AnnularFourierConvention

abbrev conjugateDataExponent : ℝ≥0∞ := ENNReal.ofReal (6 / 5 : ℝ)
abbrev convolutionKernelExponent : ℝ≥0∞ := ENNReal.ofReal (6 : ℝ)

private theorem planar_memLp_comp_smul {f : Plane → ℂ} {p : ℝ≥0∞}
    (hf : MemLp f p volume) {a : ℝ} (ha : 0 < a) :
    MemLp (fun x : Plane => f (a • x)) p volume := by
  have hm : MemLp f p (Measure.map (a • ·) (volume : Measure Plane)) := by
    rw [Measure.map_addHaar_smul (volume : Measure Plane) ha.ne']
    exact hf.smul_measure ENNReal.ofReal_ne_top
  have hmeas : Measurable (fun x : Plane => a • x) :=
    (continuous_id.const_smul a).measurable
  exact hm.comp_of_map hmeas.aemeasurable

private theorem lpNorm_ofReal_eq {f : Plane → ℂ} {p : ℝ} (hp : 0 < p)
    (hf : AEStronglyMeasurable f volume) :
    lpNorm f (ENNReal.ofReal p) volume = (∫ x : Plane, ‖f x‖ ^ p) ^ (1 / p) := by
  rw [lpNorm_eq_integral_norm_rpow_toReal (ENNReal.ofReal_ne_zero_iff.mpr hp)
    ENNReal.ofReal_ne_top hf, ENNReal.toReal_ofReal hp.le, one_div]

/-- Planar Haar volume contributes `a^(-1/3)` to the `L^6` norm of a rescaled function. -/
private theorem lpNorm6_comp_smul {f : Plane → ℂ} (hf : MemLp f convolutionKernelExponent volume)
    {a : ℝ} (ha : 0 < a) :
    lpNorm (fun x : Plane => f (a • x)) convolutionKernelExponent volume =
      a ^ (-(1 / 3 : ℝ)) * lpNorm f convolutionKernelExponent volume := by
  have hcomp := planar_memLp_comp_smul hf ha
  rw [lpNorm_ofReal_eq (by norm_num : 0 < (6 : ℝ)) hcomp.aestronglyMeasurable,
    lpNorm_ofReal_eq (by norm_num : 0 < (6 : ℝ)) hf.aestronglyMeasurable]
  have hDilation := Measure.integral_comp_smul_of_nonneg (volume : Measure Plane)
    (fun x : Plane => ‖f x‖ ^ (6 : ℝ)) a (hR := ha.le)
  simp only [finrank_euclideanSpace_fin, smul_eq_mul] at hDilation
  have hIntegral : 0 ≤ ∫ x : Plane, ‖f x‖ ^ (6 : ℝ) :=
    integral_nonneg fun x => Real.rpow_nonneg (norm_nonneg (f x)) _
  have hfactor : ((a ^ (2 : ℕ))⁻¹) ^ (1 / 6 : ℝ) = a ^ (-(1 / 3 : ℝ)) := by
    rw [← Real.rpow_neg_eq_inv_rpow, ← Real.rpow_natCast_mul ha.le (2 : ℕ)]
    norm_num
  rw [hDilation, Real.mul_rpow (inv_nonneg.mpr (sq_nonneg a)) hIntegral, hfactor]

/-- Frequency dilation for the manuscript's angular Fourier inverse. -/
theorem angularInverse_dilate (m : Plane → ℂ) {a : ℝ} (ha : 0 < a) (x : Plane) :
    angularInverse (fun ξ : Plane => m (a⁻¹ • ξ)) x =
      (a ^ (2 : ℕ)) • angularInverse m (a • x) := by
  have hcomm (ξ : Plane) :
      a⁻¹ • ((2 * Real.pi) • ξ) = (2 * Real.pi) • (a⁻¹ • ξ) := by
    rw [smul_smul, smul_smul, mul_comm]
  simp only [angularInverse_eq_inverse_frequency_dilate]
  simp_rw [hcomm]
  exact inverse_dilate (fun ξ : Plane => m ((2 * Real.pi) • ξ)) ha x

/-- The angular inverse kernel of a Schwartz symbol belongs to finite `L^p` spaces and to `L^∞`. -/
theorem memLp_angularInverse (m : Symbol) (p : ℝ≥0∞) :
    MemLp (angularInverse (m : Plane → ℂ)) p volume := by
  have hm : MemLp (fun x : Plane => (𝓕⁻ m) x) p volume := (𝓕⁻ m).memLp p
  have hπ : 0 < (2 * Real.pi)⁻¹ := inv_pos.mpr (mul_pos (by norm_num) Real.pi_pos)
  refine MemLp.ae_eq ?_
    ((planar_memLp_comp_smul hm hπ).const_smul (((2 * Real.pi) ^ (2 : ℕ))⁻¹))
  filter_upwards [] with x
  simp only [Pi.smul_apply, angularInverse_eq_scaled_inverse, SchwartzMap.fourierInv_coe]

/-- Angular kernel dilation gives the exact planar `L^6` factor. -/
theorem lpNorm6_angularInverse_dilate {m : Plane → ℂ} {a : ℝ} (ha : 0 < a)
    (hm : MemLp (angularInverse m) convolutionKernelExponent volume) :
    lpNorm (angularInverse (fun ξ : Plane => m (a⁻¹ • ξ))) convolutionKernelExponent volume =
      a ^ (5 / 3 : ℝ) * lpNorm (angularInverse m) convolutionKernelExponent volume := by
  have hEq : angularInverse (fun ξ : Plane => m (a⁻¹ • ξ)) =
      (a ^ (2 : ℕ)) • (fun x : Plane => angularInverse m (a • x)) := by
    funext x
    exact angularInverse_dilate m ha x
  rw [hEq]
  have hfactor : a ^ (2 : ℕ) * a ^ (-(1 / 3 : ℝ)) = a ^ (5 / 3 : ℝ) := by
    rw [← Real.rpow_natCast a (2 : ℕ), ← Real.rpow_add ha]
    norm_num
  rw [lpNorm_const_smul, coe_nnnorm, Real.norm_of_nonneg (sq_nonneg a),
    lpNorm6_comp_smul hm ha, ← mul_assoc, hfactor]

abbrev planarConvolution (K G : Plane → ℂ) : Plane → ℂ :=
  K ⋆[ContinuousLinearMap.mul ℂ ℂ, (volume : Measure Plane)] G

private theorem conjugate_exponents : (6 : ℝ).HolderConjugate (6 / 5 : ℝ) :=
  Real.holderConjugate_iff.mpr (by norm_num)

/-- The convolution integral exists pointwise for `L^6 * L^(6/5)` and obeys Hölder's bound. -/
theorem convolution_exists_and_point_bound {K G : Plane → ℂ}
    (hK : MemLp K convolutionKernelExponent volume)
    (hG : MemLp G conjugateDataExponent volume) (x : Plane) :
    ConvolutionExistsAt K G x (ContinuousLinearMap.mul ℂ ℂ) volume ∧
      ‖planarConvolution K G x‖ ≤
        lpNorm K convolutionKernelExponent volume * lpNorm G conjugateDataExponent volume := by
  let _ : ENNReal.HolderTriple convolutionKernelExponent conjugateDataExponent 1 :=
    conjugate_exponents.ennrealOfReal
  have hShift := (volume : Measure Plane).measurePreserving_sub_left x
  have hg : MemLp (fun y : Plane => G (x - y)) conjugateDataExponent volume :=
    hG.comp_measurePreserving hShift
  have hgNorm : lpNorm (fun y : Plane => G (x - y)) conjugateDataExponent volume =
      lpNorm G conjugateDataExponent volume := by
    calc
      _ = (eLpNorm (G ∘ fun y : Plane => x - y) conjugateDataExponent volume).toReal :=
        (toReal_eLpNorm hg.aestronglyMeasurable).symm
      _ = (eLpNorm G conjugateDataExponent volume).toReal := by
        rw [eLpNorm_comp_measurePreserving hG.aestronglyMeasurable hShift]
      _ = _ := toReal_eLpNorm hG.aestronglyMeasurable
  constructor
  · change Integrable (fun y : Plane => K y * G (x - y)) volume
    exact hK.integrable_mul hg
  change ‖∫ y : Plane, K y * G (x - y)‖ ≤ _
  refine (norm_integral_le_integral_norm _).trans ?_
  simp_rw [norm_mul]
  rw [← hgNorm, lpNorm_ofReal_eq (by norm_num : 0 < (6 : ℝ)) hK.aestronglyMeasurable,
    lpNorm_ofReal_eq (by norm_num : 0 < (6 / 5 : ℝ)) hg.aestronglyMeasurable]
  exact integral_mul_norm_le_Lp_mul_Lq conjugate_exponents hK hg

/-- The planar Young bound as an essential-supremum bound. -/
theorem lpNorm_top_planarConvolution {K G : Plane → ℂ}
    (hK : MemLp K convolutionKernelExponent volume)
    (hG : MemLp G conjugateDataExponent volume) :
    lpNorm (planarConvolution K G) ∞ volume ≤
      lpNorm K convolutionKernelExponent volume * lpNorm G conjugateDataExponent volume := by
  have hmeas : AEStronglyMeasurable (planarConvolution K G) volume :=
    (hK.aestronglyMeasurable.convolution_integrand (ContinuousLinearMap.mul ℂ ℂ)
      hG.aestronglyMeasurable).integral_prod_right'
  rw [← toReal_eLpNorm hmeas, eLpNorm_exponent_top]
  exact ENNReal.toReal_le_of_le_ofReal (mul_nonneg lpNorm_nonneg lpNorm_nonneg)
    (eLpNormEssSup_le_of_ae_bound
      (.of_forall fun x => (convolution_exists_and_point_bound hK hG x).2))

/-- The annular data block given by the cutoff kernel and planar traction data. -/
def dataBlock (m : Symbol) (n : ℤ) (G : Plane → ℂ) : Plane → ℂ :=
  planarConvolution (angularInverse (fun ξ : Plane => m (((2 : ℝ) ^ n)⁻¹ • ξ))) G

/-- The factor `2^(5n/3)` for an annular data block, in particular when `n < 0`. -/
theorem lpNorm_top_dataBlock_le (m : Symbol) (n : ℤ) {G : Plane → ℂ}
    (hG : MemLp G conjugateDataExponent volume) :
    lpNorm (dataBlock m n G) ∞ volume ≤
      ((2 : ℝ) ^ n) ^ (5 / 3 : ℝ) *
        lpNorm (angularInverse (m : Plane → ℂ)) convolutionKernelExponent volume *
        lpNorm G conjugateDataExponent volume := by
  have ha : 0 < (2 : ℝ) ^ n := zpow_pos (by norm_num) _
  have hm := memLp_angularInverse m convolutionKernelExponent
  have hK : MemLp (angularInverse (fun ξ : Plane => m (((2 : ℝ) ^ n)⁻¹ • ξ)))
      convolutionKernelExponent volume := by
    refine MemLp.ae_eq ?_
      ((planar_memLp_comp_smul hm ha).const_smul (((2 : ℝ) ^ n) ^ (2 : ℕ)))
    filter_upwards [] with x
    simp only [Pi.smul_apply, angularInverse_dilate (m : Plane → ℂ) ha]
  unfold dataBlock
  calc
    _ ≤ lpNorm (angularInverse (fun ξ : Plane => m (((2 : ℝ) ^ n)⁻¹ • ξ)))
          convolutionKernelExponent volume * lpNorm G conjugateDataExponent volume :=
      lpNorm_top_planarConvolution hK hG
    _ = _ := by rw [lpNorm6_angularInverse_dilate ha hm]

/-- Even a symbol of order minus one gives a summable sequence on the negative annuli. -/
theorem summable_negative_annuli_order_neg_one :
    Summable (fun k : ℕ =>
      (((2 : ℝ) ^ (-((k : ℤ) + 1)))⁻¹) *
        ((2 : ℝ) ^ (-((k : ℤ) + 1))) ^ (5 / 3 : ℝ)) := by
  let r : ℝ := ((2 : ℝ) ^ (2 / 3 : ℝ))⁻¹
  have hbase : 1 < (2 : ℝ) ^ (2 / 3 : ℝ) := Real.one_lt_rpow (by norm_num) (by norm_num)
  have hr : ‖r‖ < 1 := by
    rw [Real.norm_of_nonneg (inv_nonneg.mpr ((zero_lt_one.trans hbase).le))]
    exact inv_lt_one_of_one_lt₀ hbase
  have hEq : (fun k : ℕ =>
      (((2 : ℝ) ^ (-((k : ℤ) + 1)))⁻¹) *
        ((2 : ℝ) ^ (-((k : ℤ) + 1))) ^ (5 / 3 : ℝ)) = fun k : ℕ => r ^ (k + 1) := by
    funext k
    let a : ℝ := (2 : ℝ) ^ (-((k : ℤ) + 1))
    have ha : 0 < a := zpow_pos (by norm_num : 0 < (2 : ℝ)) _
    have hfactor : a⁻¹ * a ^ (5 / 3 : ℝ) = a ^ (2 / 3 : ℝ) := by
      rw [← Real.rpow_neg_one a, ← Real.rpow_add ha]
      norm_num
    change a⁻¹ * a ^ (5 / 3 : ℝ) = _
    rw [hfactor]
    change ((2 : ℝ) ^ (-((k : ℤ) + 1))) ^ (2 / 3 : ℝ) =
      (((2 : ℝ) ^ (2 / 3 : ℝ))⁻¹) ^ (k + 1)
    rw [← Real.rpow_zpow_comm (by norm_num : 0 ≤ (2 : ℝ)) (2 / 3 : ℝ),
      zpow_neg, show ((k : ℤ) + 1) = ((k + 1 : ℕ) : ℤ) by simp, zpow_natCast, inv_pow]
  rw [hEq]
  simpa only [pow_succ'] using (summable_geometric_of_norm_lt_one hr).mul_left r

/-- The same majorant controls all symbol orders above minus one. -/
theorem summable_negative_annuli {d : ℤ} (hd : -1 ≤ d) :
    Summable (fun k : ℕ =>
      ((2 : ℝ) ^ (-((k : ℤ) + 1))) ^ d *
        ((2 : ℝ) ^ (-((k : ℤ) + 1))) ^ (5 / 3 : ℝ)) := by
  refine Summable.of_nonneg_of_le ?_ ?_ summable_negative_annuli_order_neg_one
  · intro k
    have ha : 0 < (2 : ℝ) ^ (-((k : ℤ) + 1)) := zpow_pos (by norm_num) _
    exact mul_nonneg (zpow_pos ha _).le (Real.rpow_nonneg ha.le _)
  · intro k
    let a : ℝ := (2 : ℝ) ^ (-((k : ℤ) + 1))
    have ha : 0 < a := zpow_pos (by norm_num : 0 < (2 : ℝ)) _
    have hk : 0 ≤ (k : ℤ) + 1 := by positivity
    have hle : a ≤ 1 := zpow_le_one_of_nonpos₀ (by norm_num : 1 ≤ (2 : ℝ)) (neg_nonpos.mpr hk)
    have hpow := zpow_le_zpow_right_of_le_one₀ ha hle hd
    rw [zpow_neg_one] at hpow
    exact mul_le_mul_of_nonneg_right hpow (Real.rpow_nonneg ha.le _)

end

end DropFormation.Manuscript.AppA.Lemma05LowFrequency
