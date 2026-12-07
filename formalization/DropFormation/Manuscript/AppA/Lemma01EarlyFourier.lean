import DropFormation.Definitions.Geometry
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The short-time Bogovskiĭ Fourier estimate

The estimate in Appendix A.1 follows from weighted Cauchy–Schwarz and two
changes of variables. The frequency dilation contributes the inverse cube
of `1 - t`. The frequency norm contributes one further inverse power.
The substitution `s = t / (1 - t)` absorbs two powers, and the remaining
factor is bounded by four on the short-time interval.
-/

namespace DropFormation.Manuscript.AppA.Lemma01EarlyFourier

open MeasureTheory Set
open scoped ENNReal NNReal SchwartzMap

noncomputable section

/-- The weight in the Fourier estimate of Appendix A.1. -/
def rayWeight (φ : Cartesian → ℂ) (s : ℝ) (ξ : Cartesian) : ℝ≥0∞ :=
  ‖ξ‖ₑ * ‖φ (s • ξ)‖ₑ

private theorem measurable_rayWeight {φ : Cartesian → ℂ} (hφ : Measurable φ) :
    Measurable (fun p : ℝ × Cartesian ↦ rayWeight φ p.1 p.2) := by
  unfold rayWeight
  fun_prop

private theorem measurable_rayWeight_time {φ : Cartesian → ℂ} (hφ : Measurable φ)
    (ξ : Cartesian) : Measurable (fun t ↦ rayWeight φ t ξ) := by
  unfold rayWeight
  exact measurable_const.fun_mul (hφ.comp (measurable_id.smul_const ξ)).enorm

private theorem measurable_rayWeight_frequency {φ : Cartesian → ℂ} (hφ : Measurable φ)
    (t : ℝ) : Measurable (rayWeight φ t) := by
  have h : Measurable (fun ξ : Cartesian ↦ t • ξ) := by fun_prop
  exact measurable_id.enorm.fun_mul (hφ.comp h).enorm

/-- Weighted Cauchy–Schwarz in a form that also permits infinite integrals. -/
private theorem weighted_lintegral_sq_le {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {w a : X → ℝ≥0∞} (hw : Measurable w) (ha : Measurable a) :
    (∫⁻ x, w x * a x ∂μ) ^ 2 ≤ (∫⁻ x, w x ∂μ) * ∫⁻ x, w x * a x ^ 2 ∂μ := by
  have hs (b : ℝ≥0∞) : (b ^ (2 : ℝ)⁻¹) ^ (2 : ℕ) = b :=
    ENNReal.rpow_inv_natCast_pow (by decide : (2 : ℕ) ≠ 0) b
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq μ Real.HolderConjugate.two_two
    (hw.pow_const (2 : ℝ)⁻¹).aemeasurable
    ((hw.pow_const (2 : ℝ)⁻¹).mul ha).aemeasurable
  have hh : (∫⁻ x, w x * a x ∂μ) ≤
      (∫⁻ x, w x ∂μ) ^ (2 : ℝ)⁻¹ * (∫⁻ x, w x * a x ^ 2 ∂μ) ^ (2 : ℝ)⁻¹ := by
    have hp (x : X) : w x ^ (2 : ℝ)⁻¹ * (w x ^ (2 : ℝ)⁻¹ * a x) = w x * a x := by
      rw [← mul_assoc, ← pow_two, hs]
    simpa only [Pi.mul_apply, ENNReal.rpow_two, one_div, mul_pow, hs, hp] using h
  simpa only [mul_pow, hs] using (pow_le_pow_left' hh 2)

/-- The change of frequency `η = a • ξ` in three dimensions. -/
private theorem lintegral_frequency_dilation {F : Cartesian → ℝ≥0∞} (hF : Measurable F)
    {a : ℝ} (ha : 0 < a) :
    (∫⁻ ξ : Cartesian, F (a • ξ)) =
      ENNReal.ofReal ((a ^ 3)⁻¹) * ∫⁻ η : Cartesian, F η := by
  have hm : Measurable (fun ξ : Cartesian ↦ a • ξ) := by fun_prop
  rw [← lintegral_map hF hm, Measure.map_addHaar_smul volume ha.ne',
    lintegral_smul_measure, smul_eq_mul, finrank_euclideanSpace_fin,
    abs_of_nonneg (inv_nonneg.mpr (pow_nonneg ha.le _))]

private theorem lintegral_weight_frequency_dilation {φ g : Cartesian → ℂ}
    (hφ : Measurable φ) (hg : Measurable g) (t : ℝ) {a : ℝ} (ha : 0 < a) :
    (∫⁻ ξ : Cartesian, rayWeight φ t ξ * ‖g (a • ξ)‖ₑ ^ 2) =
      ENNReal.ofReal ((a ^ 3)⁻¹ * a⁻¹) *
        ∫⁻ η : Cartesian, rayWeight φ (t / a) η * ‖g η‖ₑ ^ 2 := by
  let F : Cartesian → ℝ≥0∞ := fun η ↦ rayWeight φ (t / a) η * ‖g η‖ₑ ^ 2
  have hF : Measurable F := (measurable_rayWeight_frequency hφ _).mul (hg.enorm.pow_const _)
  have hsa : t / a * a = t := div_mul_cancel₀ t ha.ne'
  have hpoint (ξ : Cartesian) : rayWeight φ t ξ * ‖g (a • ξ)‖ₑ ^ 2 =
      ENNReal.ofReal a⁻¹ * F (a • ξ) := by
    have hnorm : ENNReal.ofReal a⁻¹ * ‖a • ξ‖ₑ = ‖ξ‖ₑ := by
      rw [enorm_smul, ← mul_assoc, Real.enorm_of_nonneg ha.le,
        ← ENNReal.ofReal_mul (inv_nonneg.mpr ha.le), inv_mul_cancel₀ ha.ne',
        ENNReal.ofReal_one, one_mul]
    simp only [F, rayWeight, smul_smul, hsa, ← mul_assoc, hnorm]
  simp_rw [hpoint]
  have hm : Measurable (fun ξ : Cartesian ↦ F (a • ξ)) := hF.comp (by fun_prop)
  rw [lintegral_const_mul _ hm,
    lintegral_frequency_dilation hF ha, ← mul_assoc, mul_comm (ENNReal.ofReal a⁻¹),
    ← ENNReal.ofReal_mul (inv_nonneg.mpr (pow_nonneg ha.le _))]

private abbrev shortTime : Set ℝ := Ioc 0 (1 / 2)

private def rayParameter (t : ℝ) : ℝ := t / (1 - t)

private theorem rayParameter_derivative (t : ℝ) (ht : t ∈ shortTime) :
    HasDerivWithinAt rayParameter ((1 - t) ^ 2)⁻¹ shortTime t := by
  have ha : 1 - t ≠ 0 := by linarith [ht.2]
  have hd := (hasDerivAt_id t).div ((hasDerivAt_id t).const_sub 1) (by simpa using ha)
  have he : (1 * (1 - t) - t * -1) / (1 - t) ^ 2 = ((1 - t) ^ 2)⁻¹ := by
    rw [show 1 * (1 - t) - t * -1 = (1 : ℝ) by ring, one_div]
  rw [id_eq] at hd
  rw [he] at hd
  exact hd.hasDerivWithinAt

private theorem rayParameter_monotone : MonotoneOn rayParameter shortTime := by
  intro t ht u hu htu
  have ht' : 0 < 1 - t := by linarith [ht.2]
  have hu' : 0 < 1 - u := by linarith [hu.2]
  exact (div_le_div_iff₀ ht' hu').2 (by nlinarith only [htu])

private theorem rayParameter_image : rayParameter '' shortTime ⊆ Ioi 0 := by
  rintro _ ⟨t, ht, rfl⟩
  exact div_pos ht.1 (by linarith [ht.2])

private theorem lintegral_rayParameter_le {F : ℝ → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ t in shortTime, ENNReal.ofReal (((1 - t) ^ 3)⁻¹ * (1 - t)⁻¹) * F (rayParameter t)) ≤
      4 * ∫⁻ s in Ioi 0, F s := by
  calc
    _ ≤ ∫⁻ t in shortTime, 4 * (ENNReal.ofReal (((1 - t) ^ 2)⁻¹) * F (rayParameter t)) := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      have ht' : (1 / 2 : ℝ) ≤ 1 - t := by linarith [ht.2]
      have ha : 0 < 1 - t := by linarith
      have hi : (1 - t)⁻¹ ≤ 2 := by
        rw [inv_eq_one_div, div_le_iff₀ ha]
        linarith
      have hpow : ((1 - t) ^ 3)⁻¹ * (1 - t)⁻¹ ≤ 4 * ((1 - t) ^ 2)⁻¹ := by
        rw [← inv_pow, ← inv_pow]
        calc
          _ = ((1 - t)⁻¹) ^ 2 * ((1 - t)⁻¹) ^ 2 := by ring
          _ ≤ 4 * ((1 - t)⁻¹) ^ 2 := by
            apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
            exact (pow_le_pow_left₀ (inv_nonneg.mpr ha.le) hi 2).trans_eq (by norm_num)
      rw [← mul_assoc]
      apply mul_le_mul_left _ _
      simpa only [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4), ENNReal.ofReal_ofNat] using
        ENNReal.ofReal_le_ofReal hpow
    _ = 4 * ∫⁻ s in rayParameter '' shortTime, F s := by
      have hm : Measurable (fun t : ℝ ↦ ENNReal.ofReal (((1 - t) ^ 2)⁻¹) * F (rayParameter t)) :=
        (ENNReal.measurable_ofReal.comp (by fun_prop)).fun_mul (hF.comp (by unfold rayParameter; fun_prop))
      rw [lintegral_const_mul _ hm,
        lintegral_image_eq_lintegral_deriv_mul_of_monotoneOn measurableSet_Ioc
          rayParameter_derivative rayParameter_monotone]
    _ ≤ _ := mul_le_mul_right (lintegral_mono_set rayParameter_image) _

/-- The weighted square integral after the frequency and time substitutions. -/
theorem lintegral_weighted_fourier_sq_le {φ g : Cartesian → ℂ} (hφ : Measurable φ)
    (hg : Measurable g) (M : ℝ≥0) (hM : ∀ ξ : Cartesian, (∫⁻ s in Ioi 0, rayWeight φ s ξ) ≤ M) :
    (∫⁻ ξ : Cartesian, ∫⁻ t in shortTime, rayWeight φ t ξ * ‖g ((1 - t) • ξ)‖ₑ ^ 2) ≤
      (4 * (M : ℝ≥0∞)) * ∫⁻ ξ : Cartesian, ‖g ξ‖ₑ ^ 2 := by
  have hm₁ : Measurable (fun p : Cartesian × ℝ ↦
      rayWeight φ p.2 p.1 * ‖g ((1 - p.2) • p.1)‖ₑ ^ 2) := by
    exact ((measurable_rayWeight hφ).comp (measurable_snd.prodMk measurable_fst)).mul
      ((hg.comp ((measurable_const.sub measurable_snd).smul measurable_fst)).enorm.pow_const _)
  have hm₂ : Measurable (fun p : ℝ × Cartesian ↦ ENNReal.ofReal (((1 - p.1) ^ 3)⁻¹ * (1 - p.1)⁻¹) *
        rayWeight φ (rayParameter p.1) p.2 * ‖g p.2‖ₑ ^ 2) := by
    have hr : Measurable rayParameter := by unfold rayParameter; fun_prop
    have hc : Measurable (fun p : ℝ × Cartesian ↦ ENNReal.ofReal (((1 - p.1) ^ 3)⁻¹ * (1 - p.1)⁻¹)) :=
      ENNReal.measurable_ofReal.comp (by fun_prop)
    have hw : Measurable (fun p : ℝ × Cartesian ↦ rayWeight φ (rayParameter p.1) p.2) :=
      (measurable_rayWeight hφ).comp ((hr.comp measurable_fst).prodMk measurable_snd)
    exact (hc.fun_mul hw).fun_mul ((hg.comp measurable_snd).enorm.pow_const _)
  rw [lintegral_lintegral_swap hm₁.aemeasurable]
  calc
    _ = ∫⁻ t in shortTime, ∫⁻ ξ : Cartesian, ENNReal.ofReal (((1 - t) ^ 3)⁻¹ * (1 - t)⁻¹) *
        rayWeight φ (rayParameter t) ξ * ‖g ξ‖ₑ ^ 2 := by
      apply setLIntegral_congr_fun measurableSet_Ioc
      intro t ht
      have ha : 0 < 1 - t := by linarith [ht.2]
      dsimp only
      rw [lintegral_weight_frequency_dilation hφ hg t ha]
      simp_rw [mul_assoc, rayParameter]
      have hm : Measurable (fun ξ : Cartesian ↦ rayWeight φ (t / (1 - t)) ξ * ‖g ξ‖ₑ ^ 2) :=
        (measurable_rayWeight_frequency hφ _).fun_mul (hg.enorm.pow_const _)
      exact (lintegral_const_mul _ hm).symm
    _ = ∫⁻ ξ : Cartesian, (∫⁻ t in shortTime, ENNReal.ofReal (((1 - t) ^ 3)⁻¹ * (1 - t)⁻¹) *
        rayWeight φ (rayParameter t) ξ) * ‖g ξ‖ₑ ^ 2 := by
      rw [lintegral_lintegral_swap hm₂.aemeasurable]
      apply lintegral_congr
      intro ξ
      rw [lintegral_mul_const _]
      exact (ENNReal.measurable_ofReal.comp (by fun_prop)).fun_mul ((measurable_rayWeight_time hφ ξ).comp (by
        unfold rayParameter
        fun_prop))
    _ ≤ ∫⁻ ξ : Cartesian, (4 * (M : ℝ≥0∞)) * ‖g ξ‖ₑ ^ 2 := by
      apply lintegral_mono
      intro ξ
      apply mul_le_mul_left _ _
      exact (lintegral_rayParameter_le (measurable_rayWeight_time hφ ξ)).trans (mul_le_mul_right (hM ξ) _)
    _ = _ := lintegral_const_mul _ (hg.enorm.pow_const _)

/-- The time integral of one Fourier derivative component, with an optional lower truncation. -/
def earlyFourierComponent (φ g : Cartesian → ℂ) (j : Fin 3) (ε : ℝ) (ξ : Cartesian) : ℂ :=
  ∫ t in Ioc ε (1 / 2 : ℝ), (Complex.I * (ξ j : ℂ)) * φ (t • ξ) * g ((1 - t) • ξ)

/-- The short-time derivative estimate, uniform as the lower truncation tends to zero. -/
theorem lintegral_earlyFourierComponent_sq_le {φ g : Cartesian → ℂ} (hφ : Measurable φ)
    (hg : Measurable g) (M : ℝ≥0) (hM : ∀ ξ : Cartesian, (∫⁻ s in Ioi 0, rayWeight φ s ξ) ≤ M)
    (j : Fin 3) {ε : ℝ} (hε : 0 ≤ ε) :
    (∫⁻ ξ : Cartesian, ‖earlyFourierComponent φ g j ε ξ‖ₑ ^ 2) ≤
      (4 * (M : ℝ≥0∞) ^ 2) * ∫⁻ ξ : Cartesian, ‖g ξ‖ₑ ^ 2 := by
  have hs : Ioc ε (1 / 2 : ℝ) ⊆ shortTime := Ioc_subset_Ioc_left hε
  have hs' : shortTime ⊆ Ioi 0 := fun _ ht ↦ ht.1
  have hpoint (ξ : Cartesian) : ‖earlyFourierComponent φ g j ε ξ‖ₑ ^ 2 ≤
      (M : ℝ≥0∞) * ∫⁻ t in shortTime, rayWeight φ t ξ * ‖g ((1 - t) • ξ)‖ₑ ^ 2 := by
    have hi : ‖earlyFourierComponent φ g j ε ξ‖ₑ ≤
        ∫⁻ t in shortTime, rayWeight φ t ξ * ‖g ((1 - t) • ξ)‖ₑ := by
      apply (enorm_integral_le_lintegral_enorm _).trans
      apply le_trans _ (lintegral_mono_set hs)
      apply lintegral_mono
      intro t
      have hI : ‖Complex.I‖ₑ = 1 := by rw [← ofReal_norm, Complex.norm_I, ENNReal.ofReal_one]
      have hreal : ‖(ξ j : ℂ)‖ₑ = ‖ξ j‖ₑ := by rw [← ofReal_norm, Complex.norm_real, ofReal_norm]
      simp only [enorm_mul, hI, one_mul, rayWeight, hreal]
      exact mul_le_mul_left (mul_le_mul_left (PiLp.enorm_apply_le ξ j) _) _
    have ha : Measurable (fun t : ℝ ↦ ‖g ((1 - t) • ξ)‖ₑ) := by fun_prop
    exact (pow_le_pow_left' hi 2).trans
      ((weighted_lintegral_sq_le _ (measurable_rayWeight_time hφ ξ) ha).trans
        (mul_le_mul_left ((lintegral_mono_set hs').trans (hM ξ)) _))
  have hm : Measurable (fun ξ : Cartesian ↦ ∫⁻ t in shortTime,
      rayWeight φ t ξ * ‖g ((1 - t) • ξ)‖ₑ ^ 2) := by
    apply Measurable.lintegral_prod_right
    exact ((measurable_rayWeight hφ).comp (measurable_snd.prodMk measurable_fst)).mul
      ((hg.comp ((measurable_const.sub measurable_snd).smul measurable_fst)).enorm.pow_const _)
  calc
    _ ≤ ∫⁻ ξ : Cartesian, (M : ℝ≥0∞) * ∫⁻ t in shortTime,
        rayWeight φ t ξ * ‖g ((1 - t) • ξ)‖ₑ ^ 2 := lintegral_mono hpoint
    _ ≤ (M : ℝ≥0∞) * ((4 * (M : ℝ≥0∞)) * ∫⁻ ξ : Cartesian, ‖g ξ‖ₑ ^ 2) := by
      rw [lintegral_const_mul _ hm]
      exact mul_le_mul_right (lintegral_weighted_fourier_sq_le hφ hg M hM) _
    _ = _ := by simp only [pow_two]; ac_rfl

private theorem lintegral_rayWeight_eq_normalized {φ : Cartesian → ℂ} {ξ : Cartesian}
    (hξ : ξ ≠ 0) :
    (∫⁻ s in Ioi 0, rayWeight φ s ξ) =
      ∫⁻ u : ℝ in Ioi 0, ‖φ (u • (‖ξ‖⁻¹ • ξ))‖ₑ := by
  let a : ℝ := ‖ξ‖
  have ha : 0 < a := norm_pos_iff.mpr hξ
  have him : (fun t : ℝ ↦ a * t) '' Ioi 0 = Ioi 0 := by
    ext u
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact mul_pos ha ht
    · intro hu
      exact ⟨u / a, div_pos hu ha, by field_simp⟩
  have hd (s : ℝ) (_ : s ∈ Ioi (0 : ℝ)) :
      HasDerivWithinAt (fun t : ℝ ↦ a * t) a (Ioi 0) s := by
    simpa only [id_eq, mul_one] using ((hasDerivAt_id s).const_mul a).hasDerivWithinAt
  have hi : InjOn (fun t : ℝ ↦ a * t) (Ioi 0) :=
    fun _ _ _ _ h ↦ mul_left_cancel₀ ha.ne' h
  conv_rhs => rw [← him, lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi hd hi]
  apply setLIntegral_congr_fun measurableSet_Ioi
  intro s _
  have hr : a * s * a⁻¹ = s := by
    calc
      _ = a * a⁻¹ * s := by ring
      _ = s := by rw [mul_inv_cancel₀ ha.ne', one_mul]
  change ‖ξ‖ₑ * ‖φ (s • ξ)‖ₑ = ENNReal.ofReal |a| * ‖φ ((a * s) • (a⁻¹ • ξ))‖ₑ
  rw [abs_of_pos ha, smul_smul, hr, show a = ‖ξ‖ from rfl, ofReal_norm]

/-- A Schwartz Fourier profile has a finite uniform radial ray bound. -/
theorem exists_schwartz_ray_bound (φ : 𝓢(Cartesian, ℂ)) :
    ∃ M : ℝ≥0, ∀ ξ : Cartesian, (∫⁻ s in Ioi 0, rayWeight φ s ξ) ≤ M := by
  let A : ℝ := SchwartzMap.seminorm ℝ 0 0 φ
  let B : ℝ := SchwartzMap.seminorm ℝ 2 0 φ
  have hA : 0 ≤ A := apply_nonneg _ _
  have hB : 0 ≤ B := apply_nonneg _ _
  let C : ℝ≥0 := ⟨A + B, add_nonneg hA hB⟩
  refine ⟨C, fun ξ ↦ ?_⟩
  by_cases hξ : ξ = 0
  · simp [hξ, rayWeight]
  rw [lintegral_rayWeight_eq_normalized hξ]
  let v : Cartesian := ‖ξ‖⁻¹ • ξ
  have hv : ‖v‖ = 1 := by
    dsimp only [v]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (norm_pos_iff.mpr hξ).ne']
  have htail : (∫⁻ u in Ioi (1 : ℝ), ENNReal.ofReal (u ^ (-2 : ℝ))) = 1 := by
    rw [← ofReal_integral_eq_lintegral_ofReal (integrableOn_Ioi_rpow_of_lt (by norm_num) zero_lt_one)
      (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu using
        Real.rpow_nonneg (by linarith [mem_Ioi.mp hu]) _),
      integral_Ioi_rpow_of_lt (by norm_num) zero_lt_one]
    norm_num
  have hm : (C : ℝ≥0∞) = ENNReal.ofReal (A + B) := by
    change (C : ℝ≥0∞) = ENNReal.ofReal (C : ℝ)
    exact ENNReal.ofReal_coe_nnreal.symm
  rw [hm]
  change (∫⁻ u in Ioi (0 : ℝ), ‖φ (u • v)‖ₑ) ≤ _
  rw [← Ioc_union_Ioi_eq_Ioi (show (0 : ℝ) ≤ 1 by norm_num),
    lintegral_union measurableSet_Ioi Ioc_disjoint_Ioi_same, ENNReal.ofReal_add hA hB]
  apply add_le_add
  · calc
      _ ≤ ∫⁻ _ in Ioc (0 : ℝ) 1, ENNReal.ofReal A :=
        lintegral_mono (fun u ↦ by
          rw [← ofReal_norm]
          exact ENNReal.ofReal_le_ofReal (φ.norm_le_seminorm ℝ (u • v)))
      _ = _ := by simp [Real.volume_Ioc]
  · calc
      _ ≤ ∫⁻ u in Ioi (1 : ℝ), ENNReal.ofReal B * ENNReal.ofReal (u ^ (-2 : ℝ)) := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
        have hu' : 0 < u := by linarith [mem_Ioi.mp hu]
        have hdecay := φ.norm_pow_mul_le_seminorm ℝ 2 (u • v)
        rw [norm_smul, Real.norm_of_nonneg hu'.le, hv, mul_one] at hdecay
        rw [← ENNReal.ofReal_mul hB, ← ofReal_norm]
        apply ENNReal.ofReal_le_ofReal
        rw [Real.rpow_neg hu'.le, Real.rpow_two, ← div_eq_mul_inv, le_div_iff₀ (sq_pos_of_pos hu'), mul_comm]
        exact hdecay
      _ = _ := by rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, htail, mul_one]

/-- A short-time Fourier component is measurable in its frequency variable. -/
theorem measurable_earlyFourierComponent {φ g : Cartesian → ℂ} (hφ : Measurable φ)
    (hg : Measurable g) (j : Fin 3) (ε : ℝ) : Measurable (earlyFourierComponent φ g j ε) := by
  have hj : Measurable (fun p : Cartesian × ℝ ↦ (p.1 j : ℂ)) :=
    Complex.continuous_ofReal.measurable.comp
      ((PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) j).measurable.comp measurable_fst)
  have hm : Measurable (fun p : Cartesian × ℝ ↦
      (Complex.I * (p.1 j : ℂ)) * φ (p.2 • p.1) * g ((1 - p.2) • p.1)) :=
    ((measurable_const.mul hj).mul (hφ.comp (measurable_snd.smul measurable_fst))).mul
      (hg.comp ((measurable_const.sub measurable_snd).smul measurable_fst))
  exact (hm.stronglyMeasurable.integral_prod_right' (ν := volume.restrict (Ioc ε (1 / 2 : ℝ)))).measurable

/-- The quantitative short-time (L^2) estimate in terms of ordinary square integrals. -/
theorem integral_earlyFourierComponent_sq_le {φ g : Cartesian → ℂ} (hφ : Measurable φ)
    (hg : Measurable g) (hg₂ : MemLp g 2 volume) (M : ℝ≥0)
    (hM : ∀ ξ : Cartesian, (∫⁻ s in Ioi 0, rayWeight φ s ξ) ≤ M)
    (j : Fin 3) {ε : ℝ} (hε : 0 ≤ ε) :
    MemLp (earlyFourierComponent φ g j ε) 2 volume ∧
      (∫ ξ : Cartesian, ‖earlyFourierComponent φ g j ε ξ‖ ^ 2) ≤
        (4 * (M : ℝ) ^ 2) * ∫ ξ : Cartesian, ‖g ξ‖ ^ 2 := by
  have h := lintegral_earlyFourierComponent_sq_le hφ hg M hM j hε
  have hm := measurable_earlyFourierComponent hφ hg j ε
  have hgn : ∀ᵐ ξ : Cartesian ∂volume, 0 ≤ ‖g ξ‖ ^ 2 := ae_of_all _ (fun _ ↦ sq_nonneg _)
  have hfn : ∀ᵐ ξ : Cartesian ∂volume, 0 ≤ ‖earlyFourierComponent φ g j ε ξ‖ ^ 2 :=
    ae_of_all _ (fun _ ↦ sq_nonneg _)
  have hgi := (memLp_two_iff_integrable_sq_norm hg₂.aestronglyMeasurable).mp hg₂
  have heqg : (∫⁻ ξ : Cartesian, ‖g ξ‖ₑ ^ 2) = ENNReal.ofReal (∫ ξ : Cartesian, ‖g ξ‖ ^ 2) := by
    rw [ofReal_integral_eq_lintegral_ofReal hgi hgn]
    simp_rw [ENNReal.ofReal_pow (norm_nonneg _) 2, ofReal_norm]
  have hfi : Integrable (fun ξ : Cartesian ↦ ‖earlyFourierComponent φ g j ε ξ‖ ^ 2) := by
    refine ⟨(hm.norm.pow_const _).aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal hfn).2 ?_⟩
    simp_rw [ENNReal.ofReal_pow (norm_nonneg _) 2, ofReal_norm]
    rw [heqg] at h
    have hfactor : 4 * (M : ℝ≥0∞) ^ 2 < ∞ :=
      ENNReal.mul_lt_top ENNReal.ofNat_lt_top (ENNReal.pow_lt_top ENNReal.coe_lt_top)
    exact h.trans_lt (ENNReal.mul_lt_top hfactor ENNReal.ofReal_lt_top)
  refine ⟨(memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mpr hfi, ?_⟩
  rw [heqg] at h
  have heqf : (∫⁻ ξ : Cartesian, ‖earlyFourierComponent φ g j ε ξ‖ₑ ^ 2) =
      ENNReal.ofReal (∫ ξ : Cartesian, ‖earlyFourierComponent φ g j ε ξ‖ ^ 2) := by
    rw [ofReal_integral_eq_lintegral_ofReal hfi hfn]
    simp_rw [ENNReal.ofReal_pow (norm_nonneg _) 2, ofReal_norm]
  rw [heqf] at h
  have hc : 0 ≤ (4 * (M : ℝ) ^ 2) := by positivity
  have hcast : ENNReal.ofReal (4 * (M : ℝ) ^ 2) = 4 * (M : ℝ≥0∞) ^ 2 := by
    rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_pow M.coe_nonneg,
      ENNReal.ofReal_ofNat, ENNReal.ofReal_coe_nnreal]
  rw [← hcast, ← ENNReal.ofReal_mul hc] at h
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hc (integral_nonneg (fun _ ↦ sq_nonneg _)))).mp h

end

end DropFormation.Manuscript.AppA.Lemma01EarlyFourier
