import DropFormation.Definitions.Geometry
import DropFormation.Manuscript.AppA.Lemma02CompactEmbeddingTranslation
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Radial contrast for a smooth field on a bounded Cartesian set

The segment from `r • x` to `x` supplies the pointwise bound. Changing
variables at each intermediate radius gives the three-dimensional factor
`r ^ (-(3 / 2))` in the `L²` bound.
-/

open Function MeasureTheory Set
open scoped ENNReal NNReal

namespace DropFormation.Manuscript.AppA.Lemma02FixedDomainCompactRadialSmooth

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

omit [NormedSpace ℝ F] [CompleteSpace F] in
theorem eLpNorm_two_rpow (μ : Measure Cartesian) (u : Cartesian → F) :
    eLpNorm u 2 μ ^ (2 : ℝ) = ∫⁻ x, ‖u x‖ₑ ^ (2 : ℝ) ∂μ := by
  simpa using eLpNorm_nnreal_pow_eq_lintegral (p := (2 : ℝ≥0)) (f := u)
    (μ := μ) (by norm_num)

private theorem enorm_radial_sub_pow_le {u : Cartesian → F} (hu : ContDiff ℝ 1 u)
    (r : ℝ) (x : Cartesian) :
    ‖u x - u (r • x)‖ₑ ^ (2 : ℝ) ≤ ∫⁻ t in Ioc (0 : ℝ) 1,
      ‖(1 - r) • x‖ₑ ^ (2 : ℝ) * ‖fderiv ℝ u ((r + t * (1 - r)) • x)‖ₑ ^ (2 : ℝ) := by
  let z : ℝ → Cartesian := fun t => (r + t * (1 - r)) • x
  let w : ℝ → F := fun t => fderiv ℝ u (z t) ((1 - r) • x)
  have hz : Continuous z :=
    (continuous_const.add (continuous_id.mul continuous_const)).smul continuous_const
  have hw : Continuous w := ((hu.continuous_fderiv one_ne_zero).comp hz).clm_apply continuous_const
  have hLine (t : ℝ) : HasDerivAt z ((1 - r) • x) t := by
    simpa only [z, id_eq, one_mul] using (((hasDerivAt_id t).mul_const (1 - r)).const_add r).smul_const x
  have hD (t : ℝ) : HasDerivAt (fun v => u (z v)) (w t) t :=
    (hu.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt t (hLine t)
  have hz₀ : z 0 = r • x := by simp [z]
  have hz₁ : z 1 = x := by
    have h : r + 1 * (1 - r) = 1 := by ring
    simp only [z, h, one_smul]
  have hAvg : (∫ t in Ioc (0 : ℝ) 1, w t) = u x - u (r • x) := by
    simpa only [intervalIntegral.integral_of_le zero_le_one, hz₀, hz₁] using
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hD t) (hw.intervalIntegrable 0 1)
  let ν := (volume : Measure ℝ).restrict (Ioc 0 1)
  have hν : ν univ = 1 := by simp [ν, Real.volume_Ioc]
  have hcs := ENNReal.lintegral_mul_le_Lp_mul_Lq ν Real.HolderConjugate.two_two
    (f := fun t => ‖w t‖ₑ) (g := fun _ => (1 : ℝ≥0∞))
    hw.enorm.measurable.aemeasurable aemeasurable_const
  have hPoint : ‖u x - u (r • x)‖ₑ ^ (2 : ℝ) ≤ ∫⁻ t, ‖w t‖ₑ ^ (2 : ℝ) ∂ν := by
    rw [← hAvg]
    apply (ENNReal.le_rpow_inv_iff (z := (2 : ℝ)) (by norm_num)).mp
    exact (enorm_integral_le_lintegral_enorm _).trans (by
      simpa only [Pi.mul_apply, mul_one, ENNReal.one_rpow, lintegral_one, hν, one_div] using hcs)
  refine hPoint.trans (lintegral_mono fun t => ?_)
  rw [← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]
  apply ENNReal.rpow_le_rpow _ (by norm_num)
  rw [← ofReal_norm, ← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg _), mul_comm]
  exact ENNReal.ofReal_le_ofReal ((fderiv ℝ u (z t)).le_opNorm ((1 - r) • x))

private theorem setLIntegral_comp_homothety_le {A K : Set Cartesian}
    (hA : MeasurableSet A) (hK : MeasurableSet K) {s : ℝ} (hs : 0 < s)
    (hAK : ∀ x ∈ A, s • x ∈ K) {g : Cartesian → ℝ≥0∞} (hg : Measurable g) :
    (∫⁻ x in A, g (s • x) ∂volume) ≤
      ENNReal.ofReal ((s ^ 3)⁻¹) * ∫⁻ x in K, g x ∂volume := by
  have hEq : (fun x => g (s • x)) =ᵐ[(volume : Measure Cartesian).restrict A]
      (fun x => K.indicator g (s • x)) :=
    ae_restrict_of_forall_mem hA fun x hx => (indicator_of_mem (hAK x hx) g).symm
  rw [lintegral_congr_ae hEq]
  refine (lintegral_mono' Measure.restrict_le_self le_rfl).trans_eq ?_
  rw [← lintegral_map (hg.indicator hK) (measurable_const_smul s),
    Measure.map_addHaar_smul (volume : Measure Cartesian) hs.ne',
    finrank_euclideanSpace_fin, abs_of_pos (inv_pos.mpr (pow_pos hs 3)),
    lintegral_smul_measure, smul_eq_mul, lintegral_indicator hK]

private theorem homothety_square_factor {r s : ℝ} (hr : 0 < r) (hrs : r ≤ s) :
    ENNReal.ofReal ((s ^ 3)⁻¹) ≤
      ENNReal.ofReal (r ^ (-(3 / 2 : ℝ))) ^ (2 : ℝ) := by
  have hPow : r ^ (3 : ℝ) = r ^ (3 : ℕ) := Real.rpow_ofNat r 3
  rw [ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg hr.le _) (by norm_num),
    ← Real.rpow_mul hr.le, show -(3 / 2 : ℝ) * 2 = -(3 : ℝ) by norm_num,
    Real.rpow_neg hr.le, hPow]
  exact ENNReal.ofReal_le_ofReal (inv_anti₀ (pow_pos hr 3) (pow_le_pow_left₀ hr.le hrs 3))

/-- A localized radial `L²` estimate, with the gradient measured on any
measurable set containing all intermediate radial points. -/
theorem eLpNorm_radial_sub_le_of_contDiff {A K : Set Cartesian}
    (hA : MeasurableSet A) (hK : MeasurableSet K) {R r : ℝ} (hR : 0 ≤ R)
    (hr : 0 < r) (hr₁ : r ≤ 1) (hRad : ∀ x ∈ A, ‖x‖ ≤ R)
    (hSeg : ∀ s ∈ Icc r 1, ∀ x ∈ A, s • x ∈ K)
    {u : Cartesian → F} (hu : ContDiff ℝ 1 u) :
    eLpNorm (fun x => u x - u (r • x)) 2 (volume.restrict A) ≤
      ENNReal.ofReal ((1 - r) * R * r ^ (-(3 / 2 : ℝ))) *
        eLpNorm (fderiv ℝ u) 2 (volume.restrict K) := by
  let μ := (volume : Measure Cartesian).restrict A
  let ν := (volume : Measure ℝ).restrict (Ioc 0 1)
  let s : ℝ → ℝ := fun t => r + t * (1 - r)
  let g : Cartesian → ℝ≥0∞ := fun x => ‖fderiv ℝ u x‖ₑ ^ (2 : ℝ)
  let C := ENNReal.ofReal ((1 - r) * R) ^ (2 : ℝ)
  let B := ENNReal.ofReal (r ^ (-(3 / 2 : ℝ))) ^ (2 : ℝ)
  have hg : Continuous g := ENNReal.continuous_rpow_const.comp
    (hu.continuous_fderiv one_ne_zero).enorm
  have hs : Continuous s := continuous_const.add (continuous_id.mul continuous_const)
  have hν : ν univ = 1 := by simp [ν, Real.volume_Ioc]
  have hjoint : AEMeasurable (uncurry fun x (t : ℝ) => C * g (s t • x)) (μ.prod ν) :=
    (measurable_const.mul (hg.comp ((hs.comp continuous_snd).smul continuous_fst)).measurable).aemeasurable
  have hinner (t : ℝ) (ht : t ∈ Ioc (0 : ℝ) 1) :
      (∫⁻ x, C * g (s t • x) ∂μ) ≤ C * (B * ∫⁻ x in K, g x ∂volume) := by
    have ht' : s t ∈ Icc r 1 := by
      change r ≤ r + t * (1 - r) ∧ r + t * (1 - r) ≤ 1
      constructor
      · exact le_add_of_nonneg_right (mul_nonneg ht.1.le (sub_nonneg.mpr hr₁))
      · have hle := mul_le_mul_of_nonneg_right ht.2 (sub_nonneg.mpr hr₁)
        linarith
    have hMeas : Measurable (fun x : Cartesian => g (s t • x)) :=
      (hg.comp (continuous_const_smul (s t))).measurable
    calc
      _ = C * ∫⁻ x, g (s t • x) ∂μ := lintegral_const_mul C hMeas
      _ ≤ _ := mul_le_mul' le_rfl ((setLIntegral_comp_homothety_le hA hK (hr.trans_le ht'.1)
        (hSeg _ ht') hg.measurable).trans (mul_le_mul' (homothety_square_factor hr ht'.1) le_rfl))
  apply (ENNReal.rpow_le_rpow_iff (z := (2 : ℝ)) (by norm_num)).mp
  rw [eLpNorm_two_rpow, ENNReal.ofReal_mul (mul_nonneg (sub_nonneg.mpr hr₁) hR),
    ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
    eLpNorm_two_rpow]
  calc
    (∫⁻ x, ‖u x - u (r • x)‖ₑ ^ (2 : ℝ) ∂μ)
        ≤ ∫⁻ x, ∫⁻ t, C * g (s t • x) ∂ν ∂μ := by
          apply lintegral_mono_ae
          refine (ae_restrict_mem hA).mono fun x hx => ?_
          refine (enorm_radial_sub_pow_le hu r x).trans (lintegral_mono fun t => ?_)
          apply mul_le_mul' _ le_rfl
          apply ENNReal.rpow_le_rpow _ (by norm_num)
          rw [← ofReal_norm, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hr₁)]
          exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (hRad x hx) (sub_nonneg.mpr hr₁))
    _ = ∫⁻ t, ∫⁻ x, C * g (s t • x) ∂μ ∂ν := lintegral_lintegral_swap hjoint
    _ ≤ ∫⁻ _t, C * (B * ∫⁻ x in K, g x ∂volume) ∂ν :=
      lintegral_mono_ae ((ae_restrict_mem measurableSet_Ioc).mono hinner)
    _ = _ := by rw [lintegral_const, hν, mul_one, mul_assoc]

end DropFormation.Manuscript.AppA.Lemma02FixedDomainCompactRadialSmooth
