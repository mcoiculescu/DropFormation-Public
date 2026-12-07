import DropFormation.Definitions.Geometry
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
The slab Poincaré estimate in the truncation argument of Lemma A.1.
Apply the fundamental theorem of calculus and Cauchy–Schwarz on axial
lines. Integrating the fibre bound gives the squared slab length.
-/

open MeasureTheory Set
open scoped ENNReal

namespace DropFormation.Manuscript.AppA.Lemma01Poincare

private theorem fibre_integral_norm_sq_le
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {d : ℝ → F} (hd : Continuous d) {a b : ℝ} (hab : a ≤ b) :
    (∫ s in a..b, ‖d s‖) ^ 2 ≤ (b - a) * ∫ s in a..b, ‖d s‖ ^ 2 := by
  let ν : Measure ℝ := volume.restrict (Ioc a b)
  let : IsFiniteMeasure ν := ⟨by
    rw [show ν = volume.restrict (Ioc a b) by rfl, Measure.restrict_apply_univ,
      Real.volume_Ioc]
    exact ENNReal.ofReal_lt_top⟩
  have hD : MemLp (fun s ↦ ‖d s‖) (ENNReal.ofReal 2) ν := by
    rw [show ENNReal.ofReal (2 : ℝ) = 2 by norm_num]
    exact (memLp_two_iff_integrable_sq hd.norm.aestronglyMeasurable).2
      ((hd.norm.pow 2).intervalIntegrable a b).1
  have hOne : (∫ _ : ℝ, (1 : ℝ) ∂ν) = b - a := by
    rw [show (∫ _ : ℝ, (1 : ℝ) ∂ν) = ∫ _ in a..b, (1 : ℝ) from
      (intervalIntegral.integral_of_le hab).symm,
      intervalIntegral.integral_const, smul_eq_mul, mul_one]
  have hCS : (∫ s, ‖d s‖ ∂ν) ≤
      Real.sqrt (∫ s, ‖d s‖ ^ 2 ∂ν) * Real.sqrt (b - a) := by
    simpa only [Real.norm_of_nonneg (norm_nonneg _), norm_one, one_pow, mul_one,
      Real.rpow_two, ← Real.sqrt_eq_rpow, hOne] using
      integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two hD
        (memLp_const (p := ENNReal.ofReal 2) (μ := ν) (1 : ℝ))
  have hSq := (sq_le_sq₀ (integral_nonneg fun _ ↦ norm_nonneg _)
    (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))).2 hCS
  rw [mul_pow, Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _),
    Real.sq_sqrt (sub_nonneg.mpr hab), mul_comm] at hSq
  simpa only [intervalIntegral.integral_of_le hab, ν] using hSq

/-- The anchored fibre estimate on a closed interval. -/
theorem fibre_poincare
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {v d : ℝ → F} {a b s : ℝ} (hs : s ∈ Icc a b) (hEnd : v a = 0)
    (hv : ∀ t : ℝ, HasDerivAt v (d t) t) (hd : Continuous d) :
    ‖v s‖ ^ 2 ≤ (b - a) * ∫ t in a..b, ‖d t‖ ^ 2 := by
  have hFTC : (∫ t in a..s, d t) = v s := by
    simpa only [hEnd, sub_zero] using
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hv t)
        (hd.intervalIntegrable a s)
  have hBound : ‖v s‖ ≤ ∫ t in a..b, ‖d t‖ := by
    calc
      ‖v s‖ ≤ ∫ t in a..s, ‖d t‖ := by
        rw [← hFTC]
        exact intervalIntegral.norm_integral_le_integral_norm hs.1
      _ ≤ _ := intervalIntegral.integral_mono_interval le_rfl hs.1 hs.2
        (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) (hd.norm.intervalIntegrable a b)
  exact ((sq_le_sq₀ (norm_nonneg _) ((norm_nonneg _).trans hBound)).2 hBound).trans
    (fibre_integral_norm_sq_le hd (hs.1.trans hs.2))

private theorem integral_fibre_poincare
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {v d : ℝ → F} {a b : ℝ} (hab : a ≤ b)
    (hOutside : ∀ t ∉ Ioc a b, v t = 0)
    (hv : ∀ t : ℝ, HasDerivAt v (d t) t) (hd : Continuous d)
    (hdInt : Integrable (fun t ↦ ‖d t‖ ^ 2)) :
    (∫ t, ‖v t‖ ^ 2) ≤ (b - a) ^ 2 * ∫ t, ‖d t‖ ^ 2 := by
  have hRestrict : (∫ t, ‖v t‖ ^ 2) = ∫ t in Ioc a b, ‖v t‖ ^ 2 := by
    rw [← integral_indicator measurableSet_Ioc]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun t ↦ by
      by_cases ht : t ∈ Ioc a b
      · rw [indicator_of_mem ht]
      · rw [indicator_of_notMem ht]
        change ‖v t‖ ^ 2 = 0
        simp [hOutside t ht]
  have hvCont : Continuous v := continuous_iff_continuousAt.mpr (fun t ↦ (hv t).continuousAt)
  have hvInt : IntegrableOn (fun t ↦ ‖v t‖ ^ 2) (Ioc a b) :=
    ((hvCont.norm.pow 2).intervalIntegrable a b).1
  have hEnd : v a = 0 := hOutside a (by simp)
  have hdBound : (∫ t in a..b, ‖d t‖ ^ 2) ≤ ∫ t, ‖d t‖ ^ 2 := by
    rw [intervalIntegral.integral_of_le hab]
    exact integral_mono_measure Measure.restrict_le_self
      (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _) hdInt
  rw [hRestrict]
  calc
    _ ≤ ∫ _ in Ioc a b, (b - a) * ∫ t in a..b, ‖d t‖ ^ 2 :=
      setIntegral_mono_on hvInt intervalIntegrable_const.1 measurableSet_Ioc
        (fun s hs ↦ fibre_poincare ⟨hs.1.le, hs.2⟩ hEnd hv hd)
    _ = (b - a) ^ 2 * ∫ t in a..b, ‖d t‖ ^ 2 := by
      rw [← intervalIntegral.integral_of_le hab, intervalIntegral.integral_const, smul_eq_mul]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hdBound (sq_nonneg _)

/-- Fubini's theorem passes the fibre Poincaré bound to the product measure. -/
theorem slab_poincare
    {X F : Type*} [MeasurableSpace X] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] (μ : Measure X) [SFinite μ] {a b : ℝ} (hab : a ≤ b)
    {v d : ℝ × X → F}
    (hvInt : Integrable (fun z ↦ ‖v z‖ ^ 2) (volume.prod μ))
    (hdInt : Integrable (fun z ↦ ‖d z‖ ^ 2) (volume.prod μ))
    (hOutside : ∀ x t, t ∉ Ioc a b → v (t, x) = 0)
    (hv : ∀ x t, HasDerivAt (fun s ↦ v (s, x)) (d (t, x)) t)
    (hd : ∀ x, Continuous (fun t ↦ d (t, x))) :
    (∫ z, ‖v z‖ ^ 2 ∂volume.prod μ) ≤ (b - a) ^ 2 * ∫ z, ‖d z‖ ^ 2 ∂volume.prod μ := by
  have hBound : ∀ᵐ x ∂μ, (∫ t, ‖v (t, x)‖ ^ 2) ≤ (b - a) ^ 2 * ∫ t, ‖d (t, x)‖ ^ 2 :=
    hdInt.prod_left_ae.mono fun x hx ↦
      integral_fibre_poincare hab (hOutside x) (hv x) (hd x) hx
  calc
    _ = ∫ x, (∫ t, ‖v (t, x)‖ ^ 2) ∂μ := integral_prod_symm _ hvInt
    _ ≤ ∫ x, (b - a) ^ 2 * (∫ t, ‖d (t, x)‖ ^ 2) ∂μ :=
      integral_mono_ae hvInt.integral_prod_right
        (hdInt.integral_prod_right.const_mul ((b - a) ^ 2)) hBound
    _ = _ := by rw [integral_const_mul, integral_prod_symm _ hdInt]

private noncomputable def axialTransverse : Cartesian ≃ᵐ ℝ × Transverse :=
  ((MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm.trans
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) (Fin.last 2))).trans
    ((MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)))

private theorem measurePreserving_axialTransverse : MeasurePreserving axialTransverse := by
  have hProd :
      MeasurePreserving
        ((MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.toLp 2 (Fin 2 → ℝ))) :=
    (MeasurePreserving.id volume).prod (PiLp.volume_preserving_toLp (Fin 2))
  exact hProd.comp
    ((volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) (Fin.last 2)).comp
      (PiLp.volume_preserving_ofLp (Fin 3)))

private theorem axialTransverse_symm_eq (z : ℝ) (x : Transverse) :
    axialTransverse.symm (z, x) =
      WithLp.toLp 2 ![x 0, x 1, 0] + z • EuclideanSpace.single 2 1 := by
  calc
    _ = WithLp.toLp 2 ![x 0, x 1, z] := by
      ext i
      fin_cases i <;> rfl
    _ = _ := by
      ext i
      fin_cases i <;> simp [PiLp.add_apply, PiLp.smul_apply]

private theorem axialTransverse_symm_axial (z : ℝ) (x : Transverse) :
    axialTransverse.symm (z, x) 2 = z := by
  change (axialTransverse (axialTransverse.symm (z, x))).1 = z
  exact congrArg (fun p : ℝ × Transverse ↦ p.1) (axialTransverse.apply_symm_apply (z, x))

private theorem hasDerivAt_axialLine (z : ℝ) (x : Transverse) :
    HasDerivAt (fun t ↦ axialTransverse.symm (t, x)) (EuclideanSpace.single 2 1) z := by
  simpa only [axialTransverse_symm_eq, id_eq, one_smul] using
    ((hasDerivAt_id z).smul_const (EuclideanSpace.single 2 1 : Cartesian)).const_add
      (WithLp.toLp 2 ![x 0, x 1, 0])

/-- The axial Poincaré estimate for a compactly supported field in a
Cartesian slab. The argument also applies to finite-dimensional vector fields. -/
theorem cartesian_slab_poincare
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    [SecondCountableTopology F] {u : Cartesian → F} (hu : ContDiff ℝ 1 u)
    (huK : HasCompactSupport u) {a b : ℝ} (hab : a ≤ b)
    (hSlab : tsupport u ⊆ {x : Cartesian | x 2 ∈ Icc a b}) :
    (∫ x : Cartesian, ‖u x‖ ^ 2) ≤ (b - a) ^ 2 *
      ∫ x : Cartesian, ‖fderiv ℝ u x (EuclideanSpace.single 2 1)‖ ^ 2 := by
  let v : ℝ × Transverse → F := fun y ↦ u (axialTransverse.symm y)
  let D : Cartesian → F := fun x ↦ fderiv ℝ u x (EuclideanSpace.single 2 1)
  let d : ℝ × Transverse → F := fun y ↦ D (axialTransverse.symm y)
  have hD : Continuous D := (hu.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hDK : HasCompactSupport D := huK.fderiv_apply (𝕜 := ℝ) _
  have hU : Integrable (fun x ↦ ‖u x‖ ^ 2) :=
    (memLp_two_iff_integrable_sq_norm hu.continuous.aestronglyMeasurable).1
      (hu.continuous.memLp_of_hasCompactSupport huK)
  have hDU : Integrable (fun x ↦ ‖D x‖ ^ 2) :=
    (memLp_two_iff_integrable_sq_norm hD.aestronglyMeasurable).1
      (hD.memLp_of_hasCompactSupport hDK)
  have hPres := measurePreserving_axialTransverse.symm axialTransverse
  have hLineC (x : Transverse) : Continuous (fun t ↦ axialTransverse.symm (t, x)) :=
    continuous_iff_continuousAt.mpr (fun t ↦ (hasDerivAt_axialLine t x).continuousAt)
  have hVan (x : Transverse) (t : ℝ) (ht : t ∉ Icc a b) : v (t, x) = 0 := by
    by_contra h
    exact ht (axialTransverse_symm_axial t x ▸ hSlab (subset_tsupport u h))
  have hEnd (x : Transverse) : v (a, x) = 0 := by
    have hSubset : Iio a ⊆ {t : ℝ | v (t, x) = 0} :=
      fun t ht ↦ hVan x t (fun hm ↦ (not_lt_of_ge hm.1) ht)
    have hClosed : IsClosed {t : ℝ | v (t, x) = 0} :=
      isClosed_eq (hu.continuous.comp (hLineC x)) continuous_const
    have hA : a ∈ closure (Iio a) := by rw [closure_Iio a]; exact mem_Iic.mpr le_rfl
    exact closure_minimal hSubset hClosed hA
  have hOutside (x : Transverse) (t : ℝ) (ht : t ∉ Ioc a b) : v (t, x) = 0 := by
    by_cases he : t = a
    · subst t
      exact hEnd x
    · exact hVan x t (fun hm ↦ ht ⟨lt_of_le_of_ne hm.1 (Ne.symm he), hm.2⟩)
  have hSlope (x : Transverse) (t : ℝ) :
      HasDerivAt (fun s ↦ v (s, x)) (d (t, x)) t := by
    have hDeriv := (hu.differentiable one_ne_zero (axialTransverse.symm (t, x))).hasFDerivAt
    exact hDeriv.comp_hasDerivAt t (hasDerivAt_axialLine t x)
  have hEst := slab_poincare (volume : Measure Transverse) hab (v := v) (d := d)
    (hPres.integrable_comp_of_integrable hU) (hPres.integrable_comp_of_integrable hDU)
    hOutside hSlope (fun x ↦ hD.comp (hLineC x))
  have hUeq : (∫ y : ℝ × Transverse, ‖v y‖ ^ 2 ∂volume.prod volume) =
      ∫ x : Cartesian, ‖u x‖ ^ 2 :=
    hPres.integral_comp' (fun x ↦ ‖u x‖ ^ 2)
  have hDeq : (∫ y : ℝ × Transverse, ‖d y‖ ^ 2 ∂volume.prod volume) =
      ∫ x : Cartesian, ‖D x‖ ^ 2 :=
    hPres.integral_comp' (fun x ↦ ‖D x‖ ^ 2)
  rw [hUeq, hDeq] at hEst
  exact hEst

end DropFormation.Manuscript.AppA.Lemma01Poincare
