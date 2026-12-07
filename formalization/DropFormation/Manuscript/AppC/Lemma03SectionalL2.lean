import DropFormation.Manuscript.AppA.Lemma01MeanZeroDensity
import DropFormation.Manuscript.AppA.Lemma03AffineTransport
import DropFormation.Manuscript.AppC.Lemma02RampCancellation
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator

/-!
# The sectional force in `L²`

The volume square integral controls the square integral of the physical
sectional force, with the area of one enclosing disc as the constant.
-/

namespace DropFormation.Manuscript.AppC.Lemma03SectionalL2

open Filter MeasureTheory Set
open AppA.Lemma01MeanZeroDensity (abs_integral_le_sqrt_measure_mul_lpNorm)
open AppA.Lemma03AffineTransport (cartesianSplit cartesianSplit_symm_apply measurePreserving_cartesianSplit)
open Lemma02RampCancellation
open S02.Prop01Balance (sectionPoint)
open scoped ENNReal

noncomputable section

/-- The integral over the actual physical section at axial coordinate `z`. -/
def sectionalIntegral (h : ℝ → ℝ) (F : Cartesian → ℝ) (z : ℝ) : ℝ :=
  ∫ y in Metric.ball (0 : Transverse) (h z), F (sectionPoint y z)

private theorem cartesianSplit_last_symm (p : Transverse × ℝ) :
    (cartesianSplit (Fin.last 2)).symm p = sectionPoint p.1 p.2 := by
  rw [cartesianSplit_symm_apply, Fin.insertNth_last']
  ext i
  fin_cases i <;> rfl

private theorem sectionPoint_mem_tube_iff {h : ℝ → ℝ} {y : Transverse} {z : ℝ} :
    sectionPoint y z ∈ rampSlab h univ ↔ y ∈ Metric.ball (0 : Transverse) (h z) := by
  have hy : (WithLp.toLp 2 ![y 0, y 1] : Transverse) = y := by
    ext i
    fin_cases i <;> rfl
  change (z ∈ (univ : Set ℝ) ∧ ‖(WithLp.toLp 2 ![y 0, y 1] : Transverse)‖ < h z) ↔ _
  simp only [hy, Metric.mem_ball, dist_zero_right, mem_univ, true_and]

private theorem integral_indicator_restrict_eq {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {s t : Set X} (hs : MeasurableSet s) (hst : s ⊆ t) (f : X → ℝ) :
    (∫ x in t, s.indicator f x ∂μ) = ∫ x in s, f x ∂μ := by
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero
    (fun x hx => indicator_of_notMem (fun hxs => hx (hst hxs)) f), integral_indicator hs]

private theorem lpNorm_sq_eq_integral_sq {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {f : X → ℝ} (hf : MemLp f 2 μ) :
    lpNorm f 2 μ ^ 2 = ∫ x, f x ^ 2 ∂μ := by
  have hNorm : lpNorm f 2 μ = Real.sqrt (∫ x, f x ^ 2 ∂μ) := by
    rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num) hf.aestronglyMeasurable,
      Real.sqrt_eq_rpow]
    norm_num [Real.rpow_two, one_div, Real.norm_eq_abs, sq_abs]
  rw [hNorm, Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)]

private theorem integral_sq_le_mass_mul_integral_sq {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsFiniteMeasure μ] {f : X → ℝ} (hf : MemLp f 2 μ) :
    (∫ x, f x ∂μ) ^ 2 ≤ μ.real univ * ∫ x, f x ^ 2 ∂μ := by
  have hSq := (sq_le_sq₀ (abs_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) lpNorm_nonneg)).2
    (abs_integral_le_sqrt_measure_mul_lpNorm hf)
  rw [sq_abs, mul_pow, Real.sq_sqrt measureReal_nonneg, lpNorm_sq_eq_integral_sq hf] at hSq
  exact hSq

/-- The physical sectional integral is square integrable with the enclosing-disc area bound. -/
theorem memLp_sectionalIntegral_and_sq_le {h : ℝ → ℝ} (hh : Measurable h) {H : ℝ}
    (hUp : ∀ z, h z ≤ H) {F : Cartesian → ℝ}
    (hF : MemLp F 2 (volume.restrict (rampSlab h univ))) :
    MemLp (sectionalIntegral h F) 2 volume ∧
      (∫ z, sectionalIntegral h F z ^ 2) ≤ (volume : Measure Transverse).real (Metric.ball 0 H) *
        ∫ x in rampSlab h univ, F x ^ 2 := by
  let Ω := rampSlab h univ
  let D := Metric.ball (0 : Transverse) H
  let ν := (volume : Measure Transverse).restrict D
  let μ := (volume : Measure Transverse).prod (volume : Measure ℝ)
  let G (p : Transverse × ℝ) := Ω.indicator F (sectionPoint p.1 p.2)
  let E (z : ℝ) := ∫ y in Metric.ball (0 : Transverse) (h z), F (sectionPoint y z) ^ 2
  have hΩ : MeasurableSet Ω := measurableSet_rampSlab hh MeasurableSet.univ
  have hDfin : (volume : Measure Transverse) D < ⊤ := Metric.isBounded_ball.measure_lt_top
  let : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr hDfin.ne
  have hMP := (measurePreserving_cartesianSplit (Fin.last 2)).symm
    (cartesianSplit (Fin.last 2)).toHomeomorph.toMeasurableEquiv
  have hF₀ : MemLp (Ω.indicator F) 2 volume := (memLp_indicator_iff_restrict hΩ).2 hF
  have hG : MemLp G 2 μ := by
    have hp := hF₀.comp_measurePreserving hMP
    change MemLp (fun p : Transverse × ℝ => Ω.indicator F ((cartesianSplit (Fin.last 2)).symm p)) 2 μ at hp
    simpa only [G, cartesianSplit_last_symm] using hp
  have hGSq := (memLp_two_iff_integrable_sq hG.aestronglyMeasurable).mp hG
  have hInd (z : ℝ) : (fun y => G (y, z)) =
      (Metric.ball (0 : Transverse) (h z)).indicator (fun y => F (sectionPoint y z)) := by
    funext y
    change Ω.indicator F (sectionPoint y z) = _
    have hMem := sectionPoint_mem_tube_iff (h := h) (y := y) (z := z)
    by_cases hy : y ∈ Metric.ball (0 : Transverse) (h z)
    · rw [indicator_of_mem (hMem.2 hy), indicator_of_mem hy]
    · rw [indicator_of_notMem (fun hx => hy (hMem.1 hx)), indicator_of_notMem hy]
  have hSqInd (z : ℝ) : (fun y => G (y, z) ^ 2) =
      (Metric.ball (0 : Transverse) (h z)).indicator (fun y => F (sectionPoint y z) ^ 2) := by
    funext y
    rw [show G (y, z) = (Metric.ball (0 : Transverse) (h z)).indicator
      (fun y => F (sectionPoint y z)) y from congrFun (hInd z) y]
    by_cases hy : y ∈ Metric.ball (0 : Transverse) (h z)
    · rw [indicator_of_mem hy, indicator_of_mem hy]
    · rw [indicator_of_notMem hy, indicator_of_notMem hy, zero_pow two_ne_zero]
  have hMeanFull (z : ℝ) : (∫ y : Transverse, G (y, z)) = sectionalIntegral h F z := by
    change (∫ y : Transverse, G (y, z)) = ∫ y in Metric.ball (0 : Transverse) (h z), F (sectionPoint y z)
    rw [hInd z, integral_indicator Metric.isOpen_ball.measurableSet]
  have hEnergyFull (z : ℝ) : (∫ y : Transverse, G (y, z) ^ 2) = E z := by
    change (∫ y : Transverse, G (y, z) ^ 2) = ∫ y in Metric.ball (0 : Transverse) (h z), F (sectionPoint y z) ^ 2
    rw [hSqInd z, integral_indicator Metric.isOpen_ball.measurableSet]
  have hMeanDisc (z : ℝ) : (∫ y, G (y, z) ∂ν) = sectionalIntegral h F z := by
    rw [hInd z]
    exact integral_indicator_restrict_eq Metric.isOpen_ball.measurableSet (Metric.ball_subset_ball (hUp z)) _
  have hEnergyDisc (z : ℝ) : (∫ y, G (y, z) ^ 2 ∂ν) = E z := by
    rw [hSqInd z]
    exact integral_indicator_restrict_eq Metric.isOpen_ball.measurableSet (Metric.ball_subset_ball (hUp z)) _
  have hPoint : ∀ᵐ z ∂(volume : Measure ℝ), sectionalIntegral h F z ^ 2 ≤
      (volume : Measure Transverse).real D * E z := by
    filter_upwards [hG.aestronglyMeasurable.prodMk_right, hGSq.prod_left_ae] with z hM hI
    have hL₂ : MemLp (fun y : Transverse => G (y, z)) 2 volume :=
      (memLp_two_iff_integrable_sq hM).mpr hI
    have hf : MemLp (fun y : Transverse => G (y, z)) 2 ν := hL₂.mono_measure Measure.restrict_le_self
    have hEstimate := integral_sq_le_mass_mul_integral_sq hf
    rw [hMeanDisc z, hEnergyDisc z] at hEstimate
    simpa only [ν, measureReal_restrict_apply_univ] using hEstimate
  have hMeas : AEStronglyMeasurable (sectionalIntegral h F) volume := by
    have hM := hG.aestronglyMeasurable.prod_swap.integral_prod_right'
    exact hM.congr (Eventually.of_forall hMeanFull)
  have hEnergy : Integrable E volume := hGSq.integral_prod_right.congr (Eventually.of_forall hEnergyFull)
  have hEnergyC := hEnergy.const_mul ((volume : Measure Transverse).real D)
  have hIntegral : Integrable (fun z => sectionalIntegral h F z ^ 2) volume :=
    hEnergyC.mono_nonneg (hMeas.pow 2) (Eventually.of_forall fun _ => sq_nonneg _) hPoint
  have hFSq := (memLp_two_iff_integrable_sq hF.aestronglyMeasurable).mp hF
  have hFubini : (∫ x in Ω, F x ^ 2) = ∫ z, E z := by
    simpa only [setIntegral_univ] using setIntegral_rampSlab_eq_iterated hh MeasurableSet.univ hFSq
  refine ⟨(memLp_two_iff_integrable_sq hMeas).mpr hIntegral, ?_⟩
  calc
    _ ≤ ∫ z, (volume : Measure Transverse).real D * E z := integral_mono_ae hIntegral hEnergyC hPoint
    _ = _ := by rw [integral_const_mul, ← hFubini]

theorem memLp_sectionalIntegral {h : ℝ → ℝ} (hh : Measurable h) {H : ℝ}
    (hUp : ∀ z, h z ≤ H) {F : Cartesian → ℝ}
    (hF : MemLp F 2 (volume.restrict (rampSlab h univ))) : MemLp (sectionalIntegral h F) 2 volume :=
  (memLp_sectionalIntegral_and_sq_le hh hUp hF).1

theorem ae_integrableOn_sections {h : ℝ → ℝ} (hh : Measurable h) {F : Cartesian → ℝ}
    (hF : MemLp F 2 (volume.restrict (rampSlab h univ))) :
    ∀ᵐ z ∂(volume : Measure ℝ), IntegrableOn (fun y => F (sectionPoint y z))
      (Metric.ball (0 : Transverse) (h z)) := by
  let Ω := rampSlab h univ
  let μ := (volume : Measure Transverse).prod (volume : Measure ℝ)
  let G (p : Transverse × ℝ) := Ω.indicator F (sectionPoint p.1 p.2)
  have hΩ : MeasurableSet Ω := measurableSet_rampSlab hh MeasurableSet.univ
  have hF₀ : MemLp (Ω.indicator F) 2 volume := (memLp_indicator_iff_restrict hΩ).2 hF
  have hMP := (measurePreserving_cartesianSplit (Fin.last 2)).symm
    (cartesianSplit (Fin.last 2)).toHomeomorph.toMeasurableEquiv
  have hG : MemLp G 2 μ := by
    have hp := hF₀.comp_measurePreserving hMP
    change MemLp (fun p : Transverse × ℝ => Ω.indicator F ((cartesianSplit (Fin.last 2)).symm p)) 2 μ at hp
    simpa only [G, cartesianSplit_last_symm] using hp
  have hSq := (memLp_two_iff_integrable_sq hG.aestronglyMeasurable).1 hG
  filter_upwards [hG.aestronglyMeasurable.prodMk_right, hSq.prod_left_ae] with z hM hI
  let D := Metric.ball (0 : Transverse) (h z)
  let _ : IsFiniteMeasure ((volume : Measure Transverse).restrict D) :=
    isFiniteMeasure_restrict.mpr Metric.isBounded_ball.measure_lt_top.ne
  have hL : MemLp (fun y : Transverse => G (y, z)) 2 volume := (memLp_two_iff_integrable_sq hM).2 hI
  have hL' := hL.mono_measure (Measure.restrict_le_self (s := D))
  refine (hL'.integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)).congr ?_
  exact (ae_restrict_mem Metric.isOpen_ball.measurableSet).mono fun y hy =>
    indicator_of_mem (sectionPoint_mem_tube_iff.2 hy) F

theorem lpNorm_sectionalIntegral_sq_le {h : ℝ → ℝ} (hh : Measurable h) {H : ℝ}
    (hUp : ∀ z, h z ≤ H) {F : Cartesian → ℝ}
    (hF : MemLp F 2 (volume.restrict (rampSlab h univ))) :
    lpNorm (sectionalIntegral h F) 2 volume ^ 2 ≤ (volume : Measure Transverse).real (Metric.ball 0 H) *
      lpNorm F 2 (volume.restrict (rampSlab h univ)) ^ 2 := by
  obtain ⟨hSection, hBound⟩ := memLp_sectionalIntegral_and_sq_le hh hUp hF
  rw [lpNorm_sq_eq_integral_sq hSection, lpNorm_sq_eq_integral_sq hF]
  exact hBound

end

end DropFormation.Manuscript.AppC.Lemma03SectionalL2
