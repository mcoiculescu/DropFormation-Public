import DropFormation.Manuscript.AppA.Lemma01PiolaDensity

/-!
# Ordinary square-integrable chart pullback

On the restricted measures the pushforward by the chart has density equal
to the absolute determinant of the derivative of the inverse chart. This
gives the ordinary pullback bound used for weak derivative transport.
-/

open Filter Function MeasureTheory Set
open scoped ENNReal

namespace DropFormation.Manuscript.AppA.Lemma02ChartMeasure

open Lemma01Piola

theorem map_restrict_chart_eq_withDensity (F : Cartesian ≃ₜ Cartesian)
    (hI : ContDiff ℝ 1 F.symm) {Ω : Set Cartesian} (hΩ : MeasurableSet Ω) :
    (volume.restrict (F ⁻¹' Ω)).map F =
      (volume.restrict Ω).withDensity (fun y => ENNReal.ofReal (jacobian F.symm y)) := by
  have hImage : F.symm '' Ω = F ⁻¹' Ω := F.toEquiv.image_symm_eq_preimage Ω
  have hMap : ((volume.restrict Ω).withDensity
      (fun y => ENNReal.ofReal (jacobian F.symm y))).map F.symm =
      volume.restrict (F ⁻¹' Ω) := by
    rw [← hImage]
    exact map_withDensity_abs_det_fderiv_eq_addHaar volume hΩ.nullMeasurableSet
      (fun y _ => (hI.differentiable one_ne_zero y).hasFDerivAt.hasFDerivWithinAt)
      F.symm.injective.injOn
  rw [← hMap, Measure.map_map F.continuous.measurable F.symm.continuous.measurable,
    show (F : Cartesian → Cartesian) ∘ F.symm = id from funext F.apply_symm_apply,
    Measure.map_id]

/-- An upper bound for the inverse Jacobian bounds the pullback measure. -/
theorem map_restrict_chart_le (F : Cartesian ≃ₜ Cartesian) (hI : ContDiff ℝ 1 F.symm)
    {Ω : Set Cartesian} (hΩ : MeasurableSet Ω) {C : ℝ}
    (hC : ∀ y ∈ Ω, jacobian F.symm y ≤ C) :
    (volume.restrict (F ⁻¹' Ω)).map F ≤ ENNReal.ofReal C • volume.restrict Ω := by
  rw [map_restrict_chart_eq_withDensity F hI hΩ, ← withDensity_const]
  apply withDensity_mono
  filter_upwards [ae_restrict_mem hΩ] with y hy
  exact ENNReal.ofReal_le_ofReal (hC y hy)

theorem memLp_comp_chart {E : Type*} [NormedAddCommGroup E]
    (F : Cartesian ≃ₜ Cartesian) (hI : ContDiff ℝ 1 F.symm)
    {Ω : Set Cartesian} (hΩ : MeasurableSet Ω) {C : ℝ}
    (hC : ∀ y ∈ Ω, jacobian F.symm y ≤ C) {u : Cartesian → E}
    (hu : MemLp u 2 (volume.restrict Ω)) :
    MemLp (u ∘ F) 2 (volume.restrict (F ⁻¹' Ω)) ∧
      eLpNorm (u ∘ F) 2 (volume.restrict (F ⁻¹' Ω)) ≤
        ENNReal.ofReal C ^ (1 / 2 : ℝ) * eLpNorm u 2 (volume.restrict Ω) := by
  let hMap := map_restrict_chart_le F hI hΩ hC
  have huMap := hu.of_measure_le_smul ENNReal.ofReal_ne_top hMap
  refine ⟨huMap.comp_of_map F.continuous.measurable.aemeasurable, ?_⟩
  rw [← eLpNorm_map_measure huMap.aestronglyMeasurable F.continuous.measurable.aemeasurable]
  have hNorm := eLpNorm_le_of_measure_le_smul hMap (f := u) (p := (2 : ℝ≥0∞))
  simpa only [smul_eq_mul, ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat] using hNorm

end DropFormation.Manuscript.AppA.Lemma02ChartMeasure
