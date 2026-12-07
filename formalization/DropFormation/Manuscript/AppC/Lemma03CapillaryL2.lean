import DropFormation.Manuscript.AppC.Lemma03CapillaryBound
import DropFormation.Manuscript.AppC.Prop01GraphSurfaceMeasure
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator

/-!
# Square integrability of the capillary load

In the unit-cylinder angular coordinates the axial support band has wall
measure `4 π M`. The pointwise traction estimate therefore has the required
`√M` cost in the `L²` load norm of Lemma C.3.
-/

namespace DropFormation.Manuscript.AppC.Lemma03CapillaryL2

open MeasureTheory Set
open Prop01GraphBoundary Prop01GraphSurfaceMeasure Lemma03CapillaryBound
open scoped ENNReal

noncomputable section

/-- The angular-coordinate load on the unit cylinder for prescribed force `π T`. -/
def capillaryLoad (T : ℝ) (h : ℝ → ℝ) (p : ℝ × ℝ) : Cartesian :=
  wallLoad 1 ((T - 1) / 3) h p.1 p.2

/-- The axial support band with all angles in the reference wall measure. -/
def wallBand (M : ℝ) : Set (ℝ × ℝ) := univ ×ˢ Icc (-M) M

theorem referenceWallMeasure_wallBand (M : ℝ) :
    referenceWallMeasure 1 (wallBand M) = ENNReal.ofReal (4 * Real.pi * M) := by
  rw [wallBand, referenceWallMeasure, ENNReal.ofReal_one, one_smul, wallParameters,
    Measure.prod_prod, Measure.restrict_apply_univ, Real.volume_Ioc, Real.volume_Icc, sub_zero,
    ← ENNReal.ofReal_mul (show 0 ≤ (2 : ℝ) * Real.pi by positivity)]
  congr 1
  ring

private theorem continuous_capillaryLoad (T : ℝ) {h : ℝ → ℝ} (hh : ContDiff ℝ 2 h)
    (hPos : ∀ z, 0 < h z) : Continuous (capillaryLoad T h) := by
  have hDeriv : ContDiff ℝ 1 (deriv h) := (contDiff_succ_iff_deriv (n := 1)).mp hh |>.2.2
  have hN : Continuous (normalFactor h) := (continuous_const.add (hDeriv.continuous.pow 2)).sqrt
  have hκ : Continuous (graphCurvature h) :=
    (continuous_const.div (hh.continuous.mul hN) (fun z =>
      (mul_pos (hPos z) (normalFactor_pos h z)).ne')).sub
      (hDeriv.continuous_deriv_one.div (hN.pow 3) (fun z =>
        pow_ne_zero 3 (normalFactor_pos h z).ne'))
  have hNpair : Continuous (fun p : ℝ × ℝ => normalFactor h p.2) := hN.comp continuous_snd
  have hNne (p : ℝ × ℝ) : normalFactor h p.2 ≠ 0 := (normalFactor_pos h p.2).ne'
  have hn : Continuous (fun p : ℝ × ℝ => wallNormal h p.1 p.2) := by
    apply (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp
    apply continuous_pi
    intro i
    fin_cases i
    · exact (Real.continuous_cos.comp continuous_fst).div hNpair hNne
    · exact (Real.continuous_sin.comp continuous_fst).div hNpair hNne
    · exact (hDeriv.continuous.comp continuous_snd).neg.div hNpair hNne
  unfold capillaryLoad wallLoad
  exact (((hh.continuous.mul hN).comp continuous_snd).div_const 1).smul
    (((hκ.comp continuous_snd).neg.smul hn).sub
      ((stretchStress 1 ((T - 1) / 3)).continuous.comp hn))

theorem eLpNorm_capillaryLoad_le {M δ : ℝ} (T : ℝ) (hM : 0 ≤ M) {h : ℝ → ℝ}
    (hHeight : ∀ z, 9 / 10 ≤ h z ∧ h z ≤ 11 / 10)
    (hSlope : ∀ z, |deriv h z| ≤ 1 / 40)
    (hδ : ∀ z, |h z - 1| ≤ δ ∧ |deriv h z| ≤ δ ∧ |deriv (deriv h) z| ≤ δ)
    (hFlat : ∀ z ∉ Icc (-M) M, h z = 1) :
    eLpNorm (capillaryLoad T h) 2 (referenceWallMeasure 1) ≤
      ENNReal.ofReal (18 * (1 + |T|) * δ * Real.sqrt (4 * Real.pi * M)) := by
  let μ := referenceWallMeasure 1
  let s := wallBand M
  let B := 18 * (1 + |T|) * δ
  have hs : MeasurableSet s := MeasurableSet.univ.prod measurableSet_Icc
  have hSupport : s.indicator (capillaryLoad T h) = capillaryLoad T h := by
    apply indicator_eq_self.2
    intro p hp
    show p ∈ s
    refine ⟨mem_univ _, ?_⟩
    by_contra hz
    exact hp (wallLoad_eq_zero_off_Icc ((T - 1) / 3) hFlat hz p.1)
  have hBound (p : ℝ × ℝ) : ‖capillaryLoad T h p‖ ≤ B := by
    obtain ⟨hlo, hhi⟩ := hHeight p.2
    obtain ⟨hr, hd, hdd⟩ := hδ p.2
    exact norm_wallLoad_one_le (h := h) (z := p.2) T p.1
      (by linarith only [hlo]) (by linarith only [hhi])
      ((hSlope p.2).trans (by norm_num)) hr hd hdd
  have hMass : (μ.restrict s) univ = ENNReal.ofReal (4 * Real.pi * M) := by
    rw [Measure.restrict_apply_univ]
    exact referenceWallMeasure_wallBand M
  have hExponent : ((2 : ℝ≥0∞).toReal)⁻¹ = (1 / 2 : ℝ) := by
    norm_num [ENNReal.toReal_ofNat]
  have hArea : 0 ≤ 4 * Real.pi * M := by positivity
  calc
    _ = eLpNorm (capillaryLoad T h) 2 (μ.restrict s) := by
      rw [← eLpNorm_indicator_eq_eLpNorm_restrict hs, hSupport]
    _ ≤ (μ.restrict s) univ ^ ((2 : ℝ≥0∞).toReal)⁻¹ * ENNReal.ofReal B :=
      eLpNorm_le_of_ae_bound (Filter.Eventually.of_forall hBound)
    _ = _ := by
      rw [hMass, hExponent, ENNReal.ofReal_rpow_of_nonneg hArea (by norm_num),
        ← Real.sqrt_eq_rpow, ← ENNReal.ofReal_mul (Real.sqrt_nonneg _),
        mul_comm (Real.sqrt (4 * Real.pi * M)) B]

/-- The actual supported load belongs to the boundary `L²` space. -/
theorem memLp_capillaryLoad {M δ : ℝ} (T : ℝ) (hM : 0 ≤ M) {h : ℝ → ℝ} (hh : ContDiff ℝ 2 h)
    (hHeight : ∀ z, 9 / 10 ≤ h z ∧ h z ≤ 11 / 10)
    (hSlope : ∀ z, |deriv h z| ≤ 1 / 40)
    (hδ : ∀ z, |h z - 1| ≤ δ ∧ |deriv h z| ≤ δ ∧ |deriv (deriv h) z| ≤ δ)
    (hFlat : ∀ z ∉ Icc (-M) M, h z = 1) :
    MemLp (capillaryLoad T h) 2 (referenceWallMeasure 1) := by
  have hPos (z : ℝ) : 0 < h z := by linarith only [(hHeight z).1]
  exact ⟨(continuous_capillaryLoad T hh hPos).aestronglyMeasurable,
    (eLpNorm_capillaryLoad_le T hM hHeight hSlope hδ hFlat).trans_lt ENNReal.ofReal_lt_top⟩

theorem norm_capillaryLoad_toLp_le {M δ : ℝ} (T : ℝ) (hM : 0 ≤ M) {h : ℝ → ℝ}
    (hHeight : ∀ z, 9 / 10 ≤ h z ∧ h z ≤ 11 / 10)
    (hSlope : ∀ z, |deriv h z| ≤ 1 / 40)
    (hδ : ∀ z, |h z - 1| ≤ δ ∧ |deriv h z| ≤ δ ∧ |deriv (deriv h) z| ≤ δ)
    (hFlat : ∀ z ∉ Icc (-M) M, h z = 1)
    (hL : MemLp (capillaryLoad T h) 2 (referenceWallMeasure 1)) :
    ‖hL.toLp (capillaryLoad T h)‖ ≤ 18 * (1 + |T|) * δ * Real.sqrt (4 * Real.pi * M) := by
  have hδ₀ : 0 ≤ δ := (abs_nonneg _).trans (hδ 0).1
  rw [Lp.norm_toLp]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top
    (eLpNorm_capillaryLoad_le T hM hHeight hSlope hδ hFlat)).trans_eq
    (ENNReal.toReal_ofReal (by positivity))

end

end DropFormation.Manuscript.AppC.Lemma03CapillaryL2
