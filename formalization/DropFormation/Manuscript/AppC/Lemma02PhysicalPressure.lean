import DropFormation.Manuscript.AppA.Lemma02DivergenceAdapter
import DropFormation.Manuscript.AppC.Lemma02RadiusBounds
import DropFormation.Manuscript.AppC.Lemma02SlabTraction

/-!
# Uniform homogeneous pressure on the physical radius slabs
-/

open MeasureTheory Set

namespace DropFormation.Manuscript.AppC.Lemma02SlabTraction

open AppA.Lemma02DivergenceAdapter AppA.Lemma02WeakKorn
open Lemma02EnergyGeometry Lemma02RadiusSlab Lemma02RampCancellation Lemma02Stress Lemma02TubeDecay

/-- One mean-zero divergence lift constant works on the whole family of physical radius slabs. -/
theorem exists_uniform_radiusSlab_zeroTraceLift : ∃ B : ℝ, 0 ≤ B ∧ ∀ (h : ℝ → ℝ) (c : ℝ),
    Differentiable ℝ h → (∀ z, (9 / 10 : ℝ) ≤ h z ∧ h z ≤ 11 / 10) →
    (∀ z, |deriv h z| ≤ 1 / 40) → ∀ [IsFiniteMeasure (volume.restrict (radiusSlab h c))],
    HasZeroTraceDivergenceLift (radiusSlab h c) B := by
  obtain ⟨K, hK, hLift⟩ := exists_KornDivergenceLift
  obtain ⟨D, hD, hGeometry⟩ := exists_uniform_radiusSlab_starBall
  let ρ : ℝ := 1 / 4
  refine ⟨K * (D / ρ) ^ (5 / 2 : ℝ), by positivity, ?_⟩
  intro h c hh hRadius hSlope hFinite
  let S := radiusSlab h c
  let _ : IsFiniteMeasure (volume.restrict S) := hFinite
  obtain ⟨hOpen, hBound, hNonempty, hDiam, hStar⟩ := hGeometry h c hh hRadius hSlope
  have hρ : 0 < ρ := by norm_num [ρ]
  have hLiftHere := hLift hOpen hBound hNonempty (axialShift c) hρ hStar
  have hScale : K * (Metric.diam S / ρ) ^ (5 / 2 : ℝ) ≤ K * (D / ρ) ^ (5 / 2 : ℝ) := by
    apply mul_le_mul_of_nonneg_left _ hK
    exact Real.rpow_le_rpow (div_nonneg Metric.diam_nonneg hρ.le)
      (div_le_div_of_nonneg_right hDiam hρ.le) (by norm_num)
  intro q hq
  obtain ⟨G, hG, hDiv, hGNorm⟩ := hLiftHere q hq
  exact ⟨G, hG, hDiv, hGNorm.trans (mul_le_mul_of_nonneg_right hScale (norm_nonneg _))⟩

/-- Uniform pressure estimate for the actual homogeneous weak traction pair on each radius slab. -/
theorem exists_uniform_radiusSlab_pressure : ∃ P : ℝ, 0 ≤ P ∧ ∀ (h : ℝ → ℝ) (a b c : ℝ),
    ContDiff ℝ 1 h → (∀ z, (9 / 10 : ℝ) ≤ h z ∧ h z ≤ 11 / 10) →
    (∀ z, |deriv h z| ≤ 1 / 40) → radiusSlab h c ⊆ rampSlab h (Icc a b) →
    ∀ (p : Cartesian → ℝ) (A : Cartesian → Cartesian →L[ℝ] Cartesian),
    MemLp p 2 (volume.restrict (radiusSlab h c)) →
    MemLp A 2 (volume.restrict (radiusSlab h c)) →
    IntegrableOn (fun x => strainDensity (A x)) (radiusSlab h c) →
    EndSupportedWeakTraction (rampSlab h (Icc a b)) a b p A →
    (∫ x in radiusSlab h c, p x ^ 2) ≤ P * (∫ x in radiusSlab h c, strainDensity (A x)) := by
  obtain ⟨B, hB, hDivergence⟩ := exists_uniform_radiusSlab_zeroTraceLift
  obtain ⟨P, hP, hPressure⟩ := exists_uniform_pressure_bound_of_zeroTraceLift B hB
  obtain ⟨_, _, V, hV, hMeasure⟩ := exists_uniform_radiusSlab_bounds
  refine ⟨P, hP, ?_⟩
  intro h a b c hh hRadius hSlope hSub p A hp hA hE hWeak
  have hPos (z : ℝ) : 0 < h z := by linarith only [(hRadius z).1]
  have hVol := (hMeasure h c ((hRadius c).2.trans (by norm_num)) (fun z _ => (hRadius z).2)).2
  let _ : IsFiniteMeasure (volume.restrict (radiusSlab h c)) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact hVol.trans_lt hV⟩
  exact hPressure h a b c hh hRadius hSlope (axialInterior_of_radiusSlab_subset hPos hSub)
    (hDivergence h c hh.differentiable_one hRadius hSlope) p A hp hA hE hWeak

end DropFormation.Manuscript.AppC.Lemma02SlabTraction
