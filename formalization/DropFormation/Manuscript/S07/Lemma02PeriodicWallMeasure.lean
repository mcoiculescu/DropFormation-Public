import DropFormation.Manuscript.S07.Lemma02PeriodicWallPolar
import DropFormation.Manuscript.S07.Lemma02PeriodicTractionLoad

/-!
# The physical measure on a periodic radial wall

The radial change of variables uses the base density `H²`, where `H` is
the lifted height. The surface area density is `H √(1+H'²)`.
-/

namespace DropFormation.Manuscript.S07.Lemma02PeriodicWallMeasure

open Filter MeasureTheory Set
open DropFormation.Manuscript.AppC.Prop01GraphBoundary
open DropFormation.Manuscript.AppC.Prop01GraphSurfaceMeasure
open Lemma02PeriodicTractionLoad Lemma02PeriodicWallPolar
open scoped ENNReal

noncomputable section

variable {L : ℝ} {h : AddCircle L → ℝ}

theorem periodicWallMeasure_eq_wallParameterDensity
    (hPos : ∀ z, 0 ≤ h z) :
    periodicWallMeasure h =
      (wallParameterMeasure L).withDensity
        (fun p => ENNReal.ofReal (liftCircle L h p.2 * normalFactor (liftCircle L h) p.2)) := by
  let J : Set (ℝ × ℝ) := {p | p.2 ∈ Ico 0 L}
  have hJ : MeasurableSet J := measurableSet_Ico.preimage measurable_snd
  have hRect : J = (univ : Set ℝ) ×ˢ Ico 0 L := by
    ext p
    simp [J]
  have hMeasure : wallParameters.restrict J = wallParameterMeasure L := by
    unfold wallParameterMeasure
    rw [hRect, wallParameters, ← Measure.prod_restrict, Measure.restrict_univ]
  have hDensity (p : ℝ × ℝ) :
      wallDensity (liftCircle L h) p.1 p.2 =
        liftCircle L h p.2 * normalFactor (liftCircle L h) p.2 :=
    wallDensity_eq (show 0 ≤ liftCircle L h p.2 from hPos _) p.1
  change (wallParameters.withDensity
    (fun p => ENNReal.ofReal (wallDensity (liftCircle L h) p.1 p.2))).restrict J = _
  rw [restrict_withDensity hJ, hMeasure]
  simp only [hDensity]

private theorem ae_mem_wallParameterAxial (L : ℝ) :
    ∀ᵐ p ∂wallParameterMeasure L, p.2 ∈ Icc 0 L := by
  have hz : ∀ᵐ z ∂(volume : Measure ℝ).restrict (Ico 0 L), z ∈ Icc 0 L :=
    (ae_restrict_mem measurableSet_Ico).mono fun _ hz => Ico_subset_Icc_self hz
  exact (Measure.quasiMeasurePreserving_snd
    (μ := (volume : Measure ℝ).restrict (Ioc 0 (2 * Real.pi)))
    (ν := (volume : Measure ℝ).restrict (Ico 0 L))).ae hz

variable [Fact (0 < L)]

/-- A positive lower height and bounded slope on a period give a bounded
inclusion from the radial base measure to the physical surface measure. -/
theorem exists_periodicWallMeasure_le_radialBase
    (hh : ContDiff ℝ 1 (liftCircle L h)) (hPos : ∀ z, 0 < h z) :
    ∃ C : ℝ, 0 ≤ C ∧ periodicWallMeasure h ≤ ENNReal.ofReal C • radialBaseMeasure h := by
  let H := liftCircle L h
  have hHpos (z : ℝ) : 0 < H z := hPos _
  have hJne : (Icc (0 : ℝ) L).Nonempty := ⟨0, le_rfl, (show 0 < L from Fact.out).le⟩
  have hN : Continuous (normalFactor H) :=
    (continuous_const.add ((hh.continuous_deriv (by simp)).pow 2)).sqrt
  obtain ⟨r, _, hr⟩ := isCompact_Icc.exists_isMinOn hJne hh.continuous.continuousOn
  obtain ⟨s, _, hs⟩ := isCompact_Icc.exists_isMaxOn hJne hN.continuousOn
  let C := normalFactor H s / H r
  have hC : 0 ≤ C := (div_pos (normalFactor_pos H s) (hHpos r)).le
  refine ⟨C, hC, ?_⟩
  rw [periodicWallMeasure_eq_wallParameterDensity (fun z => (hPos z).le),
    radialBaseMeasure, ← withDensity_smul' _ _ ENNReal.ofReal_ne_top]
  refine withDensity_mono ?_
  filter_upwards [ae_mem_wallParameterAxial L] with p hp
  change ENNReal.ofReal (H p.2 * normalFactor H p.2) ≤
    ENNReal.ofReal C * ENNReal.ofReal (H p.2 ^ 2)
  rw [← ENNReal.ofReal_mul hC]
  apply ENNReal.ofReal_le_ofReal
  have hSlope : normalFactor H p.2 ≤ C * H p.2 := calc
    _ ≤ normalFactor H s := hs hp
    _ = C * H r := (div_mul_cancel₀ _ (hHpos r).ne').symm
    _ ≤ _ := mul_le_mul_of_nonneg_left (hr hp) hC
  calc
    _ ≤ H p.2 * (C * H p.2) := mul_le_mul_of_nonneg_left hSlope (hHpos p.2).le
    _ = _ := by ring

/-- The radial base has finite measure because the squared height is bounded
on the compact axial period. -/
theorem isFiniteMeasure_radialBase (hh : Continuous (liftCircle L h)) :
    IsFiniteMeasure (radialBaseMeasure h) := by
  let : IsFiniteMeasure (wallParameterMeasure L) := by
    unfold wallParameterMeasure
    infer_instance
  have hJne : (Icc (0 : ℝ) L).Nonempty := ⟨0, le_rfl, (show 0 < L from Fact.out).le⟩
  obtain ⟨r, _, hr⟩ := isCompact_Icc.exists_isMaxOn hJne (hh.pow 2).continuousOn
  let C : ℝ≥0∞ := ENNReal.ofReal (liftCircle L h r ^ 2)
  unfold radialBaseMeasure
  apply isFiniteMeasure_withDensity
  have hBound : (∫⁻ p, ENNReal.ofReal (liftCircle L h p.2 ^ 2) ∂wallParameterMeasure L) ≤
      ∫⁻ _ , C ∂wallParameterMeasure L := by
    refine lintegral_mono_ae ?_
    filter_upwards [ae_mem_wallParameterAxial L] with p hp
    exact ENNReal.ofReal_le_ofReal (hr hp)
  have hFinite : (∫⁻ _, C ∂wallParameterMeasure L) < ∞ := by
    rw [lintegral_const]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)
  exact (hBound.trans_lt hFinite).ne

end

end DropFormation.Manuscript.S07.Lemma02PeriodicWallMeasure
