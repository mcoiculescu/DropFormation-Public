import DropFormation.Manuscript.S05.Prop01SlabBounds
import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Screened-energy decay rate `μC` for Proposition 5.1

Defines the explicit universal screened-energy rate constant `μC` matching
`reference/manuscript/proof-elliptic.tex`, lines 153--157 (`\eqref{el:sv-energy}`)
and `AppB.ScreenedStrain.strainEnergy_le_of_radius_tiling`:
`μC = min (1 / 400) (1 + localWeakConstant * (12 * Real.exp (1 / 100)))⁻¹`,
constructed from the uniform unit-slab Korn, lateral trace, and inhomogeneous
pressure constants in `DropFormation.Manuscript.S05.Prop01SlabBounds`.
-/

namespace DropFormation.Manuscript.S05.Prop01Rate

open MeasureTheory Set
open AppA.Lemma02SlabSymmetry AppA.Lemma03LocalMollify
open AppB.Lemma01OrthogonalAction AppB.Lemma01LateralMeasure
open AppB.Lemma01Statement AppB.Lemma01WeakSymmetry AppB.ScreenedPressureSlab
open AppC.Lemma02Stress

noncomputable section

/-- Uniform unit-slab axial-mean Korn constant from `Prop01SlabBounds.exists_uniform_unitSlab_korn`. -/
def unitSlabKornConstant : ℝ :=
  Classical.choose Prop01SlabBounds.exists_uniform_unitSlab_korn

theorem unitSlabKornConstant_pos : 0 < unitSlabKornConstant :=
  (Classical.choose_spec Prop01SlabBounds.exists_uniform_unitSlab_korn).1

theorem unitSlabKornConstant_spec {h : ℝ → ℝ} (hh : ContDiff ℝ 2 h) (hPos : ∀ z, 0 < h z)
    (hBounds : ∀ z ∈ Ioo (-1 : ℝ) 1, (9 / 10 : ℝ) ≤ h z ∧ h z ≤ 11 / 10)
    (hSlope : ∀ z ∈ Ioo (-1 : ℝ) 1, |deriv h z| ≤ 1 / 20)
    (hCurv : ∀ z ∈ Ioo (-1 : ℝ) 1, |deriv (deriv h) z| ≤ 1 / 20)
    {w : Cartesian → Cartesian} {A : Cartesian → Cartesian →L[ℝ] Cartesian}
    (hWeak : WeakDerivative volume (unitSlab h 1) w A)
    (hw : MemLp w 2 (volume.restrict (unitSlab h 1)))
    (hA : MemLp A 2 (volume.restrict (unitSlab h 1)))
    (hwSym : SlabSymmetric h 1 w)
    (hMean : (∫ x in unitSlab h 1, w x 2) = 0) :
    Real.sqrt (∫ x in unitSlab h 1, ‖w x‖ ^ 2) +
      Real.sqrt (∫ x in unitSlab h 1, gradientDensity (A x)) ≤
        unitSlabKornConstant * Real.sqrt (∫ x in unitSlab h 1, strainDensity (A x)) :=
  (Classical.choose_spec Prop01SlabBounds.exists_uniform_unitSlab_korn).2
    hh hPos hBounds hSlope hCurv hWeak hw hA hwSym hMean

/-- Uniform unit-slab inhomogeneous pressure constant from
`Prop01SlabBounds.exists_uniform_unitSlab_pressure`. -/
def unitSlabPressureConstant : ℝ :=
  Classical.choose Prop01SlabBounds.exists_uniform_unitSlab_pressure

theorem unitSlabPressureConstant_pos : 0 < unitSlabPressureConstant :=
  (Classical.choose_spec Prop01SlabBounds.exists_uniform_unitSlab_pressure).1

theorem unitSlabPressureConstant_spec {h : ℝ → ℝ} (hh : ContDiff ℝ 2 h) (hPos : ∀ z, 0 < h z)
    (hBounds : ∀ z ∈ Ioo (-1 : ℝ) 1, (9 / 10 : ℝ) ≤ h z ∧ h z ≤ 11 / 10)
    (hSlope : ∀ z ∈ Ioo (-1 : ℝ) 1, |deriv h z| ≤ 1 / 20)
    (hCurv : ∀ z ∈ Ioo (-1 : ℝ) 1, |deriv (deriv h) z| ≤ 1 / 20)
    {p : Cartesian → ℝ} {A Φ : Cartesian → Cartesian →L[ℝ] Cartesian}
    {F : Cartesian → Cartesian} {g : Real.Angle → ℝ → Cartesian}
    (hp : MemLp p 2 (volume.restrict (unitSlab h 1)))
    (hA : MemLp A 2 (volume.restrict (unitSlab h 1)))
    (hΦ : MemLp Φ 2 (volume.restrict (unitSlab h 1)))
    (hF : MemLp F 2 (volume.restrict (unitSlab h 1)))
    (hg : MemLp (fun q : ℝ × Real.Angle => g q.2 q.1) 2 (lateralMeasure h 1))
    (hWeak : ∀ v : Cartesian → Cartesian, ContDiff ℝ 1 v → EndSupportedTest v →
      SlabWeakIdentity h 1 (fun x => stress 1 (p x) (A x)) Φ F g v) :
    Real.sqrt (∫ x in unitSlab h 1, p x ^ 2) ≤ unitSlabPressureConstant *
      (Real.sqrt (∫ x in unitSlab h 1, strainDensity (A x)) +
        Real.sqrt (∫ x in unitSlab h 1, gradientDensity (Φ x)) +
        Real.sqrt (∫ x in unitSlab h 1, ‖F x‖ ^ 2) +
        Real.sqrt (∫ q : ℝ × Real.Angle, ‖g q.2 q.1‖ ^ 2 ∂lateralMeasure h 1)) :=
  (Classical.choose_spec Prop01SlabBounds.exists_uniform_unitSlab_pressure).2
    hh hPos hBounds hSlope hCurv hp hA hΦ hF hg hWeak

/-- Uniform `H¹`-to-lateral trace constant on `unitSlab h 1` (`√4 = 2`). -/
def unitSlabTraceConstant : ℝ := 2

theorem unitSlabTraceConstant_pos : 0 < unitSlabTraceConstant := by
  unfold unitSlabTraceConstant
  norm_num

/-- Local tile energy constant `C₀` from `\eqref{el:local-energy}` used in the
screened-energy absorption condition `(1 + C₀ * 12 * Real.exp (1 / 100))⁻¹`. -/
def localWeakConstant : ℝ :=
  256 * (unitSlabKornConstant + 1) ^ 2 * (unitSlabPressureConstant + 1) ^ 2

theorem localWeakConstant_pos : 0 < localWeakConstant := by
  have hK := unitSlabKornConstant_pos
  have hP := unitSlabPressureConstant_pos
  unfold localWeakConstant
  positivity

/-- Shared screened-energy rate constant `μ_C` for `\eqref{el:sv-energy}`
(`reference/manuscript/proof-elliptic.tex`, line 156;
`reference/manuscript/stokes-estimates.tex`, line 31). -/
def μC : ℝ :=
  min (1 / 400 : ℝ) (1 + localWeakConstant * (12 * Real.exp (1 / 100)))⁻¹

theorem μC_pos : 0 < μC := by
  have hC := localWeakConstant_pos
  unfold μC
  exact lt_min (by norm_num) (inv_pos.mpr (by positivity))

theorem μC_le_inv400 : μC ≤ (1 / 400 : ℝ) :=
  min_le_left _ _

theorem μC_le_absorption :
    μC ≤ (1 + localWeakConstant * (12 * Real.exp (1 / 100)))⁻¹ :=
  min_le_right _ _

theorem le_absorption_of_le_μC {C₀ μ : ℝ} (hC₀₀ : 0 ≤ C₀) (hC₀ : C₀ ≤ localWeakConstant)
    (hμ : μ ≤ μC) :
    μ ≤ min (1 / 400 : ℝ) (1 + C₀ * (12 * Real.exp (1 / 100)))⁻¹ := by
  refine le_min (hμ.trans μC_le_inv400) (hμ.trans (μC_le_absorption.trans ?_))
  have hC₀Den : 0 < 1 + C₀ * (12 * Real.exp (1 / 100)) := by positivity
  have hScale : 1 + C₀ * (12 * Real.exp (1 / 100)) ≤
      1 + localWeakConstant * (12 * Real.exp (1 / 100)) := by
    nlinarith [Real.exp_pos (1 / 100)]
  exact (inv_le_inv₀ (by have := localWeakConstant_pos; positivity) hC₀Den).mpr hScale

end

end DropFormation.Manuscript.S05.Prop01Rate