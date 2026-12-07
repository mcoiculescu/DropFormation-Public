import DropFormation.Manuscript.AppC.Lemma03EndSupportedTraction
import DropFormation.Manuscript.AppC.Lemma03WeakUniqueness

/-!
# Uniqueness of the physical energy solution

Two solutions with equal divergence and the same load satisfy the
homogeneous traction law on every finite tube. Their difference has zero
sectional resultant, so the expanding-slab argument identifies the strain
and pressure and leaves a single constant axial translation.
-/

namespace DropFormation.Manuscript.AppC.Lemma03PhysicalUniqueness

open Filter MeasureTheory Set
open AppA.Lemma02ZeroTrace (ScalarLp divergenceLp divergenceLp_ae)
open AppA.Lemma03LocalMollify (WeakDerivative)
open AppA.Lemma03PhysicalH1 (weakDerivative_congr)
open AppB.Lemma01MeanSubtraction (axialUnit)
open AppB.ScreenedPressureSlab (unitSlab)
open Lemma02RampCancellation (rampSlab)
open Lemma02EnergyGeometry (radiusSlab)
open Lemma02Stress (strainDensity)
open Lemma03EndSupportedTraction Lemma03Exhaustion Lemma03GlobalKorn Lemma03InvariantPressure
open Lemma03StrainRange Lemma03WeakUniqueness
open Prop01GraphChange (graphTube isOpen_graphTube)
open scoped ENNReal InnerProductSpace

noncomputable section

set_option maxHeartbeats 1200000 in
theorem physical_energy_solution_unique_modulo_axial_translation {h : ℝ → ℝ} (hh : ContDiff ℝ 1 h)
    (hRadius : ∀ z, (9 / 10 : ℝ) ≤ h z ∧ h z ≤ 11 / 10) (hSlope : ∀ z, |deriv h z| ≤ 1 / 40)
    {hFinite : volume (unitSlab h 1) < ∞} {B : ℝ} (hB : 0 ≤ B)
    (hK : SlabKornEstimates hh.continuous hFinite B) (u u' : TubeRep h hh.continuous hFinite)
    (p p' : invariantScalars hh.continuous)
    (hDiv : divergenceLp (graphTube h) u.gradient = divergenceLp (graphTube h) u'.gradient)
    (hWeak : ∀ v : TubeRep h hh.continuous hFinite,
      2 * ⟪strainCoordinates (graphTube h) u.gradient, strainCoordinates (graphTube h) v.gradient⟫_ℝ -
        ⟪(p : ScalarLp (graphTube h)), divergenceLp (graphTube h) v.gradient⟫_ℝ =
      2 * ⟪strainCoordinates (graphTube h) u'.gradient, strainCoordinates (graphTube h) v.gradient⟫_ℝ -
        ⟪(p' : ScalarLp (graphTube h)), divergenceLp (graphTube h) v.gradient⟫_ℝ) :
    (∀ᵐ x ∂volume.restrict (graphTube h), strain (u.gradient x) = strain (u'.gradient x)) ∧
    (∀ᵐ x ∂volume.restrict (graphTube h), (p : ScalarLp (graphTube h)) x = (p' : ScalarLp (graphTube h)) x) ∧
    ∃ m : ℝ, ∀ᵐ x ∂volume.restrict (graphTube h), u.velocity x - u'.velocity x = m • axialUnit := by
  let Ω := graphTube h
  have hTube : rampSlab h univ = Ω := by
    ext x
    exact ⟨fun hx => hx.2, fun hx => ⟨mem_univ _, hx⟩⟩
  let w := u.add (u'.smul (-1))
  have hVelocity : w.velocity = u.velocity - u'.velocity := by
    simp only [w, EnergyRep.add, EnergyRep.smul, neg_one_smul, sub_eq_add_neg]
  have hGradient : w.gradient = u.gradient - u'.gradient := by
    simp only [w, EnergyRep.add, EnergyRep.smul, neg_one_smul, sub_eq_add_neg]
  have hGradientAE : w.gradient =ᵐ[volume.restrict Ω] fun x => u.gradient x - u'.gradient x := by
    rw [hGradient]
    exact Lp.coeFn_sub _ _
  have hOmega : MeasurableSet Ω := (isOpen_graphTube hh.continuous).measurableSet
  have hW : WeakDerivative volume (rampSlab h univ) (u.velocity - u'.velocity)
      ((fun x => u.gradient x) - (fun x => u'.gradient x)) := by
    rw [hTube, ← hVelocity]
    exact weakDerivative_congr (weakDerivative_of_centeredCuts hOmega w.weak) EventuallyEq.rfl hGradientAE
  have hMem (R : ℝ) (_ : 0 < R) : MemLp (u.velocity - u'.velocity) 2
      (volume.restrict (rampSlab h (Icc (-R) R))) := hVelocity ▸ memLp_window w R
  have hDivAE : ∀ᵐ x ∂volume.restrict (rampSlab h univ), divergenceOf (u.gradient x) = divergenceOf (u'.gradient x) := by
    rw [hTube]
    filter_upwards [divergenceLp_ae Ω u.gradient, divergenceLp_ae Ω u'.gradient] with x hx hx'
    rw [hDiv] at hx
    exact hx.symm.trans hx'
  have hLocal (c : ℝ) : ∃ m : ℝ,
      IntegrableOn (fun x => ‖(u.velocity - u'.velocity) x - m • axialUnit‖ ^ 2) (radiusSlab h c) ∧
      (∫ x in radiusSlab h c, ‖(u.velocity - u'.velocity) x - m • axialUnit‖ ^ 2) ≤
        B * (∫ x in radiusSlab h c, strainDensity (u.gradient x - u'.gradient x)) := by
    obtain ⟨m, hI, hNorm⟩ := hK.velocity w c
    rw [hVelocity] at hI hNorm
    have hMeasure : volume.restrict (radiusSlab h c) ≤ volume.restrict Ω :=
      Measure.restrict_mono_set volume fun _ hx => hx.2
    have hEq : (∫ x in radiusSlab h c, strainDensity (w.gradient x)) =
        ∫ x in radiusSlab h c, strainDensity (u.gradient x - u'.gradient x) :=
      integral_congr_ae ((hGradientAE.filter_mono (ae_mono hMeasure)).mono fun _ hx => congrArg strainDensity hx)
    exact ⟨m, hI, hNorm.trans_eq (congrArg (B * ·) hEq)⟩
  have hMemP : MemLp (p : ScalarLp Ω) 2 (volume.restrict (rampSlab h univ)) := by
    rw [hTube]
    exact Lp.memLp _
  have hMemP' : MemLp (p' : ScalarLp Ω) 2 (volume.restrict (rampSlab h univ)) := by
    rw [hTube]
    exact Lp.memLp _
  have hMemA : MemLp u.gradient 2 (volume.restrict (rampSlab h univ)) := by
    rw [hTube]
    exact Lp.memLp _
  have hMemA' : MemLp u'.gradient 2 (volume.restrict (rampSlab h univ)) := by
    rw [hTube]
    exact Lp.memLp _
  have hEnd (R : ℝ) (_ : 0 < R) := endSupportedWeakTraction_of_equal_energy_pairings hh
    (fun z => (hRadius z).1) (fun z => (hRadius z).2) u u' p p' hWeak (-R) R
  obtain ⟨hStrain, hPressure, m, hTranslation⟩ :=
    strain_pressure_ae_eq_of_homogeneous_difference hh hRadius hSlope hW hMem
      hMemP hMemP' hMemA hMemA' hDivAE hEnd hB hLocal
  rw [hTube] at hStrain hPressure hTranslation
  exact ⟨hStrain, hPressure, m, hTranslation⟩

end

end DropFormation.Manuscript.AppC.Lemma03PhysicalUniqueness
