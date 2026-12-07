import DropFormation.Manuscript.AppC.Lemma03EnergyGauge
import DropFormation.Manuscript.AppC.Lemma03LoadCompatibility
import DropFormation.Manuscript.AppC.Lemma03PhysicalWeakSolution

/-!
# Removing the axial gauge from the weak test identity

The bulk and wall pairings acquire the same constant axial test velocity
under normalization. Compatibility of the loads cancels the two axial
resultants. The gradient and divergence terms use the original weak jet.
-/

namespace DropFormation.Manuscript.AppC.Lemma03PhysicalWeakTests

open Filter MeasureTheory Set
open AppA.Lemma02ZeroTrace (GradientLp ScalarLp divergenceLp divergenceLp_ae strainLp strainLp_ae)
open AppA.Lemma03LocalMollify (WeakDerivative)
open AppB.Lemma01MeanSubtraction
open AppB.Lemma01OrthogonalAction (rotation reflection)
open AppB.ScreenedPressureSlab (unitSlab)
open Lemma02Stress Lemma03EnergyGauge Lemma03Exhaustion Lemma03GlobalKorn Lemma03LoadCompatibility
open Lemma03PhysicalEnergyExistence (WallLp)
open Lemma03PhysicalStrainSpace Lemma03PhysicalWallLoad
open Lemma03SlabFullLift (SlabJet)
open Lemma03StrainHilbert Lemma03StrainRange
open Lemma03WallPolar (radialBaseMeasure)
open Prop01GraphChange (graphTube)
open scoped ENNReal InnerProductSpace

noncomputable section

private theorem axialShift_toLp_ae {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] (f : Lp Cartesian 2 μ) (m : ℝ) :
    f + m • axialTranslationLp μ =ᵐ[μ] fun x => f x + m • axialUnit := by
  have hC : axialTranslationLp μ =ᵐ[μ] fun _ : X => axialUnit :=
    (memLp_const axialUnit).coeFn_toLp
  filter_upwards [Lp.coeFn_add f (m • axialTranslationLp μ),
    Lp.coeFn_smul m (axialTranslationLp μ), hC] with x hAdd hSmul hc
  rw [hAdd, Pi.add_apply, hSmul, Pi.smul_apply, hc]

/-- A common axial translation leaves the actual body, wall, and flux load unchanged. -/
theorem physical_load_pairing_eq_of_axialTranslation {h : ℝ → ℝ} (hh : ContDiff ℝ 1 h)
    (hLo : ∀ z, (9 / 10 : ℝ) ≤ h z) (hUp : ∀ z, h z ≤ 11 / 10)
    (hSlope : ∀ z, |deriv h z| ≤ 1 / 40) {M : ℝ} (hM : 0 ≤ M)
    (F : VelocityLp (window h M)) (G : WallLp h M)
    (Ψ D : Lp Columns 2 (volume.restrict (graphTube h)))
    (hCompatible : (∫ x in window h M, F x 2) +
      (∫ p, G p 2 ∂wallCutMeasure h (Icc (-M) M)) = 0)
    (j i : SlabJet (window h M)) (m : ℝ)
    (hU : i.1 =ᵐ[volume.restrict (window h M)] fun x => j.1 x + m • axialUnit)
    (hD : i.2 =ᵐ[volume.restrict (window h M)] j.2) :
    ⟪F, i.1⟫_ℝ +
        (∫ p, ⟪G p, radialTraceValue i p⟫_ℝ ∂wallCutMeasure h (Icc (-M) M)) - ⟪Ψ, D⟫_ℝ =
      ⟪F, j.1⟫_ℝ +
        (∫ p, ⟪G p, radialTraceValue j p⟫_ℝ ∂wallCutMeasure h (Icc (-M) M)) - ⟪Ψ, D⟫_ℝ := by
  let μ := volume.restrict (window h M)
  let ν := wallCutMeasure h (Icc (-M) M)
  have : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr (window_volume_bound hLo hUp hM).1.ne
  have : IsFiniteMeasure ν := isFiniteMeasure_wallCutMeasure hLo hUp hSlope M
  have : IsFiniteMeasure (radialBaseMeasure h (Icc (-M) M)) := isFiniteMeasure_radialBase hLo hUp M
  obtain ⟨T, _, hT⟩ := exists_physicalWallTrace hh hLo hUp hSlope M
  let G' : Lp Cartesian 2 ν := G
  let T' : SlabJet (window h M) →L[ℝ] Lp Cartesian 2 ν := T
  have hBodyShift : i.1 = j.1 + m • axialTranslationLp μ :=
    Lp.ext (hU.trans (axialShift_toLp_ae j.1 m).symm)
  have hTraceShift := radialTraceValue_add_const hh measurableSet_Icc hLo hUp hSlope j i
    (m • axialUnit) hU hD
  have hWallShift : T' i = T' j + m • axialTranslationLp ν := by
    apply Lp.ext
    filter_upwards [hT i, hTraceShift, hT j, axialShift_toLp_ae (T' j) m] with p h1 h2 h3 h4
    have h4' : (T' j + m • axialTranslationLp ν) p = (T j) p + m • axialUnit := h4
    exact ((h1.trans h2).trans (congrArg (· + m • axialUnit) h3.symm)).trans h4'.symm
  have hWallPair (k : SlabJet (window h M)) :
      ⟪G', T' k⟫_ℝ = ∫ p, ⟪G' p, radialTraceValue k p⟫_ℝ ∂ν := by
    rw [MeasureTheory.L2.inner_def]
    exact integral_congr_ae ((hT k).mono fun p hp => congrArg (fun y => ⟪G' p, y⟫_ℝ) hp)
  have hCompatible' : (∫ x in window h M, F x 2) + (∫ p, G' p 2 ∂ν) = 0 := hCompatible
  change ⟪F, i.1⟫_ℝ + (∫ p, ⟪G' p, radialTraceValue i p⟫_ℝ ∂ν) - ⟪Ψ, D⟫_ℝ =
    ⟪F, j.1⟫_ℝ + (∫ p, ⟪G' p, radialTraceValue j p⟫_ℝ ∂ν) - ⟪Ψ, D⟫_ℝ
  rw [← hWallPair i, ← hWallPair j, hBodyShift, hWallShift]
  exact bulk_wall_flux_pairing_add_axialTranslation F j.1 G' (T' j) Ψ D m hCompatible'

private theorem window_measure_le (h : ℝ → ℝ) (M : ℝ) :
    volume.restrict (window h M) ≤ volume.restrict (graphTube h) :=
  Measure.restrict_mono_set volume fun _ hx => hx.2

/-- Restrict an unnormalized whole-tube weak jet to the axial support of the load. -/
def wallJetOfWeakTest {h : ℝ → ℝ} {v : Cartesian → Cartesian}
    (hv : MemLp v 2 (volume.restrict (graphTube h))) (D : GradientLp (graphTube h))
    (M : ℝ) : SlabJet (window h M) :=
  ((hv.mono_measure (window_measure_le h M)).toLp v,
    ((Lp.memLp D).mono_measure (window_measure_le h M)).toLp D)

/-- The weak momentum identity holds on equivariant tests without fixing their central mean. -/
theorem physical_weak_identity_on_equivariant_tests {h : ℝ → ℝ} (hh : ContDiff ℝ 1 h)
    (hLo : ∀ z, (9 / 10 : ℝ) ≤ h z) (hUp : ∀ z, h z ≤ 11 / 10)
    (hSlope : ∀ z, |deriv h z| ≤ 1 / 40) {M : ℝ} (hM : 0 ≤ M)
    {hFinite : volume (unitSlab h 1) < ∞} (u : TubeRep h hh.continuous hFinite)
    (p : ScalarLp (graphTube h)) (F : VelocityLp (window h M)) (G : WallLp h M)
    (Ψ : Lp Columns 2 (volume.restrict (graphTube h)))
    (hCompatible : (∫ x in window h M, F x 2) +
      (∫ q, G q 2 ∂wallCutMeasure h (Icc (-M) M)) = 0)
    (hEquation : ∀ w : TubeRep h hh.continuous hFinite,
      2 * ⟪strainCoordinates (graphTube h) u.gradient, strainCoordinates (graphTube h) w.gradient⟫_ℝ -
        ⟪p, divergenceLp (graphTube h) w.gradient⟫_ℝ =
        ⟪F, (memLp_window w M).toLp w.velocity⟫_ℝ +
          (∫ q, ⟪G q, radialTraceValue (wallJetOfRep w M) q⟫_ℝ ∂wallCutMeasure h (Icc (-M) M)) -
          ⟪Ψ, columns.compLpL 2 (volume.restrict (graphTube h)) w.gradient⟫_ℝ)
    {v : Cartesian → Cartesian} {D : GradientLp (graphTube h)}
    (hv : MemLp v 2 (volume.restrict (graphTube h))) (hWeak : WeakDerivative volume (graphTube h) v D)
    (hRot : ∀ θ : Real.Angle, ∀ᵐ x ∂volume.restrict (graphTube h), v (rotation θ x) = rotation θ (v x))
    (hRef : ∀ᵐ x ∂volume.restrict (graphTube h), v (reflection x) = reflection (v x)) :
    2 * ⟪strainCoordinates (graphTube h) u.gradient, strainCoordinates (graphTube h) D⟫_ℝ -
      ⟪p, divergenceLp (graphTube h) D⟫_ℝ =
      ⟪F, (wallJetOfWeakTest hv D M).1⟫_ℝ +
        (∫ q, ⟪G q, radialTraceValue (wallJetOfWeakTest hv D M) q⟫_ℝ ∂wallCutMeasure h (Icc (-M) M)) -
        ⟪Ψ, columns.compLpL 2 (volume.restrict (graphTube h)) D⟫_ℝ := by
  have hPos : 0 < volume (unitSlab h 1) := (unitSlab_volume_pos_lt_top (h := h) (a := 1)
    (by norm_num) (by norm_num) (fun z _ => hLo z) (fun z _ => hUp z)).1
  have hCuts (n : ℕ) : volume (centeredCut (graphTube h) n) < ∞ := by
    rw [centeredCut_graphTube]
    exact unitSlab_measure_lt_top_of_bounded_height (by positivity) (by norm_num) hUp
  obtain ⟨w, hwD, hw⟩ := exists_energyRep_of_equivariant_weakDerivative hh.continuous hFinite hPos hCuts
    hv hWeak hRot hRef
  let m := -(slabAxialMean h 1 v)
  let j := wallJetOfWeakTest hv D M
  let i := wallJetOfRep w M
  let μ := volume.restrict (window h M)
  have hjU : j.1 =ᵐ[μ] v := (hv.mono_measure (window_measure_le h M)).coeFn_toLp
  have hiU : i.1 =ᵐ[μ] w.velocity := (memLp_window w M).coeFn_toLp
  have hShift : i.1 =ᵐ[μ] fun x => j.1 x + m • axialUnit := by
    filter_upwards [hiU, hjU] with x hx hJx
    rw [hx, hJx, hw]
    change subtractSlabAxialMean h 1 v x = v x + (-(slabAxialMean h 1 v)) • axialUnit
    rw [subtractSlabAxialMean, neg_smul, sub_eq_add_neg]
  have hjD : j.2 =ᵐ[μ] D := ((Lp.memLp D).mono_measure (window_measure_le h M)).coeFn_toLp
  have hiD : i.2 =ᵐ[μ] w.gradient :=
    ((Lp.memLp w.gradient).mono_measure (window_measure_le h M)).coeFn_toLp
  have hD : i.2 =ᵐ[μ] j.2 := by
    rw [hwD] at hiD
    exact hiD.trans hjD.symm
  have he := hEquation w
  rw [hwD] at he
  exact he.trans (physical_load_pairing_eq_of_axialTranslation hh hLo hUp hSlope hM F G Ψ
    (columns.compLpL 2 (volume.restrict (graphTube h)) D) hCompatible j i m hShift hD)

private theorem frobeniusPairing_strain_right (A D : Cartesian →L[ℝ] Cartesian) :
    frobeniusPairing (strain A) (strain D) = frobeniusPairing (strain A) D := by
  have hEntry (M : Cartesian →L[ℝ] Cartesian) (i j : Fin 3) :
      strain M (EuclideanSpace.single j 1) i =
        (M (EuclideanSpace.single j 1) i + M (EuclideanSpace.single i 1) j) / 2 :=
    AppA.Lemma02Korn.strain_entry M i j
  simp only [← inner_columns, PiLp.inner_apply, Real.inner_apply, Fintype.sum_prod_type, columns_apply,
    Fin.sum_univ_three]
  simp_rw [hEntry A, hEntry D]
  ring

private theorem strainCoordinates_ae (Ω : Set Cartesian) (A : GradientLp Ω) :
    strainCoordinates Ω A =ᵐ[volume.restrict Ω] fun x => columns (strain (A x)) :=
  (columns.coeFn_compLpL (strainLp Ω A)).trans
    ((strainLp_ae Ω A).mono fun _ hx => congrArg columns hx)

/-- The variational pairing is the physical stress contracted with the weak test gradient. -/
theorem integral_stress_pairing_eq_energy (Ω : Set Cartesian) (p : ScalarLp Ω) (A D : GradientLp Ω) :
    (∫ x in Ω, frobeniusPairing (stress 1 (p x) (A x)) (D x)) =
      2 * ⟪strainCoordinates Ω A, strainCoordinates Ω D⟫_ℝ - ⟪p, divergenceLp Ω D⟫_ℝ := by
  have hS := MeasureTheory.L2.integrable_inner (𝕜 := ℝ) (strainCoordinates Ω A) (strainCoordinates Ω D)
  have hP := MeasureTheory.L2.integrable_inner (𝕜 := ℝ) p (divergenceLp Ω D)
  simp only [MeasureTheory.L2.inner_def]
  rw [← integral_const_mul, ← integral_sub (hS.const_mul 2) hP]
  apply integral_congr_ae
  filter_upwards [strainCoordinates_ae Ω A, strainCoordinates_ae Ω D, divergenceLp_ae Ω D] with
    x hA hD hDiv
  rw [stress_pairing, hA, hD, hDiv, inner_columns, frobeniusPairing_strain_right, Real.inner_apply]

end

end DropFormation.Manuscript.AppC.Lemma03PhysicalWeakTests
