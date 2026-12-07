import DropFormation.Manuscript.AppC.Lemma02PhysicalKornGradient
import DropFormation.Manuscript.AppC.Lemma03CapillaryEnergy
import DropFormation.Manuscript.AppC.Lemma03CapillaryForceFromWeak
import DropFormation.Manuscript.AppC.Lemma03KornSymmetry
import DropFormation.Manuscript.AppC.Lemma03PhysicalUniqueness
import DropFormation.Manuscript.AppC.Lemma03PhysicalWeakTests
import DropFormation.Manuscript.AppC.Lemma03RestoredForce
import DropFormation.Manuscript.AppC.Lemma03SectionalL2
import DropFormation.Manuscript.AppC.Lemma03Statement
import DropFormation.Manuscript.AppC.Lemma03StressAverage
import DropFormation.Manuscript.AppC.Lemma03WeakUniqueness
import DropFormation.Manuscript.AppC.Lemma03WindowBridge

/-!
# Existence and uniqueness of the capillary window solution (Lemma C.3)

We assemble `Lemma03Statement.statement` from:
* the variational energy solution `Lemma03CapillaryEnergy.exists_capillary_perturbation_energy`,
* the section-mean shift normalization `Lemma03WindowBridge.exists_continuous_sectionMean`,
* the equivariant weak test identity `Lemma03PhysicalWeakTests.physical_weak_identity_on_equivariant_tests`,
* the restored total axial force `Lemma03CapillaryForceFromWeak` + `Lemma03RestoredForce`,
* the homogeneous weak traction uniqueness `Lemma03WeakUniqueness` + `Lemma03WindowBridge.endSupportedWeakTraction_of_isTubeTest_zero`,
* and the `δ`-perturbation energy bound modulo axial translations `Lemma03PhysicalUniqueness`.
-/

namespace DropFormation.Manuscript.AppC.Lemma03

open ContinuousLinearMap Filter MeasureTheory Set
open AppA.Lemma02ZeroTrace (GradientLp ScalarLp divergenceLp divergenceLp_ae)
open AppA.Lemma03LocalMollify (WeakDirectionalDerivative WeakDerivative)
open AppA.Lemma03PhysicalH1 (weakDerivative_add weakDerivative_congr weakDerivative_const_smul)
open AppA.Lemma03WeakClosure (weakDerivative_fderiv)
open AppB.Lemma01AverageDerivative (contDiff_one_orthogonalAverage)
open AppB.Lemma01MeanSubtraction (axialUnit)
open AppB.Lemma01OrthogonalAction (reflection rotation rotation_real)
open AppB.Lemma01StressAction (memLp_stress)
open AppB.Lemma01VectorAverage (orthogonalAverage orthogonalAverage_reflection orthogonalAverage_rotation)
open AppB.ScreenedPressureSlab (unitSlab)
open Lemma02DecayFromSlabs (stressColumn)
open Lemma02EnergyGeometry (radiusSlab)
open Lemma02RadiusSlab (exists_uniform_physical_radiusSlab_Korn_bounds)
open Lemma02RampCancellation (measurableSet_rampSlab rampSlab)
open Lemma02Stress (frobeniusPairing gradientDensity strainDensity)
open Lemma03CapillaryEnergy (exists_capillary_perturbation_energy)
open Lemma03CapillaryForceFromWeak (sectionalStress_eq_neg_correction_of_physical_weak_solution)
open Lemma03DivergenceInvariance (energyVelocity_ae_equivariant)
open Lemma03EnergyGauge (unitSlab_measure_lt_top_of_bounded_height)
open Lemma03Exhaustion (centeredCut)
open Lemma03GlobalKorn (TubeRep memLp_window strain_energy_eq_sq_norm window)
open Lemma03InvariantPressure (invariantScalars)
open Lemma03KornAssembly (exists_physicalSlabKornEstimates)
open Lemma03KornSymmetry (ae_noSwirl_of_equivariant)
open Lemma03PhysicalCapillaryLoad
  (integral_physicalCapillaryLoad_toLp_axial_zero memLp_physicalCapillaryLoad physicalCapillaryLoad)
open Lemma03PhysicalStrainSpace (centeredCut_graphTube)
open Lemma03PhysicalUniqueness (physical_energy_solution_unique_modulo_axial_translation)
open Lemma03PhysicalWallLoad
  (isFiniteMeasure_radialBase physicalWallTrace_classical radialTraceValue wallCutMeasure wallJetOfRep)
open Lemma03PhysicalWeakTests
  (integral_stress_pairing_eq_energy physical_weak_identity_on_equivariant_tests wallJetOfWeakTest)
open Lemma03RestoredForce (totalAxialForce_ae_eq_of_weak_disturbance)
open Lemma03SectionalL2 (ae_integrableOn_sections)
open Lemma03StrainHilbert (columns norm_columns_strain_sq)
open Lemma03StrainRange (strainCoordinates)
open Lemma03StressAverage (integral_stress_tensorAverageCLM_eq)
open Lemma03TubeAverage (iUnion_centeredCut memLp_orthogonalAverage_tube tensorAverageCLM
  tensorAverageCLM_ae weakDerivative_orthogonalAverage_tube)
open Lemma03WallPolar (radialBaseMeasure volumeCut)
open Lemma03WeakUniqueness
  (memLp_gradient_of_finite_strain_and_local_Korn strain_pressure_ae_eq_of_homogeneous_difference)
open Lemma03WindowBridge
  (capillaryWallPairing_eq_integral_wallCut endSupportedWeakTraction_of_isTubeTest_zero
   exists_continuous_sectionMean stretchingGradient_eq_stretchGradient
   stretchingVelocity_eq_stretchGradient)
open Lemma06MatchedStress (totalAxialForce)
open Prop01GraphBoundary (axialProjection_apply axialVector normalFactor
  stretchGradient stretchStress stretchStress_eq_stress wallParam)
open Prop01GraphChange (graphTube isOpen_graphTube)
open S02.Prop01Balance (sectionPoint)
open WindowSetting
open scoped ContDiff ENNReal InnerProductSpace Topology

noncomputable section

private theorem stress_add (p q : ℝ) (A B : Cartesian →L[ℝ] Cartesian) :
    stress 1 (p + q) (A + B) = stress 1 p A + stress 1 q B := by
  ext v i
  simp only [stress, strain, map_add, add_apply, smul_apply, PiLp.add_apply, PiLp.smul_apply,
    smul_eq_mul]
  ring

private theorem stress_sub (p q : ℝ) (A B : Cartesian →L[ℝ] Cartesian) :
    stress 1 (p - q) (A - B) = stress 1 p A - stress 1 q B := by
  have h := stress_add (p - q) q (A - B) B
  rw [sub_add_cancel, sub_add_cancel] at h
  exact eq_sub_of_add_eq h.symm

private theorem frobeniusPairing_add_left (S₁ S₂ M : Cartesian →L[ℝ] Cartesian) :
    frobeniusPairing (S₁ + S₂) M = frobeniusPairing S₁ M + frobeniusPairing S₂ M := by
  simp only [frobeniusPairing, add_apply, inner_add_left, Finset.sum_add_distrib]

private theorem frobeniusPairing_sub_left (S₁ S₂ M : Cartesian →L[ℝ] Cartesian) :
    frobeniusPairing (S₁ - S₂) M = frobeniusPairing S₁ M - frobeniusPairing S₂ M := by
  simp only [frobeniusPairing, sub_apply, inner_sub_left, Finset.sum_sub_distrib]

private theorem weakDerivative_sub {Ω : Set Cartesian}
    {u v : Cartesian → Cartesian} {D E : Cartesian → Cartesian →L[ℝ] Cartesian}
    (hU : WeakDerivative volume Ω u D) (hV : WeakDerivative volume Ω v E)
    (hu : MemLp u 2 (volume.restrict Ω)) (hv : MemLp v 2 (volume.restrict Ω))
    (hD : MemLp D 2 (volume.restrict Ω)) (hE : MemLp E 2 (volume.restrict Ω)) :
    WeakDerivative volume Ω (u - v) (D - E) := by
  refine weakDerivative_congr
    (weakDerivative_add hU (weakDerivative_const_smul hV (-1 : ℝ))
      hu (hv.const_smul (-1 : ℝ)) hD (hE.const_smul (-1 : ℝ)))
    (Eventually.of_forall fun x => by simp [sub_eq_add_neg])
    (Eventually.of_forall fun x => by simp [sub_eq_add_neg])

private theorem weakDerivative_sub_local {Ω : Set Cartesian} (hΩ : MeasurableSet Ω)
    {u v : Cartesian → Cartesian} {D E : Cartesian → Cartesian →L[ℝ] Cartesian}
    (hU : WeakDerivative volume Ω u D) (hV : WeakDerivative volume Ω v E)
    (hLoc : ∀ R : ℝ, 0 ≤ R →
      MemLp u 2 (volume.restrict (Ω ∩ Metric.closedBall 0 R)) ∧
      MemLp v 2 (volume.restrict (Ω ∩ Metric.closedBall 0 R)) ∧
      MemLp D 2 (volume.restrict (Ω ∩ Metric.closedBall 0 R)) ∧
      MemLp E 2 (volume.restrict (Ω ∩ Metric.closedBall 0 R))) :
    WeakDerivative volume Ω (u - v) (D - E) := by
  intro e ψ hψ hc hs
  obtain ⟨R, hR⟩ := hc.isBounded.subset_closedBall 0
  have hR0 : 0 ≤ max R 0 := le_max_right _ _
  let S := Ω ∩ Metric.closedBall (0 : Cartesian) (max R 0)
  have hSMeas : MeasurableSet S := hΩ.inter measurableSet_closedBall
  have hSubS : tsupport ψ ⊆ S := fun x hx =>
    ⟨hs hx, Metric.mem_closedBall.mpr ((Metric.mem_closedBall.mp (hR hx)).trans (le_max_left _ _))⟩
  have hU_S := AppA.Lemma03EndExtension.weakDerivative_restrict (inter_subset_left : S ⊆ Ω) hU
  have hV_S := AppA.Lemma03EndExtension.weakDerivative_restrict (inter_subset_left : S ⊆ Ω) hV
  obtain ⟨hu, hv, hD, hE⟩ := hLoc (max R 0) hR0
  have hId := weakDerivative_sub hU_S hV_S hu hv hD hE e ψ hψ hc hSubS
  have hInd1 : Ω.indicator (fun x => fderiv ℝ ψ x e • (u - v) x) =
      S.indicator (fun x => fderiv ℝ ψ x e • (u - v) x) := by
    funext x
    by_cases hx : x ∈ S
    · rw [indicator_of_mem hx.1, indicator_of_mem hx]
    · have hxSup : x ∉ tsupport ψ := fun h => hx (hSubS h)
      have hxFd : fderiv ℝ ψ x = 0 := fderiv_of_notMem_tsupport ℝ hxSup
      simp [hx, hxFd]
  have hInd2 : Ω.indicator (fun x => ψ x • (D - E) x e) =
      S.indicator (fun x => ψ x • (D - E) x e) := by
    funext x
    by_cases hx : x ∈ S
    · rw [indicator_of_mem hx.1, indicator_of_mem hx]
    · have hxSup : x ∉ tsupport ψ := fun h => hx (hSubS h)
      have hx0 : ψ x = 0 := image_eq_zero_of_notMem_tsupport hxSup
      simp [hx, hx0]
  rw [← integral_indicator hΩ, hInd1, integral_indicator hSMeas,
    ← integral_indicator hΩ, hInd2, integral_indicator hSMeas]
  exact hId

private theorem weakDerivative_add_local {Ω : Set Cartesian} (hΩ : MeasurableSet Ω)
    {u v : Cartesian → Cartesian} {D E : Cartesian → Cartesian →L[ℝ] Cartesian}
    (hU : WeakDerivative volume Ω u D) (hV : WeakDerivative volume Ω v E)
    (hLoc : ∀ R : ℝ, 0 ≤ R →
      MemLp u 2 (volume.restrict (Ω ∩ Metric.closedBall 0 R)) ∧
      MemLp v 2 (volume.restrict (Ω ∩ Metric.closedBall 0 R)) ∧
      MemLp D 2 (volume.restrict (Ω ∩ Metric.closedBall 0 R)) ∧
      MemLp E 2 (volume.restrict (Ω ∩ Metric.closedBall 0 R))) :
    WeakDerivative volume Ω (u + v) (D + E) := by
  intro e ψ hψ hc hs
  obtain ⟨R, hR⟩ := hc.isBounded.subset_closedBall 0
  have hR0 : 0 ≤ max R 0 := le_max_right _ _
  let S := Ω ∩ Metric.closedBall (0 : Cartesian) (max R 0)
  have hSMeas : MeasurableSet S := hΩ.inter measurableSet_closedBall
  have hSubS : tsupport ψ ⊆ S := fun x hx =>
    ⟨hs hx, Metric.mem_closedBall.mpr ((Metric.mem_closedBall.mp (hR hx)).trans (le_max_left _ _))⟩
  have hU_S := AppA.Lemma03EndExtension.weakDerivative_restrict (inter_subset_left : S ⊆ Ω) hU
  have hV_S := AppA.Lemma03EndExtension.weakDerivative_restrict (inter_subset_left : S ⊆ Ω) hV
  obtain ⟨hu, hv, hD, hE⟩ := hLoc (max R 0) hR0
  have hId := weakDerivative_add hU_S hV_S hu hv hD hE e ψ hψ hc hSubS
  have hInd1 : Ω.indicator (fun x => fderiv ℝ ψ x e • (u + v) x) =
      S.indicator (fun x => fderiv ℝ ψ x e • (u + v) x) := by
    funext x
    by_cases hx : x ∈ S
    · rw [indicator_of_mem hx.1, indicator_of_mem hx]
    · have hxSup : x ∉ tsupport ψ := fun h => hx (hSubS h)
      have hxFd : fderiv ℝ ψ x = 0 := fderiv_of_notMem_tsupport ℝ hxSup
      simp [hx, hxFd]
  have hInd2 : Ω.indicator (fun x => ψ x • (D + E) x e) =
      S.indicator (fun x => ψ x • (D + E) x e) := by
    funext x
    by_cases hx : x ∈ S
    · rw [indicator_of_mem hx.1, indicator_of_mem hx]
    · have hxSup : x ∉ tsupport ψ := fun h => hx (hSubS h)
      have hx0 : ψ x = 0 := image_eq_zero_of_notMem_tsupport hxSup
      simp [hx, hx0]
  rw [← integral_indicator hΩ, hInd1, integral_indicator hSMeas,
    ← integral_indicator hΩ, hInd2, integral_indicator hSMeas]
  exact hId

private theorem cartesianSplit_last_symm (p : Transverse × ℝ) :
    (AppA.Lemma03AffineTransport.cartesianSplit (Fin.last 2)).symm p = sectionPoint p.1 p.2 := by
  rw [AppA.Lemma03AffineTransport.cartesianSplit_symm_apply, Fin.insertNth_last']
  ext i
  fin_cases i <;> rfl

private theorem sectionPoint_mem_tube_iff {h : ℝ → ℝ} {y : Transverse} {z : ℝ} :
    sectionPoint y z ∈ rampSlab h univ ↔ y ∈ Metric.ball (0 : Transverse) (h z) := by
  have hy : (WithLp.toLp 2 ![y 0, y 1] : Transverse) = y := by
    ext i
    fin_cases i <;> rfl
  have hPt : WithLp.toLp 2 ![sectionPoint y z 0, sectionPoint y z 1] = y := by
    simpa [sectionPoint] using hy
  have hZ : sectionPoint y z 2 = z := rfl
  change (sectionPoint y z 2 ∈ univ ∧
    ‖WithLp.toLp 2 ![sectionPoint y z 0, sectionPoint y z 1]‖ < h (sectionPoint y z 2)) ↔
    dist y 0 < h z
  rw [hPt, hZ, dist_zero_right]
  exact ⟨fun h => h.2, fun h => ⟨mem_univ _, h⟩⟩

private theorem secondDeriv_le_of_mul_le {h : ℝ → ℝ}
    (hLo : ∀ z, (9 / 10 : ℝ) ≤ h z) (hCurv : ∀ z, |h z * deriv (deriv h) z| ≤ 1 / 40)
    (z : ℝ) : |deriv (deriv h) z| ≤ 1 / 40 / (9 / 10) := by
  have hPos : 0 < h z := by linarith only [hLo z]
  have hMul : |h z| * |deriv (deriv h) z| ≤ 1 / 40 := by
    rw [← abs_mul]; exact hCurv z
  rw [abs_of_pos hPos] at hMul
  have h9 : (9 / 10 : ℝ) * |deriv (deriv h) z| ≤ h z * |deriv (deriv h) z| :=
    mul_le_mul_of_nonneg_right (hLo z) (abs_nonneg _)
  linarith only [hMul, h9]

private theorem rampSlab_eq_graphTube {h : ℝ → ℝ} :
    rampSlab h (univ : Set ℝ) = graphTube h := by
  ext x
  simp only [rampSlab, mem_ofPred_eq, mem_univ, true_and, graphTube]
  rfl

private theorem memLp_const_on_rampSlab {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {h : ℝ → ℝ} (hh : Continuous h) (hUp : ∀ z, h z ≤ (11 / 10 : ℝ))
    (a b : ℝ) (c : E) : MemLp (fun _ : Cartesian => c) 2 (volume.restrict (rampSlab h (Icc a b))) := by
  have hSub : rampSlab h (Icc a b) ⊆ rampSlab h (Icc (-(max |a| |b| + 1)) (max |a| |b| + 1)) := by
    intro x hx
    refine ⟨⟨?_, ?_⟩, hx.2⟩
    · linarith only [hx.1.1, neg_le_abs a, le_abs_self a, le_max_left (|a|) (|b|)]
    · linarith only [hx.1.2, le_abs_self b, le_max_right (|a|) (|b|)]
  have hBase := Lemma03WeakUniqueness.memLp_continuous_on_boundedSlab (E := E)
    hh.measurable (by positivity : (0 : ℝ) ≤ max |a| |b| + 1) hUp
    (continuous_const : Continuous fun _ : Cartesian => c)
  exact hBase.mono_measure (Measure.restrict_mono_set volume hSub)

private theorem memLp_const_on_radiusSlab {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {h : ℝ → ℝ} (hh : Continuous h) (hUp : ∀ z, h z ≤ (11 / 10 : ℝ))
    (c : ℝ) (v : E) : MemLp (fun _ : Cartesian => v) 2 (volume.restrict (radiusSlab h c)) := by
  have hSub : radiusSlab h c ⊆ rampSlab h (Icc (c - 11 / 10) (c + 11 / 10)) := fun _ hx =>
    ⟨⟨by linarith only [hx.1.1, hUp c], by linarith only [hx.1.2, hUp c]⟩, hx.2⟩
  exact (memLp_const_on_rampSlab hh hUp (c - 11 / 10) (c + 11 / 10) v).mono_measure
    (Measure.restrict_mono_set volume hSub)

private theorem stretchingVelocity_weakDerivative (e : ℝ) (Ω : Set Cartesian) :
    WeakDerivative volume Ω (stretchingVelocity e) (fun _ => stretchingGradient e) := by
  have hCont : ContDiff ℝ 1 (fun x : Cartesian => stretchingGradient e x) :=
    (stretchingGradient e).contDiff
  have hF : ∀ x : Cartesian, fderiv ℝ (fun y : Cartesian => stretchingGradient e y) x =
      stretchingGradient e := fun x => (stretchingGradient e).fderiv
  refine weakDerivative_congr (weakDerivative_fderiv hCont) ?_ ?_
  · exact Eventually.of_forall fun _ => rfl
  · exact Eventually.of_forall hF

private theorem stretchingVelocity_rotation (e : ℝ) (φ : ℝ) (x : Cartesian) :
    stretchingVelocity e (rotateCartesian φ x) = rotateCartesian φ (stretchingVelocity e x) := by
  have hEq : stretchingVelocity e = stretchGradient e := funext (stretchingVelocity_eq_stretchGradient e)
  rw [hEq]
  ext i
  fin_cases i <;>
    simp [stretchGradient, axialProjection_apply, axialVector, rotateCartesian] <;> ring

private theorem stretchingVelocity_swirlFree (e : ℝ) (x : Cartesian) :
    -x 1 * stretchingVelocity e x 0 + x 0 * stretchingVelocity e x 1 = 0 := by
  rw [stretchingVelocity_eq_stretchGradient]
  simp [stretchGradient, axialProjection_apply, axialVector]
  ring

private theorem divergenceOf_stretchingGradient (e : ℝ) :
    divergenceOf (stretchingGradient e) = 0 := by
  rw [stretchingGradient_eq_stretchGradient]
  simp [divergenceOf, stretchGradient, axialProjection_apply, axialVector, Fin.sum_univ_three]
  ring

private theorem stress_stretching_eq (e : ℝ) :
    stress 1 (stretchingPressure 1 e) (stretchingGradient e) = stretchStress 1 e := by
  rw [stretchingGradient_eq_stretchGradient]
  simpa only [stretchingPressure, div_one] using (stretchStress_eq_stress 1 e).symm

private theorem frobeniusPairing_stress_bg_add (e sP : ℝ) (sA sM : Cartesian →L[ℝ] Cartesian) :
    frobeniusPairing (stress 1 (stretchingPressure 1 e + sP) (stretchingGradient e + sA)) sM =
      frobeniusPairing (stretchStress 1 e) sM + frobeniusPairing (stress 1 sP sA) sM := by
  rw [stress_add, stress_stretching_eq e, frobeniusPairing_add_left]

private theorem axialUnit_rotation (φ : ℝ) : rotateCartesian φ axialUnit = axialUnit := by
  ext i
  fin_cases i <;> simp [rotateCartesian, axialUnit]

private theorem ae_integrableOn_sections_of_loc {h : ℝ → ℝ} (hh : Continuous h)
    {v : Cartesian → Cartesian}
    (hv : ∀ a b : ℝ, MemLp v 2 (volume.restrict (rampSlab h (Icc a b)))) :
    ∀ᵐ z ∂(volume : Measure ℝ), IntegrableOn (fun y => v (sectionPoint y z) 2)
      (Metric.ball (0 : Transverse) (h z)) volume := by
  have hBand (n : ℕ) : ∀ᵐ z ∂(volume : Measure ℝ), z ∈ Ioo (-((n : ℝ) + 1)) ((n : ℝ) + 1) →
      IntegrableOn (fun y => v (sectionPoint y z) 2) (Metric.ball (0 : Transverse) (h z)) volume := by
    let S := rampSlab h (Icc (-((n : ℝ) + 1)) ((n : ℝ) + 1))
    have hSMeas : MeasurableSet S := measurableSet_rampSlab hh.measurable measurableSet_Icc
    let F : Cartesian → ℝ := S.indicator fun x => v x 2
    have hFMem : MemLp F 2 (volume.restrict (rampSlab h univ)) := by
      have hLoc2 : MemLp (fun x => v x 2) 2 (volume.restrict S) :=
        (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).comp_memLp' (hv (-((n : ℝ) + 1)) ((n : ℝ) + 1))
      have hRestr : (volume.restrict (rampSlab h univ)).restrict S = volume.restrict S :=
        Measure.restrict_restrict_of_subset fun _ hx => ⟨mem_univ _, hx.2⟩
      refine ⟨(aestronglyMeasurable_indicator_iff hSMeas).2 (by rw [hRestr]; exact hLoc2.1), ?_⟩
      rw [eLpNorm_indicator_eq_eLpNorm_restrict (f := fun x => v x 2) hSMeas, hRestr]
      exact hLoc2.2
    filter_upwards [ae_integrableOn_sections hh.measurable hFMem] with z hz hzIn
    refine hz.congr_fun (fun y hy => ?_) measurableSet_ball
    have hy0 : (WithLp.toLp 2 ![y 0, y 1] : Transverse) = y := by
      ext i
      fin_cases i <;> rfl
    have hyMem : sectionPoint y z ∈ S := ⟨Ioo_subset_Icc_self hzIn, by simpa [sectionPoint, hy0] using hy⟩
    simp only [F, indicator_of_mem hyMem]
  filter_upwards [ae_all_iff.2 hBand] with z hz
  obtain ⟨n, hn⟩ := exists_nat_gt |z|
  exact hz n ⟨by linarith only [neg_abs_le z, hn], by linarith only [le_abs_self z, hn]⟩

private theorem sectionMean_stretching_add {h : ℝ → ℝ} (hPos : ∀ z, 0 < h z) (e c : ℝ)
    {v : Cartesian → Cartesian} {z : ℝ}
    (hv : IntegrableOn (fun y => v (sectionPoint y z) 2) (Metric.ball (0 : Transverse) (h z)) volume) :
    sectionMean h (fun x => stretchingVelocity e x + (v x - c • axialUnit)) z =
      e * z + (sectionMean h v z - c) := by
  let D := Metric.ball (0 : Transverse) (h z)
  have hFin : (volume : Measure Transverse) D < (⊤ : ℝ≥0∞) := Metric.isBounded_ball.measure_lt_top
  let _ : IsFiniteMeasure ((volume : Measure Transverse).restrict D) := isFiniteMeasure_restrict.mpr hFin.ne
  have hArea : (volume : Measure Transverse).real D = Real.pi * h z ^ 2 := by
    rw [show D = Metric.ball 0 (h z) from rfl, measureReal_def, EuclideanSpace.volume_ball_fin_two,
      ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal (hPos z).le,
      ENNReal.toReal_ofReal Real.pi_pos.le, mul_comm]
  have hAreaNe : Real.pi * h z ^ 2 ≠ 0 := (mul_pos Real.pi_pos (sq_pos_of_pos (hPos z))).ne'
  have hStretch (y : Transverse) : stretchingVelocity e (sectionPoint y z) 2 = e * z := by
    rw [stretchingVelocity_eq_stretchGradient]
    simp [stretchGradient, axialProjection_apply, axialVector, sectionPoint]
    ring
  have hConstInt (κ : ℝ) : (∫ _ in D, κ) = (Real.pi * h z ^ 2) * κ := by
    rw [setIntegral_const, smul_eq_mul, hArea]
  have hInt1 : IntegrableOn (fun _ : Transverse => e * z - c) D volume := integrableOn_const
  have hPt : (fun y : Transverse =>
      (stretchingVelocity e (sectionPoint y z) + (v (sectionPoint y z) - c • axialUnit)) 2) =
      fun y => (e * z - c) + v (sectionPoint y z) 2 := by
    funext y
    simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
      axialUnit, PiLp.single_eq_same, mul_one, hStretch y]
    ring
  rw [sectionMean, sectionMean, hPt, integral_add hInt1 hv, hConstInt (e * z - c), add_div,
    mul_div_cancel_left₀ _ hAreaNe]
  ring

private theorem sectionMean_sub_eq {h : ℝ → ℝ} (hPos : ∀ z, 0 < h z)
    {u u' : Cartesian → Cartesian} {m z : ℝ}
    (hu : IntegrableOn (fun y => u (sectionPoint y z) 2) (Metric.ball (0 : Transverse) (h z)) volume)
    (hu' : IntegrableOn (fun y => u' (sectionPoint y z) 2) (Metric.ball (0 : Transverse) (h z)) volume)
    (hAE : ∀ᵐ y ∂(volume.restrict (Metric.ball (0 : Transverse) (h z))),
      u' (sectionPoint y z) - u (sectionPoint y z) = m • axialUnit) :
    sectionMean h u' z - sectionMean h u z = m := by
  let D := Metric.ball (0 : Transverse) (h z)
  have hFin : (volume : Measure Transverse) D < (⊤ : ℝ≥0∞) := Metric.isBounded_ball.measure_lt_top
  let _ : IsFiniteMeasure ((volume : Measure Transverse).restrict D) := isFiniteMeasure_restrict.mpr hFin.ne
  have hArea : (volume : Measure Transverse).real D = Real.pi * h z ^ 2 := by
    rw [show D = Metric.ball 0 (h z) from rfl, measureReal_def, EuclideanSpace.volume_ball_fin_two,
      ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal (hPos z).le,
      ENNReal.toReal_ofReal Real.pi_pos.le, mul_comm]
  have hAreaNe : Real.pi * h z ^ 2 ≠ 0 := (mul_pos Real.pi_pos (sq_pos_of_pos (hPos z))).ne'
  have hCoord : (fun y => u' (sectionPoint y z) 2 - u (sectionPoint y z) 2) =ᵐ[volume.restrict D]
      fun _ => m := by
    filter_upwards [hAE] with y hy
    have hy2 := congrArg (fun v : Cartesian => v 2) hy
    simpa [axialUnit] using hy2
  rw [sectionMean, sectionMean, ← sub_div, ← integral_sub hu' hu, integral_congr_ae hCoord,
    setIntegral_const, smul_eq_mul, hArea, mul_div_cancel_left₀ _ hAreaNe]

private theorem weakDerivative_const_eq_zero_ae {h : ℝ → ℝ} (hh : Continuous h)
    {c : Cartesian} {B : Cartesian → Cartesian →L[ℝ] Cartesian}
    (hWeak : WeakDerivative volume (graphTube h) (fun _ => c) B)
    (hLoc : ∀ a b : ℝ, MemLp B 2 (volume.restrict (rampSlab h (Icc a b)))) :
    B =ᵐ[volume.restrict (graphTube h)] 0 := by
  have hConstWeak : WeakDerivative volume (graphTube h) (fun _ => c) 0 := by
    refine weakDerivative_congr (weakDerivative_fderiv (contDiff_const : ContDiff ℝ 1 fun _ : Cartesian => c))
      EventuallyEq.rfl (Eventually.of_forall fun x => by simp)
  have hZeroWeak : WeakDerivative volume (graphTube h) (fun _ => (0 : Cartesian)) B := by
    have hLocBall : ∀ R : ℝ, 0 ≤ R →
        MemLp (fun _ : Cartesian => c) 2 (volume.restrict (graphTube h ∩ Metric.closedBall 0 R)) ∧
        MemLp (fun _ : Cartesian => c) 2 (volume.restrict (graphTube h ∩ Metric.closedBall 0 R)) ∧
        MemLp B 2 (volume.restrict (graphTube h ∩ Metric.closedBall 0 R)) ∧
        MemLp (0 : Cartesian → Cartesian →L[ℝ] Cartesian) 2 (volume.restrict (graphTube h ∩ Metric.closedBall 0 R)) := by
      intro R hR
      have hFin : (volume : Measure Cartesian) (graphTube h ∩ Metric.closedBall 0 R) < (⊤ : ℝ≥0∞) :=
        lt_of_le_of_lt (measure_mono inter_subset_right) Metric.isBounded_closedBall.measure_lt_top
      let _ : IsFiniteMeasure (volume.restrict (graphTube h ∩ Metric.closedBall 0 R)) :=
        isFiniteMeasure_restrict.mpr hFin.ne
      have hSub : graphTube h ∩ Metric.closedBall 0 R ⊆ rampSlab h (Icc (-R) R) := by
        intro x hx
        have hx2 : |x 2| ≤ R := by
          calc |x 2| = ‖x 2‖ := (Real.norm_eq_abs _).symm
            _ ≤ ‖x‖ := PiLp.norm_apply_le x 2
            _ ≤ R := mem_closedBall_zero_iff.mp hx.2
        exact ⟨abs_le.mp hx2, hx.1⟩
      exact ⟨memLp_const c, memLp_const c,
        (hLoc (-R) R).mono_measure (Measure.restrict_mono_set volume hSub), memLp_const 0⟩
    have := weakDerivative_sub_local (isOpen_graphTube hh).measurableSet hWeak hConstWeak hLocBall
    refine weakDerivative_congr this (Eventually.of_forall fun _ => by simp)
      (Eventually.of_forall fun x => by simp)
  have hDirZero (e : Cartesian) : (fun x => B x e) =ᵐ[volume.restrict (graphTube h)] 0 := by
    have hCut (n : ℕ) :
        (fun x => B x e) =ᵐ[volume.restrict (rampSlab h (Ioo (-((n : ℝ) + 1)) ((n : ℝ) + 1)))] 0 := by
      let U := rampSlab h (Ioo (-((n : ℝ) + 1)) ((n : ℝ) + 1))
      have hUOpen : IsOpen U :=
        (isOpen_Ioo.preimage (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous).inter
          (isOpen_graphTube hh)
      have hUSub : U ⊆ rampSlab h (Icc (-((n : ℝ) + 1)) ((n : ℝ) + 1)) := fun _ hx =>
        ⟨Ioo_subset_Icc_self hx.1, hx.2⟩
      have hMemU : MemLp (fun x => B x e) 2 (volume.restrict U) :=
        ((ContinuousLinearMap.apply ℝ Cartesian e).comp_memLp'
          (hLoc (-((n : ℝ) + 1)) ((n : ℝ) + 1))).mono_measure
          (Measure.restrict_mono_set volume hUSub)
      have hIntLoc : LocallyIntegrableOn (fun x => B x e) U volume :=
        locallyIntegrableOn_of_locallyIntegrable_restrict (hMemU.locallyIntegrable (by norm_num))
      have hAe : ∀ᵐ x ∂(volume : Measure Cartesian), x ∈ U → B x e = 0 := by
        refine hUOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero hIntLoc fun ψ hψ hψK hψU => ?_
        have hUSubG : U ⊆ graphTube h := fun _ hx => hx.2
        have hWeakU := hZeroWeak e ψ (hψ.of_le le_rfl) hψK (hψU.trans hUSubG)
        have hLeftZero : (∫ y in graphTube h, fderiv ℝ ψ y e • (0 : Cartesian)) = 0 := by simp
        rw [hLeftZero, eq_comm, neg_eq_zero] at hWeakU
        have hCompl : ∀ x ∉ graphTube h, ψ x • B x e = 0 := fun x hx => by
          rw [image_eq_zero_of_notMem_tsupport (fun hxt => hx (hUSubG (hψU hxt))), zero_smul]
        rwa [setIntegral_eq_integral_of_forall_compl_eq_zero hCompl] at hWeakU
      exact (ae_restrict_iff' hUOpen.measurableSet).2 hAe
    have hUnion : (⋃ n : ℕ, rampSlab h (Ioo (-((n : ℝ) + 1)) ((n : ℝ) + 1))) = graphTube h := by
      ext x
      simp only [mem_iUnion, rampSlab, mem_Ioo]
      constructor
      · rintro ⟨_, _, hx⟩; exact hx
      · intro hx
        obtain ⟨n, hn⟩ := exists_nat_gt |x 2|
        refine ⟨n, ⟨?_, ?_⟩, hx⟩
        · linarith only [neg_abs_le (x 2), hn]
        · linarith only [le_abs_self (x 2), hn]
    rw [← hUnion]
    exact (ae_restrict_iUnion_iff (fun n : ℕ => rampSlab h (Ioo (-((n : ℝ) + 1)) ((n : ℝ) + 1)))
      (fun x => B x e = 0)).2 hCut
  filter_upwards [hDirZero (EuclideanSpace.single 0 1), hDirZero (EuclideanSpace.single 1 1),
    hDirZero (EuclideanSpace.single 2 1)] with x hx0 hx1 hx2
  ext v
  have hv : v = v 0 • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) +
      v 1 • EuclideanSpace.single (1 : Fin 3) (1 : ℝ) +
      v 2 • EuclideanSpace.single (2 : Fin 3) (1 : ℝ) := by
    ext i; fin_cases i <;> simp
  conv_lhs => rw [hv]
  simp [map_add, map_smul, show B x (EuclideanSpace.single 0 1) = 0 from hx0,
    show B x (EuclideanSpace.single 1 1) = 0 from hx1,
    show B x (EuclideanSpace.single 2 1) = 0 from hx2]

private theorem isTubeTest_memLp {h : ℝ → ℝ} (hh : Continuous h)
    (hUp : ∀ z, h z ≤ (11 / 10 : ℝ)) {φ : Cartesian → Cartesian} (hφ : IsTubeTest φ) :
    MemLp φ 2 (volume.restrict (graphTube h)) ∧
      MemLp (fderiv ℝ φ) 2 (volume.restrict (graphTube h)) := by
  obtain ⟨hφC1, Mφ, hφSupp⟩ := hφ
  let M' := max Mφ 0 + 1
  have hM'_pos : 0 ≤ M' := by dsimp only [M']; positivity
  let J : Set ℝ := Icc (-M') M'
  let P : Set Cartesian := (fun x : Cartesian => x 2) ⁻¹' J
  have hPMeas : MeasurableSet P :=
    measurableSet_Icc.preimage (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.measurable
  have hRestr {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      (f : Cartesian → E) (hfCont : Continuous f)
      (hfZero : ∀ x : Cartesian, x 2 ∉ J → f x = 0) :
      MemLp f 2 (volume.restrict (graphTube h)) := by
    have hMemSlab : MemLp f 2 (volume.restrict (rampSlab h J)) :=
      Lemma03WeakUniqueness.memLp_continuous_on_boundedSlab hh.measurable hM'_pos hUp hfCont
    have hIndEq : f = P.indicator f := by
      funext x
      by_cases hxP : x ∈ P
      · rw [indicator_of_mem hxP]
      · rw [indicator_of_notMem hxP, hfZero x hxP]
    have hRestrEq : (volume.restrict (graphTube h)).restrict P = volume.restrict (rampSlab h J) := by
      rw [Measure.restrict_restrict hPMeas, show P ∩ graphTube h = rampSlab h J from rfl]
    refine ⟨hfCont.aestronglyMeasurable, ?_⟩
    rw [hIndEq, eLpNorm_indicator_eq_eLpNorm_restrict (f := f) hPMeas, hRestrEq]
    exact hMemSlab.2
  have hφZero (x : Cartesian) (hx : x 2 ∉ J) : φ x = 0 := by
    apply hφSupp
    rw [mem_Icc, not_and_or, not_le, not_le] at hx
    rcases hx with hLt | hGt
    · linarith only [hLt, neg_le_abs (x 2), le_max_left Mφ 0]
    · linarith only [hGt, le_abs_self (x 2), le_max_left Mφ 0]
  have hdZero (x : Cartesian) (hx : x 2 ∉ J) : fderiv ℝ φ x = 0 := by
    have hOpen : IsOpen {y : Cartesian | y 2 ∉ J} :=
      isClosed_Icc.isOpen_compl.preimage (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous
    have hLocal : φ =ᶠ[𝓝 x] fun _ => 0 :=
      Filter.eventuallyEq_of_mem (hOpen.mem_nhds hx) fun y hy => hφZero y hy
    rw [hLocal.fderiv_eq, fderiv_const_apply]
  exact ⟨hRestr φ hφC1.continuous hφZero,
    hRestr (fderiv ℝ φ) (hφC1.continuous_fderiv one_ne_zero) hdZero⟩

private theorem tubeRep_locallyH1 {h : ℝ → ℝ} (hc : Continuous h)
    {hFinite : volume (unitSlab h 1) < (⊤ : ℝ≥0∞)} (u : TubeRep h hc hFinite) (a b : ℝ) :
    MemLp u.velocity 2 (volume.restrict (rampSlab h (Icc a b))) ∧
      MemLp u.gradient 2 (volume.restrict (rampSlab h (Icc a b))) := by
  let M := max |a| |b| + 1
  have hSubW : rampSlab h (Icc a b) ⊆ window h M := fun _ hx =>
    ⟨⟨by linarith only [hx.1.1, neg_le_abs a, le_max_left (|a|) (|b|)],
      by linarith only [hx.1.2, le_abs_self b, le_max_right (|a|) (|b|)]⟩, hx.2⟩
  have hSubG : rampSlab h (Icc a b) ⊆ graphTube h := fun _ hx => hx.2
  exact ⟨(memLp_window u M).mono_measure (Measure.restrict_mono_set volume hSubW),
    (Lp.memLp u.gradient).mono_measure (Measure.restrict_mono_set volume hSubG)⟩

private theorem tubeRep_weakDerivative {h : ℝ → ℝ} (hc : Continuous h)
    {hFinite : volume (unitSlab h 1) < (⊤ : ℝ≥0∞)} (u : TubeRep h hc hFinite) :
    WeakDerivative volume (graphTube h) u.velocity u.gradient := by
  intro e ψ hψ hψK hψG
  obtain ⟨R, hR⟩ := hψK.isBounded.subset_closedBall 0
  obtain ⟨n, hn⟩ := exists_nat_gt R
  have hCut : centeredCut (graphTube h) n = unitSlab h ((n : ℝ) + 1) := centeredCut_graphTube h n
  have hSubCut : tsupport ψ ⊆ centeredCut (graphTube h) n := by
    intro x hx
    refine ⟨hψG hx, ?_⟩
    have hxB := hR hx
    rw [Metric.mem_closedBall, dist_zero_right] at hxB
    have h2 : |x 2| ≤ R := by
      have : |x 2| = ‖x 2‖ := (Real.norm_eq_abs _).symm
      rw [this]
      exact (PiLp.norm_apply_le x 2).trans hxB
    exact lt_of_le_of_lt h2 (by linarith only [hn])
  have hWeakN := u.weak n e ψ hψ hψK hSubCut
  have hSubG : centeredCut (graphTube h) n ⊆ graphTube h := fun _ hx => hx.1
  have hZeroL : ∀ x ∈ graphTube h \ centeredCut (graphTube h) n,
      fderiv ℝ ψ x e • u.velocity x = 0 := fun x ⟨_, hxN⟩ => by
    rw [fderiv_of_notMem_tsupport ℝ (fun hxt => hxN (hSubCut hxt)), zero_apply, zero_smul]
  have hZeroR : ∀ x ∈ graphTube h \ centeredCut (graphTube h) n,
      ψ x • u.gradient x e = 0 := fun x ⟨_, hxN⟩ => by
    rw [image_eq_zero_of_notMem_tsupport (fun hxt => hxN (hSubCut hxt)), zero_smul]
  have hGMeas : MeasurableSet (graphTube h) := (isOpen_graphTube hc).measurableSet
  have hMeasN : MeasurableSet (centeredCut (graphTube h) n) := by
    rw [hCut]
    exact (AppB.ScreenedPressureSlab.isOpen_unitSlab fun _ _ => hc.continuousAt).measurableSet
  have hIndL : (graphTube h).indicator (fun x => fderiv ℝ ψ x e • u.velocity x) =
      (centeredCut (graphTube h) n).indicator (fun x => fderiv ℝ ψ x e • u.velocity x) := by
    funext x
    by_cases hx : x ∈ centeredCut (graphTube h) n
    · rw [indicator_of_mem (hSubG hx), indicator_of_mem hx]
    · rw [indicator_of_notMem hx]
      by_cases hxG : x ∈ graphTube h
      · rw [indicator_of_mem hxG, fderiv_of_notMem_tsupport ℝ (fun hxt => hx (hSubCut hxt)),
          zero_apply, zero_smul]
      · rw [indicator_of_notMem hxG]
  have hIndR : (graphTube h).indicator (fun x => ψ x • u.gradient x e) =
      (centeredCut (graphTube h) n).indicator (fun x => ψ x • u.gradient x e) := by
    funext x
    by_cases hx : x ∈ centeredCut (graphTube h) n
    · rw [indicator_of_mem (hSubG hx), indicator_of_mem hx]
    · rw [indicator_of_notMem hx]
      by_cases hxG : x ∈ graphTube h
      · rw [indicator_of_mem hxG, image_eq_zero_of_notMem_tsupport (fun hxt => hx (hSubCut hxt)),
          zero_smul]
      · rw [indicator_of_notMem hxG]
  rw [← integral_indicator hGMeas, hIndL, integral_indicator hMeasN,
    ← integral_indicator hGMeas, hIndR, integral_indicator hMeasN]
  exact hWeakN

private theorem integrable_frobeniusPairing_on {μ : Measure Cartesian}
    {S M : Cartesian → Cartesian →L[ℝ] Cartesian} (hS : MemLp S 2 μ) (hM : MemLp M 2 μ) :
    Integrable (fun x => frobeniusPairing (S x) (M x)) μ := by
  have hSM : Integrable (fun x => ‖S x‖ * ‖M x‖) μ := hS.norm.integrable_mul hM.norm
  have hPt (x : Cartesian) : ‖frobeniusPairing (S x) (M x)‖ ≤ 3 * (‖S x‖ * ‖M x‖) := by
    rw [Real.norm_eq_abs]
    unfold frobeniusPairing
    calc |∑ j : Fin 3, ⟪S x (EuclideanSpace.single j 1), M x (EuclideanSpace.single j 1)⟫_ℝ|
      ≤ ∑ j : Fin 3, |⟪S x (EuclideanSpace.single j 1), M x (EuclideanSpace.single j 1)⟫_ℝ| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ : Fin 3, ‖S x‖ * ‖M x‖ := Finset.sum_le_sum fun j _ => by
        calc |⟪S x (EuclideanSpace.single j 1), M x (EuclideanSpace.single j 1)⟫_ℝ|
          ≤ ‖S x (EuclideanSpace.single j 1)‖ * ‖M x (EuclideanSpace.single j 1)‖ :=
            abs_real_inner_le_norm _ _
        _ ≤ (‖S x‖ * ‖EuclideanSpace.single j (1 : ℝ)‖) *
              (‖M x‖ * ‖EuclideanSpace.single j (1 : ℝ)‖) :=
            mul_le_mul (ContinuousLinearMap.le_opNorm _ _) (ContinuousLinearMap.le_opNorm _ _)
              (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
        _ = ‖S x‖ * ‖M x‖ := by
            simp [PiLp.norm_single]
    _ = 3 * (‖S x‖ * ‖M x‖) := by simp
  have hEq : (fun x => frobeniusPairing (S x) (M x)) = fun x =>
      (⟪S x (EuclideanSpace.single 0 1), M x (EuclideanSpace.single 0 1)⟫_ℝ +
       ⟪S x (EuclideanSpace.single 1 1), M x (EuclideanSpace.single 1 1)⟫_ℝ) +
      ⟪S x (EuclideanSpace.single 2 1), M x (EuclideanSpace.single 2 1)⟫_ℝ := by
    funext x
    change ∑ j : Fin 3, ⟪S x (EuclideanSpace.single j 1), M x (EuclideanSpace.single j 1)⟫_ℝ = _
    rw [Fin.sum_univ_three]
  refine Integrable.mono' (hSM.const_mul 3) ?_ (Eventually.of_forall hPt)
  rw [hEq]
  exact (((hS.aestronglyMeasurable.apply_continuousLinearMap _).inner
    (hM.aestronglyMeasurable.apply_continuousLinearMap _)).add
    ((hS.aestronglyMeasurable.apply_continuousLinearMap _).inner
    (hM.aestronglyMeasurable.apply_continuousLinearMap _))).add
    ((hS.aestronglyMeasurable.apply_continuousLinearMap _).inner
    (hM.aestronglyMeasurable.apply_continuousLinearMap _))

private theorem integrable_stretchStress_fderiv {h : ℝ → ℝ} (hh : Continuous h)
    (hUp : ∀ z, h z ≤ (11 / 10 : ℝ)) (e : ℝ) {φ : Cartesian → Cartesian} (hφ : IsTubeTest φ)
    (hGradφMem : MemLp (fderiv ℝ φ) 2 (volume.restrict (graphTube h))) :
    Integrable (fun x => frobeniusPairing (stretchStress 1 e) (fderiv ℝ φ x))
      (volume.restrict (graphTube h)) := by
  obtain ⟨_, Mφ, hφSupp⟩ := hφ
  let M' := max Mφ 0 + 1
  let P : Set Cartesian := (fun x : Cartesian => x 2) ⁻¹' Icc (-M') M'
  have hPMeas : MeasurableSet P :=
    measurableSet_Icc.preimage (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.measurable
  have hZeroOut : ∀ x : Cartesian, x 2 ∉ Icc (-M') M' →
      frobeniusPairing (stretchStress 1 e) (fderiv ℝ φ x) = 0 := fun x hx => by
    have hOpen : IsOpen {y : Cartesian | y 2 ∉ Icc (-M') M'} :=
      isClosed_Icc.isOpen_compl.preimage (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous
    have hLocal : φ =ᶠ[𝓝 x] fun _ => 0 :=
      Filter.eventuallyEq_of_mem (hOpen.mem_nhds hx) fun y hy => by
        apply hφSupp
        have hy' : ¬(-M' ≤ y 2 ∧ y 2 ≤ M') := hy
        rw [not_and_or, not_le, not_le] at hy'
        rcases hy' with hLt | hGt
        · linarith only [hLt, neg_le_abs (y 2), le_max_left Mφ 0]
        · linarith only [hGt, le_abs_self (y 2), le_max_left Mφ 0]
    have hFd : fderiv ℝ φ x = 0 := by rw [hLocal.fderiv_eq, fderiv_const_apply]
    simp [hFd, frobeniusPairing]
  have hMemS : MemLp (fun _ : Cartesian => stretchStress 1 e) 2
      (volume.restrict (rampSlab h (Icc (-M') M'))) :=
    memLp_const_on_rampSlab hh hUp (-M') M' (stretchStress 1 e)
  have hMemD : MemLp (fderiv ℝ φ) 2 (volume.restrict (rampSlab h (Icc (-M') M'))) :=
    hGradφMem.mono_measure (Measure.restrict_mono_set volume fun _ hx => hx.2)
  have hIntSlab := integrable_frobeniusPairing_on hMemS hMemD
  rw [show (rampSlab h (Icc (-M') M')) = P ∩ graphTube h from rfl,
    ← Measure.restrict_restrict hPMeas] at hIntSlab
  refine ((integrable_indicator_iff hPMeas).mpr hIntSlab).congr (Eventually.of_forall fun x => ?_)
  by_cases hx : x ∈ P
  · rw [indicator_of_mem hx]
  · rw [indicator_of_notMem hx]; exact (hZeroOut x hx).symm

private theorem tubeRep_weakTraction {M T : ℝ} (hM : 1 ≤ M) {h : ℝ → ℝ} (hh : ContDiff ℝ 2 h)
    (hRadius : ∀ z, (9 / 10 : ℝ) ≤ h z ∧ h z ≤ 11 / 10)
    (hSlope : ∀ z, |deriv h z| ≤ 1 / 40)
    (hFlat : ∀ z ∉ Icc (-M) M, h z = 1)
    {hFinite : volume (unitSlab h 1) < (⊤ : ℝ≥0∞)} (uDist : TubeRep h hh.continuous hFinite)
    (pDist : invariantScalars hh.continuous)
    (hEq : ∀ v : TubeRep h hh.continuous hFinite,
      2 * ⟪strainCoordinates (graphTube h) uDist.gradient, strainCoordinates (graphTube h) v.gradient⟫_ℝ -
        ⟪(pDist : ScalarLp (graphTube h)), divergenceLp (graphTube h) v.gradient⟫_ℝ =
        ∫ q, ⟪physicalCapillaryLoad T h q, radialTraceValue (wallJetOfRep v M) q⟫_ℝ
          ∂wallCutMeasure h (Icc (-M) M))
    (hL : MemLp (physicalCapillaryLoad T h) 2 (wallCutMeasure h (Icc (-M) M)))
    {φ : Cartesian → Cartesian} (hφ : IsTubeTest φ) :
    (∫ x in graphTube h, frobeniusPairing (stress 1 (stretchingPressure 1 (backgroundStrain 1 T) +
      (pDist : ScalarLp (graphTube h)) x) (stretchingGradient (backgroundStrain 1 T) + uDist.gradient x))
      (fderiv ℝ φ x)) = -capillaryWallPairing h φ := by
  have hh₁ : ContDiff ℝ 1 h := hh.of_le (by norm_num)
  have hLo (z : ℝ) : (9 / 10 : ℝ) ≤ h z := (hRadius z).1
  have hUp (z : ℝ) : h z ≤ (11 / 10 : ℝ) := (hRadius z).2
  have hPos (z : ℝ) : 0 < h z := by linarith only [hLo z]
  have hM₀ : 0 ≤ M := by linarith only [hM]
  let e := backgroundStrain 1 T
  have heVal : e = (T - 1) / 3 := by dsimp only [e, backgroundStrain]; ring
  have hCuts (n : ℕ) : volume (unitSlab h ((n : ℝ) + 1)) < (⊤ : ℝ≥0∞) :=
    unitSlab_measure_lt_top_of_bounded_height (by positivity) (show (0 : ℝ) ≤ 11 / 10 by norm_num) hUp
  obtain ⟨hφMem, hGradφMem⟩ := isTubeTest_memLp hh.continuous hUp hφ
  let D : GradientLp (graphTube h) := hGradφMem.toLp (fderiv ℝ φ)
  let D_avg : GradientLp (graphTube h) := tensorAverageCLM hh.continuous hCuts D
  have hφC1 : ContDiff ℝ 1 φ := hφ.1
  have hWeakφ : WeakDerivative volume (graphTube h) φ D :=
    weakDerivative_congr (weakDerivative_fderiv hφC1) EventuallyEq.rfl hGradφMem.coeFn_toLp.symm
  have hAvgMem : MemLp (orthogonalAverage φ) 2 (volume.restrict (graphTube h)) :=
    memLp_orthogonalAverage_tube hh.continuous hφMem
  have hAvgWeak : WeakDerivative volume (graphTube h) (orthogonalAverage φ) D_avg :=
    weakDerivative_congr (weakDerivative_orthogonalAverage_tube hh.continuous hCuts hφMem hWeakφ)
      EventuallyEq.rfl (tensorAverageCLM_ae hh.continuous hCuts D).symm
  have hAvgC1 : ContDiff ℝ 1 (orthogonalAverage φ) := contDiff_one_orthogonalAverage hφC1
  have hClassWeak : WeakDerivative volume (graphTube h) (orthogonalAverage φ)
      (fderiv ℝ (orthogonalAverage φ)) := weakDerivative_fderiv hAvgC1
  have hDiffWeak : WeakDerivative volume (graphTube h) (fun _ => (0 : Cartesian))
      (fun x => D_avg x - fderiv ℝ (orthogonalAverage φ) x) := by
    have hLocBall : ∀ R : ℝ, 0 ≤ R →
        MemLp (orthogonalAverage φ) 2 (volume.restrict (graphTube h ∩ Metric.closedBall 0 R)) ∧
        MemLp (orthogonalAverage φ) 2 (volume.restrict (graphTube h ∩ Metric.closedBall 0 R)) ∧
        MemLp D_avg 2 (volume.restrict (graphTube h ∩ Metric.closedBall 0 R)) ∧
        MemLp (fderiv ℝ (orthogonalAverage φ)) 2 (volume.restrict (graphTube h ∩ Metric.closedBall 0 R)) := by
      intro R hR
      have hSubG : volume.restrict (graphTube h ∩ Metric.closedBall 0 R) ≤ volume.restrict (graphTube h) :=
        Measure.restrict_mono_set volume inter_subset_left
      have hSubB : graphTube h ∩ Metric.closedBall 0 R ⊆ rampSlab h (Icc (-R) R) := by
        intro x hx
        have hx2 : |x 2| ≤ R := by
          calc |x 2| = ‖x 2‖ := (Real.norm_eq_abs _).symm
            _ ≤ ‖x‖ := PiLp.norm_apply_le x 2
            _ ≤ R := mem_closedBall_zero_iff.mp hx.2
        exact ⟨abs_le.mp hx2, hx.1⟩
      have hSubBox : rampSlab h (Icc (-R) R) ⊆ rampSlab h (Icc (-(R + 1)) (R + 1)) := fun _ hx =>
        ⟨⟨by linarith [hx.1.1], by linarith [hx.1.2]⟩, hx.2⟩
      have hFderivMem : MemLp (fderiv ℝ (orthogonalAverage φ)) 2
          (volume.restrict (graphTube h ∩ Metric.closedBall 0 R)) :=
        (Lemma03WeakUniqueness.memLp_continuous_on_boundedSlab hh.continuous.measurable
          (by positivity : (0 : ℝ) ≤ R + 1) hUp (hAvgC1.continuous_fderiv one_ne_zero)).mono_measure
          (Measure.restrict_mono_set volume (hSubB.trans hSubBox))
      exact ⟨hAvgMem.mono_measure hSubG, hAvgMem.mono_measure hSubG,
        (Lp.memLp D_avg).mono_measure hSubG, hFderivMem⟩
    refine weakDerivative_congr (weakDerivative_sub_local (isOpen_graphTube hh.continuous).measurableSet
      hAvgWeak hClassWeak hLocBall)
      (Eventually.of_forall fun _ => by simp) (Eventually.of_forall fun _ => by simp)
  have hDiffLoc (a b : ℝ) : MemLp (fun x => D_avg x - fderiv ℝ (orthogonalAverage φ) x) 2
      (volume.restrict (rampSlab h (Icc a b))) := by
    have hD1 : MemLp D_avg 2 (volume.restrict (rampSlab h (Icc a b))) :=
      (Lp.memLp D_avg).mono_measure (Measure.restrict_mono_set volume fun _ hx => hx.2)
    have hSub : rampSlab h (Icc a b) ⊆ rampSlab h (Icc (-(max |a| |b| + 1)) (max |a| |b| + 1)) := by
      intro x hx
      refine ⟨⟨?_, ?_⟩, hx.2⟩
      · linarith only [hx.1.1, neg_le_abs a, le_max_left (|a|) (|b|)]
      · linarith only [hx.1.2, le_abs_self b, le_max_right (|a|) (|b|)]
    have hD2 : MemLp (fderiv ℝ (orthogonalAverage φ)) 2 (volume.restrict (rampSlab h (Icc a b))) :=
      (Lemma03WeakUniqueness.memLp_continuous_on_boundedSlab hh.continuous.measurable
        (by positivity : (0 : ℝ) ≤ max |a| |b| + 1) hUp (hAvgC1.continuous_fderiv one_ne_zero)).mono_measure
        (Measure.restrict_mono_set volume hSub)
    exact hD1.sub hD2
  have hD_avg_eq : D_avg =ᵐ[volume.restrict (graphTube h)] fderiv ℝ (orthogonalAverage φ) := by
    filter_upwards [weakDerivative_const_eq_zero_ae hh.continuous hDiffWeak hDiffLoc] with x hx
    exact sub_eq_zero.mp hx
  have hBodyZero : (∫ x in window h M, (0 : Lemma03StrainRange.VelocityLp (window h M)) x 2) = 0 := by
    have hAE := (Lp.coeFn_zero Cartesian 2 (volume.restrict (window h M))).mono
      fun x hx => congrArg (fun v : Cartesian => v 2) hx
    rw [integral_congr_ae hAE]
    simp
  have hCompatible : (∫ x in window h M, (0 : Lemma03StrainRange.VelocityLp (window h M)) x 2) +
      (∫ q, (hL.toLp (physicalCapillaryLoad T h)) q 2 ∂wallCutMeasure h (Icc (-M) M)) = 0 := by
    rw [hBodyZero, zero_add]
    exact integral_physicalCapillaryLoad_toLp_axial_zero T hM₀ hh hPos hFlat hL
  have hEqW (w : TubeRep h hh.continuous hFinite) :
      2 * ⟪strainCoordinates (graphTube h) uDist.gradient, strainCoordinates (graphTube h) w.gradient⟫_ℝ -
        ⟪(pDist : ScalarLp (graphTube h)), divergenceLp (graphTube h) w.gradient⟫_ℝ =
        ⟪(0 : Lemma03StrainRange.VelocityLp (window h M)), (memLp_window w M).toLp w.velocity⟫_ℝ +
          (∫ q, ⟪(hL.toLp (physicalCapillaryLoad T h)) q, radialTraceValue (wallJetOfRep w M) q⟫_ℝ
            ∂wallCutMeasure h (Icc (-M) M)) -
          ⟪(0 : Lp Lemma03StrainHilbert.Columns 2 (volume.restrict (graphTube h))),
            columns.compLpL 2 (volume.restrict (graphTube h)) w.gradient⟫_ℝ := by
    rw [inner_zero_left, inner_zero_left, zero_add, sub_zero, hEq w]
    refine integral_congr_ae (hL.coeFn_toLp.mono fun q hq => ?_)
    exact congrArg (fun v => ⟪v, radialTraceValue (wallJetOfRep w M) q⟫_ℝ) hq.symm
  have hId := physical_weak_identity_on_equivariant_tests hh₁ hLo hUp hSlope hM₀ uDist
    (pDist : ScalarLp (graphTube h)) 0 (hL.toLp (physicalCapillaryLoad T h)) 0 hCompatible hEqW
    hAvgMem hAvgWeak (fun θ => Eventually.of_forall (orthogonalAverage_rotation φ θ))
    (Eventually.of_forall (orthogonalAverage_reflection φ))
  rw [inner_zero_left, inner_zero_left, zero_add, sub_zero] at hId
  have hWallTrace : radialTraceValue (wallJetOfWeakTest hAvgMem D_avg M) =ᵐ[wallCutMeasure h (Icc (-M) M)]
      fun q => orthogonalAverage φ (wallParam h q.1 q.2) := by
    have hMeasW : volume.restrict (volumeCut h (Icc (-M) M)) ≤ volume.restrict (graphTube h) :=
      Measure.restrict_mono_set volume fun _ hx => hx.2
    have hU : (wallJetOfWeakTest hAvgMem D_avg M).1 =ᵐ[volume.restrict (volumeCut h (Icc (-M) M))]
        orthogonalAverage φ := (hAvgMem.mono_measure hMeasW).coeFn_toLp
    have hD : (wallJetOfWeakTest hAvgMem D_avg M).2 =ᵐ[volume.restrict (volumeCut h (Icc (-M) M))]
        fderiv ℝ (orthogonalAverage φ) :=
      (((Lp.memLp D_avg).mono_measure hMeasW).coeFn_toLp).trans (hD_avg_eq.filter_mono (ae_mono hMeasW))
    let _ : IsFiniteMeasure (radialBaseMeasure h (Icc (-M) M)) :=
      isFiniteMeasure_radialBase hLo hUp M
    exact physicalWallTrace_classical hh₁ measurableSet_Icc hLo hSlope hAvgC1
      (wallJetOfWeakTest hAvgMem D_avg M) hU hD
  have hDistPair : (∫ x in graphTube h,
      frobeniusPairing (stress 1 ((pDist : ScalarLp (graphTube h)) x) (uDist.gradient x)) (fderiv ℝ φ x)) =
      ∫ q, ⟪physicalCapillaryLoad T h q, orthogonalAverage φ (wallParam h q.1 q.2)⟫_ℝ
        ∂wallCutMeasure h (Icc (-M) M) := by
    calc
      (∫ x in graphTube h,
          frobeniusPairing (stress 1 ((pDist : ScalarLp (graphTube h)) x) (uDist.gradient x))
            (fderiv ℝ φ x))
        = ∫ x in graphTube h,
            frobeniusPairing (stress 1 ((pDist : ScalarLp (graphTube h)) x) (uDist.gradient x)) (D x) := by
          refine integral_congr_ae (hGradφMem.coeFn_toLp.mono fun x hx => ?_)
          exact congrArg (frobeniusPairing _) hx.symm
      _ = ∫ x in graphTube h,
            frobeniusPairing (stress 1 ((pDist : ScalarLp (graphTube h)) x) (uDist.gradient x))
              (D_avg x) := (integral_stress_tensorAverageCLM_eq hh.continuous hFinite hCuts uDist pDist D).symm
      _ = 2 * ⟪strainCoordinates (graphTube h) uDist.gradient, strainCoordinates (graphTube h) D_avg⟫_ℝ -
            ⟪(pDist : ScalarLp (graphTube h)), divergenceLp (graphTube h) D_avg⟫_ℝ :=
          integral_stress_pairing_eq_energy (graphTube h) (pDist : ScalarLp (graphTube h)) uDist.gradient D_avg
      _ = ∫ q, ⟪(hL.toLp (physicalCapillaryLoad T h)) q,
            radialTraceValue (wallJetOfWeakTest hAvgMem D_avg M) q⟫_ℝ ∂wallCutMeasure h (Icc (-M) M) := hId
      _ = ∫ q, ⟪physicalCapillaryLoad T h q, orthogonalAverage φ (wallParam h q.1 q.2)⟫_ℝ
            ∂wallCutMeasure h (Icc (-M) M) := by
          refine integral_congr_ae ?_
          filter_upwards [hL.coeFn_toLp, hWallTrace] with q hq1 hq2
          rw [hq1, hq2]
  have hInt1 : Integrable (fun x => frobeniusPairing (stretchStress 1 e) (fderiv ℝ φ x))
      (volume.restrict (graphTube h)) :=
    integrable_stretchStress_fderiv hh.continuous hUp e hφ hGradφMem
  have hInt2 : Integrable (fun x =>
      frobeniusPairing (stress 1 ((pDist : ScalarLp (graphTube h)) x) (uDist.gradient x)) (fderiv ℝ φ x))
      (volume.restrict (graphTube h)) :=
    integrable_frobeniusPairing_on
      (memLp_stress (η := 1) (Lp.memLp uDist.gradient) (Lp.memLp (pDist : ScalarLp (graphTube h))))
      hGradφMem
  have hSumInt : (∫ x in graphTube h, frobeniusPairing (stress 1 (stretchingPressure 1 e +
      (pDist : ScalarLp (graphTube h)) x) (stretchingGradient e + uDist.gradient x)) (fderiv ℝ φ x)) =
      (∫ x in graphTube h, frobeniusPairing (stretchStress 1 e) (fderiv ℝ φ x) +
        frobeniusPairing (stress 1 ((pDist : ScalarLp (graphTube h)) x) (uDist.gradient x))
          (fderiv ℝ φ x)) :=
    integral_congr_ae (Eventually.of_forall fun x =>
      frobeniusPairing_stress_bg_add e ((pDist : ScalarLp (graphTube h)) x)
        (uDist.gradient x) (fderiv ℝ φ x))
  rw [hSumInt, integral_add hInt1 hInt2, hDistPair, add_comm, heVal]
  exact capillaryWallPairing_eq_integral_wallCut T hM₀ hh hPos hFlat hφ

private theorem rotateCartesian_preserves_tube {h : ℝ → ℝ} (φ : ℝ) (x : Cartesian) :
    rotateCartesian φ x ∈ graphTube h ↔ x ∈ graphTube h := by
  rw [← rotation_real φ x]
  change ‖WithLp.toLp 2 ![rotation (φ : Real.Angle) x 0, rotation (φ : Real.Angle) x 1]‖ <
      h ((rotation (φ : Real.Angle) x) 2) ↔
    ‖WithLp.toLp 2 ![x 0, x 1]‖ < h (x 2)
  have hNorm : ‖WithLp.toLp 2 ![rotation (φ : Real.Angle) x 0, rotation (φ : Real.Angle) x 1]‖ =
      ‖WithLp.toLp 2 ![x 0, x 1]‖ := by
    have hRotNorm : ‖rotation (φ : Real.Angle) x‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [(rotation (φ : Real.Angle)).norm_map x]
    have h2 : (rotation (φ : Real.Angle) x) 2 = x 2 := rfl
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq] at hRotNorm
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
      EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
    simp only [Fin.sum_univ_three, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, h2] at hRotNorm ⊢
    linarith only [hRotNorm]
  have h2 : (rotation (φ : Real.Angle) x) 2 = x 2 := rfl
  rw [hNorm, h2]

private theorem memLp_stretchingVelocity_ramp {h : ℝ → ℝ} (hh : Continuous h)
    (hUp : ∀ z, h z ≤ (11 / 10 : ℝ)) (e a b : ℝ) :
    MemLp (stretchingVelocity e) 2 (volume.restrict (rampSlab h (Icc a b))) := by
  have hSub : rampSlab h (Icc a b) ⊆ rampSlab h (Icc (-(max |a| |b| + 1)) (max |a| |b| + 1)) := by
    intro x hx
    refine ⟨⟨?_, ?_⟩, hx.2⟩
    · linarith only [hx.1.1, neg_le_abs a, le_max_left (|a|) (|b|)]
    · linarith only [hx.1.2, le_abs_self b, le_max_right (|a|) (|b|)]
  have hCont : Continuous (stretchingVelocity e) := by
    have hEq : stretchingVelocity e = fun x => stretchingGradient e x := rfl
    rw [hEq]
    exact (stretchingGradient e).continuous
  exact (Lemma03WeakUniqueness.memLp_continuous_on_boundedSlab hh.measurable
    (by positivity : (0 : ℝ) ≤ max |a| |b| + 1) hUp hCont).mono_measure
    (Measure.restrict_mono_set volume hSub)

private theorem weakGradient_of_tubeRep_shift {h : ℝ → ℝ} (hh : Continuous h)
    (hUp : ∀ z, h z ≤ (11 / 10 : ℝ)) {hFinite : volume (unitSlab h 1) < (⊤ : ℝ≥0∞)}
    (uDist : TubeRep h hh hFinite) (e c₀ : ℝ) :
    WeakDerivative volume (graphTube h)
      (fun x => stretchingVelocity e x + (uDist.velocity x - c₀ • axialUnit))
      (fun x => stretchingGradient e + uDist.gradient x) := by
  have hDistWeak : WeakDerivative volume (graphTube h) uDist.velocity uDist.gradient :=
    tubeRep_weakDerivative hh uDist
  have hDistLoc : ∀ a b : ℝ, MemLp uDist.velocity 2 (volume.restrict (rampSlab h (Icc a b))) ∧
      MemLp uDist.gradient 2 (volume.restrict (rampSlab h (Icc a b))) :=
    tubeRep_locallyH1 hh uDist
  have hContSv : Continuous (stretchingVelocity e) := by
    change Continuous (fun x : Cartesian => stretchingGradient e x)
    exact (stretchingGradient e).continuous
  have h1 := stretchingVelocity_weakDerivative e (graphTube h)
  have hC : WeakDerivative volume (graphTube h) (fun _ => -(c₀ • axialUnit)) 0 := by
    refine weakDerivative_congr (weakDerivative_fderiv (contDiff_const : ContDiff ℝ 1 _))
      EventuallyEq.rfl (Eventually.of_forall fun _ => by simp)
  have hLoc1 (R : ℝ) (hR : 0 ≤ R) :
      MemLp uDist.velocity 2 (volume.restrict (graphTube h ∩ Metric.closedBall 0 R)) ∧
      MemLp (fun _ : Cartesian => -(c₀ • axialUnit)) 2
        (volume.restrict (graphTube h ∩ Metric.closedBall 0 R)) ∧
      MemLp uDist.gradient 2 (volume.restrict (graphTube h ∩ Metric.closedBall 0 R)) ∧
      MemLp (0 : Cartesian → Cartesian →L[ℝ] Cartesian) 2
        (volume.restrict (graphTube h ∩ Metric.closedBall 0 R)) := by
    have hFin : (volume : Measure Cartesian) (graphTube h ∩ Metric.closedBall 0 R) < (⊤ : ℝ≥0∞) :=
      lt_of_le_of_lt (measure_mono inter_subset_right) Metric.isBounded_closedBall.measure_lt_top
    let _ : IsFiniteMeasure (volume.restrict (graphTube h ∩ Metric.closedBall 0 R)) :=
      isFiniteMeasure_restrict.mpr hFin.ne
    have hSub : graphTube h ∩ Metric.closedBall 0 R ⊆ rampSlab h (Icc (-R) R) := by
      intro x hx
      have hx2 : |x 2| ≤ R := by
        calc |x 2| = ‖x 2‖ := (Real.norm_eq_abs _).symm
          _ ≤ ‖x‖ := PiLp.norm_apply_le x 2
          _ ≤ R := mem_closedBall_zero_iff.mp hx.2
      exact ⟨abs_le.mp hx2, hx.1⟩
    have hM := Measure.restrict_mono_set volume hSub
    exact ⟨(hDistLoc (-R) R).1.mono_measure hM, memLp_const _,
      (hDistLoc (-R) R).2.mono_measure hM, memLp_const 0⟩
  have h2 : WeakDerivative volume (graphTube h) (fun x => uDist.velocity x + -(c₀ • axialUnit))
      uDist.gradient :=
    weakDerivative_congr (weakDerivative_add_local (isOpen_graphTube hh).measurableSet
      hDistWeak hC hLoc1) EventuallyEq.rfl (Eventually.of_forall fun _ => by simp)
  have hLoc2 (R : ℝ) (hR : 0 ≤ R) :
      MemLp (stretchingVelocity e) 2 (volume.restrict (graphTube h ∩ Metric.closedBall 0 R)) ∧
      MemLp (fun x => uDist.velocity x + -(c₀ • axialUnit)) 2
        (volume.restrict (graphTube h ∩ Metric.closedBall 0 R)) ∧
      MemLp (fun _ : Cartesian => stretchingGradient e) 2
        (volume.restrict (graphTube h ∩ Metric.closedBall 0 R)) ∧
      MemLp uDist.gradient 2 (volume.restrict (graphTube h ∩ Metric.closedBall 0 R)) := by
    have hSub : graphTube h ∩ Metric.closedBall 0 R ⊆ rampSlab h (Icc (-R) R) := by
      intro x hx
      have hx2 : |x 2| ≤ R := by
        calc |x 2| = ‖x 2‖ := (Real.norm_eq_abs _).symm
          _ ≤ ‖x‖ := PiLp.norm_apply_le x 2
          _ ≤ R := mem_closedBall_zero_iff.mp hx.2
      exact ⟨abs_le.mp hx2, hx.1⟩
    have hSubBox : rampSlab h (Icc (-R) R) ⊆ rampSlab h (Icc (-(R + 1)) (R + 1)) := fun _ hx =>
      ⟨⟨by linarith [hx.1.1], by linarith [hx.1.2]⟩, hx.2⟩
    have hM := Measure.restrict_mono_set volume hSub
    have hSvR : MemLp (stretchingVelocity e) 2 (volume.restrict (graphTube h ∩ Metric.closedBall 0 R)) :=
      (Lemma03WeakUniqueness.memLp_continuous_on_boundedSlab hh.measurable
        (by positivity : (0 : ℝ) ≤ R + 1) hUp hContSv).mono_measure
        (Measure.restrict_mono_set volume (hSub.trans hSubBox))
    exact ⟨hSvR, (hLoc1 R hR).1.add (hLoc1 R hR).2.1,
      (memLp_const_on_rampSlab hh hUp (-R) R (stretchingGradient e)).mono_measure hM,
      (hLoc1 R hR).2.2.1⟩
  have h3 := weakDerivative_add_local (isOpen_graphTube hh).measurableSet h1 h2 hLoc2
  refine weakDerivative_congr h3 (Eventually.of_forall fun x => ?_)
    (Eventually.of_forall fun _ => rfl)
  simp [sub_eq_add_neg]

private theorem noSwirl_of_tubeRep {h : ℝ → ℝ} (hh : Continuous h)
    {hFinite : volume (unitSlab h 1) < (⊤ : ℝ≥0∞)} (uDist : TubeRep h hh hFinite) :
    ∀ᵐ x ∂volume.restrict (graphTube h), -x 1 * uDist.velocity x 0 + x 0 * uDist.velocity x 1 = 0 := by
  have hRotSwirl := energyVelocity_ae_equivariant hh hFinite uDist
  have hRotPres (θ : Real.Angle) : MeasurePreserving (rotation θ) (volume.restrict (graphTube h))
      (volume.restrict (graphTube h)) := by
    have hm := (rotation θ).measurePreserving.restrict_preimage (isOpen_graphTube hh).measurableSet
    have hPre : rotation θ ⁻¹' graphTube h = graphTube h := by
      ext x
      rw [mem_preimage]
      induction θ using Real.Angle.induction_on with
      | h φ =>
        rw [rotation_real]
        exact rotateCartesian_preserves_tube φ x
    rwa [hPre] at hm
  have hRefPres : MeasurePreserving reflection (volume.restrict (graphTube h))
      (volume.restrict (graphTube h)) := by
    have hm := reflection.measurePreserving.restrict_preimage (isOpen_graphTube hh).measurableSet
    have hPre : reflection ⁻¹' graphTube h = graphTube h := by
      ext x
      have hRefNorm : ‖WithLp.toLp 2 ![reflection x 0, reflection x 1]‖ =
          ‖WithLp.toLp 2 ![x 0, x 1]‖ := by
        have h1 : ‖reflection x‖ ^ 2 = ‖x‖ ^ 2 := by rw [reflection.norm_map x]
        have h2 : reflection x 2 = x 2 := rfl
        rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq] at h1
        rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
          EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
        simp only [Fin.sum_univ_three, Fin.sum_univ_two, Matrix.cons_val_zero,
          Matrix.cons_val_one, h2] at h1 ⊢
        linarith only [h1]
      have h2 : reflection x 2 = x 2 := rfl
      change ‖WithLp.toLp 2 ![reflection x 0, reflection x 1]‖ < h (reflection x 2) ↔
        ‖WithLp.toLp 2 ![x 0, x 1]‖ < h (x 2)
      rw [hRefNorm, h2]
    rwa [hPre] at hm
  have hMeasU : AEStronglyMeasurable uDist.velocity (volume.restrict (graphTube h)) := by
    have hCut (n : ℕ) : AEStronglyMeasurable uDist.velocity
        (volume.restrict (centeredCut (graphTube h) n)) := (uDist.memVelocity n).aestronglyMeasurable
    have hU : AEStronglyMeasurable uDist.velocity
        (volume.restrict (⋃ n : ℕ, centeredCut (graphTube h) n)) :=
      AEStronglyMeasurable.iUnion hCut
    rwa [iUnion_centeredCut (graphTube h)] at hU
  exact ae_noSwirl_of_equivariant hMeasU hRotPres hRefPres hRotSwirl.1 hRotSwirl.2

private theorem locallyH1_of_tubeRep_shift {h : ℝ → ℝ} (hh : Continuous h)
    (hUp : ∀ z, h z ≤ (11 / 10 : ℝ)) {hFinite : volume (unitSlab h 1) < (⊤ : ℝ≥0∞)}
    (uDist : TubeRep h hh hFinite) (e c₀ a b : ℝ) :
    MemLp (fun x => stretchingVelocity e x + (uDist.velocity x - c₀ • axialUnit)) 2
        (volume.restrict (rampSlab h (Icc a b))) ∧
      MemLp (fun x => stretchingGradient e + uDist.gradient x) 2
        (volume.restrict (rampSlab h (Icc a b))) := by
  have hDistLoc := tubeRep_locallyH1 hh uDist a b
  have hSv := memLp_stretchingVelocity_ramp hh hUp e a b
  have hConst := memLp_const_on_rampSlab hh hUp a b (c₀ • axialUnit)
  have hSa := memLp_const_on_rampSlab hh hUp a b (stretchingGradient e)
  exact ⟨hSv.add (hDistLoc.1.sub hConst), hSa.add hDistLoc.2⟩

private theorem strainL2_of_tubeRep_shift {h : ℝ → ℝ} (hh : Continuous h)
    {hFinite : volume (unitSlab h 1) < (⊤ : ℝ≥0∞)} (uDist : TubeRep h hh hFinite) (e : ℝ) :
    MemLp (fun x => strain ((stretchingGradient e + uDist.gradient x) - stretchingGradient e)) 2
      (volume.restrict (graphTube h)) := by
  have hEqS : (fun x => strain ((stretchingGradient e + uDist.gradient x) - stretchingGradient e)) =
      fun x => strain (uDist.gradient x) := by
    funext x; rw [add_sub_cancel_left]
  rw [hEqS]
  have hSae := AppA.Lemma02ZeroTrace.strainLp_ae (graphTube h) uDist.gradient
  have hSLp : MemLp (AppA.Lemma02ZeroTrace.strainLp (graphTube h) uDist.gradient) 2
      (volume.restrict (graphTube h)) :=
    Lp.memLp _
  exact hSLp.ae_eq hSae

private theorem isCapillarySolution_of_tubeRep {M T : ℝ} (hM : 1 ≤ M) {h : ℝ → ℝ}
    (hh : ContDiff ℝ 2 h) (hRadius : ∀ z, (9 / 10 : ℝ) ≤ h z ∧ h z ≤ 11 / 10)
    (hSlope : ∀ z, |deriv h z| ≤ 1 / 40) (hFlat : ∀ z ∉ Icc (-M) M, h z = 1)
    {hFinite : volume (unitSlab h 1) < (⊤ : ℝ≥0∞)} (uDist : TubeRep h hh.continuous hFinite)
    (pDist : invariantScalars hh.continuous)
    (hDiv : divergenceLp (graphTube h) uDist.gradient = 0)
    (hEq : ∀ v : TubeRep h hh.continuous hFinite,
      2 * ⟪strainCoordinates (graphTube h) uDist.gradient, strainCoordinates (graphTube h) v.gradient⟫_ℝ -
        ⟪(pDist : ScalarLp (graphTube h)), divergenceLp (graphTube h) v.gradient⟫_ℝ =
        ∫ q, ⟪physicalCapillaryLoad T h q, radialTraceValue (wallJetOfRep v M) q⟫_ℝ
          ∂wallCutMeasure h (Icc (-M) M))
    (hL : MemLp (physicalCapillaryLoad T h) 2 (wallCutMeasure h (Icc (-M) M))) :
    ∃ c₀ : ℝ,
      IsCapillarySolution 1 T h
        (fun x => stretchingVelocity (backgroundStrain 1 T) x + (uDist.velocity x - c₀ • axialUnit))
        (fun x => stretchingGradient (backgroundStrain 1 T) + uDist.gradient x)
        (fun x => stretchingPressure 1 (backgroundStrain 1 T) + (pDist : ScalarLp (graphTube h)) x) := by
  have hLo (z : ℝ) : (9 / 10 : ℝ) ≤ h z := (hRadius z).1
  have hUp (z : ℝ) : h z ≤ (11 / 10 : ℝ) := (hRadius z).2
  have hPos (z : ℝ) : 0 < h z := by linarith only [hLo z]
  have hDistWeak : WeakDerivative volume (graphTube h) uDist.velocity uDist.gradient :=
    tubeRep_weakDerivative hh.continuous uDist
  have hDistLoc : ∀ a b : ℝ, MemLp uDist.velocity 2 (volume.restrict (rampSlab h (Icc a b))) ∧
      MemLp uDist.gradient 2 (volume.restrict (rampSlab h (Icc a b))) :=
    tubeRep_locallyH1 hh.continuous uDist
  obtain ⟨m₀, hm₀Cont, hm₀AE⟩ := exists_continuous_sectionMean hh hLo hDistWeak hDistLoc
  refine ⟨m₀ 0, ?_⟩
  have hDivZero : ∀ᵐ x ∂volume.restrict (graphTube h), divergenceOf (uDist.gradient x) = 0 := by
    filter_upwards [divergenceLp_ae (graphTube h) uDist.gradient,
      Lp.coeFn_zero ℝ 2 (volume.restrict (graphTube h))] with x hx h0
    rw [← hx, hDiv]
    exact h0
  have hRotSwirl := energyVelocity_ae_equivariant hh.continuous hFinite uDist
  have hNoSwirl : ∀ᵐ x ∂volume.restrict (graphTube h),
      -x 1 * uDist.velocity x 0 + x 0 * uDist.velocity x 1 = 0 :=
    noSwirl_of_tubeRep hh.continuous uDist
  refine
    { straight := ⟨M + 1, fun z hz => hFlat z fun hIcc => by linarith only [abs_le.mpr hIcc, hz]⟩
      weakGradient := weakGradient_of_tubeRep_shift hh.continuous hUp uDist (backgroundStrain 1 T) (m₀ 0)
      locallyH1 := locallyH1_of_tubeRep_shift hh.continuous hUp uDist (backgroundStrain 1 T) (m₀ 0)
      strainL2 := strainL2_of_tubeRep_shift hh.continuous uDist (backgroundStrain 1 T)
      pressureL2 := by
        have hEqP : (fun x => (stretchingPressure 1 (backgroundStrain 1 T) + (pDist : ScalarLp (graphTube h)) x) -
            stretchingPressure 1 (backgroundStrain 1 T)) = fun x => (pDist : ScalarLp (graphTube h)) x := by
          funext x; ring
        rw [hEqP]
        exact Lp.memLp (pDist : ScalarLp (graphTube h))
      divergenceFree := by
        filter_upwards [hDivZero] with x hx
        simp only [divergenceOf, add_apply, PiLp.add_apply, Finset.sum_add_distrib]
        change divergenceOf (stretchingGradient (backgroundStrain 1 T)) + divergenceOf (uDist.gradient x) = 0
        rw [divergenceOf_stretchingGradient, hx, add_zero]
      axisymmetric := fun φ => by
        filter_upwards [hRotSwirl.1 (φ : Real.Angle)] with x hx
        have hS := stretchingVelocity_rotation (backgroundStrain 1 T) φ x
        have hA := axialUnit_rotation φ
        simp_rw [← rotation_real φ] at hS hA ⊢
        simp only [hS, hx, hA, map_add, map_sub, map_smul]
      swirlFree := by
        filter_upwards [hNoSwirl] with x hx
        have h0 : (stretchingVelocity (backgroundStrain 1 T) x + (uDist.velocity x - m₀ 0 • axialUnit)) 0 =
            stretchingVelocity (backgroundStrain 1 T) x 0 + uDist.velocity x 0 := by
          simp [axialUnit]
        have h1 : (stretchingVelocity (backgroundStrain 1 T) x + (uDist.velocity x - m₀ 0 • axialUnit)) 1 =
            stretchingVelocity (backgroundStrain 1 T) x 1 + uDist.velocity x 1 := by
          simp [axialUnit]
        rw [h0, h1]
        have hS := stretchingVelocity_swirlFree (backgroundStrain 1 T) x
        linarith only [hx, hS]
      weakTraction := fun φ hφ => tubeRep_weakTraction hM hh hRadius hSlope hFlat uDist pDist hEq hL hφ
      centralMean := by
        refine ⟨fun z => backgroundStrain 1 T * z + (m₀ z - m₀ 0),
          (continuous_const.mul continuous_id).add (hm₀Cont.sub continuous_const), by ring, ?_⟩
        filter_upwards [ae_integrableOn_sections_of_loc hh.continuous (fun a b => (hDistLoc a b).1),
          hm₀AE] with z hzInt hmz
        rw [sectionMean_stretching_add hPos (backgroundStrain 1 T) (m₀ 0) hzInt, hmz] }

private theorem isFixedForceSolution_of_tubeRep {M T : ℝ} (hM : 1 ≤ M) {h : ℝ → ℝ}
    (hh : ContDiff ℝ 2 h) (hRadius : ∀ z, (9 / 10 : ℝ) ≤ h z ∧ h z ≤ 11 / 10)
    (hSlope : ∀ z, |deriv h z| ≤ 1 / 40) (hFlat : ∀ z ∉ Icc (-M) M, h z = 1)
    {hFinite : volume (unitSlab h 1) < (⊤ : ℝ≥0∞)} (uDist : TubeRep h hh.continuous hFinite)
    (pDist : invariantScalars hh.continuous)
    (hDiv : divergenceLp (graphTube h) uDist.gradient = 0)
    (hEq : ∀ v : TubeRep h hh.continuous hFinite,
      2 * ⟪strainCoordinates (graphTube h) uDist.gradient, strainCoordinates (graphTube h) v.gradient⟫_ℝ -
        ⟪(pDist : ScalarLp (graphTube h)), divergenceLp (graphTube h) v.gradient⟫_ℝ =
        ∫ q, ⟪physicalCapillaryLoad T h q, radialTraceValue (wallJetOfRep v M) q⟫_ℝ
          ∂wallCutMeasure h (Icc (-M) M))
    (hL : MemLp (physicalCapillaryLoad T h) 2 (wallCutMeasure h (Icc (-M) M))) :
    ∃ (u : Cartesian → Cartesian) (A : Cartesian → Cartesian →L[ℝ] Cartesian) (p : Cartesian → ℝ),
      A = (fun x => stretchingGradient (backgroundStrain 1 T) + uDist.gradient x) ∧
      IsFixedForceSolution 1 T h u A p := by
  have hLo (z : ℝ) : (9 / 10 : ℝ) ≤ h z := (hRadius z).1
  have hPos (z : ℝ) : 0 < h z := by linarith only [hLo z]
  have hM₀ : 0 ≤ M := by linarith only [hM]
  let e := backgroundStrain 1 T
  have heVal : e = (T - 1) / 3 := by dsimp only [e, backgroundStrain]; ring
  obtain ⟨c₀, hCap⟩ := isCapillarySolution_of_tubeRep hM hh hRadius hSlope hFlat uDist pDist hDiv hEq hL
  let u : Cartesian → Cartesian := fun x => stretchingVelocity e x + (uDist.velocity x - c₀ • axialUnit)
  let A : Cartesian → Cartesian →L[ℝ] Cartesian := fun x => stretchingGradient e + uDist.gradient x
  let p : Cartesian → ℝ := fun x => stretchingPressure 1 e + (pDist : ScalarLp (graphTube h)) x
  have hSecStress := sectionalStress_eq_neg_correction_of_physical_weak_solution hh hRadius hSlope hM₀
    T hFlat uDist (pDist : ScalarLp (graphTube h)) hL hDiv fun w => by
      rw [hEq w]
      refine integral_congr_ae (hL.coeFn_toLp.mono fun q hq => ?_)
      exact congrArg (fun v => ⟪v, radialTraceValue (wallJetOfRep w M) q⟫_ℝ) hq.symm
  have hForceDist := totalAxialForce_ae_eq_of_weak_disturbance hh.continuous.measurable hPos T
    ((Lp.memLp (pDist : ScalarLp (graphTube h))).mono_measure (by rw [rampSlab_eq_graphTube]))
    ((Lp.memLp uDist.gradient).mono_measure (by rw [rampSlab_eq_graphTube])) hSecStress
  have hForce : ∀ᵐ z, (∫ y in Metric.ball (0 : Transverse) (h z), stressColumn p A (sectionPoint y z) 2) +
      2 * Real.pi * (h z / normalFactor h z) = Real.pi * T := by
    filter_upwards [hForceDist] with z hz
    have hPEq : (fun x => (pDist : ScalarLp (graphTube h)) x + (1 - (T - 1) / 3)) = p := by
      funext x; simp [p, stretchingPressure, heVal]; ring
    have hAEq : (fun x => uDist.gradient x + stretchGradient ((T - 1) / 3)) = A := by
      funext x; simp [A, stretchingGradient_eq_stretchGradient, heVal, add_comm]
    have hz' : totalAxialForce h p A z = Real.pi * T := by
      simpa only [hPEq, hAEq] using hz
    simpa only [totalAxialForce, Lemma06MatchedStress.diskStressFlux, mul_assoc] using hz'
  exact ⟨u, A, p, rfl, ⟨hCap, hForce⟩⟩

private theorem memLp_stretchingVelocity_on_rampSlab {h : ℝ → ℝ} (hh : Continuous h)
    (hUp : ∀ z, h z ≤ (11 / 10 : ℝ)) (e a b : ℝ) :
    MemLp (stretchingVelocity e) 2 (volume.restrict (rampSlab h (Icc a b))) := by
  have hSub : rampSlab h (Icc a b) ⊆ rampSlab h (Icc (-(max |a| |b| + 1)) (max |a| |b| + 1)) := by
    intro x hx
    refine ⟨⟨?_, ?_⟩, hx.2⟩
    · linarith only [hx.1.1, neg_le_abs a, le_abs_self a, le_max_left (|a|) (|b|)]
    · linarith only [hx.1.2, le_abs_self b, le_max_right (|a|) (|b|)]
  have hCont : Continuous (stretchingVelocity e) := by
    have hEq : stretchingVelocity e = fun x => stretchingGradient e x := rfl
    rw [hEq]
    exact (stretchingGradient e).continuous
  exact (Lemma03WeakUniqueness.memLp_continuous_on_boundedSlab hh.measurable
    (by positivity : (0 : ℝ) ≤ max |a| |b| + 1) hUp hCont).mono_measure
    (Measure.restrict_mono_set volume hSub)

private theorem measurePreserving_rotateCartesian_radiusSlab {h : ℝ → ℝ} (hh : Continuous h)
    (c φ : ℝ) :
    MeasurePreserving (rotateCartesian φ) (volume.restrict (radiusSlab h c))
      (volume.restrict (radiusSlab h c)) := by
  have hEq : rotateCartesian φ = rotation (φ : Real.Angle) := by
    funext x; exact (rotation_real φ x).symm
  rw [hEq]
  have hOpen : IsOpen (radiusSlab h c) :=
    (isOpen_Ioo.preimage (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous).inter
      (isOpen_graphTube hh)
  have hInv : ∀ x, rotation (φ : Real.Angle) x ∈ radiusSlab h c ↔ x ∈ radiusSlab h c := fun x => by
    have h2 : (rotation (φ : Real.Angle) x) 2 = x 2 := rfl
    have hTube : rotation (φ : Real.Angle) x ∈ graphTube h ↔ x ∈ graphTube h := by
      rw [rotation_real]
      exact rotateCartesian_preserves_tube φ x
    exact and_congr (by rw [h2]) hTube
  have hm := (rotation (φ : Real.Angle)).measurePreserving.restrict_preimage hOpen.measurableSet
  have hPre : rotation (φ : Real.Angle) ⁻¹' radiusSlab h c = radiusSlab h c := by
    ext x; exact hInv x
  rwa [hPre] at hm

private theorem distGradMem_of_isCapillarySolution {T : ℝ} {h : ℝ → ℝ}
    (hh : ContDiff ℝ 2 h) (hRadius : ∀ z, (9 / 10 : ℝ) ≤ h z ∧ h z ≤ 11 / 10)
    (hSlope : ∀ z, |deriv h z| ≤ 1 / 40) (hCurv : ∀ z, |h z * deriv (deriv h) z| ≤ 1 / 40)
    {v : Cartesian → Cartesian} {D : Cartesian → Cartesian →L[ℝ] Cartesian} {q : Cartesian → ℝ}
    (hv : IsCapillarySolution 1 T h v D q) :
    MemLp (fun x => D x - stretchingGradient (backgroundStrain 1 T)) 2 (volume.restrict (rampSlab h univ)) := by
  have hUp (z : ℝ) : h z ≤ (11 / 10 : ℝ) := (hRadius z).2
  let e := backgroundStrain 1 T
  obtain ⟨B, hB, hKorn⟩ := exists_uniform_physical_radiusSlab_Korn_bounds
  let wD : Cartesian → Cartesian := fun x => v x - stretchingVelocity e x
  let AD : Cartesian → Cartesian →L[ℝ] Cartesian := fun x => D x - stretchingGradient e
  have hStrainInt : IntegrableOn (fun x => strainDensity (AD x)) (rampSlab h univ) := by
    have hC := columns.comp_memLp' hv.strainL2
    rw [← rampSlab_eq_graphTube] at hC
    simpa only [IntegrableOn, Function.comp_apply, norm_columns_strain_sq] using
      (memLp_two_iff_integrable_sq_norm hC.aestronglyMeasurable).mp hC
  have hALocRad (c : ℝ) : MemLp AD 2 (volume.restrict (radiusSlab h c)) := by
    have hSub : radiusSlab h c ⊆ rampSlab h (Icc (c - 11 / 10) (c + 11 / 10)) := fun _ hx =>
      ⟨⟨by linarith only [hx.1.1, hUp c], by linarith only [hx.1.2, hUp c]⟩, hx.2⟩
    exact ((hv.locallyH1 (c - 11 / 10) (c + 11 / 10)).2.mono_measure
      (Measure.restrict_mono_set volume hSub)).sub
      (memLp_const_on_radiusSlab hh.continuous hUp c (stretchingGradient e))
  refine memLp_gradient_of_finite_strain_and_local_Korn hh.continuous.measurable hRadius hStrainInt
    hALocRad hB fun c => ?_
  have hSub : radiusSlab h c ⊆ rampSlab h (Icc (c - 11 / 10) (c + 11 / 10)) := fun _ hx =>
    ⟨⟨by linarith only [hx.1.1, hUp c], by linarith only [hx.1.2, hUp c]⟩, hx.2⟩
  have hSubG : radiusSlab h c ⊆ graphTube h := fun _ hx => hx.2
  have hMeasSub : volume.restrict (radiusSlab h c) ≤ volume.restrict (graphTube h) :=
    Measure.restrict_mono_set volume hSubG
  have hwMem : MemLp wD 2 (volume.restrict (radiusSlab h c)) :=
    ((hv.locallyH1 (c - 11 / 10) (c + 11 / 10)).1.mono_measure
      (Measure.restrict_mono_set volume hSub)).sub
      ((memLp_stretchingVelocity_on_rampSlab hh.continuous hUp e (c - 11 / 10) (c + 11 / 10)).mono_measure
        (Measure.restrict_mono_set volume hSub))
  have hWeakRad : WeakDerivative volume (radiusSlab h c) wD AD :=
    weakDerivative_sub (AppA.Lemma03EndExtension.weakDerivative_restrict hSubG hv.weakGradient)
      (stretchingVelocity_weakDerivative e (radiusSlab h c))
      ((hv.locallyH1 (c - 11 / 10) (c + 11 / 10)).1.mono_measure (Measure.restrict_mono_set volume hSub))
      ((memLp_stretchingVelocity_on_rampSlab hh.continuous hUp e (c - 11 / 10) (c + 11 / 10)).mono_measure
        (Measure.restrict_mono_set volume hSub))
      (((hv.locallyH1 (c - 11 / 10) (c + 11 / 10)).2).mono_measure (Measure.restrict_mono_set volume hSub))
      (memLp_const_on_radiusSlab hh.continuous hUp c (stretchingGradient e))
  have hRotRad (φ : ℝ) : ∀ᵐ x ∂volume.restrict (radiusSlab h c),
      wD (rotateCartesian φ x) = rotateCartesian φ (wD x) := by
    filter_upwards [(hv.axisymmetric φ).filter_mono (ae_mono hMeasSub)] with x hx
    have hS := stretchingVelocity_rotation e φ x
    rw [← rotation_real φ] at hx hS ⊢
    simp only [wD, hx, hS]
    exact (map_sub (rotation (φ : Real.Angle)) _ _).symm
  have hSwirlRad : ∀ᵐ x ∂volume.restrict (radiusSlab h c),
      -x 1 * wD x 0 + x 0 * wD x 1 = 0 := by
    filter_upwards [hv.swirlFree.filter_mono (ae_mono hMeasSub)] with x hx
    have hS := stretchingVelocity_swirlFree e x
    have h0 : wD x 0 = v x 0 - stretchingVelocity e x 0 := rfl
    have h1 : wD x 1 = v x 1 - stretchingVelocity e x 1 := rfl
    rw [h0, h1]
    linarith only [hx, hS]
  obtain ⟨_, _, _, _, hGradBd⟩ := hKorn h c hh hRadius hSlope hCurv wD AD hwMem (hALocRad c)
    hWeakRad hRotRad hSwirlRad
  exact hGradBd

private theorem uniqueness_of_isCapillarySolution {T : ℝ} {h : ℝ → ℝ}
    (hh : ContDiff ℝ 2 h) (hRadius : ∀ z, (9 / 10 : ℝ) ≤ h z ∧ h z ≤ 11 / 10)
    (hSlope : ∀ z, |deriv h z| ≤ 1 / 40) (hCurv : ∀ z, |h z * deriv (deriv h) z| ≤ 1 / 40)
    {u : Cartesian → Cartesian} {A : Cartesian → Cartesian →L[ℝ] Cartesian} {p : Cartesian → ℝ}
    (hu : IsCapillarySolution 1 T h u A p)
    {u' : Cartesian → Cartesian} {A' : Cartesian → Cartesian →L[ℝ] Cartesian} {p' : Cartesian → ℝ}
    (hu' : IsCapillarySolution 1 T h u' A' p') :
    u' =ᵐ[volume.restrict (graphTube h)] u ∧
      A' =ᵐ[volume.restrict (graphTube h)] A ∧
      p' =ᵐ[volume.restrict (graphTube h)] p := by
  have hh₁ : ContDiff ℝ 1 h := hh.of_le (by norm_num)
  have hLo (z : ℝ) : (9 / 10 : ℝ) ≤ h z := (hRadius z).1
  have hUp (z : ℝ) : h z ≤ (11 / 10 : ℝ) := (hRadius z).2
  have hPos (z : ℝ) : 0 < h z := by linarith only [hLo z]
  let e := backgroundStrain 1 T
  let w₁ : Cartesian → Cartesian := fun x => u' x - stretchingVelocity e x
  let A₁ : Cartesian → Cartesian →L[ℝ] Cartesian := fun x => A' x - stretchingGradient e
  let p₁ : Cartesian → ℝ := fun x => p' x - stretchingPressure 1 e
  let w₂ : Cartesian → Cartesian := fun x => u x - stretchingVelocity e x
  let A₂ : Cartesian → Cartesian →L[ℝ] Cartesian := fun x => A x - stretchingGradient e
  let p₂ : Cartesian → ℝ := fun x => p x - stretchingPressure 1 e
  obtain ⟨B, hB, hKorn⟩ := exists_uniform_physical_radiusSlab_Korn_bounds
  have hA₁Mem : MemLp A₁ 2 (volume.restrict (rampSlab h univ)) :=
    distGradMem_of_isCapillarySolution hh hRadius hSlope hCurv hu'
  have hA₂Mem : MemLp A₂ 2 (volume.restrict (rampSlab h univ)) :=
    distGradMem_of_isCapillarySolution hh hRadius hSlope hCurv hu
  have hp₁Mem : MemLp p₁ 2 (volume.restrict (rampSlab h univ)) := by
    rw [rampSlab_eq_graphTube]; exact hu'.pressureL2
  have hp₂Mem : MemLp p₂ 2 (volume.restrict (rampSlab h univ)) := by
    rw [rampSlab_eq_graphTube]; exact hu.pressureL2
  have hDiffGrad : WeakDerivative volume (rampSlab h univ) (w₁ - w₂) (A₁ - A₂) := by
    have hSubW : w₁ - w₂ = u' - u := by funext x; simp [w₁, w₂]
    have hSubA : A₁ - A₂ = A' - A := by funext x; simp [A₁, A₂]
    rw [hSubW, hSubA, rampSlab_eq_graphTube]
    exact weakDerivative_sub_local (isOpen_graphTube hh.continuous).measurableSet
      hu'.weakGradient hu.weakGradient fun R _ => by
        have hSub : graphTube h ∩ Metric.closedBall 0 R ⊆ rampSlab h (Icc (-R) R) := by
          intro x hx
          have hx2 : |x 2| ≤ R := by
            calc |x 2| = ‖x 2‖ := (Real.norm_eq_abs _).symm
              _ ≤ ‖x‖ := PiLp.norm_apply_le x 2
              _ ≤ R := mem_closedBall_zero_iff.mp hx.2
          exact ⟨abs_le.mp hx2, hx.1⟩
        have hM := Measure.restrict_mono_set volume hSub
        exact ⟨(hu'.locallyH1 (-R) R).1.mono_measure hM, (hu.locallyH1 (-R) R).1.mono_measure hM,
          (hu'.locallyH1 (-R) R).2.mono_measure hM, (hu.locallyH1 (-R) R).2.mono_measure hM⟩
  have hwDiffMem (R : ℝ) (_ : 0 < R) :
      MemLp (w₁ - w₂) 2 (volume.restrict (rampSlab h (Icc (-R) R))) := by
    have hSubW : w₁ - w₂ = u' - u := by funext x; simp [w₁, w₂]
    rw [hSubW]
    exact (hu'.locallyH1 (-R) R).1.sub (hu.locallyH1 (-R) R).1
  have hDivDiff : ∀ᵐ x ∂volume.restrict (rampSlab h univ), divergenceOf (A₁ x) = divergenceOf (A₂ x) := by
    rw [rampSlab_eq_graphTube]
    filter_upwards [hu'.divergenceFree, hu.divergenceFree] with x h1 h2
    simp only [A₁, A₂, divergenceOf, sub_apply, PiLp.sub_apply, Finset.sum_sub_distrib]
    change divergenceOf (A' x) - divergenceOf (stretchingGradient e) =
      divergenceOf (A x) - divergenceOf (stretchingGradient e)
    rw [h1, h2]
  have hWeakDiff (R : ℝ) (_ : 0 < R) :
      Lemma02TubeDecay.EndSupportedWeakTraction (rampSlab h (Icc (-R) R)) (-R) R (p₁ - p₂) (A₁ - A₂) := by
    have hpSub : p₁ - p₂ = p' - p := by funext x; simp [p₁, p₂]
    have hASub : A₁ - A₂ = A' - A := by funext x; simp [A₁, A₂]
    rw [hpSub, hASub]
    refine endSupportedWeakTraction_of_isTubeTest_zero hh hPos ?_ ?_ ?_
    · intro c d
      have hpSub' : (fun x => p' x - p x) =
          fun x => (p' x - stretchingPressure 1 e) - (p x - stretchingPressure 1 e) := by
        funext x; ring
      change MemLp (fun x => p' x - p x) 2 (volume.restrict (rampSlab h (Icc c d)))
      rw [hpSub']
      have hSubG : volume.restrict (rampSlab h (Icc c d)) ≤ volume.restrict (graphTube h) :=
        Measure.restrict_mono_set volume fun _ hx => hx.2
      exact (hu'.pressureL2.sub hu.pressureL2).mono_measure hSubG
    · exact fun c d => (hu'.locallyH1 c d).2.sub (hu.locallyH1 c d).2
    · intro φ hφ
      have hStressSub (x : Cartesian) :
          frobeniusPairing (stress 1 (p' x - p x) (A' x - A x)) (fderiv ℝ φ x) =
            frobeniusPairing (stress 1 (p' x) (A' x)) (fderiv ℝ φ x) -
              frobeniusPairing (stress 1 (p x) (A x)) (fderiv ℝ φ x) := by
        rw [stress_sub, frobeniusPairing_sub_left]
      obtain ⟨_, hGradφMem⟩ := isTubeTest_memLp hh.continuous hUp hφ
      let eB := backgroundStrain 1 T
      have hStressMem {q : Cartesian → ℝ} {D : Cartesian → Cartesian →L[ℝ] Cartesian}
          (hq : MemLp (fun x => q x - stretchingPressure 1 eB) 2 (volume.restrict (graphTube h)))
          (hD : MemLp (fun x => D x - stretchingGradient eB) 2 (volume.restrict (graphTube h))) :
          Integrable (fun x => frobeniusPairing (stress 1 (q x) (D x)) (fderiv ℝ φ x))
            (volume.restrict (graphTube h)) := by
        have hDistInt := integrable_frobeniusPairing_on
          (memLp_stress (η := 1) hD hq) hGradφMem
        have hBgInt := integrable_stretchStress_fderiv hh.continuous hUp eB hφ hGradφMem
        have hSum : (fun x => frobeniusPairing (stress 1 (q x) (D x)) (fderiv ℝ φ x)) =
            (fun x => frobeniusPairing (stretchStress 1 eB) (fderiv ℝ φ x) +
              frobeniusPairing (stress 1 (q x - stretchingPressure 1 eB) (D x - stretchingGradient eB))
                (fderiv ℝ φ x)) := by
          funext x
          have hSA : stress 1 (q x) (D x) = stretchStress 1 eB +
              stress 1 (q x - stretchingPressure 1 eB) (D x - stretchingGradient eB) := by
            have h1 : stretchingPressure 1 eB + (q x - stretchingPressure 1 eB) = q x := by ring
            have h2 : stretchingGradient eB + (D x - stretchingGradient eB) = D x := by abel
            have hS := stress_add (stretchingPressure 1 eB) (q x - stretchingPressure 1 eB)
              (stretchingGradient eB) (D x - stretchingGradient eB)
            rw [h1, h2, stress_stretching_eq eB] at hS
            exact hS
          rw [hSA, frobeniusPairing_add_left]
        rw [hSum]
        exact hBgInt.add hDistInt
      have hInt' := hStressMem hu'.pressureL2 (by rw [← rampSlab_eq_graphTube]; exact hA₁Mem)
      have hInt := hStressMem hu.pressureL2 (by rw [← rampSlab_eq_graphTube]; exact hA₂Mem)
      have hFunEq : (fun x => frobeniusPairing (stress 1 ((p' - p) x) ((A' - A) x)) (fderiv ℝ φ x)) =
          fun x => frobeniusPairing (stress 1 (p' x) (A' x)) (fderiv ℝ φ x) -
            frobeniusPairing (stress 1 (p x) (A x)) (fderiv ℝ φ x) :=
        funext hStressSub
      rw [hFunEq, integral_sub hInt' hInt, hu'.weakTraction φ hφ, hu.weakTraction φ hφ, sub_self]
  have hKornDiff (c : ℝ) : ∃ m : ℝ,
      IntegrableOn (fun x => ‖(w₁ - w₂) x - m • EuclideanSpace.single 2 1‖ ^ 2) (radiusSlab h c) ∧
      (∫ x in radiusSlab h c, ‖(w₁ - w₂) x - m • EuclideanSpace.single 2 1‖ ^ 2) ≤
        B * (∫ x in radiusSlab h c, strainDensity ((A₁ - A₂) x)) := by
    have hSubW : w₁ - w₂ = u' - u := by funext x; simp [w₁, w₂]
    have hSubA : A₁ - A₂ = A' - A := by funext x; simp [A₁, A₂]
    rw [hSubW, hSubA]
    have hSub : radiusSlab h c ⊆ rampSlab h (Icc (c - 11 / 10) (c + 11 / 10)) := fun _ hx =>
      ⟨⟨by linarith only [hx.1.1, hUp c], by linarith only [hx.1.2, hUp c]⟩, hx.2⟩
    have hSubG : radiusSlab h c ⊆ graphTube h := fun _ hx => hx.2
    have hMeasSub : volume.restrict (radiusSlab h c) ≤ volume.restrict (graphTube h) :=
      Measure.restrict_mono_set volume hSubG
    have hwRad : MemLp (u' - u) 2 (volume.restrict (radiusSlab h c)) :=
      ((hu'.locallyH1 (c - 11 / 10) (c + 11 / 10)).1.sub
        (hu.locallyH1 (c - 11 / 10) (c + 11 / 10)).1).mono_measure
        (Measure.restrict_mono_set volume hSub)
    have hARad : MemLp (A' - A) 2 (volume.restrict (radiusSlab h c)) :=
      ((hu'.locallyH1 (c - 11 / 10) (c + 11 / 10)).2.sub
        (hu.locallyH1 (c - 11 / 10) (c + 11 / 10)).2).mono_measure
        (Measure.restrict_mono_set volume hSub)
    have hWeakRad : WeakDerivative volume (radiusSlab h c) (u' - u) (A' - A) :=
      weakDerivative_sub (AppA.Lemma03EndExtension.weakDerivative_restrict hSubG hu'.weakGradient)
        (AppA.Lemma03EndExtension.weakDerivative_restrict hSubG hu.weakGradient)
        ((hu'.locallyH1 (c - 11 / 10) (c + 11 / 10)).1.mono_measure (Measure.restrict_mono_set volume hSub))
        ((hu.locallyH1 (c - 11 / 10) (c + 11 / 10)).1.mono_measure (Measure.restrict_mono_set volume hSub))
        ((hu'.locallyH1 (c - 11 / 10) (c + 11 / 10)).2.mono_measure (Measure.restrict_mono_set volume hSub))
        ((hu.locallyH1 (c - 11 / 10) (c + 11 / 10)).2.mono_measure (Measure.restrict_mono_set volume hSub))
    have hRotRad (φ : ℝ) : ∀ᵐ x ∂volume.restrict (radiusSlab h c),
        (u' - u) (rotateCartesian φ x) = rotateCartesian φ ((u' - u) x) := by
      filter_upwards [(hu'.axisymmetric φ).filter_mono (ae_mono hMeasSub),
        (hu.axisymmetric φ).filter_mono (ae_mono hMeasSub)] with x h1 h2
      rw [← rotation_real φ] at h1 h2 ⊢
      simp only [Pi.sub_apply, h1, h2]
      exact (map_sub (rotation (φ : Real.Angle)) _ _).symm
    have hSwirlRad : ∀ᵐ x ∂volume.restrict (radiusSlab h c),
        -x 1 * (u' - u) x 0 + x 0 * (u' - u) x 1 = 0 := by
      filter_upwards [hu'.swirlFree.filter_mono (ae_mono hMeasSub),
        hu.swirlFree.filter_mono (ae_mono hMeasSub)] with x h1 h2
      change -x 1 * (u' x 0 - u x 0) + x 0 * (u' x 1 - u x 1) = 0
      linarith only [h1, h2]
    obtain ⟨m, hmInt, hmBd, _, _⟩ := hKorn h c hh hRadius hSlope hCurv (u' - u) (A' - A)
      hwRad hARad hWeakRad hRotRad hSwirlRad
    exact ⟨m, hmInt, hmBd⟩
  obtain ⟨_, hPAE, m, hmAE⟩ := strain_pressure_ae_eq_of_homogeneous_difference hh₁ hRadius hSlope
    hDiffGrad hwDiffMem hp₁Mem hp₂Mem hA₁Mem hA₂Mem hDivDiff hWeakDiff hB hKornDiff
  have hpEq : p' =ᵐ[volume.restrict (graphTube h)] p := by
    rw [← rampSlab_eq_graphTube]
    filter_upwards [hPAE] with x hx
    change p' x - stretchingPressure 1 e = p x - stretchingPressure 1 e at hx
    linarith only [hx]
  have huDiffAE : ∀ᵐ x ∂volume.restrict (graphTube h), u' x - u x = m • axialUnit := by
    rw [← rampSlab_eq_graphTube]
    filter_upwards [hmAE] with x hx
    simpa only [w₁, w₂, sub_sub_sub_cancel_right, axialUnit] using hx
  have hAEq : A' =ᵐ[volume.restrict (graphTube h)] A := by
    have hConstWeak : WeakDerivative volume (graphTube h) (fun _ => m • axialUnit) (A' - A) := by
      refine weakDerivative_congr (weakDerivative_sub_local (isOpen_graphTube hh.continuous).measurableSet
        hu'.weakGradient hu.weakGradient fun R _ => by
          have hSub : graphTube h ∩ Metric.closedBall 0 R ⊆ rampSlab h (Icc (-R) R) := by
            intro x hx
            have hx2 : |x 2| ≤ R := by
              calc |x 2| = ‖x 2‖ := (Real.norm_eq_abs _).symm
                _ ≤ ‖x‖ := PiLp.norm_apply_le x 2
                _ ≤ R := mem_closedBall_zero_iff.mp hx.2
            exact ⟨abs_le.mp hx2, hx.1⟩
          have hM := Measure.restrict_mono_set volume hSub
          exact ⟨(hu'.locallyH1 (-R) R).1.mono_measure hM, (hu.locallyH1 (-R) R).1.mono_measure hM,
            (hu'.locallyH1 (-R) R).2.mono_measure hM, (hu.locallyH1 (-R) R).2.mono_measure hM⟩)
        huDiffAE EventuallyEq.rfl
    have hALoc (a b : ℝ) : MemLp (A' - A) 2 (volume.restrict (rampSlab h (Icc a b))) :=
      (hu'.locallyH1 a b).2.sub (hu.locallyH1 a b).2
    filter_upwards [weakDerivative_const_eq_zero_ae hh.continuous hConstWeak hALoc] with x hx
    exact sub_eq_zero.mp hx
  have hmZero : m = 0 := by
    obtain ⟨m', hm'Cont, hm'0, hm'AE⟩ := hu'.centralMean
    obtain ⟨mu, hmuCont, hmu0, hmuAE⟩ := hu.centralMean
    have hSliceAE : ∀ᵐ z ∂(volume : Measure ℝ), ∀ᵐ y ∂(volume.restrict (Metric.ball (0 : Transverse) (h z))),
        u' (sectionPoint y z) - u (sectionPoint y z) = m • axialUnit := by
      let μ := (volume : Measure Transverse).prod (volume : Measure ℝ)
      let cs := (AppA.Lemma03AffineTransport.cartesianSplit (Fin.last 2)).toHomeomorph.toMeasurableEquiv
      have hMP := (AppA.Lemma03AffineTransport.measurePreserving_cartesianSplit (Fin.last 2)).symm cs
      have hTubeAe : ∀ᵐ x ∂(volume : Measure Cartesian), x ∈ graphTube h →
          u' x - u x = m • axialUnit :=
        (ae_restrict_iff' (isOpen_graphTube hh.continuous).measurableSet).1 huDiffAE
      have hOnProd : ∀ᵐ q ∂μ, sectionPoint q.1 q.2 ∈ graphTube h →
          u' (sectionPoint q.1 q.2) - u (sectionPoint q.1 q.2) = m • axialUnit := by
        have hComp := hMP.quasiMeasurePreserving.ae hTubeAe
        have hCs : ∀ p : Transverse × ℝ, cs.symm p = sectionPoint p.1 p.2 := cartesianSplit_last_symm
        simpa only [hCs] using hComp
      have hSwap : ∀ᵐ q ∂((volume : Measure ℝ).prod (volume : Measure Transverse)),
          sectionPoint q.2 q.1 ∈ graphTube h →
          u' (sectionPoint q.2 q.1) - u (sectionPoint q.2 q.1) = m • axialUnit :=
        Measure.measurePreserving_swap.quasiMeasurePreserving.ae hOnProd
      filter_upwards [Measure.ae_ae_of_ae_prod hSwap] with z hz
      exact (ae_restrict_iff' measurableSet_ball).2 (hz.mono fun y hy hyBall =>
        hy ((sectionPoint_mem_tube_iff.2 hyBall).2))
    have hDiffSection : ∀ᵐ z ∂(volume : Measure ℝ), m' z - mu z = m := by
      filter_upwards [ae_integrableOn_sections_of_loc hh.continuous (fun a b => (hu.locallyH1 a b).1),
        ae_integrableOn_sections_of_loc hh.continuous (fun a b => (hu'.locallyH1 a b).1),
        hm'AE, hmuAE, hSliceAE] with z hIntu hIntu' hz' hz hSl
      rw [← hz', ← hz]
      exact sectionMean_sub_eq hPos hIntu hIntu' hSl
    have h0 := congrFun (Measure.eq_of_ae_eq hDiffSection (hm'Cont.sub hmuCont) continuous_const) 0
    linarith only [hm'0, hmu0, h0]
  have huEq : u' =ᵐ[volume.restrict (graphTube h)] u := by
    filter_upwards [huDiffAE] with x hx
    rw [hmZero, zero_smul] at hx
    exact sub_eq_zero.mp hx
  exact ⟨huEq, hAEq, hpEq⟩

theorem result : Lemma03Statement.statement := by
  obtain ⟨C₀, hC₀, hCap⟩ := exists_capillary_perturbation_energy
  obtain ⟨B, hB, hKorn⟩ := exists_physicalSlabKornEstimates
  refine ⟨C₀, hC₀, fun M T h hM hh hRadius hSlope hCurv hFlat => ?_⟩
  have hh₁ : ContDiff ℝ 1 h := hh.of_le (by norm_num)
  have hLo (z : ℝ) : (9 / 10 : ℝ) ≤ h z := (hRadius z).1
  have hUp (z : ℝ) : h z ≤ (11 / 10 : ℝ) := (hRadius z).2
  have hM₀ : 0 ≤ M := by linarith only [hM]
  have hFinite : volume (unitSlab h 1) < (⊤ : ℝ≥0∞) :=
    unitSlab_measure_lt_top_of_bounded_height (by positivity) (show (0 : ℝ) ≤ 11 / 10 by norm_num) hUp
  have hδ1 : ∀ z, |h z - 1| ≤ 1 ∧ |deriv h z| ≤ 1 ∧ |deriv (deriv h) z| ≤ 1 := fun z =>
    ⟨abs_le.mpr ⟨by linarith only [hLo z], by linarith only [hUp z]⟩,
      (hSlope z).trans (by norm_num),
      (secondDeriv_le_of_mul_le hLo hCurv z).trans (by norm_num)⟩
  obtain ⟨uDist, pDist, hDiv1, hEq1, _, _⟩ := hCap T hM hh hFinite hRadius hSlope hCurv hδ1 hFlat
  have hL : MemLp (physicalCapillaryLoad T h) 2 (wallCutMeasure h (Icc (-M) M)) :=
    memLp_physicalCapillaryLoad T hM₀ hh hRadius hSlope hδ1
  obtain ⟨u, A, p, hAEq, hFixed⟩ :=
    isFixedForceSolution_of_tubeRep hM hh hRadius hSlope hFlat uDist pDist hDiv1 hEq1 hL
  refine ⟨u, A, p, hFixed,
    fun u' A' p' hCapSol => uniqueness_of_isCapillarySolution hh hRadius hSlope hCurv hFixed.toIsCapillarySolution hCapSol,
    fun δ hδ => ?_⟩
  obtain ⟨uδ, pδ, hDivδ, hEqδ, _, hBoundδ⟩ := hCap T hM hh hFinite hRadius hSlope hCurv hδ hFlat
  have hStrainEq := (physical_energy_solution_unique_modulo_axial_translation hh₁ hRadius hSlope hB
    (hKorn h hh hFinite hRadius hSlope hCurv) uDist uδ pDist pδ (hDiv1.trans hDivδ.symm)
    fun v => (hEq1 v).trans (hEqδ v).symm).1
  have hIntEq : (∫ x in graphTube h, strainDensity (A x - stretchingGradient (backgroundStrain 1 T))) =
      ∫ x in graphTube h, strainDensity (uδ.gradient x) := by
    apply integral_congr_ae
    filter_upwards [hStrainEq] with x hx
    simp only [hAEq, add_sub_cancel_left]
    rw [← norm_columns_strain_sq, ← norm_columns_strain_sq]
    exact congrArg (fun M => ‖columns M‖ ^ 2) hx
  rw [hIntEq, strain_energy_eq_sq_norm uδ, Real.sqrt_sq (norm_nonneg _)]
  refine hBoundδ.trans_eq ?_
  have hM1 : 0 ≤ 1 + M := by linarith only [hM]
  have hPow : (1 + M) * Real.sqrt (1 + M) = (1 + M) ^ ((3 : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, show (3 : ℝ) / 2 = 1 + (1 / 2 : ℝ) by norm_num, Real.rpow_add (by linarith only [hM]),
      Real.rpow_one]
  rw [hPow]

end

end DropFormation.Manuscript.AppC.Lemma03