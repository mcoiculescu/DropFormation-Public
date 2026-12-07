import DropFormation.Definitions.Stokes
import DropFormation.Definitions.TubeGeometryLemmas
import DropFormation.Manuscript.AppA.Lemma05Statement
import DropFormation.Manuscript.AppB.Lemma01LateralMeasure
import DropFormation.Manuscript.AppB.Lemma01OrthogonalAction
import DropFormation.Manuscript.AppB.Lemma01PolarAverage
import DropFormation.Manuscript.AppB.Lemma01Statement
import DropFormation.Manuscript.AppB.Lemma01WeakSymmetry
import DropFormation.Manuscript.AppB.ScreenedWeakBalance
import DropFormation.Manuscript.AppB.ScreenedWeight
import DropFormation.Manuscript.AppB.ScreenedWeightIntegral
import DropFormation.Manuscript.AppC.Lemma02Stress
import DropFormation.Manuscript.AppC.Lemma03WallPolar
import DropFormation.Manuscript.AppC.Prop01GraphBoundary
import DropFormation.Manuscript.AppF.Lemma03ComparisonIdentities
import DropFormation.Manuscript.AppF.Lemma03Statement
import DropFormation.Manuscript.AppF.Lemma03WindowEnergyForm
import DropFormation.Manuscript.S02.Prop01
import DropFormation.Manuscript.S02.Prop01Balance
import DropFormation.Manuscript.S02.Prop01Normalization
import DropFormation.Manuscript.S07.Prop01AxialTranslation
import DropFormation.Manuscript.S08.ParameterDilation
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Frame reduction, comparison difference weak balance, and screened energy identity for Lemma F.3

Reduces a general periodic `ClassicalStokes 1 1` slice to the local frame `radiusFrame`
at scale `ρ` centered at `Z`, establishes the self-contained cylindrical stress integration
by parts identity for compactly supported `C¹` test fields on the closed tube, proves
the slice axial force and residual cancellations, and passes to the global screened energy
identity for `screeningWeight b μ z₀`.
-/

namespace DropFormation.Manuscript.AppF.Lemma03WeakBalance

open Bornology ContinuousLinearMap Filter MeasureTheory Set Topology
open scoped BigOperators ContDiff ENNReal InnerProductSpace Interval Pointwise Topology

open DropFormation.Manuscript.AppA.Lemma05Statement (tubeWallPoint tubeWallPairing)
open DropFormation.Manuscript.AppB.Lemma01WeakSymmetry (lateralAreaDensity)
open DropFormation.Manuscript.AppB.Lemma01LateralMeasure (lateralMeasure)
open DropFormation.Manuscript.AppB.Lemma01OrthogonalAction (angleHaar)
open DropFormation.Manuscript.AppB.Lemma01PolarAverage (wallPoint wallPoint_eq)
open DropFormation.Manuscript.AppB.ScreenedWeakBalance (axialDrift axialStressColumn comovingField comovingField_eq)
open DropFormation.Manuscript.AppB.ScreenedWeight
  (naturalCoordinate screeningWeight hasDerivAt_naturalCoordinate
    abs_deriv_screeningWeight)
open DropFormation.Manuscript.AppC.Lemma02RampCancellation (rampSlab)
open DropFormation.Manuscript.AppC.Lemma02Stress
  (frobeniusPairing gradientDensity strainDensity)
open DropFormation.Manuscript.AppC.Lemma03WallPolar (radialLift)
open DropFormation.Manuscript.AppC.Prop01GraphBoundary
  (normalFactor normalFactor_pos wallDensity wallDensity_eq wallNormal_liftCircle)
open DropFormation.Manuscript.AppF.Lemma03ComparisonField
  (compDrift compPressure compVelocity compVelocityDeriv contDiff_compPressure
    contDiff_compVelocity contDiff_evalZ div_compVelocity evalZ evalZ_periodic
    fderiv_compVelocity iota periodic_compPressure periodic_comoving_compVelocity
    periodic_fderiv_compVelocity)
open DropFormation.Manuscript.AppF.Lemma03ComparisonIdentities
  (axMom_slice0_jetRange axMom_slice2_jetRange axialStressColumn_comp_disc compMomentumResidual
    compMomentumResidual_eq compTractionResidual compTractionResidual_eq curvatureReal
    radMom_slice1_jetRange radMom_slice3_jetRange wallNormal)
open DropFormation.Manuscript.AppF.Lemma03WindowEnergyForm (naturalDistance radiusFrame)
open DropFormation.Manuscript.AppF.Lemma03Statement (windowVelocity)
open DropFormation.Manuscript.S02.Prop01Balance
  (axialForce axialForce_eq axialSectionIntegral sectionFlux sectionFlux_integral_eq_zero
    sectionFlux_periodic sectionPoint)
open DropFormation.Manuscript.S02.Prop01Normalization
  (integral_sectionFlux_eq_integral_fundamentalTube)
open DropFormation.Manuscript.S07.Prop01AxialTranslation
  (axialTranslate contDiff_axialTranslate liftCircle_axialTranslate)
open DropFormation.Manuscript.S08.ParameterDilation
  (classicalStokes_scaled curvature_scaledRadius deriv_scaledRadius fderivWithin_dilated
    liftCircle_scaledRadius liftField_scaledPressure liftField_scaledVelocity
    mem_liftedClosedTube_scaledRadius_iff mem_liftedTube_scaledRadius_iff
    outwardNormal_scaledRadius scaledPressure scaledRadius scaledVelocity stress_dilated)

noncomputable section

private def eAxial : Cartesian := EuclideanSpace.single (2 : Fin 3) (1 : ℝ)

private theorem mem_liftedTube_iff {L : ℝ} {h : AddCircle L → ℝ} (hp : ∀ z, 0 < h z) {x : Cartesian} :
    x ∈ liftedTube h ↔ ‖(periodicProjection L x).1‖ < liftCircle L h (x 2) := by
  change periodicProjection L x ∈ tube h ↔ _
  rw [mem_tube_iff]
  · have hSq : ‖(periodicProjection L x).1‖ ^ 2 =
        ((periodicProjection L x).1 0) ^ 2 + ((periodicProjection L x).1 1) ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    change ((periodicProjection L x).1 0) ^ 2 + ((periodicProjection L x).1 1) ^ 2 <
        liftCircle L h (x 2) ^ 2 ↔ _
    rw [← hSq]
    exact sq_lt_sq₀ (norm_nonneg _) (hp _).le
  · exact hp _

private theorem mem_liftedClosedTube_of_mem_liftedSurface {L : ℝ} {h : AddCircle L → ℝ}
    {x : Cartesian} (hx : x ∈ liftedSurface h) : x ∈ liftedClosedTube h := by
  change periodicProjection L x ∈ closure (tube h)
  rw [closure_eq_self_union_frontier]
  exact Or.inr hx

/-! ### Coordinate Fubini between `Cartesian` and `ℝ × Transverse` -/

noncomputable def axialTransverse : Cartesian ≃ᵐ ℝ × Transverse :=
  ((MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm.trans
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) (Fin.last 2))).trans
    ((MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)))

theorem measurePreserving_axialTransverse : MeasurePreserving axialTransverse := by
  have hprod :
      MeasurePreserving
        ((MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.toLp 2 (Fin 2 → ℝ))) :=
    (MeasurePreserving.id volume).prod (PiLp.volume_preserving_toLp (Fin 2))
  exact hprod.comp
    ((volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) (Fin.last 2)).comp
      (PiLp.volume_preserving_ofLp (Fin 3)))

theorem axialTransverse_symm_apply (z : ℝ) (y : Transverse) :
    axialTransverse.symm (z, y) = sectionPoint y z := by
  ext i
  fin_cases i <;> rfl

theorem axialTransverse_apply (x : Cartesian) :
    axialTransverse x = (x 2, WithLp.toLp 2 ![x 0, x 1]) := by
  apply Prod.ext
  · rfl
  · ext i
    fin_cases i <;> rfl

/-! ### Wall measure on `ℝ × Real.Angle` and Haar integral conversion -/

/-- Global lateral wall measure on `ℝ × Real.Angle` for a smooth positive profile `b`. -/
def globalWallMeasure (b : ℝ → ℝ) : Measure (ℝ × Real.Angle) :=
  (volume.withDensity (fun z => ENNReal.ofReal (lateralAreaDensity b z))).prod angleHaar

theorem globalWallMeasure_restrict_Ioo (b : ℝ → ℝ) (a : ℝ) :
    (globalWallMeasure b).restrict (Ioo (-a) a ×ˢ univ) = lateralMeasure b a := by
  unfold globalWallMeasure lateralMeasure
    AppB.Lemma01LateralMeasure.lateralAxialMeasure
  rw [← Measure.prod_restrict,
    ← restrict_withDensity measurableSet_Ioo,
    Measure.restrict_univ]

theorem angleHaar_integral_eq_interval {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : Real.Angle → E) :
    (∫ θ in (0 : ℝ)..(2 * Real.pi), f (θ : Real.Angle)) =
      (2 * Real.pi) • ∫ θ : Real.Angle, f θ ∂angleHaar := by
  have : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  rw [intervalIntegral.integral_of_le Real.two_pi_pos.le]
  let g : AddCircle (2 * Real.pi) → E := f
  have hPre : (∫ θ in Ioc (0 : ℝ) (2 * Real.pi), g (θ : AddCircle (2 * Real.pi))) =
      ∫ c : AddCircle (2 * Real.pi), g c := by
    simpa only [zero_add] using AddCircle.integral_preimage (2 * Real.pi) 0 g
  change (∫ θ in Ioc (0 : ℝ) (2 * Real.pi), g (θ : AddCircle (2 * Real.pi))) = _
  rw [hPre, AddCircle.volume_eq_smul_haarAddCircle (T := 2 * Real.pi), integral_smul_measure,
    ENNReal.toReal_ofReal Real.two_pi_pos.le]
  rfl

theorem integral_Ico_angleHaar_eq_interval {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : Real.Angle → E) :
    (∫ θ in Ico (0 : ℝ) (2 * Real.pi), f (θ : Real.Angle)) =
      (2 * Real.pi) • ∫ θ : Real.Angle, f θ ∂angleHaar := by
  rw [Measure.restrict_congr_set Ico_ae_eq_Ioc, ← intervalIntegral.integral_of_le Real.two_pi_pos.le]
  exact angleHaar_integral_eq_interval f

/-! ### Axial translation and scale reduction of `ClassicalStokes 1 1` -/

/-- Axial translation of a periodic velocity/pressure field. -/
def shiftPeriodic {L : ℝ} {E : Type*} (s : ℝ) (f : PeriodicSpace L → E) : PeriodicSpace L → E :=
  fun x => f (x.1, x.2 + (s : AddCircle L))

theorem liftField_shiftPeriodic {L : ℝ} {E : Type*} (s : ℝ) (f : PeriodicSpace L → E)
    (x : Cartesian) :
    liftField L (shiftPeriodic s f) x = liftField L f (x + s • eAxial) := by
  change f (WithLp.toLp 2 ![x 0, x 1], (x 2 : AddCircle L) + (s : AddCircle L)) =
    f (WithLp.toLp 2 ![(x + s • eAxial) 0, (x + s • eAxial) 1],
      ((x + s • eAxial) 2 : AddCircle L))
  congr 1
  apply Prod.ext
  · ext i
    fin_cases i <;> simp [eAxial, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  · simp [eAxial, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]

theorem mem_tube_axialTranslate_iff {L : ℝ} (s : ℝ) (h : AddCircle L → ℝ) (x : PeriodicSpace L) :
    x ∈ tube (axialTranslate s h) ↔ (x.1, x.2 + (s : AddCircle L)) ∈ tube h := Iff.rfl

theorem mem_surface_axialTranslate_iff {L : ℝ} (s : ℝ) {h : AddCircle L → ℝ}
    (hc : Continuous h) (hp : ∀ z, 0 < h z) (x : PeriodicSpace L) :
    x ∈ surface (axialTranslate s h) ↔ (x.1, x.2 + (s : AddCircle L)) ∈ surface h := by
  have hc' : Continuous (axialTranslate s h) := hc.comp (continuous_id.add continuous_const)
  have hp' : ∀ z, 0 < axialTranslate s h z := fun z => hp _
  rw [surface_eq_radiusGraph hc' hp', surface_eq_radiusGraph hc hp]
  rfl

theorem mem_closedTube_axialTranslate_iff {L : ℝ} (s : ℝ) {h : AddCircle L → ℝ}
    (hc : Continuous h) (hp : ∀ z, 0 < h z) (x : PeriodicSpace L) :
    x ∈ closure (tube (axialTranslate s h)) ↔
      (x.1, x.2 + (s : AddCircle L)) ∈ closure (tube h) := by
  simp only [closure_eq_self_union_frontier, Set.mem_union]
  exact or_congr (mem_tube_axialTranslate_iff s h x)
    (mem_surface_axialTranslate_iff s hc hp x)

theorem mem_liftedTube_axialTranslate_iff {L : ℝ} (s : ℝ) (h : AddCircle L → ℝ)
    (x : Cartesian) :
    x ∈ liftedTube (axialTranslate s h) ↔ x + s • eAxial ∈ liftedTube h := by
  change periodicProjection L x ∈ tube (axialTranslate s h) ↔
    periodicProjection L (x + s • eAxial) ∈ tube h
  have hproj : periodicProjection L (x + s • eAxial) =
      ((periodicProjection L x).1, (periodicProjection L x).2 + (s : AddCircle L)) := by
    apply Prod.ext
    · ext i; fin_cases i <;> simp [periodicProjection, eAxial, PiLp.add_apply, PiLp.smul_apply]
    · simp [periodicProjection, eAxial, PiLp.add_apply, PiLp.smul_apply]
  rw [hproj]
  rfl

theorem mem_liftedSurface_axialTranslate_iff {L : ℝ} (s : ℝ) {h : AddCircle L → ℝ}
    (hc : Continuous h) (hp : ∀ z, 0 < h z) (x : Cartesian) :
    x ∈ liftedSurface (axialTranslate s h) ↔ x + s • eAxial ∈ liftedSurface h := by
  change periodicProjection L x ∈ surface (axialTranslate s h) ↔
    periodicProjection L (x + s • eAxial) ∈ surface h
  have hproj : periodicProjection L (x + s • eAxial) =
      ((periodicProjection L x).1, (periodicProjection L x).2 + (s : AddCircle L)) := by
    apply Prod.ext
    · ext i; fin_cases i <;> simp [periodicProjection, eAxial, PiLp.add_apply, PiLp.smul_apply]
    · simp [periodicProjection, eAxial, PiLp.add_apply, PiLp.smul_apply]
  rw [hproj]
  exact mem_surface_axialTranslate_iff s hc hp (periodicProjection L x)

theorem mem_liftedClosedTube_axialTranslate_iff {L : ℝ} (s : ℝ) {h : AddCircle L → ℝ}
    (hc : Continuous h) (hp : ∀ z, 0 < h z) (x : Cartesian) :
    x ∈ liftedClosedTube (axialTranslate s h) ↔ x + s • eAxial ∈ liftedClosedTube h := by
  change periodicProjection L x ∈ closure (tube (axialTranslate s h)) ↔
    periodicProjection L (x + s • eAxial) ∈ closure (tube h)
  have hproj : periodicProjection L (x + s • eAxial) =
      ((periodicProjection L x).1, (periodicProjection L x).2 + (s : AddCircle L)) := by
    apply Prod.ext
    · ext i; fin_cases i <;> simp [periodicProjection, eAxial, PiLp.add_apply, PiLp.smul_apply]
    · simp [periodicProjection, eAxial, PiLp.add_apply, PiLp.smul_apply]
  rw [hproj]
  exact mem_closedTube_axialTranslate_iff s hc hp (periodicProjection L x)

private theorem contDiffOn_comp_add_right {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {n : ℕ∞ω} {f : Cartesian → F} {s t : Set Cartesian} {c : Cartesian}
    (hst : ∀ x, x ∈ s ↔ x + c ∈ t) (hf : ContDiffOn ℝ n f t) :
    ContDiffOn ℝ n (fun y => f (y + c)) s := by
  have hMap : MapsTo (fun y => y + c) s t := fun x hx => (hst x).1 hx
  exact hf.comp (contDiff_id.add contDiff_const).contDiffOn hMap

private theorem fderivWithin_comp_add_right {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : Cartesian → F) (c x : Cartesian) {s t : Set Cartesian}
    (hs : UniqueDiffWithinAt ℝ s x)
    (hpre : MapsTo (fun y => y + c) s t)
    (hf : DifferentiableWithinAt ℝ f t (x + c)) :
    fderivWithin ℝ (fun y => f (y + c)) s x = fderivWithin ℝ f t (x + c) := by
  have hc1 : HasFDerivWithinAt (fun y : Cartesian => y + c) (ContinuousLinearMap.id ℝ Cartesian) s x :=
    ((hasFDerivAt_id x).add_const c).hasFDerivWithinAt
  have h1 := hf.hasFDerivWithinAt.comp x hc1 hpre
  exact (h1.fderivWithin hs).trans (by simp)

private theorem gradientWithin_comp_add_right (f : Cartesian → ℝ) (c x : Cartesian)
    {s t : Set Cartesian} (hs : UniqueDiffWithinAt ℝ s x)
    (hpre : MapsTo (fun y => y + c) s t) (hf : DifferentiableWithinAt ℝ f t (x + c)) :
    gradientWithin (fun y => f (y + c)) s x = gradientWithin f t (x + c) := by
  apply ext_inner_right ℝ
  intro v
  rw [inner_gradientWithin_left, inner_gradientWithin_left,
    fderivWithin_comp_add_right f c x hs hpre hf]

private theorem laplacianWithin_comp_add_right (f : Cartesian → Cartesian)
    {s t : Set Cartesian} {c x : Cartesian} (hs : IsOpen s) (ht : IsOpen t)
    (hx : x ∈ s) (hst : ∀ y, y ∈ s ↔ y + c ∈ t) (_hf : ContDiffOn ℝ 2 f t) :
    InnerProductSpace.laplacianWithin (fun y => f (y + c)) s x =
      InnerProductSpace.laplacianWithin f t (x + c) := by
  have hxt : x + c ∈ t := (hst x).1 hx
  rw [InnerProductSpace.laplacianWithin_eq_iteratedFDerivWithin_stdOrthonormalBasis _ hs.uniqueDiffOn hx,
    InnerProductSpace.laplacianWithin_eq_iteratedFDerivWithin_stdOrthonormalBasis _ ht.uniqueDiffOn hxt]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hsEq : iteratedFDerivWithin ℝ 2 (fun y => f (y + c)) s x =
      iteratedFDeriv ℝ 2 (fun y => f (y + c)) x :=
    iteratedFDerivWithin_of_isOpen 2 hs hx
  have htEq : iteratedFDerivWithin ℝ 2 f t (x + c) = iteratedFDeriv ℝ 2 f (x + c) :=
    iteratedFDerivWithin_of_isOpen 2 ht hxt
  rw [hsEq, htEq, iteratedFDeriv_two_apply, iteratedFDeriv_two_apply]
  have hFd : fderiv ℝ (fun y => f (y + c)) =ᶠ[𝓝 x] fun y => fderiv ℝ f (y + c) := by
    refine Filter.Eventually.of_forall fun y => ?_
    exact fderiv_comp_add_right c
  rw [hFd.fderiv_eq, fderiv_comp_add_right c]

/-- Axial translation preserves `ClassicalStokes 1 1`. -/
theorem classicalStokes_axialTranslate {L : ℝ} [Fact (0 < L)] (s : ℝ)
    {h : AddCircle L → ℝ} (hh : ContDiff ℝ 2 (liftCircle L h)) (hp : ∀ z, 0 < h z)
    {u : Velocity L} {p : Pressure L} (hs : ClassicalStokes 1 1 h u p) :
    ClassicalStokes 1 1 (axialTranslate s h) (shiftPeriodic s u) (shiftPeriodic s p) := by
  have hc : Continuous h := continuous_coinduced_dom.mpr hh.continuous
  have hc' : Continuous (axialTranslate s h) := hc.comp (continuous_id.add continuous_const)
  have hp' : ∀ z, 0 < axialTranslate s h z := fun z => hp _
  have hu := funext (liftField_shiftPeriodic s u)
  have hq := funext (liftField_shiftPeriodic s p)
  have hmem := mem_liftedTube_axialTranslate_iff s h
  have hmemSurf := mem_liftedSurface_axialTranslate_iff s hc hp
  have hmemClosed := mem_liftedClosedTube_axialTranslate_iff s hc hp
  have hUniqueCl : UniqueDiffOn ℝ (liftedClosedTube (axialTranslate s h)) :=
    uniqueDiffOn_liftedClosedTube hc' hp'
      ((contDiff_axialTranslate s hh).of_le (by norm_num)).differentiable_one
  refine
    { velocityInterior := ?_
      velocityClosure := ?_
      pressureInterior := ?_
      pressureClosure := ?_
      axisymmetric := ?_
      swirlFree := ?_
      momentum := ?_
      incompressible := ?_
      traction := ?_
      axialNormalization := ?_ }
  · rw [hu]
    exact contDiffOn_comp_add_right hmem hs.velocityInterior
  · rw [hu]
    exact contDiffOn_comp_add_right hmemClosed hs.velocityClosure
  · rw [hq]
    exact contDiffOn_comp_add_right hmem hs.pressureInterior
  · rw [hq]
    have hMap : MapsTo (fun x => x + s • eAxial) (liftedClosedTube (axialTranslate s h))
        (liftedClosedTube h) := fun x hx => (hmemClosed x).1 hx
    exact hs.pressureClosure.comp (continuous_id.add continuous_const).continuousOn hMap
  · intro x hx θ
    exact hs.axisymmetric _ ((mem_closedTube_axialTranslate_iff s hc hp x).1 hx) θ
  · intro x hx
    exact hs.swirlFree _ ((mem_closedTube_axialTranslate_iff s hc hp x).1 hx)
  · intro x hx
    rw [hu, hq]
    have hOpenS := isOpen_liftedTube hc'
    have hOpenT := isOpen_liftedTube hc
    rw [laplacianWithin_comp_add_right (liftField L u) hOpenS hOpenT hx hmem hs.velocityInterior,
      gradientWithin_comp_add_right (liftField L p) (s • eAxial) x
        (hOpenS.uniqueDiffWithinAt hx) (fun y hy => (hmem y).1 hy)
        (hs.pressureInterior.differentiableOn one_ne_zero _ ((hmem x).1 hx))]
    exact hs.momentum (x + s • eAxial) ((hmem x).1 hx)
  · intro x hx
    rw [hu]
    have hOpenS := isOpen_liftedTube hc'
    rw [fderivWithin_comp_add_right (liftField L u) (s • eAxial) x
      (hOpenS.uniqueDiffWithinAt hx) (fun y hy => (hmem y).1 hy)
      ((hs.velocityInterior.of_le (by norm_num)).differentiableOn one_ne_zero _ ((hmem x).1 hx))]
    exact hs.incompressible (x + s • eAxial) ((hmem x).1 hx)
  · intro x hx
    rw [hu, hq]
    have hdiff : DifferentiableWithinAt ℝ (liftField L u) (liftedClosedTube h) (x + s • eAxial) :=
      hs.velocityClosure.differentiableOn one_ne_zero _
        (mem_liftedClosedTube_of_mem_liftedSurface ((hmemSurf x).1 hx))
    have hfd : fderivWithin ℝ (fun y => liftField L u (y + s • eAxial))
          (liftedClosedTube (axialTranslate s h)) x =
        fderivWithin ℝ (liftField L u) (liftedClosedTube h) (x + s • eAxial) :=
      fderivWithin_comp_add_right (liftField L u) (s • eAxial) x
        (hUniqueCl x (mem_liftedClosedTube_of_mem_liftedSurface hx))
        (fun y hy => (hmemClosed y).1 hy) hdiff
    have hn : outwardNormal (axialTranslate s h) (periodicProjection L x).1 (x 2) =
        outwardNormal h (periodicProjection L (x + s • eAxial)).1 ((x + s • eAxial) 2) := by
      have hproj1 : (periodicProjection L (x + s • eAxial)).1 = (periodicProjection L x).1 := by
        ext i; fin_cases i <;> simp [periodicProjection, eAxial, PiLp.add_apply, PiLp.smul_apply]
      have hderiv : deriv (liftCircle L (axialTranslate s h)) (x 2) =
          deriv (liftCircle L h) (x 2 + s) := by
        rw [show liftCircle L (axialTranslate s h) = fun z => liftCircle L h (z + s) from
          funext (liftCircle_axialTranslate s h), deriv_comp_add_const]
      have hax2 : (x + s • eAxial) 2 = x 2 + s := by
        simp [eAxial, PiLp.add_apply, PiLp.smul_apply]
      rw [hproj1, hax2]
      ext i
      fin_cases i <;> simp [outwardNormal, liftCircle_axialTranslate, hderiv]
    have hcurv : curvature (axialTranslate s h) (x 2) = curvature h ((x + s • eAxial) 2) := by
      have h1 : deriv (liftCircle L (axialTranslate s h)) =
          fun z => deriv (liftCircle L h) (z + s) := funext fun z => by
        rw [show liftCircle L (axialTranslate s h) = fun w => liftCircle L h (w + s) from
          funext (liftCircle_axialTranslate s h), deriv_comp_add_const]
      have h2' : deriv (fun z => deriv (liftCircle L h) (z + s)) (x 2) =
          deriv (deriv (liftCircle L h)) (x 2 + s) :=
        deriv_comp_add_const _ s (x 2)
      have hax2 : (x + s • eAxial) 2 = x 2 + s := by
        simp [eAxial, PiLp.add_apply, PiLp.smul_apply]
      simp [curvature, liftCircle_axialTranslate, h1, h2', hax2]
    rw [hfd, hn, hcurv]
    exact hs.traction (x + s • eAxial) ((hmemSurf x).1 hx)
  · have huCont : ContinuousOn (liftField L (shiftPeriodic s u))
        (liftedClosedTube (axialTranslate s h)) :=
      (contDiffOn_comp_add_right hmemClosed hs.velocityClosure).continuousOn.congr fun x _ =>
        liftField_shiftPeriodic s u x
    have hFlux := integral_sectionFlux_eq_integral_fundamentalTube hc' huCont
    rw [← hFlux]
    have hEqF : ∀ z, (∫ p : Transverse in Metric.ball 0 (liftCircle L (axialTranslate s h) z),
        axialVelocity (shiftPeriodic s u) (p, (z : AddCircle L))) =
        sectionFlux h u (z + s) := by
      intro z
      rw [liftCircle_axialTranslate, S02.Prop01Balance.sectionFlux_eq_disc]
      refine setIntegral_congr_fun measurableSet_ball fun y _ => ?_
      simp [axialVelocity, shiftPeriodic]
    simp_rw [hEqF]
    have hPer := (sectionFlux_periodic (h := h) u).intervalIntegral_add_eq s 0
    simpa [zero_add, add_comm] using
      hPer.trans (by simpa only [zero_add] using sectionFlux_integral_eq_zero hc hs)

/-- Rescaled radius profile at center `Z` and scale `ρ > 0`. -/
def frameRadius {L : ℝ} (h : AddCircle L → ℝ) (Z ρ : ℝ) (hL : 0 < L) (hρ : 0 < ρ) :
    AddCircle (ρ⁻¹ * L) → ℝ :=
  scaledRadius (inv_pos.mpr hρ) hL (axialTranslate Z h)

/-- Rescaled velocity at center `Z` and scale `ρ > 0`. -/
def frameVelocity {L : ℝ} (u : Velocity L) (Z ρ : ℝ) (hL : 0 < L) (hρ : 0 < ρ) :
    Velocity (ρ⁻¹ * L) :=
  scaledVelocity (inv_pos.mpr hρ) hL 1 (shiftPeriodic Z u)

/-- Rescaled pressure at center `Z` and scale `ρ > 0`. -/
def framePressure {L : ℝ} (p : Pressure L) (Z ρ : ℝ) (hL : 0 < L) (hρ : 0 < ρ) :
    Pressure (ρ⁻¹ * L) :=
  scaledPressure (inv_pos.mpr hρ) hL 1 (shiftPeriodic Z p)

theorem liftCircle_frameRadius {L : ℝ} (h : AddCircle L → ℝ) (Z ρ : ℝ) (hL : 0 < L)
    (hρ : 0 < ρ) (z : ℝ) :
    liftCircle (ρ⁻¹ * L) (frameRadius h Z ρ hL hρ) z = radiusFrame (liftCircle L h) Z ρ z := by
  rw [frameRadius, liftCircle_scaledRadius, liftCircle_axialTranslate, inv_inv]
  simp only [radiusFrame, div_eq_inv_mul, add_comm]

theorem liftField_frameVelocity {L : ℝ} (u : Velocity L) (Z ρ : ℝ) (hL : 0 < L)
    (hρ : 0 < ρ) (x : Cartesian) :
    liftField (ρ⁻¹ * L) (frameVelocity u Z ρ hL hρ) x = windowVelocity u Z ρ 0 x := by
  rw [frameVelocity, liftField_scaledVelocity, one_smul, liftField_shiftPeriodic, inv_inv]
  simp only [windowVelocity, eAxial]
  have hSingle : Z • EuclideanSpace.single (2 : Fin 3) (1 : ℝ) = EuclideanSpace.single (2 : Fin 3) Z := by
    ext i; fin_cases i <;> simp [PiLp.smul_apply]
  have hZero : (EuclideanSpace.single (2 : Fin 3) (0 : ℝ) : Cartesian) = 0 := by
    ext i; fin_cases i <;> simp
  rw [hSingle, hZero, sub_zero, add_comm]

theorem frame_classicalStokes {L : ℝ} [Fact (0 < L)] {h : AddCircle L → ℝ}
    (hh : ContDiff ℝ 2 (liftCircle L h)) (hp : ∀ z, 0 < h z) {u : Velocity L} {p : Pressure L}
    (hs : ClassicalStokes 1 1 h u p) (Z ρ : ℝ) (hρ : 0 < ρ) :
    ClassicalStokes 1 1 (frameRadius h Z ρ Fact.out hρ) (frameVelocity u Z ρ Fact.out hρ)
      (framePressure p Z ρ Fact.out hρ) := by
  have hShift := classicalStokes_axialTranslate Z hh hp hs
  have hCont' : Continuous (axialTranslate Z h) :=
    continuous_coinduced_dom.mpr (contDiff_axialTranslate Z hh).continuous
  have hPos' : ∀ z, 0 < axialTranslate Z h z := fun z => hp _
  have hDiff' : Differentiable ℝ (liftCircle L (axialTranslate Z h)) :=
    ((contDiff_axialTranslate Z hh).of_le (by norm_num)).differentiable one_ne_zero
  simpa only [frameRadius, frameVelocity, framePressure, div_one] using
    classicalStokes_scaled (inv_pos.mpr hρ) Fact.out one_ne_zero hCont' hPos' hDiff' hShift

theorem frame_axialForce_eq {L : ℝ} [Fact (0 < L)] {h : AddCircle L → ℝ}
    (hh : ContDiff ℝ 2 (liftCircle L h)) (hp : ∀ z, 0 < h z) {u : Velocity L} {p : Pressure L}
    (hs : ClassicalStokes 1 1 h u p) (Z ρ : ℝ) (hρ : 0 < ρ) (z : ℝ) :
    axialForce 1 1 (frameRadius h Z ρ Fact.out hρ) (frameVelocity u Z ρ Fact.out hρ)
        (framePressure p Z ρ Fact.out hρ) z =
      Real.pi * (S02.Prop01.tension 1 1 (fun _ => h) (fun _ => u) (fun _ => p) 0 / ρ) := by
  let hL : 0 < L := Fact.out
  let a : ℝ := ρ⁻¹
  have ha : 0 < a := inv_pos.mpr hρ
  let L' : ℝ := a * L
  have hL' : Fact (0 < L') := ⟨mul_pos ha hL⟩
  let b := frameRadius h Z ρ hL hρ
  let u_b := frameVelocity u Z ρ hL hρ
  let p_b := framePressure p Z ρ hL hρ
  let hS := axialTranslate Z h
  let uS := shiftPeriodic Z u
  let pS := shiftPeriodic Z p
  have hShift := classicalStokes_axialTranslate Z hh hp hs
  have hFrame := frame_classicalStokes hh hp hs Z ρ hρ
  have hdb : ContDiff ℝ 2 (liftCircle L' b) := by
    change ContDiff ℝ 2 (liftCircle (ρ⁻¹ * L) (frameRadius h Z ρ hL hρ))
    rw [show liftCircle (ρ⁻¹ * L) (frameRadius h Z ρ hL hρ) =
        fun t => radiusFrame (liftCircle L h) Z ρ t from
      funext (liftCircle_frameRadius h Z ρ hL hρ)]
    exact ((hh.comp (contDiff_const.add (contDiff_const.mul contDiff_id))).div_const ρ)
  have hcb : Continuous b := continuous_coinduced_dom.mpr hdb.continuous
  have hcS : Continuous hS := continuous_coinduced_dom.mpr (contDiff_axialTranslate Z hh).continuous
  have hc0 : Continuous h := continuous_coinduced_dom.mpr hh.continuous
  have hpb : ∀ t, 0 < b t := fun t => mul_pos ha (hp _)
  rw [axialForce_eq hcb hpb hdb hFrame z 0]
  have hDisc : axialSectionIntegral b (S02.Prop01Balance.axialStressColumn 1 b u_b p_b) 0 =
      ρ⁻¹ * axialSectionIntegral hS (S02.Prop01Balance.axialStressColumn 1 hS uS pS) 0 := by
    have hStress_pt : ∀ y ∈ Metric.ball (0 : Transverse) (liftCircle L' b 0),
        (S02.Prop01Balance.axialStressColumn 1 b u_b p_b (sectionPoint y 0)) 2 =
          a⁻¹ * (S02.Prop01Balance.axialStressColumn 1 hS uS pS (sectionPoint (a⁻¹ • y) 0)) 2 := by
      intro y hy
      have hyTube : sectionPoint y 0 ∈ liftedTube b := by
        rw [mem_liftedTube_iff hpb]
        have hProj1 : (periodicProjection L' (sectionPoint y 0)).1 = y := by
          ext i; fin_cases i <;> rfl
        have hAx2 : (sectionPoint y 0) 2 = 0 := rfl
        rw [hProj1, hAx2]
        simpa [Metric.mem_ball, dist_zero_right] using hy
      have hyTubeS : a⁻¹ • sectionPoint y 0 ∈ liftedTube hS :=
        (mem_liftedTube_scaledRadius_iff ha hL hS (sectionPoint y 0)).1 hyTube
      have hSubB : liftedTube b ⊆ liftedClosedTube b := fun _ hx => subset_closure hx
      have hSubS : liftedTube hS ⊆ liftedClosedTube hS := fun _ hx => subset_closure hx
      have hOpenB := isOpen_liftedTube hcb
      have hOpenS := isOpen_liftedTube hcS
      have hFdB : fderivWithin ℝ (liftField L' u_b) (liftedClosedTube b) (sectionPoint y 0) =
          fderivWithin ℝ (liftField L' u_b) (liftedTube b) (sectionPoint y 0) :=
        (fderivWithin_subset hSubB (hOpenB.uniqueDiffWithinAt hyTube)
          (hFrame.velocityClosure.differentiableOn one_ne_zero _ (hSubB hyTube))).symm
      have hFdS : fderivWithin ℝ (liftField L uS) (liftedClosedTube hS) (a⁻¹ • sectionPoint y 0) =
          fderivWithin ℝ (liftField L uS) (liftedTube hS) (a⁻¹ • sectionPoint y 0) :=
        (fderivWithin_subset hSubS (hOpenS.uniqueDiffWithinAt hyTubeS)
          (hShift.velocityClosure.differentiableOn one_ne_zero _ (hSubS hyTubeS))).symm
      have huDil : liftField L' u_b = fun w => (1 : ℝ) • liftField L uS (a⁻¹ • w) :=
        funext (liftField_scaledVelocity ha hL 1 uS)
      have hfdDil := fderivWithin_dilated (liftField L uS) a 1
        (hOpenB.uniqueDiffWithinAt hyTube)
      have hEqB : a⁻¹ • liftedTube b = liftedTube hS := by
        dsimp only [b, frameRadius]
        exact S08.ParameterDilation.smul_liftedTube_scaledRadius ha hL hS
      rw [← huDil, hEqB] at hfdDil
      have hptS : a⁻¹ • sectionPoint y 0 = sectionPoint (a⁻¹ • y) 0 := by
        ext i; fin_cases i <;> simp [sectionPoint, PiLp.smul_apply]
      have hpDil : liftField L' p_b (sectionPoint y 0) =
          (1 / a) * liftField L pS (a⁻¹ • sectionPoint y 0) :=
        liftField_scaledPressure ha hL 1 pS (sectionPoint y 0)
      dsimp only [S02.Prop01Balance.axialStressColumn]
      rw [hFdB, hfdDil, ← hFdS, hpDil]
      have hSt := stress_dilated (a := a) (η := 1) (γ := 1) one_ne_zero
        (p := liftField L pS (a⁻¹ • sectionPoint y 0))
        (fderivWithin ℝ (liftField L uS) (liftedClosedTube hS) (a⁻¹ • sectionPoint y 0))
      rw [div_one] at hSt
      rw [hSt, hptS]
      simp [PiLp.smul_apply, smul_eq_mul, one_div]
    unfold axialSectionIntegral
    rw [setIntegral_congr_fun measurableSet_ball hStress_pt]
    let F : Transverse → ℝ := fun w =>
      (S02.Prop01Balance.axialStressColumn 1 hS uS pS (sectionPoint w 0)) 2
    have hBall : a⁻¹ • Metric.ball (0 : Transverse) (liftCircle L' b 0) =
        Metric.ball (0 : Transverse) (liftCircle L hS 0) := by
      rw [show liftCircle L' b = liftCircle (a * L) (scaledRadius ha hL hS) from rfl,
        liftCircle_scaledRadius, mul_zero]
      ext w
      simp only [Set.mem_smul_set_iff_inv_smul_mem₀ (inv_ne_zero ha.ne'), inv_inv,
        Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos ha]
      exact ⟨fun h => lt_of_mul_lt_mul_left h ha.le, fun h => mul_lt_mul_of_pos_left h ha⟩
    have hScaleInt := Measure.setIntegral_comp_smul_of_pos (volume : Measure Transverse) F
      (Metric.ball (0 : Transverse) (liftCircle L' b 0)) (inv_pos.mpr ha)
    rw [hBall, finrank_euclideanSpace_fin] at hScaleInt
    rw [integral_const_mul, hScaleInt]
    simp only [smul_eq_mul, a, inv_inv]
    dsimp only [F]
    field_simp [hρ.ne']
  have hSurf : 2 * Real.pi * 1 * (liftCircle L' b 0 / Real.sqrt (1 + deriv (liftCircle L' b) 0 ^ 2)) =
      ρ⁻¹ * (2 * Real.pi * 1 * (liftCircle L hS 0 / Real.sqrt (1 + deriv (liftCircle L hS) 0 ^ 2))) := by
    change 2 * Real.pi * 1 * (liftCircle (a * L) (scaledRadius ha hL hS) 0 /
        Real.sqrt (1 + deriv (liftCircle (a * L) (scaledRadius ha hL hS)) 0 ^ 2)) = _
    rw [liftCircle_scaledRadius, deriv_scaledRadius, mul_zero]
    simp only [a]
    ring
  have hZero1 : axialForce 1 1 b u_b p_b 0 = ρ⁻¹ * axialForce 1 1 hS uS pS 0 := by
    unfold axialForce
    rw [hDisc, hSurf]
    ring
  have hZero2 : axialForce 1 1 hS uS pS 0 = axialForce 1 1 h u p Z := by
    have hDiscS : axialSectionIntegral hS (S02.Prop01Balance.axialStressColumn 1 hS uS pS) 0 =
        axialSectionIntegral h (S02.Prop01Balance.axialStressColumn 1 h u p) Z := by
      unfold axialSectionIntegral
      rw [liftCircle_axialTranslate, zero_add]
      refine setIntegral_congr_fun measurableSet_ball fun y hy => ?_
      have hyTubeS : sectionPoint y 0 ∈ liftedTube hS := by
        have hpos' : ∀ z, 0 < hS z := fun z => hp _
        rw [mem_liftedTube_iff hpos']
        have hProj1 : (periodicProjection L (sectionPoint y 0)).1 = y := by
          ext i; fin_cases i <;> rfl
        have hAx2 : (sectionPoint y 0) 2 = 0 := rfl
        rw [hProj1, hAx2]
        simpa [hS, liftCircle_axialTranslate, zero_add, Metric.mem_ball, dist_zero_right] using hy
      have hyTube : sectionPoint y 0 + Z • eAxial ∈ liftedTube h :=
        (mem_liftedTube_axialTranslate_iff Z h (sectionPoint y 0)).1 hyTubeS
      have hSubS : liftedTube hS ⊆ liftedClosedTube hS := fun _ hx => subset_closure hx
      have hSub : liftedTube h ⊆ liftedClosedTube h := fun _ hx => subset_closure hx
      have hOpenS := isOpen_liftedTube hcS
      have hOpen := isOpen_liftedTube hc0
      have hpt : sectionPoint y 0 + Z • eAxial = sectionPoint y Z := by
        ext i; fin_cases i <;> simp [sectionPoint, eAxial, PiLp.add_apply, PiLp.smul_apply]
      have hFdS : fderivWithin ℝ (liftField L uS) (liftedClosedTube hS) (sectionPoint y 0) =
          fderivWithin ℝ (liftField L uS) (liftedTube hS) (sectionPoint y 0) :=
        (fderivWithin_subset hSubS (hOpenS.uniqueDiffWithinAt hyTubeS)
          (hShift.velocityClosure.differentiableOn one_ne_zero _ (hSubS hyTubeS))).symm
      have hFd : fderivWithin ℝ (liftField L u) (liftedClosedTube h) (sectionPoint y Z) =
          fderivWithin ℝ (liftField L u) (liftedTube h) (sectionPoint y Z) := by
        rw [← hpt]
        exact (fderivWithin_subset hSub (hOpen.uniqueDiffWithinAt hyTube)
          (hs.velocityClosure.differentiableOn one_ne_zero _ (hSub hyTube))).symm
      have hFdEq : fderivWithin ℝ (liftField L uS) (liftedTube hS) (sectionPoint y 0) =
          fderivWithin ℝ (liftField L u) (liftedTube h) (sectionPoint y Z) := by
        rw [show liftField L uS = fun w => liftField L u (w + Z • eAxial) from
          funext (liftField_shiftPeriodic Z u)]
        rw [fderivWithin_comp_add_right (liftField L u) (Z • eAxial) (sectionPoint y 0)
          (hOpenS.uniqueDiffWithinAt hyTubeS)
          (fun w hw => (mem_liftedTube_axialTranslate_iff Z h w).1 hw)
          ((hs.velocityInterior.of_le (by norm_num)).differentiableOn one_ne_zero _ hyTube), hpt]
      have hpEq : liftField L pS (sectionPoint y 0) = liftField L p (sectionPoint y Z) := by
        rw [liftField_shiftPeriodic, hpt]
      dsimp only [S02.Prop01Balance.axialStressColumn]
      rw [hFdS, hFdEq, ← hFd, hpEq]
    have hSurfS : liftCircle L hS 0 / Real.sqrt (1 + deriv (liftCircle L hS) 0 ^ 2) =
        liftCircle L h Z / Real.sqrt (1 + deriv (liftCircle L h) Z ^ 2) := by
      have hderiv : deriv (liftCircle L hS) 0 = deriv (liftCircle L h) Z := by
        rw [show liftCircle L hS = fun w => liftCircle L h (w + Z) from
          funext (liftCircle_axialTranslate Z h), deriv_comp_add_const, zero_add]
      rw [liftCircle_axialTranslate, zero_add, hderiv]
    unfold axialForce
    rw [hDiscS, hSurfS]
  have hTens : axialForce 1 1 h u p Z =
      Real.pi * S02.Prop01.tension 1 1 (fun _ => h) (fun _ => u) (fun _ => p) 0 := by
    rw [axialForce_eq hc0 hp hh hs Z 0]
    simp only [S02.Prop01.tension, S02.Prop01.force]
    field_simp [Real.pi_ne_zero]
  rw [hZero1, hZero2, hTens]
  ring

/-! ### Cylindrical divergence and compact-support Cauchy stress integration by parts -/

private def eRadial (θ : ℝ) : Cartesian := WithLp.toLp 2 ![Real.cos θ, Real.sin θ, 0]

private def eAngular (θ : ℝ) : Cartesian := WithLp.toLp 2 ![-Real.sin θ, Real.cos θ, 0]

private theorem continuous_eRadial : Continuous eRadial := by
  refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 ↦ ℝ)).comp (continuous_pi fun i ↦ ?_)
  fin_cases i
  · exact Real.continuous_cos
  · exact Real.continuous_sin
  · exact continuous_const

private theorem continuous_eAngular : Continuous eAngular := by
  refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 ↦ ℝ)).comp (continuous_pi fun i ↦ ?_)
  fin_cases i
  · exact Real.continuous_sin.neg
  · exact Real.continuous_cos
  · exact continuous_const

private theorem hasDerivAt_eAngular (θ : ℝ) : HasDerivAt eAngular (-eRadial θ) θ := by
  have hpi : HasDerivAt (fun t ↦ ![-Real.sin t, Real.cos t, (0 : ℝ)])
      ![-Real.cos θ, -Real.sin θ, 0] θ := by
    rw [hasDerivAt_pi]
    intro i
    fin_cases i
    · exact (Real.hasDerivAt_sin θ).neg
    · exact Real.hasDerivAt_cos θ
    · exact hasDerivAt_const θ (0 : ℝ)
  have heq : (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).symm
      ![-Real.cos θ, -Real.sin θ, 0] = -eRadial θ := by
    ext i; fin_cases i <;> simp [eRadial]
  rw [← heq]
  exact ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).symm.hasFDerivAt.comp_hasDerivAt θ hpi)

private theorem divergenceOf_eq_radial_frame (M : Cartesian →L[ℝ] Cartesian) (θ : ℝ) :
    divergenceOf M = ⟪M (eRadial θ), eRadial θ⟫_ℝ + ⟪M (eAngular θ), eAngular θ⟫_ℝ +
      ⟪M eAxial, eAxial⟫_ℝ := by
  let b0 : Cartesian := EuclideanSpace.single 0 1
  let b1 : Cartesian := EuclideanSpace.single 1 1
  let b2 : Cartesian := EuclideanSpace.single 2 1
  have hR : eRadial θ = Real.cos θ • b0 + Real.sin θ • b1 := by
    ext i; fin_cases i <;> simp [eRadial, b0, b1]
  have hA : eAngular θ = (-Real.sin θ) • b0 + Real.cos θ • b1 := by
    ext i; fin_cases i <;> simp [eAngular, b0, b1]
  have hZ : eAxial = b2 := rfl
  have hi0 : ∀ v : Cartesian, ⟪v, b0⟫_ℝ = v 0 := fun v ↦ by simp [b0, PiLp.inner_apply]
  have hi1 : ∀ v : Cartesian, ⟪v, b1⟫_ℝ = v 1 := fun v ↦ by simp [b1, PiLp.inner_apply]
  have hi2 : ∀ v : Cartesian, ⟪v, b2⟫_ℝ = v 2 := fun v ↦ by simp [b2, PiLp.inner_apply]
  rw [hR, hA, hZ, map_add, map_smul, map_smul, map_add, map_smul, map_smul]
  simp only [inner_add_left, inner_add_right, real_inner_smul_right, hi0, hi1, hi2, PiLp.smul_apply]
  have hS := Real.sin_sq_add_cos_sq θ
  unfold divergenceOf
  rw [Fin.sum_univ_three]
  change M b0 0 + M b1 1 + M b2 2 = _
  calc
    M b0 0 + M b1 1 + M b2 2 = (M b0 0 + M b1 1) * (Real.sin θ ^ 2 + Real.cos θ ^ 2) + M b2 2 := by
      rw [hS, mul_one]
    _ = _ := by
      simp only [smul_eq_mul]
      ring

private def cylMap {L : ℝ} (h : AddCircle L → ℝ) (θ z s : ℝ) : Cartesian :=
  radialLift (liftCircle L h) ((θ, z), s)

private theorem cylMap_eq {L : ℝ} (h : AddCircle L → ℝ) (θ z s : ℝ) :
    cylMap h θ z s = WithLp.toLp 2
      ![s * liftCircle L h z * Real.cos θ, s * liftCircle L h z * Real.sin θ, z] := rfl

private theorem continuous_cylMap {L : ℝ} {h : AddCircle L → ℝ} (hc : Continuous (liftCircle L h)) :
    Continuous (fun p : (ℝ × ℝ) × ℝ ↦ cylMap h p.1.1 p.1.2 p.2) := by
  refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 ↦ ℝ)).comp (continuous_pi fun i ↦ ?_)
  fin_cases i
  · exact (continuous_snd.mul (hc.comp continuous_fst.snd)).mul
      (Real.continuous_cos.comp continuous_fst.fst)
  · exact (continuous_snd.mul (hc.comp continuous_fst.snd)).mul
      (Real.continuous_sin.comp continuous_fst.fst)
  · exact continuous_fst.snd

private theorem hasDerivAt_cylMap_s {L : ℝ} (h : AddCircle L → ℝ) (θ z s : ℝ) :
    HasDerivAt (fun s' ↦ cylMap h θ z s') (liftCircle L h z • eRadial θ) s := by
  have hpi : HasDerivAt (fun s' ↦ ![s' * liftCircle L h z * Real.cos θ,
      s' * liftCircle L h z * Real.sin θ, z])
      ![liftCircle L h z * Real.cos θ, liftCircle L h z * Real.sin θ, 0] s := by
    rw [hasDerivAt_pi]
    intro i; fin_cases i
    · simpa using (((hasDerivAt_id s).mul_const (liftCircle L h z)).mul_const (Real.cos θ))
    · simpa using (((hasDerivAt_id s).mul_const (liftCircle L h z)).mul_const (Real.sin θ))
    · exact hasDerivAt_const s z
  have heq : (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).symm
      ![liftCircle L h z * Real.cos θ, liftCircle L h z * Real.sin θ, 0] =
      liftCircle L h z • eRadial θ := by
    ext i; fin_cases i <;> simp [eRadial]
  rw [← heq]
  exact ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).symm.hasFDerivAt.comp_hasDerivAt s hpi)

private theorem hasDerivAt_cylMap_θ {L : ℝ} (h : AddCircle L → ℝ) (θ z s : ℝ) :
    HasDerivAt (fun θ' ↦ cylMap h θ' z s) ((s * liftCircle L h z) • eAngular θ) θ := by
  have hpi : HasDerivAt (fun θ' ↦ ![s * liftCircle L h z * Real.cos θ',
      s * liftCircle L h z * Real.sin θ', z])
      ![(s * liftCircle L h z) * (-Real.sin θ), (s * liftCircle L h z) * Real.cos θ, 0] θ := by
    rw [hasDerivAt_pi]
    intro i; fin_cases i
    · exact (Real.hasDerivAt_cos θ).const_mul (s * liftCircle L h z)
    · exact (Real.hasDerivAt_sin θ).const_mul (s * liftCircle L h z)
    · exact hasDerivAt_const θ z
  have heq : (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).symm
      ![(s * liftCircle L h z) * (-Real.sin θ), (s * liftCircle L h z) * Real.cos θ, 0] =
      (s * liftCircle L h z) • eAngular θ := by
    ext i; fin_cases i <;> simp [eAngular]
  rw [← heq]
  exact ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).symm.hasFDerivAt.comp_hasDerivAt θ hpi)

private theorem hasDerivAt_cylMap_z {L : ℝ} {h : AddCircle L → ℝ}
    (hh : Differentiable ℝ (liftCircle L h)) (θ z s : ℝ) :
    HasDerivAt (fun z' ↦ cylMap h θ z' s)
      ((s * deriv (liftCircle L h) z) • eRadial θ + eAxial) z := by
  have hz : HasDerivAt (liftCircle L h) (deriv (liftCircle L h) z) z := (hh z).hasDerivAt
  have hpi : HasDerivAt (fun z' ↦ ![s * liftCircle L h z' * Real.cos θ,
      s * liftCircle L h z' * Real.sin θ, z'])
      ![s * deriv (liftCircle L h) z * Real.cos θ,
        s * deriv (liftCircle L h) z * Real.sin θ, 1] z := by
    rw [hasDerivAt_pi]
    intro i; fin_cases i
    · exact (hz.const_mul s).mul_const (Real.cos θ)
    · exact (hz.const_mul s).mul_const (Real.sin θ)
    · exact hasDerivAt_id z
  have heq : (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).symm
      ![s * deriv (liftCircle L h) z * Real.cos θ,
        s * deriv (liftCircle L h) z * Real.sin θ, 1] =
      (s * deriv (liftCircle L h) z) • eRadial θ + eAxial := by
    ext i; fin_cases i <;> simp [eRadial, eAxial]
  rw [← heq]
  exact ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).symm.hasFDerivAt.comp_hasDerivAt z hpi)

private theorem integral_cylMap_divergenceOf_eq {L : ℝ} (h : AddCircle L → ℝ)
    (hh : ContDiff ℝ 1 (liftCircle L h))
    {W : Cartesian → Cartesian} {G : Cartesian → Cartesian →L[ℝ] Cartesian}
    {a b rMax : ℝ} (hab : a ≤ b) (hr : 0 ≤ rMax)
    (hW : ∀ θ ∈ Icc 0 (2 * Real.pi), ∀ z ∈ Icc a b, ∀ s ∈ Icc 0 rMax,
      HasFDerivAt W (G (cylMap h θ z s)) (cylMap h θ z s))
    (hWcont : ContinuousOn (fun p : (ℝ × ℝ) × ℝ ↦ W (cylMap h p.1.1 p.1.2 p.2))
      ((Icc 0 (2 * Real.pi) ×ˢ Icc a b) ×ˢ Icc 0 rMax))
    (hGcont : ContinuousOn (fun p : (ℝ × ℝ) × ℝ ↦ G (cylMap h p.1.1 p.1.2 p.2))
      ((Icc 0 (2 * Real.pi) ×ˢ Icc a b) ×ˢ Icc 0 rMax)) :
    (∫ z in a..b, ∫ θ in 0..2 * Real.pi, ∫ s in 0..rMax,
      s * (liftCircle L h z) ^ 2 * divergenceOf (G (cylMap h θ z s))) =
      (∫ z in a..b, ∫ θ in 0..2 * Real.pi,
        rMax * liftCircle L h z * ⟪W (cylMap h θ z rMax), eRadial θ⟫_ℝ -
          rMax ^ 2 * liftCircle L h z * deriv (liftCircle L h) z *
            ⟪W (cylMap h θ z rMax), eAxial⟫_ℝ) +
      (∫ θ in 0..2 * Real.pi, ∫ s in 0..rMax,
        s * ((liftCircle L h b) ^ 2 * ⟪W (cylMap h θ b s), eAxial⟫_ℝ -
          (liftCircle L h a) ^ 2 * ⟪W (cylMap h θ a s), eAxial⟫_ℝ)) := by
  have hc : Continuous (liftCircle L h) := hh.continuous
  have hd : Differentiable ℝ (liftCircle L h) := hh.differentiable (by norm_num)
  have hdc : Continuous (deriv (liftCircle L h)) :=
    (hh.continuous_fderiv (by norm_num)).clm_apply continuous_const |>.congr fun z ↦ rfl
  let A (θ z s : ℝ) : ℝ :=
    s * liftCircle L h z * ⟪W (cylMap h θ z s), eRadial θ⟫_ℝ -
      s ^ 2 * liftCircle L h z * deriv (liftCircle L h) z * ⟪W (cylMap h θ z s), eAxial⟫_ℝ
  let B (θ z s : ℝ) : ℝ := liftCircle L h z * ⟪W (cylMap h θ z s), eAngular θ⟫_ℝ
  let C (θ z s : ℝ) : ℝ := s * (liftCircle L h z) ^ 2 * ⟪W (cylMap h θ z s), eAxial⟫_ℝ
  let dA (θ z s : ℝ) : ℝ :=
    liftCircle L h z * ⟪W (cylMap h θ z s), eRadial θ⟫_ℝ +
      s * (liftCircle L h z) ^ 2 * ⟪G (cylMap h θ z s) (eRadial θ), eRadial θ⟫_ℝ -
      2 * s * liftCircle L h z * deriv (liftCircle L h) z * ⟪W (cylMap h θ z s), eAxial⟫_ℝ -
      s ^ 2 * (liftCircle L h z) ^ 2 * deriv (liftCircle L h) z *
        ⟪G (cylMap h θ z s) (eRadial θ), eAxial⟫_ℝ
  let dB (θ z s : ℝ) : ℝ :=
    -(liftCircle L h z * ⟪W (cylMap h θ z s), eRadial θ⟫_ℝ) +
      s * (liftCircle L h z) ^ 2 * ⟪G (cylMap h θ z s) (eAngular θ), eAngular θ⟫_ℝ
  let dC (θ z s : ℝ) : ℝ :=
    2 * s * liftCircle L h z * deriv (liftCircle L h) z * ⟪W (cylMap h θ z s), eAxial⟫_ℝ +
      s ^ 2 * (liftCircle L h z) ^ 2 * deriv (liftCircle L h) z *
        ⟪G (cylMap h θ z s) (eRadial θ), eAxial⟫_ℝ +
      s * (liftCircle L h z) ^ 2 * ⟪G (cylMap h θ z s) eAxial, eAxial⟫_ℝ
  have hSum (θ z s : ℝ) :
      dA θ z s + dB θ z s + dC θ z s =
        s * (liftCircle L h z) ^ 2 * divergenceOf (G (cylMap h θ z s)) := by
    rw [divergenceOf_eq_radial_frame (G (cylMap h θ z s)) θ]
    dsimp only [dA, dB, dC]
    ring
  have hdA_deriv {θ z s : ℝ} (hθ : θ ∈ Icc 0 (2 * Real.pi)) (hz : z ∈ Icc a b)
      (hs : s ∈ Icc 0 rMax) : HasDerivAt (fun s' ↦ A θ z s') (dA θ z s) s := by
    have hWs := (hW θ hθ z hz s hs).comp_hasDerivAt s (hasDerivAt_cylMap_s h θ z s)
    have h1 := ((hasDerivAt_id' s).mul_const (liftCircle L h z)).mul
      (HasDerivAt.inner ℝ hWs (hasDerivAt_const s (eRadial θ)))
    have h2 := ((hasDerivAt_pow 2 s).mul_const
      (liftCircle L h z * deriv (liftCircle L h) z)).mul
      (HasDerivAt.inner ℝ hWs (hasDerivAt_const s eAxial))
    refine ((h1.sub h2).congr_of_eventuallyEq (Eventually.of_forall fun s' ↦ by
      simp only [A, Pi.sub_apply, Pi.mul_apply, Function.comp_apply]
      ring)).congr_deriv ?_
    simp only [Function.comp_apply, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, one_mul,
      inner_zero_right, zero_add, map_smul, real_inner_smul_left, dA]
    ring
  have hdB_deriv {θ z s : ℝ} (hθ : θ ∈ Icc 0 (2 * Real.pi)) (hz : z ∈ Icc a b)
      (hs : s ∈ Icc 0 rMax) : HasDerivAt (fun θ' ↦ B θ' z s) (dB θ z s) θ := by
    have hWθ := (hW θ hθ z hz s hs).comp_hasDerivAt θ (hasDerivAt_cylMap_θ h θ z s)
    have hIn := HasDerivAt.inner ℝ hWθ (hasDerivAt_eAngular θ)
    refine (hIn.const_mul (liftCircle L h z)).congr_deriv ?_
    simp only [Function.comp_apply, map_smul, real_inner_smul_left, inner_neg_right, dB]
    ring
  have hdC_deriv {θ z s : ℝ} (hθ : θ ∈ Icc 0 (2 * Real.pi)) (hz : z ∈ Icc a b)
      (hs : s ∈ Icc 0 rMax) : HasDerivAt (fun z' ↦ C θ z' s) (dC θ z s) z := by
    have hWz := (hW θ hθ z hz s hs).comp_hasDerivAt z (hasDerivAt_cylMap_z hd θ z s)
    have hZ : HasDerivAt (fun z' ↦ s * (liftCircle L h z') ^ 2)
        (2 * s * liftCircle L h z * deriv (liftCircle L h) z) z := by
      refine (((hd z).hasDerivAt.pow 2).const_mul s).congr_deriv ?_
      simp only [Nat.add_one_sub_one, pow_one]
      ring
    have h1 := hZ.mul (HasDerivAt.inner ℝ hWz (hasDerivAt_const z eAxial))
    refine h1.congr_deriv ?_
    simp only [Function.comp_apply, inner_zero_right, zero_add, map_add, map_smul, inner_add_left,
      real_inner_smul_left, dC]
    dsimp only [cylMap, radialLift]
    ring
  let Box := (Icc 0 (2 * Real.pi) ×ˢ Icc a b) ×ˢ Icc 0 rMax
  have hdAcont : ContinuousOn (fun p : (ℝ × ℝ) × ℝ ↦ dA p.1.1 p.1.2 p.2) Box := by
    have h1 := ((hc.comp continuous_fst.snd).continuousOn.mul
      (hWcont.inner (continuous_eRadial.comp continuous_fst.fst).continuousOn))
    have h2 := ((continuous_snd.continuousOn.mul ((hc.comp continuous_fst.snd).pow 2).continuousOn).mul
      ((hGcont.clm_apply (continuous_eRadial.comp continuous_fst.fst).continuousOn).inner
        (continuous_eRadial.comp continuous_fst.fst).continuousOn))
    have h3 := ((((continuous_const (y := (2 : ℝ)).mul continuous_snd).mul
      (hc.comp continuous_fst.snd)).mul (hdc.comp continuous_fst.snd)).continuousOn.mul
      (hWcont.inner (continuousOn_const (c := eAxial))))
    have h4 := ((((continuous_snd.pow 2).mul ((hc.comp continuous_fst.snd).pow 2)).mul
      (hdc.comp continuous_fst.snd)).continuousOn.mul
      ((hGcont.clm_apply (continuous_eRadial.comp continuous_fst.fst).continuousOn).inner
        (continuousOn_const (c := eAxial))))
    exact ((h1.add h2).sub h3).sub h4
  have hdBcont : ContinuousOn (fun p : (ℝ × ℝ) × ℝ ↦ dB p.1.1 p.1.2 p.2) Box := by
    have h1 := ((hc.comp continuous_fst.snd).continuousOn.mul
      (hWcont.inner (continuous_eRadial.comp continuous_fst.fst).continuousOn)).neg
    have h2 := ((continuous_snd.continuousOn.mul ((hc.comp continuous_fst.snd).pow 2).continuousOn).mul
      ((hGcont.clm_apply (continuous_eAngular.comp continuous_fst.fst).continuousOn).inner
        (continuous_eAngular.comp continuous_fst.fst).continuousOn))
    exact h1.add h2
  have hdCcont : ContinuousOn (fun p : (ℝ × ℝ) × ℝ ↦ dC p.1.1 p.1.2 p.2) Box := by
    have h1 := ((((continuous_const (y := (2 : ℝ)).mul continuous_snd).mul
      (hc.comp continuous_fst.snd)).mul (hdc.comp continuous_fst.snd)).continuousOn.mul
      (hWcont.inner (continuousOn_const (c := eAxial))))
    have h2 := ((((continuous_snd.pow 2).mul ((hc.comp continuous_fst.snd).pow 2)).mul
      (hdc.comp continuous_fst.snd)).continuousOn.mul
      ((hGcont.clm_apply (continuous_eRadial.comp continuous_fst.fst).continuousOn).inner
        (continuousOn_const (c := eAxial))))
    have h3 := ((continuous_snd.continuousOn.mul ((hc.comp continuous_fst.snd).pow 2).continuousOn).mul
      ((hGcont.clm_apply (continuousOn_const (c := eAxial))).inner
        (continuousOn_const (c := eAxial))))
    exact (h1.add h2).add h3
  have hint_s (f : (ℝ × ℝ) × ℝ → ℝ) (hf : ContinuousOn f Box) :
      ∀ θ ∈ Icc 0 (2 * Real.pi), ∀ z ∈ Icc a b, IntervalIntegrable (fun s ↦ f ((θ, z), s)) volume 0 rMax := by
    intro θ hθ z hz
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hr]
    exact hf.comp (continuousOn_const.prodMk continuousOn_id) (fun s hs ↦ ⟨⟨hθ, hz⟩, hs⟩)
  have hint_θ (f : (ℝ × ℝ) × ℝ → ℝ) (hf : ContinuousOn f Box) :
      ∀ z ∈ Icc a b, ∀ s ∈ Icc 0 rMax, IntervalIntegrable (fun θ ↦ f ((θ, z), s)) volume 0 (2 * Real.pi) := by
    intro z hz s hs
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
    exact hf.comp ((continuousOn_id.prodMk continuousOn_const).prodMk continuousOn_const)
      (fun θ hθ ↦ ⟨⟨hθ, hz⟩, hs⟩)
  have hint_z (f : (ℝ × ℝ) × ℝ → ℝ) (hf : ContinuousOn f Box) :
      ∀ θ ∈ Icc 0 (2 * Real.pi), ∀ s ∈ Icc 0 rMax, IntervalIntegrable (fun z ↦ f ((θ, z), s)) volume a b := by
    intro θ hθ s hs
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hab]
    exact hf.comp ((continuousOn_const.prodMk continuousOn_id).prodMk continuousOn_const)
      (fun z hz ↦ ⟨⟨hθ, hz⟩, hs⟩)
  have hBox_compact : IsCompact Box :=
    (isCompact_Icc.prod isCompact_Icc).prod isCompact_Icc
  let BoxO := (Ioc 0 (2 * Real.pi) ×ˢ Ioc a b) ×ˢ Ioc 0 rMax
  have hBoxO_sub : BoxO ⊆ Box :=
    prod_mono (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self) Ioc_subset_Icc_self
  have hIntBox (f : (ℝ × ℝ) × ℝ → ℝ) (hf : ContinuousOn f Box) :
      Integrable f (((volume.restrict (Ioc 0 (2 * Real.pi))).prod (volume.restrict (Ioc a b))).prod
        (volume.restrict (Ioc 0 rMax))) := by
    have hOn : IntegrableOn f BoxO volume := (hf.integrableOn_compact hBox_compact).mono_set hBoxO_sub
    rw [Measure.prod_restrict, Measure.prod_restrict]
    exact hOn
  have hdA_int := hIntBox (fun p ↦ dA p.1.1 p.1.2 p.2) hdAcont
  have hdB_int := hIntBox (fun p ↦ dB p.1.1 p.1.2 p.2) hdBcont
  have hdC_int := hIntBox (fun p ↦ dC p.1.1 p.1.2 p.2) hdCcont
  have hdA_val {θ z : ℝ} (hθ : θ ∈ Icc 0 (2 * Real.pi)) (hz : z ∈ Icc a b) :
      (∫ s in 0..rMax, dA θ z s) =
        rMax * liftCircle L h z * ⟪W (cylMap h θ z rMax), eRadial θ⟫_ℝ -
          rMax ^ 2 * liftCircle L h z * deriv (liftCircle L h) z * ⟪W (cylMap h θ z rMax), eAxial⟫_ℝ := by
    have h0 : A θ z 0 = 0 := by simp [A]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s hs ↦ hdA_deriv hθ hz (by rwa [uIcc_of_le hr] at hs))
      (hint_s _ hdAcont θ hθ z hz), h0, sub_zero]
  have hdB_val {z s : ℝ} (hz : z ∈ Icc a b) (hs : s ∈ Icc 0 rMax) :
      (∫ θ in 0..2 * Real.pi, dB θ z s) = 0 := by
    have hPer : B (2 * Real.pi) z s = B 0 z s := by
      have hΦ : cylMap h (2 * Real.pi) z s = cylMap h 0 z s := by
        ext i; fin_cases i <;> simp [cylMap_eq]
      have hE : eAngular (2 * Real.pi) = eAngular 0 := by
        ext i; fin_cases i <;> simp [eAngular]
      simp only [B, hΦ, hE]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun θ hθ ↦ hdB_deriv (by rwa [uIcc_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)] at hθ) hz hs)
      (hint_θ _ hdBcont z hz s hs), hPer, sub_self]
  have hdC_val {θ s : ℝ} (hθ : θ ∈ Icc 0 (2 * Real.pi)) (hs : s ∈ Icc 0 rMax) :
      (∫ z in a..b, dC θ z s) =
        s * ((liftCircle L h b) ^ 2 * ⟪W (cylMap h θ b s), eAxial⟫_ℝ -
          (liftCircle L h a) ^ 2 * ⟪W (cylMap h θ a s), eAxial⟫_ℝ) := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun z hz ↦ hdC_deriv hθ (by rwa [uIcc_of_le hab] at hz) hs)
      (hint_z _ hdCcont θ hθ s hs)]
    dsimp only [C]; ring
  let μθ : Measure ℝ := volume.restrict (Ioc 0 (2 * Real.pi))
  let μz : Measure ℝ := volume.restrict (Ioc a b)
  let μs : Measure ℝ := volume.restrict (Ioc 0 rMax)
  have hIter_eq (f : (ℝ × ℝ) × ℝ → ℝ) (hf : Integrable f ((μθ.prod μz).prod μs)) :
      (∫ z in a..b, ∫ θ in 0..2 * Real.pi, ∫ s in 0..rMax, f ((θ, z), s)) =
        ∫ p, f p ∂((μθ.prod μz).prod μs) := by
    have hSwap : ∫ p, f p ∂((μθ.prod μz).prod μs) =
        ∫ z, ∫ θ, ∫ s, f ((θ, z), s) ∂μs ∂μθ ∂μz := by
      rw [integral_prod _ hf, integral_prod_symm _ (hf.integral_prod_left)]
    rw [hSwap, intervalIntegral.integral_of_le hab]
    refine setIntegral_congr_fun measurableSet_Ioc fun z _ ↦ ?_
    rw [intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
    refine setIntegral_congr_fun measurableSet_Ioc fun θ _ ↦ ?_
    exact intervalIntegral.integral_of_le hr
  have hIter_A :
      (∫ p, dA p.1.1 p.1.2 p.2 ∂((μθ.prod μz).prod μs)) =
        ∫ z in a..b, ∫ θ in 0..2 * Real.pi,
          rMax * liftCircle L h z * ⟪W (cylMap h θ z rMax), eRadial θ⟫_ℝ -
            rMax ^ 2 * liftCircle L h z * deriv (liftCircle L h) z *
              ⟪W (cylMap h θ z rMax), eAxial⟫_ℝ := by
    rw [← hIter_eq (fun p ↦ dA p.1.1 p.1.2 p.2) hdA_int]
    rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab]
    refine setIntegral_congr_fun measurableSet_Ioc fun z hz ↦ ?_
    rw [intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi),
      intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
    refine setIntegral_congr_fun measurableSet_Ioc fun θ hθ ↦ ?_
    exact hdA_val (Ioc_subset_Icc_self hθ) (Ioc_subset_Icc_self hz)
  have hIter_B : (∫ p, dB p.1.1 p.1.2 p.2 ∂((μθ.prod μz).prod μs)) = 0 := by
    rw [integral_prod_symm _ hdB_int]
    refine setIntegral_eq_zero_of_forall_eq_zero fun s hs ↦ ?_
    have hBs : Integrable (fun q : ℝ × ℝ ↦ dB q.1 q.2 s) (μθ.prod μz) := by
      have hOn : IntegrableOn (fun q : ℝ × ℝ ↦ dB q.1 q.2 s) (Ioc 0 (2 * Real.pi) ×ˢ Ioc a b) volume :=
        ((hdBcont.comp (continuousOn_id.prodMk continuousOn_const)
          (fun q hq ↦ ⟨hq, Ioc_subset_Icc_self hs⟩)).integrableOn_compact
          (isCompact_Icc.prod isCompact_Icc)).mono_set (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
      rw [Measure.prod_restrict]
      exact hOn
    rw [integral_prod_symm _ hBs]
    refine setIntegral_eq_zero_of_forall_eq_zero fun z hz ↦ ?_
    rw [← intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
    exact hdB_val (Ioc_subset_Icc_self hz) (Ioc_subset_Icc_self hs)
  have hIter_C :
      (∫ p, dC p.1.1 p.1.2 p.2 ∂((μθ.prod μz).prod μs)) =
        ∫ θ in 0..2 * Real.pi, ∫ s in 0..rMax,
          s * ((liftCircle L h b) ^ 2 * ⟪W (cylMap h θ b s), eAxial⟫_ℝ -
            (liftCircle L h a) ^ 2 * ⟪W (cylMap h θ a s), eAxial⟫_ℝ) := by
    let gC (θ s : ℝ) : ℝ :=
      s * ((liftCircle L h b) ^ 2 * ⟪W (cylMap h θ b s), eAxial⟫_ℝ -
        (liftCircle L h a) ^ 2 * ⟪W (cylMap h θ a s), eAxial⟫_ℝ)
    have hGCcont : ContinuousOn (fun p : ℝ × ℝ ↦ gC p.1 p.2) (Icc 0 (2 * Real.pi) ×ˢ Icc 0 rMax) := by
      have hW_b : ContinuousOn (fun p : ℝ × ℝ ↦ W (cylMap h p.1 b p.2))
          (Icc 0 (2 * Real.pi) ×ˢ Icc 0 rMax) :=
        hWcont.comp ((continuousOn_fst.prodMk continuousOn_const).prodMk continuousOn_snd)
          (fun p hp ↦ ⟨⟨hp.1, right_mem_Icc.2 hab⟩, hp.2⟩)
      have hW_a : ContinuousOn (fun p : ℝ × ℝ ↦ W (cylMap h p.1 a p.2))
          (Icc 0 (2 * Real.pi) ×ˢ Icc 0 rMax) :=
        hWcont.comp ((continuousOn_fst.prodMk continuousOn_const).prodMk continuousOn_snd)
          (fun p hp ↦ ⟨⟨hp.1, left_mem_Icc.2 hab⟩, hp.2⟩)
      exact continuousOn_snd.mul
        ((continuousOn_const.mul (hW_b.inner continuousOn_const)).sub
          (continuousOn_const.mul (hW_a.inner continuousOn_const)))
    have hgC_int : Integrable (fun p : ℝ × ℝ ↦ gC p.1 p.2) (μθ.prod μs) := by
      have hOn : IntegrableOn (fun p : ℝ × ℝ ↦ gC p.1 p.2) (Ioc 0 (2 * Real.pi) ×ˢ Ioc 0 rMax) volume :=
        (hGCcont.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
          (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
      rw [Measure.prod_restrict]
      exact hOn
    have hStep1 :
        (∫ p, dC p.1.1 p.1.2 p.2 ∂((μθ.prod μz).prod μs)) =
          ∫ s, ∫ θ, gC θ s ∂μθ ∂μs := by
      rw [integral_prod_symm _ hdC_int]
      refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
      have hCs : Integrable (fun q : ℝ × ℝ ↦ dC q.1 q.2 s) (μθ.prod μz) := by
        have hOn : IntegrableOn (fun q : ℝ × ℝ ↦ dC q.1 q.2 s) (Ioc 0 (2 * Real.pi) ×ˢ Ioc a b) volume :=
          ((hdCcont.comp (continuousOn_id.prodMk continuousOn_const)
            (fun q hq ↦ ⟨hq, Ioc_subset_Icc_self hs⟩)).integrableOn_compact
            (isCompact_Icc.prod isCompact_Icc)).mono_set (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
        rw [Measure.prod_restrict]
        exact hOn
      rw [integral_prod _ hCs]
      refine setIntegral_congr_fun measurableSet_Ioc fun θ hθ ↦ ?_
      rw [← intervalIntegral.integral_of_le hab]
      exact hdC_val (Ioc_subset_Icc_self hθ) (Ioc_subset_Icc_self hs)
    rw [hStep1, ← integral_prod_symm _ hgC_int, integral_prod _ hgC_int]
    rw [intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
    refine setIntegral_congr_fun measurableSet_Ioc fun θ _ ↦ ?_
    exact (intervalIntegral.integral_of_le hr).symm
  have hLHS :
      (∫ z in a..b, ∫ θ in 0..2 * Real.pi, ∫ s in 0..rMax,
        s * (liftCircle L h z) ^ 2 * divergenceOf (G (cylMap h θ z s))) =
        (∫ p, dA p.1.1 p.1.2 p.2 ∂((μθ.prod μz).prod μs)) +
        (∫ p, dB p.1.1 p.1.2 p.2 ∂((μθ.prod μz).prod μs)) +
        (∫ p, dC p.1.1 p.1.2 p.2 ∂((μθ.prod μz).prod μs)) := by
    have hDivCont : ContinuousOn (fun p : (ℝ × ℝ) × ℝ ↦
        p.2 * (liftCircle L h p.1.2) ^ 2 * divergenceOf (G (cylMap h p.1.1 p.1.2 p.2))) Box := by
      refine ContinuousOn.congr ?_ fun p _ ↦ (hSum p.1.1 p.1.2 p.2).symm
      exact (hdAcont.add hdBcont).add hdCcont
    rw [hIter_eq _ (hIntBox _ hDivCont)]
    have hEq : (fun p : (ℝ × ℝ) × ℝ ↦
        p.2 * (liftCircle L h p.1.2) ^ 2 * divergenceOf (G (cylMap h p.1.1 p.1.2 p.2))) =
        (fun p ↦ dA p.1.1 p.1.2 p.2 + dB p.1.1 p.1.2 p.2 + dC p.1.1 p.1.2 p.2) := by
      ext p; exact (hSum p.1.1 p.1.2 p.2).symm
    have hdAB_int : Integrable (fun p ↦ dA p.1.1 p.1.2 p.2 + dB p.1.1 p.1.2 p.2)
        ((μθ.prod μz).prod μs) := hdA_int.add hdB_int
    rw [hEq, integral_add hdAB_int hdC_int, integral_add hdA_int hdB_int]
  rw [hLHS, hIter_A, hIter_B, hIter_C, add_zero]

private theorem cylMap_mem_liftedTube {L : ℝ} {h : AddCircle L → ℝ} (hp : ∀ z, 0 < h z)
    {θ z s : ℝ} (hs₀ : 0 ≤ s) (hs₁ : s < 1) : cylMap h θ z s ∈ liftedTube h := by
  rw [mem_liftedTube_iff_definingFunction_lt hp]
  change (s * liftCircle L h z * Real.cos θ) ^ 2 + (s * liftCircle L h z * Real.sin θ) ^ 2 -
    liftCircle L h z ^ 2 < 0
  have h1 : (s * liftCircle L h z * Real.cos θ) ^ 2 + (s * liftCircle L h z * Real.sin θ) ^ 2 =
      s ^ 2 * liftCircle L h z ^ 2 * (Real.sin θ ^ 2 + Real.cos θ ^ 2) := by ring
  rw [h1, Real.sin_sq_add_cos_sq, mul_one, sub_neg]
  have hs2 : s ^ 2 < 1 := pow_lt_one₀ hs₀ hs₁ two_ne_zero
  simpa only [one_mul, liftCircle] using mul_lt_mul_of_pos_right hs2 (sq_pos_of_pos (hp (z : AddCircle L)))

private theorem cylMap_mem_liftedClosedTube {L : ℝ} {h : AddCircle L → ℝ} (hc : Continuous h)
    (hp : ∀ z, 0 < h z) {θ z s : ℝ} (hs₀ : 0 ≤ s) (hs₁ : s ≤ 1) :
    cylMap h θ z s ∈ liftedClosedTube h := by
  rw [mem_liftedClosedTube_iff_definingFunction_le hc hp]
  change (s * liftCircle L h z * Real.cos θ) ^ 2 + (s * liftCircle L h z * Real.sin θ) ^ 2 -
    liftCircle L h z ^ 2 ≤ 0
  have h1 : (s * liftCircle L h z * Real.cos θ) ^ 2 + (s * liftCircle L h z * Real.sin θ) ^ 2 =
      s ^ 2 * liftCircle L h z ^ 2 * (Real.sin θ ^ 2 + Real.cos θ ^ 2) := by ring
  rw [h1, Real.sin_sq_add_cos_sq, mul_one, sub_nonpos]
  have hs2 : s ^ 2 ≤ 1 := pow_le_one₀ hs₀ hs₁
  simpa only [one_mul] using mul_le_mul_of_nonneg_right hs2 (sq_nonneg _)

private theorem cylMap_one_mem_liftedSurface {L : ℝ} {h : AddCircle L → ℝ} (hc : Continuous h)
    (hp : ∀ z, 0 < h z) (θ z : ℝ) : cylMap h θ z 1 ∈ liftedSurface h := by
  change periodicProjection L (cylMap h θ z 1) ∈ surface h
  rw [surface_eq_radiusGraph hc hp]
  change ‖WithLp.toLp 2 ![1 * liftCircle L h z * Real.cos θ,
    1 * liftCircle L h z * Real.sin θ]‖ = liftCircle L h z
  have hSq : ‖WithLp.toLp 2 ![1 * liftCircle L h z * Real.cos θ,
      1 * liftCircle L h z * Real.sin θ]‖ ^ 2 = liftCircle L h z ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    change (1 * liftCircle L h z * Real.cos θ) ^ 2 + (1 * liftCircle L h z * Real.sin θ) ^ 2 = _
    calc
      _ = liftCircle L h z ^ 2 * (Real.sin θ ^ 2 + Real.cos θ ^ 2) := by ring
      _ = _ := by rw [Real.sin_sq_add_cos_sq, mul_one]
  exact (sq_eq_sq₀ (norm_nonneg _) (hp _).le).mp hSq

private theorem cylMap_one_eq_wallPoint {L : ℝ} (h : AddCircle L → ℝ) (θ z : ℝ) :
    cylMap h θ z 1 = wallPoint (liftCircle L h) (θ : Real.Angle) z := by
  rw [wallPoint_eq]
  ext i
  fin_cases i <;> simp [cylMap_eq]

private theorem volumeCut_subset_liftedTube {L : ℝ} {h : AddCircle L → ℝ} (hp : ∀ z, 0 < h z)
    (J : Set ℝ) : AppC.Lemma03WallPolar.volumeCut (liftCircle L h) J ⊆ liftedTube h := by
  intro x hx
  change x 2 ∈ _ ∧ ‖WithLp.toLp 2 ![x 0, x 1]‖ < liftCircle L h (x 2) at hx
  rw [mem_liftedTube_iff hp]
  exact hx.2

private theorem rampSlab_Ioo_ae_eq_volumeCut_Ico {L : ℝ} (h : AddCircle L → ℝ) (c₁ c₂ : ℝ) :
    rampSlab (liftCircle L h) (Ioo c₁ c₂) =ᵐ[volume]
      AppC.Lemma03WallPolar.volumeCut (liftCircle L h) (Ico c₁ c₂) := by
  change (rampSlab (liftCircle L h) (Ioo c₁ c₂) : Set Cartesian) =ᵐ[volume]
    rampSlab (liftCircle L h) (Ico c₁ c₂)
  have hDiff : ∀ᵐ x : Cartesian, x 2 ≠ c₁ := AppC.Lemma02RampCancellation.ae_axial_ne c₁
  filter_upwards [hDiff] with x hx
  simp only [rampSlab, mem_Ioo, mem_Ico]
  exact propext ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨⟨h1.le, h2⟩, h3⟩,
    fun ⟨⟨h1, h2⟩, h3⟩ => ⟨⟨lt_of_le_of_ne h1 hx.symm, h2⟩, h3⟩⟩

private theorem integral_volumeCut_eq_cylMap {L : ℝ} {h : AddCircle L → ℝ}
    (hh : ContDiff ℝ 1 (liftCircle L h)) (hp : ∀ z, 0 < h z) {a b : ℝ} (hab : a ≤ b)
    {F : Cartesian → ℝ} (hF : ContinuousOn F (liftedClosedTube h)) :
    (∫ x in AppC.Lemma03WallPolar.volumeCut (liftCircle L h) (Ico a b), F x) =
      ∫ z in a..b, ∫ θ in 0..2 * Real.pi, ∫ s in 0..1,
        s * (liftCircle L h z) ^ 2 * F (cylMap h θ z s) := by
  have hcL : Continuous (liftCircle L h) := hh.continuous
  have hc : Continuous h := continuous_coinduced_dom.mpr hcL
  have hBoxC : IsCompact ((Icc 0 (2 * Real.pi) ×ˢ Icc a b) ×ˢ Icc (0 : ℝ) 1) :=
    (isCompact_Icc.prod isCompact_Icc).prod isCompact_Icc
  have hMaps : MapsTo (fun q : (ℝ × ℝ) × ℝ ↦ cylMap h q.1.1 q.1.2 q.2)
      ((Icc 0 (2 * Real.pi) ×ˢ Icc a b) ×ˢ Icc (0 : ℝ) 1) (liftedClosedTube h) :=
    fun q hq ↦ cylMap_mem_liftedClosedTube hc hp hq.2.1 hq.2.2
  have hFC : ContinuousOn (fun q : (ℝ × ℝ) × ℝ ↦ F (cylMap h q.1.1 q.1.2 q.2))
      ((Icc 0 (2 * Real.pi) ×ˢ Icc a b) ×ˢ Icc (0 : ℝ) 1) :=
    hF.comp (continuous_cylMap hcL).continuousOn hMaps
  obtain ⟨M, hM⟩ := hBoxC.exists_bound_of_continuousOn hFC
  let ρR := AppC.Lemma03WallPolar.unitRadialMeasure
  let ρB := AppC.Lemma03WallPolar.radialBaseMeasure (liftCircle L h) (Ico a b)
  let ρW := AppC.Lemma03WallPolar.wallParameterMeasure (Ico a b)
  have hρW_eq : ρW = volume.restrict (Ioc 0 (2 * Real.pi) ×ˢ Ico a b) := by
    unfold ρW AppC.Lemma03WallPolar.wallParameterMeasure
    rw [Measure.prod_restrict]
    rfl
  have hFiniteW : IsFiniteMeasure ρW := by
    constructor
    rw [hρW_eq, Measure.restrict_apply_univ, Measure.volume_eq_prod, Measure.prod_prod,
      Real.volume_Ioc, Real.volume_Ico]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
  have hBaseM : Measurable (fun p : ℝ × ℝ ↦ ENNReal.ofReal (liftCircle L h p.2 ^ 2)) :=
    ((hcL.comp continuous_snd).pow 2).measurable.ennreal_ofReal
  obtain ⟨Mh, hMh⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((hcL.pow 2).continuousOn : ContinuousOn (fun z ↦ liftCircle L h z ^ 2) (Icc a b))
  have hAE_B : ∀ᵐ p ∂ρW, ENNReal.ofReal (liftCircle L h p.2 ^ 2) ≤ ENNReal.ofReal (max Mh 0) := by
    rw [hρW_eq]
    filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ico)] with p hp
    apply ENNReal.ofReal_le_ofReal
    have hp2 : p.2 ∈ Icc a b := Ico_subset_Icc_self hp.2
    exact ((Real.norm_of_nonneg (sq_nonneg _)).symm.trans_le (hMh p.2 hp2)).trans (le_max_left _ _)
  have hFiniteB : IsFiniteMeasure ρB := by
    constructor
    unfold ρB AppC.Lemma03WallPolar.radialBaseMeasure
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    calc
      ∫⁻ p, ENNReal.ofReal (liftCircle L h p.2 ^ 2) ∂ρW
        ≤ ∫⁻ _ : ℝ × ℝ, ENNReal.ofReal (max Mh 0) ∂ρW := lintegral_mono_ae hAE_B
      _ = ENNReal.ofReal (max Mh 0) * ρW univ := lintegral_const _
      _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)
  have hAE_R : ∀ᵐ s ∂(volume.restrict (Ioc (0 : ℝ) 1)), ENNReal.ofReal s ≤ 1 := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    exact ENNReal.ofReal_le_one.mpr hs.2
  have hFiniteR : IsFiniteMeasure ρR := by
    constructor
    unfold ρR AppC.Lemma03WallPolar.unitRadialMeasure
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    calc
      ∫⁻ s, ENNReal.ofReal s ∂volume.restrict (Ioc (0 : ℝ) 1)
        ≤ ∫⁻ _ : ℝ, (1 : ℝ≥0∞) ∂volume.restrict (Ioc (0 : ℝ) 1) := lintegral_mono_ae hAE_R
      _ = volume (Ioc (0 : ℝ) 1) := by simp
      _ < ⊤ := by simp
  have hAE_Box : ∀ᵐ q ∂(ρB.prod ρR), q ∈ (Ioc 0 (2 * Real.pi) ×ˢ Ico a b) ×ˢ Ioc (0 : ℝ) 1 := by
    let S₁ : Set (ℝ × ℝ) := Ioc 0 (2 * Real.pi) ×ˢ Ico a b
    let S₂ : Set ℝ := Ioc (0 : ℝ) 1
    have h1 : ρB S₁ᶜ = 0 := by
      change ρB {p | ¬ p ∈ S₁} = 0
      rw [← ae_iff]
      refine withDensity_absolutelyContinuous _ _ ?_
      rw [show AppC.Lemma03WallPolar.wallParameterMeasure (Ico a b) = volume.restrict S₁ from hρW_eq]
      exact ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ico)
    have h2 : ρR S₂ᶜ = 0 := by
      change ρR {s | ¬ s ∈ S₂} = 0
      rw [← ae_iff]
      exact withDensity_absolutelyContinuous _ _ (ae_restrict_mem measurableSet_Ioc)
    rw [ae_iff]
    have hSub : (S₁ ×ˢ S₂)ᶜ ⊆ (S₁ᶜ ×ˢ univ) ∪ (univ ×ˢ S₂ᶜ) := by
      intro q hq
      by_cases hq1 : q.1 ∈ S₁
      · exact Or.inr ⟨trivial, fun hq2 ↦ hq ⟨hq1, hq2⟩⟩
      · exact Or.inl ⟨hq1, trivial⟩
    refine measure_mono_null hSub (measure_union_null ?_ ?_)
    · rw [Measure.prod_prod, h1, zero_mul]
    · rw [Measure.prod_prod, h2, mul_zero]
  have hAE_Box_Icc : ∀ᵐ q ∂(ρB.prod ρR), q ∈ (Icc 0 (2 * Real.pi) ×ˢ Icc a b) ×ˢ Icc (0 : ℝ) 1 :=
    hAE_Box.mono fun q hq ↦ ⟨⟨Ioc_subset_Icc_self hq.1.1, Ico_subset_Icc_self hq.1.2⟩, Ioc_subset_Icc_self hq.2⟩
  have hBoxM : MeasurableSet ((Icc 0 (2 * Real.pi) ×ˢ Icc a b) ×ˢ Icc (0 : ℝ) 1) :=
    (measurableSet_Icc.prod measurableSet_Icc).prod measurableSet_Icc
  have hIntProd : Integrable (fun q : (ℝ × ℝ) × ℝ ↦ F (cylMap h q.1.1 q.1.2 q.2)) (ρB.prod ρR) := by
    refine Integrable.of_bound ?_ (max M 0) ?_
    · rw [← Measure.restrict_eq_self_of_ae_mem hAE_Box_Icc]
      exact hFC.aestronglyMeasurable hBoxM
    · filter_upwards [hAE_Box_Icc] with q hq
      exact (hM q hq).trans (le_max_left _ _)
  have hMP := AppC.Lemma03WallPolar.measurePreserving_radialLift hh (fun z ↦ hp (z : AddCircle L))
    (measurableSet_Ico : MeasurableSet (Ico a b))
  have hF_meas : AEStronglyMeasurable F
      (volume.restrict (AppC.Lemma03WallPolar.volumeCut (liftCircle L h) (Ico a b))) := by
    have hSub : AppC.Lemma03WallPolar.volumeCut (liftCircle L h) (Ico a b) ⊆ liftedClosedTube h :=
      (volumeCut_subset_liftedTube hp _).trans fun _ hx => subset_closure hx
    have hClosed : IsClosed (liftedClosedTube h) :=
      isClosed_closure.preimage (continuous_periodicProjection L)
    exact (hF.aestronglyMeasurable hClosed.measurableSet).mono_measure
      (Measure.restrict_mono hSub le_rfl)
  change (∫ y, F y ∂volume.restrict (AppC.Lemma03WallPolar.volumeCut (liftCircle L h) (Ico a b))) = _
  have hMap : Measure.map (fun q : (ℝ × ℝ) × ℝ ↦ cylMap h q.1.1 q.1.2 q.2) (ρB.prod ρR) =
      volume.restrict (AppC.Lemma03WallPolar.volumeCut (liftCircle L h) (Ico a b)) := hMP.map_eq
  rw [← hMap, integral_map (continuous_cylMap hcL).measurable.aemeasurable (hMap ▸ hF_meas)]
  change (∫ q, F (cylMap h q.1.1 q.1.2 q.2) ∂(ρB.prod ρR)) = _
  rw [integral_prod _ hIntProd]
  have hStepR (p : ℝ × ℝ) :
      (∫ s, F (cylMap h p.1 p.2 s) ∂ρR) =
        ∫ s in Ioc (0 : ℝ) 1, s * F (cylMap h p.1 p.2 s) := by
    have hmR : AEMeasurable (fun s : ℝ ↦ ENNReal.ofReal s) (volume.restrict (Ioc (0 : ℝ) 1)) :=
      (measurable_id.ennreal_ofReal : Measurable fun s : ℝ ↦ ENNReal.ofReal s).aemeasurable
    change (∫ s, F (cylMap h p.1 p.2 s) ∂(volume.restrict (Ioc 0 1)).withDensity
      (fun s : ℝ ↦ ENNReal.ofReal s)) = _
    rw [integral_withDensity_eq_integral_toReal_smul₀ hmR
      (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
    rw [ENNReal.toReal_ofReal hs.1.le, smul_eq_mul]
  simp_rw [hStepR]
  unfold ρB AppC.Lemma03WallPolar.radialBaseMeasure
  rw [integral_withDensity_eq_integral_toReal_smul₀ hBaseM.aemeasurable
    (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  have hPull :
      (∫ p : ℝ × ℝ, (ENNReal.ofReal (liftCircle L h p.2 ^ 2)).toReal •
          (∫ s in Ioc (0 : ℝ) 1, s * F (cylMap h p.1 p.2 s)) ∂ρW) =
        ∫ p : ℝ × ℝ, (∫ s in Ioc (0 : ℝ) 1,
          s * (liftCircle L h p.2) ^ 2 * F (cylMap h p.1 p.2 s)) ∂ρW := by
    refine integral_congr_ae (ae_of_all _ fun p ↦ ?_)
    dsimp only
    rw [ENNReal.toReal_ofReal (sq_nonneg _), smul_eq_mul, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ ?_
    ring
  rw [hPull]
  let g (q : (ℝ × ℝ) × ℝ) : ℝ :=
    q.2 * (liftCircle L h q.1.2) ^ 2 * F (cylMap h q.1.1 q.1.2 q.2)
  have hgCont : ContinuousOn g ((Icc 0 (2 * Real.pi) ×ˢ Icc a b) ×ˢ Icc (0 : ℝ) 1) :=
    (continuousOn_snd.mul ((hcL.comp continuous_fst.snd).pow 2).continuousOn).mul hFC
  have hgInt : Integrable g (ρW.prod (volume.restrict (Ioc (0 : ℝ) 1))) := by
    have hSub : (Ioc 0 (2 * Real.pi) ×ˢ Ico a b) ×ˢ Ioc (0 : ℝ) 1 ⊆
        (Icc 0 (2 * Real.pi) ×ˢ Icc a b) ×ˢ Icc (0 : ℝ) 1 :=
      prod_mono (prod_mono Ioc_subset_Icc_self Ico_subset_Icc_self) Ioc_subset_Icc_self
    have hOn : IntegrableOn g ((Ioc 0 (2 * Real.pi) ×ˢ Ico a b) ×ˢ Ioc (0 : ℝ) 1) volume :=
      (hgCont.integrableOn_compact hBoxC).mono_set hSub
    rw [hρW_eq, Measure.prod_restrict]
    exact hOn
  have hSwap1 :
      (∫ p, (∫ s in Ioc (0 : ℝ) 1, g (p, s)) ∂ρW) =
        ∫ z in Ico a b, ∫ θ in Ioc 0 (2 * Real.pi), ∫ s in Ioc (0 : ℝ) 1, g ((θ, z), s) := by
    have hgB : Integrable (fun p : ℝ × ℝ ↦ ∫ s in Ioc (0 : ℝ) 1, g (p, s)) ρW :=
      hgInt.integral_prod_left
    change (∫ p, (fun q ↦ ∫ s in Ioc (0 : ℝ) 1, g (q, s)) p ∂AppC.Lemma03WallPolar.wallParameterMeasure (Ico a b)) = _
    unfold AppC.Lemma03WallPolar.wallParameterMeasure at hgB ⊢
    exact integral_prod_symm _ hgB
  change (∫ p, (∫ s in Ioc (0 : ℝ) 1, g (p, s)) ∂ρW) = _
  rw [hSwap1, restrict_Ico_eq_restrict_Ioc, intervalIntegral.integral_of_le hab]
  refine setIntegral_congr_fun measurableSet_Ioc fun z _ ↦ ?_
  rw [intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
  refine setIntegral_congr_fun measurableSet_Ioc fun θ _ ↦ ?_
  exact (intervalIntegral.integral_of_le zero_le_one).symm

private def realAdjointCLM : (Cartesian →L[ℝ] Cartesian) →L[ℝ] (Cartesian →L[ℝ] Cartesian) :=
  LinearMap.mkContinuous
    { toFun := ContinuousLinearMap.adjoint
      map_add' := fun A B ↦ by
        apply ContinuousLinearMap.ext
        intro v
        apply ext_inner_left ℝ
        intro u
        rw [ContinuousLinearMap.adjoint_inner_right, add_apply, add_apply,
          inner_add_left, inner_add_right, ContinuousLinearMap.adjoint_inner_right,
          ContinuousLinearMap.adjoint_inner_right]
      map_smul' := fun c A ↦ by
        apply ContinuousLinearMap.ext
        intro v
        apply ext_inner_left ℝ
        intro u
        rw [ContinuousLinearMap.adjoint_inner_right, smul_apply, smul_apply,
          RingHom.id_apply, real_inner_smul_left, real_inner_smul_right,
          ContinuousLinearMap.adjoint_inner_right] }
    1
    fun A ↦ by
      rw [one_mul]
      refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg A) fun v ↦ ?_
      by_cases hv : A.adjoint v = 0
      · change ‖A.adjoint v‖ ≤ ‖A‖ * ‖v‖; rw [hv, norm_zero]; positivity
      have hSq : ‖A.adjoint v‖ ^ 2 ≤ (‖A‖ * ‖v‖) * ‖A.adjoint v‖ := by
        calc
          ‖A.adjoint v‖ ^ 2 = ⟪A.adjoint v, A.adjoint v⟫_ℝ := (real_inner_self_eq_norm_sq _).symm
          _ = ⟪A (A.adjoint v), v⟫_ℝ := ContinuousLinearMap.adjoint_inner_right A (A.adjoint v) v
          _ = ⟪v, A (A.adjoint v)⟫_ℝ := real_inner_comm _ _
          _ ≤ ‖v‖ * ‖A (A.adjoint v)‖ := real_inner_le_norm _ _
          _ ≤ ‖v‖ * (‖A‖ * ‖A.adjoint v‖) := by gcongr; exact A.le_opNorm _
          _ = (‖A‖ * ‖v‖) * ‖A.adjoint v‖ := by ring
      exact le_of_mul_le_mul_right (by simpa [sq] using hSq) (norm_pos_iff.mpr hv)

@[simp] private theorem realAdjointCLM_apply (A : Cartesian →L[ℝ] Cartesian) :
    realAdjointCLM A = A.adjoint := rfl

private def strainCLM : (Cartesian →L[ℝ] Cartesian) →L[ℝ] (Cartesian →L[ℝ] Cartesian) :=
  (1 / 2 : ℝ) • (ContinuousLinearMap.id ℝ (Cartesian →L[ℝ] Cartesian) + realAdjointCLM)

private theorem stress_one_eq (q : ℝ) (A : Cartesian →L[ℝ] Cartesian) :
    stress 1 q A = (-q) • ContinuousLinearMap.id ℝ Cartesian + (2 : ℝ) • strainCLM A := by
  ext v
  simp [stress, strain, strainCLM, realAdjointCLM_apply, add_apply, smul_apply]

private theorem continuousOn_stress_one {s : Set Cartesian} {q : Cartesian → ℝ}
    {A : Cartesian → Cartesian →L[ℝ] Cartesian} (hq : ContinuousOn q s) (hA : ContinuousOn A s) :
    ContinuousOn (fun x => stress 1 (q x) (A x)) s := by
  simp_rw [stress_one_eq]
  exact (hq.neg.smul continuousOn_const).add
    ((continuousOn_const : ContinuousOn (fun _ : Cartesian => (2 : ℝ)) s).smul
      (strainCLM.continuous.comp_continuousOn hA))

private theorem continuous_stress_one {q : Cartesian → ℝ}
    {A : Cartesian → Cartesian →L[ℝ] Cartesian} (hq : Continuous q) (hA : Continuous A) :
    Continuous (fun x => stress 1 (q x) (A x)) := by
  simp_rw [stress_one_eq]
  exact (hq.neg.smul continuous_const).add
    ((continuous_const : Continuous (fun _ : Cartesian => (2 : ℝ))).smul
      (strainCLM.continuous.comp hA))

private theorem transverse_coord_abs_le (a b : ℝ) :
    |a| ≤ ‖(WithLp.toLp 2 ![a, b] : Transverse)‖ ∧
      |b| ≤ ‖(WithLp.toLp 2 ![a, b] : Transverse)‖ :=
  ⟨by have h := PiLp.norm_apply_le (WithLp.toLp 2 ![a, b] : Transverse) 0
      rwa [Real.norm_eq_abs] at h,
    by have h := PiLp.norm_apply_le (WithLp.toLp 2 ![a, b] : Transverse) 1
       rwa [Real.norm_eq_abs] at h⟩

private theorem stress_selfAdjoint (η p : ℝ) (A : Cartesian →L[ℝ] Cartesian) :
    (stress η p A).adjoint = stress η p A := by
  rw [stress, strain]
  have hadjAdd (S T : Cartesian →L[ℝ] Cartesian) : (S + T).adjoint = S.adjoint + T.adjoint :=
    realAdjointCLM.map_add S T
  have hadjSmul (c : ℝ) (S : Cartesian →L[ℝ] Cartesian) : (c • S).adjoint = c • S.adjoint :=
    realAdjointCLM.map_smul c S
  simp only [hadjAdd, hadjSmul, ContinuousLinearMap.adjoint_id, ContinuousLinearMap.adjoint_adjoint]
  rw [add_comm A.adjoint A]

private theorem frobeniusPairing_id_left (H : Cartesian →L[ℝ] Cartesian) :
    frobeniusPairing (ContinuousLinearMap.id ℝ Cartesian) H = divergenceOf H := by
  unfold frobeniusPairing divergenceOf
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  change ⟪ContinuousLinearMap.id ℝ Cartesian (EuclideanSpace.single i 1),
      H (EuclideanSpace.single i 1)⟫_ℝ = (H (EuclideanSpace.single i 1)).ofLp i
  rw [ContinuousLinearMap.id_apply, EuclideanSpace.inner_single_left, map_one, one_mul]

private def divergenceCLM : (Cartesian →L[ℝ] Cartesian) →L[ℝ] ℝ :=
  ∑ i : Fin 3, (EuclideanSpace.proj i).comp
    (ContinuousLinearMap.apply ℝ Cartesian (EuclideanSpace.single i (1 : ℝ)))

private theorem divergenceCLM_apply (A : Cartesian →L[ℝ] Cartesian) :
    divergenceCLM A = divergenceOf A := by
  simp [divergenceCLM, divergenceOf]

private theorem div_stress_mul_test_zeroDiv {U : Set Cartesian} (hOpen : IsOpen U) {x : Cartesian}
    (hx : x ∈ U) {u : Cartesian → Cartesian} (hu2 : ContDiffOn ℝ 2 u U)
    {p : Cartesian → ℝ} (hp1 : ContDiffOn ℝ 1 p U)
    (hd : ∀ y ∈ U, divergenceOf (fderiv ℝ u y) = 0)
    {ψ : Cartesian → Cartesian} (hψ1 : ContDiffOn ℝ 1 ψ U) :
    ∃ DW : Cartesian →L[ℝ] Cartesian,
      HasFDerivAt (fun y ↦ stress 1 (p y) (fderiv ℝ u y) (ψ y)) DW x ∧
      divergenceOf DW =
        ⟪InnerProductSpace.laplacianWithin u U x - gradientWithin p U x, ψ x⟫_ℝ +
          frobeniusPairing (stress 1 (p x) (fderiv ℝ u x)) (fderiv ℝ ψ x) := by
  have hu2At : ContDiffAt ℝ 2 u x := hu2.contDiffAt (hOpen.mem_nhds hx)
  have hp1At : ContDiffAt ℝ 1 p x := hp1.contDiffAt (hOpen.mem_nhds hx)
  have hψ1At : ContDiffAt ℝ 1 ψ x := hψ1.contDiffAt (hOpen.mem_nhds hx)
  have huDeriv : HasFDerivAt (fderiv ℝ u) (fderiv ℝ (fderiv ℝ u) x) x :=
    ((hu2At.fderiv_right (m := 1) (by decide)).differentiableAt one_ne_zero).hasFDerivAt
  have hpDeriv : HasFDerivAt p (fderiv ℝ p x) x :=
    (hp1At.differentiableAt one_ne_zero).hasFDerivAt
  have hψDeriv : HasFDerivAt ψ (fderiv ℝ ψ x) x :=
    (hψ1At.differentiableAt one_ne_zero).hasFDerivAt
  let Du₁ := fderiv ℝ u x
  let Du₂ := fderiv ℝ (fderiv ℝ u) x
  have hSym : ∀ a b : Cartesian, Du₂ a b = Du₂ b a :=
    fun a b ↦ (hu2At.isSymmSndFDerivAt (by simp)).eq a b
  have h1 : HasFDerivAt (fun y ↦ (-p y) • ψ y)
      ((-fderiv ℝ p x).smulRight (ψ x) + (-p x) • fderiv ℝ ψ x) x := by
    refine (hpDeriv.neg.smul hψDeriv).congr_fderiv ?_
    ext y; simp [add_comm]
  have h2 : HasFDerivAt (fun y ↦ (fderiv ℝ u y) (ψ y))
      (Du₂.flip (ψ x) + Du₁.comp (fderiv ℝ ψ x)) x :=
    (huDeriv.clm_apply hψDeriv).congr_fderiv (add_comm _ _)
  have h3 : HasFDerivAt (fun y ↦ (fderiv ℝ u y).adjoint (ψ y))
      ((realAdjointCLM.comp Du₂).flip (ψ x) + Du₁.adjoint.comp (fderiv ℝ ψ x)) x :=
    ((realAdjointCLM.hasFDerivAt.comp x huDeriv).clm_apply hψDeriv).congr_fderiv (add_comm _ _)
  let DW : Cartesian →L[ℝ] Cartesian :=
    ((-fderiv ℝ p x).smulRight (ψ x) + (-p x) • fderiv ℝ ψ x) +
      ((Du₂.flip (ψ x) + Du₁.comp (fderiv ℝ ψ x)) +
        ((realAdjointCLM.comp Du₂).flip (ψ x) + Du₁.adjoint.comp (fderiv ℝ ψ x)))
  refine ⟨DW, ?_, ?_⟩
  · have hSum : HasFDerivAt
        (fun y ↦ (-p y) • ψ y + ((fderiv ℝ u y) (ψ y) + (fderiv ℝ u y).adjoint (ψ y)))
        DW x := h1.add (h2.add h3)
    refine hSum.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ ?_)
    simp [stress, strain, smul_add, smul_smul]
  have hDiv_add (A B : Cartesian →L[ℝ] Cartesian) :
      divergenceOf (A + B) = divergenceOf A + divergenceOf B := by
    unfold divergenceOf; simp [Finset.sum_add_distrib]
  have hDiv_smul (c : ℝ) (A : Cartesian →L[ℝ] Cartesian) :
      divergenceOf (c • A) = c * divergenceOf A := by
    unfold divergenceOf; simp [Finset.mul_sum]
  have divergenceOf_smulRight (φ : Cartesian →L[ℝ] ℝ) (e : Cartesian) :
      divergenceOf (φ.smulRight e) = φ e := by
    unfold divergenceOf
    simp only [ContinuousLinearMap.smulRight_apply, PiLp.smul_apply, smul_eq_mul]
    have hRep : (∑ i : Fin 3, e i • (EuclideanSpace.single i (1 : ℝ) : Cartesian)) = e := by
      ext j; fin_cases j <;> simp [Fin.sum_univ_three]
    calc
      ∑ i : Fin 3, φ (EuclideanSpace.single i 1) * e i
        = ∑ i : Fin 3, e i * φ (EuclideanSpace.single i 1) :=
            Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
      _ = φ (∑ i : Fin 3, e i • (EuclideanSpace.single i (1 : ℝ) : Cartesian)) := by
            rw [map_sum]
            refine Finset.sum_congr rfl fun i _ ↦ (map_smul φ (e i) _).symm
      _ = φ e := by rw [hRep]
  have hGrad_p : fderiv ℝ p x (ψ x) = ⟪gradientWithin p U x, ψ x⟫_ℝ := by
    have hEq : gradientWithin p U x = (InnerProductSpace.toDual ℝ Cartesian).symm (fderiv ℝ p x) := by
      unfold gradientWithin
      rw [fderivWithin_of_isOpen hOpen hx]
    rw [hEq, InnerProductSpace.toDual_symm_apply]
  have hDiv_Du2 : divergenceOf (Du₂ (ψ x)) = 0 := by
    have hd_deriv : HasFDerivAt (fun _ : Cartesian => (0 : ℝ)) (divergenceCLM.comp Du₂) x := by
      refine (divergenceCLM.hasFDerivAt.comp x huDeriv).congr_of_eventuallyEq ?_
      filter_upwards [hOpen.mem_nhds hx] with y hy
      rw [Function.comp_apply, divergenceCLM_apply, hd y hy]
    have hEq : divergenceCLM.comp Du₂ = 0 :=
      hd_deriv.unique (hasFDerivAt_const (0 : ℝ) x)
    have h0 := congrArg (fun φ => φ (ψ x)) hEq
    simpa only [ContinuousLinearMap.comp_apply, divergenceCLM_apply, zero_apply] using h0
  have hDiv_flip : divergenceOf (Du₂.flip (ψ x)) = 0 := by
    rw [← hDiv_Du2]
    unfold divergenceOf
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [ContinuousLinearMap.flip_apply, hSym]
  have hInnerL (v : Cartesian) (i : Fin 3) : ⟪EuclideanSpace.single i 1, v⟫_ℝ = v.ofLp i := by
    simp [EuclideanSpace.inner_single_left]
  have hLap : divergenceOf ((realAdjointCLM.comp Du₂).flip (ψ x)) =
      ⟪InnerProductSpace.laplacianWithin u U x, ψ x⟫_ℝ := by
    have hLapEq : InnerProductSpace.laplacianWithin u U x =
        ∑ i : Fin 3, Du₂ (EuclideanSpace.single i 1) (EuclideanSpace.single i 1) := by
      rw [InnerProductSpace.laplacianWithin_eq_iteratedFDerivWithin_orthonormalBasis u
        hOpen.uniqueDiffOn hx (EuclideanSpace.basisFun (Fin 3) ℝ)]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [iteratedFDerivWithin_of_isOpen 2 hOpen hx, EuclideanSpace.basisFun_apply]
      simp [Du₂, iteratedFDeriv_two_apply]
    rw [hLapEq, sum_inner]
    unfold divergenceOf
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [ContinuousLinearMap.flip_apply, ContinuousLinearMap.comp_apply, realAdjointCLM_apply]
    change ((Du₂ (EuclideanSpace.single i 1)).adjoint (ψ x)).ofLp i =
      ⟪Du₂ (EuclideanSpace.single i 1) (EuclideanSpace.single i 1), ψ x⟫_ℝ
    rw [← hInnerL _ i, ← ContinuousLinearMap.adjoint_inner_right]
  have hTestPair :
      (-p x) * divergenceOf (fderiv ℝ ψ x) +
        (divergenceOf (Du₁.comp (fderiv ℝ ψ x)) +
          divergenceOf (Du₁.adjoint.comp (fderiv ℝ ψ x))) =
        frobeniusPairing (stress 1 (p x) Du₁) (fderiv ℝ ψ x) := by
    have hStress_apply (v : Cartesian) :
        stress 1 (p x) Du₁ v = (-p x) • v + (Du₁ v + Du₁.adjoint v) := by
      simp only [stress, strain, add_apply, smul_apply, ContinuousLinearMap.id_apply, smul_smul]
      norm_num
    unfold frobeniusPairing
    have h1_pair : divergenceOf (fderiv ℝ ψ x) =
        ∑ i : Fin 3, ⟪EuclideanSpace.single i 1, fderiv ℝ ψ x (EuclideanSpace.single i 1)⟫_ℝ := by
      unfold divergenceOf
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      exact (hInnerL (fderiv ℝ ψ x (EuclideanSpace.single i 1)) i).symm
    have h2_pair : divergenceOf (Du₁.comp (fderiv ℝ ψ x)) =
        ∑ i : Fin 3, ⟪Du₁.adjoint (EuclideanSpace.single i 1),
          fderiv ℝ ψ x (EuclideanSpace.single i 1)⟫_ℝ := by
      unfold divergenceOf
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [ContinuousLinearMap.comp_apply]
      change (Du₁ (fderiv ℝ ψ x (EuclideanSpace.single i 1))).ofLp i = _
      exact (hInnerL _ i).symm.trans
        (ContinuousLinearMap.adjoint_inner_left Du₁
          (fderiv ℝ ψ x (EuclideanSpace.single i 1)) (EuclideanSpace.single i 1)).symm
    have h3_pair : divergenceOf (Du₁.adjoint.comp (fderiv ℝ ψ x)) =
        ∑ i : Fin 3, ⟪Du₁ (EuclideanSpace.single i 1),
          fderiv ℝ ψ x (EuclideanSpace.single i 1)⟫_ℝ := by
      unfold divergenceOf
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [ContinuousLinearMap.comp_apply]
      change (Du₁.adjoint (fderiv ℝ ψ x (EuclideanSpace.single i 1))).ofLp i = _
      exact (hInnerL _ i).symm.trans
        (ContinuousLinearMap.adjoint_inner_right Du₁
          (EuclideanSpace.single i 1) (fderiv ℝ ψ x (EuclideanSpace.single i 1)))
    rw [h1_pair, h2_pair, h3_pair]
    change _ = ∑ i : Fin 3,
      ⟪stress 1 (p x) Du₁ (EuclideanSpace.single i 1), fderiv ℝ ψ x (EuclideanSpace.single i 1)⟫_ℝ
    simp only [hStress_apply, inner_add_left, real_inner_smul_left, Finset.sum_add_distrib,
      ← Finset.mul_sum]
    ring
  dsimp only [DW]
  simp only [hDiv_add, hDiv_smul, divergenceOf_smulRight, neg_apply, hGrad_p, hDiv_flip, hLap]
  rw [inner_sub_left]
  linarith [hTestPair]

set_option maxHeartbeats 800000 in
/-- Compact-support Cauchy stress integration by parts on a bounded cylindrical cut. -/
theorem stress_ibp_on_volumeCut {M : ℝ} [Fact (0 < M)] {b : AddCircle M → ℝ}
    (hb : ContDiff ℝ 2 (liftCircle M b)) (hp : ∀ z, 0 < b z)
    {u : Cartesian → Cartesian} (hu2 : ContDiffOn ℝ 2 u (liftedTube b))
    (hu1 : ContDiffOn ℝ 1 u (liftedClosedTube b))
    {p : Cartesian → ℝ} (hp1 : ContDiffOn ℝ 1 p (liftedTube b))
    (hp0 : ContinuousOn p (liftedClosedTube b))
    {f : Cartesian → Cartesian} (hfCont : ContinuousOn f (liftedClosedTube b))
    (hMom : ∀ x ∈ liftedTube b,
      -InnerProductSpace.laplacianWithin u (liftedTube b) x +
        gradientWithin p (liftedTube b) x = f x)
    (hIncomp : ∀ x ∈ liftedTube b,
      divergenceOf (fderivWithin ℝ u (liftedTube b) x) = 0)
    {g : Cartesian → Cartesian}
    (hgCont : ContinuousOn (fun q : ℝ × Real.Angle => g (wallPoint (liftCircle M b) q.2 q.1)) univ)
    (hTraction : ∀ x ∈ liftedSurface b,
      stress 1 (p x) (fderivWithin ℝ u (liftedClosedTube b) x)
        (outwardNormal b (periodicProjection M x).1 (x 2)) = g x)
    {c₁ c₂ : ℝ} (hc : c₁ ≤ c₂)
    {ψ : Cartesian → Cartesian} (hψ1 : ContDiffOn ℝ 1 ψ (liftedClosedTube b))
    (hψSupp : ∀ x ∈ liftedClosedTube b, x 2 ∉ Ioo c₁ c₂ → ψ x = 0) :
    (∫ x in AppC.Lemma03WallPolar.volumeCut (liftCircle M b) (Ico c₁ c₂),
      frobeniusPairing (stress 1 (p x) (fderivWithin ℝ u (liftedTube b) x))
        (fderivWithin ℝ ψ (liftedTube b) x)) =
      (∫ x in AppC.Lemma03WallPolar.volumeCut (liftCircle M b) (Ico c₁ c₂), ⟪f x, ψ x⟫_ℝ) +
        (∫ q in Ioo c₁ c₂ ×ˢ univ,
          ⟪g (wallPoint (liftCircle M b) q.2 q.1),
            ψ (wallPoint (liftCircle M b) q.2 q.1)⟫_ℝ ∂globalWallMeasure (liftCircle M b)) := by
  classical
  have hcL : Continuous (liftCircle M b) := hb.continuous
  have hc_b : Continuous b := continuous_coinduced_dom.mpr hcL
  have hOpenU : IsOpen (liftedTube b) := isOpen_liftedTube hc_b
  have hClosedU : IsClosed (liftedClosedTube b) :=
    isClosed_closure.preimage (continuous_periodicProjection M)
  have hUniqueCl : UniqueDiffOn ℝ (liftedClosedTube b) :=
    uniqueDiffOn_liftedClosedTube hc_b hp (hb.of_le (by norm_num)).differentiable_one
  have hSubU : liftedTube b ⊆ liftedClosedTube b := fun _ hx => subset_closure hx
  have hDuClCont : ContinuousOn (fderivWithin ℝ u (liftedClosedTube b)) (liftedClosedTube b) :=
    hu1.continuousOn_fderivWithin hUniqueCl le_rfl
  have hDψClCont : ContinuousOn (fderivWithin ℝ ψ (liftedClosedTube b)) (liftedClosedTube b) :=
    hψ1.continuousOn_fderivWithin hUniqueCl le_rfl
  have hDuEq (x : Cartesian) (hx : x ∈ liftedTube b) :
      fderivWithin ℝ u (liftedClosedTube b) x = fderiv ℝ u x := by
    rw [← fderivWithin_subset hSubU (hOpenU.uniqueDiffWithinAt hx)
      (hu1.differentiableOn one_ne_zero _ (hSubU hx)), fderivWithin_of_isOpen hOpenU hx]
  have hDuTube (x : Cartesian) (hx : x ∈ liftedTube b) :
      fderivWithin ℝ u (liftedTube b) x = fderiv ℝ u x :=
    fderivWithin_of_isOpen hOpenU hx
  have hDψEq (x : Cartesian) (hx : x ∈ liftedTube b) :
      fderivWithin ℝ ψ (liftedClosedTube b) x = fderiv ℝ ψ x := by
    rw [← fderivWithin_subset hSubU (hOpenU.uniqueDiffWithinAt hx)
      (hψ1.differentiableOn one_ne_zero _ (hSubU hx)), fderivWithin_of_isOpen hOpenU hx]
  have hDψTube (x : Cartesian) (hx : x ∈ liftedTube b) :
      fderivWithin ℝ ψ (liftedTube b) x = fderiv ℝ ψ x :=
    fderivWithin_of_isOpen hOpenU hx
  let F_bulk (x : Cartesian) : ℝ :=
    -⟪f x, ψ x⟫_ℝ +
      frobeniusPairing (stress 1 (p x) (fderivWithin ℝ u (liftedClosedTube b) x))
        (fderivWithin ℝ ψ (liftedClosedTube b) x)
  have hF_bulk_cont : ContinuousOn F_bulk (liftedClosedTube b) := by
    have hStressCont : ContinuousOn (fun x => stress 1 (p x) (fderivWithin ℝ u (liftedClosedTube b) x))
        (liftedClosedTube b) :=
      continuousOn_stress_one hp0 hDuClCont
    have hPair : ContinuousOn (fun x =>
        frobeniusPairing (stress 1 (p x) (fderivWithin ℝ u (liftedClosedTube b) x))
          (fderivWithin ℝ ψ (liftedClosedTube b) x)) (liftedClosedTube b) := by
      unfold frobeniusPairing
      exact continuousOn_finsetSum Finset.univ fun i _ =>
        (hStressCont.clm_apply continuousOn_const).inner (hDψClCont.clm_apply continuousOn_const)
    exact (hfCont.inner hψ1.continuousOn).neg.add hPair
  have hW_int : ∀ x ∈ liftedTube b,
      ∃ DW : Cartesian →L[ℝ] Cartesian,
        HasFDerivAt (fun y => stress 1 (p y) (fderiv ℝ u y) (ψ y)) DW x ∧
        divergenceOf DW = F_bulk x := by
    intro x hx
    obtain ⟨DW, hW, hDiv⟩ := div_stress_mul_test_zeroDiv hOpenU hx hu2
      hp1 (fun y hy => by simpa only [← hDuTube y hy] using hIncomp y hy) (hψ1.mono hSubU)
    refine ⟨DW, hW, ?_⟩
    dsimp only [F_bulk]
    rw [hDiv, hDuEq x hx, hDψEq x hx]
    have hMomx : InnerProductSpace.laplacianWithin u (liftedTube b) x -
        gradientWithin p (liftedTube b) x = -f x := by
      rw [← hMom x hx]; abel
    rw [hMomx, inner_neg_left]
  let W_int (x : Cartesian) : Cartesian := stress 1 (p x) (fderiv ℝ u x) (ψ x)
  let DW_int (x : Cartesian) : Cartesian →L[ℝ] Cartesian :=
    if hx : x ∈ liftedTube b then Classical.choose (hW_int x hx) else 0
  have hDW_int {x : Cartesian} (hx : x ∈ liftedTube b) :
      HasFDerivAt W_int (DW_int x) x ∧ divergenceOf (DW_int x) = F_bulk x := by
    have hEq : DW_int x = Classical.choose (hW_int x hx) := by
      dsimp only [DW_int]; split_ifs; rfl
    rw [hEq]
    exact Classical.choose_spec (hW_int x hx)
  -- Sequence `r n = 1 - 1 / (n + 2) -> 1^-`
  let r : ℕ → ℝ := fun n => 1 - 1 / ((n : ℝ) + 2)
  have hr_pos (n : ℕ) : 0 < r n := by
    dsimp [r]
    have hn : (2 : ℝ) ≤ (n : ℝ) + 2 := by linarith
    have : 1 / ((n : ℝ) + 2) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hn
    linarith
  have hr_lt (n : ℕ) : r n < 1 := by
    dsimp [r]
    have h2 : 0 < (n : ℝ) + 2 := by positivity
    exact sub_lt_self 1 (one_div_pos.mpr h2)
  have hr_tend : Tendsto r atTop (𝓝 1) := by
    have h0 : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa only [sub_zero] using tendsto_const_nhds.sub h0
  let Box₁ := (Icc 0 (2 * Real.pi) ×ˢ Icc c₁ c₂) ×ˢ Icc (0 : ℝ) 1
  have hBox₁_compact : IsCompact Box₁ := (isCompact_Icc.prod isCompact_Icc).prod isCompact_Icc
  have hBox₁_maps : MapsTo (fun q : (ℝ × ℝ) × ℝ => cylMap b q.1.1 q.1.2 q.2) Box₁ (liftedClosedTube b) :=
    fun q hq => cylMap_mem_liftedClosedTube hc_b hp hq.2.1 hq.2.2
  have hIBP_n (n : ℕ) :
      (∫ z in c₁..c₂, ∫ θ in 0..2 * Real.pi, ∫ s in 0..(r n),
        s * (liftCircle M b z) ^ 2 * F_bulk (cylMap b θ z s)) =
      (∫ z in c₁..c₂, ∫ θ in 0..2 * Real.pi,
        r n * liftCircle M b z * ⟪W_int (cylMap b θ z (r n)), eRadial θ⟫_ℝ -
          (r n) ^ 2 * liftCircle M b z * deriv (liftCircle M b) z *
            ⟪W_int (cylMap b θ z (r n)), eAxial⟫_ℝ) := by
    let Box_n := (Icc 0 (2 * Real.pi) ×ˢ Icc c₁ c₂) ×ˢ Icc 0 (r n)
    have hMaps_n : MapsTo (fun q : (ℝ × ℝ) × ℝ => cylMap b q.1.1 q.1.2 q.2) Box_n (liftedTube b) :=
      fun q hq => cylMap_mem_liftedTube hp hq.2.1 (hq.2.2.trans_lt (hr_lt n))
    have hW_n : ∀ θ ∈ Icc 0 (2 * Real.pi), ∀ z ∈ Icc c₁ c₂, ∀ s ∈ Icc 0 (r n),
        HasFDerivAt W_int (DW_int (cylMap b θ z s)) (cylMap b θ z s) :=
      fun θ _ z _ s hs => (hDW_int (cylMap_mem_liftedTube hp hs.1 (hs.2.trans_lt (hr_lt n)))).1
    have hW_cont : ContinuousOn (fun q : (ℝ × ℝ) × ℝ => W_int (cylMap b q.1.1 q.1.2 q.2)) Box_n := by
      have hStress_n : ContinuousOn (fun x => stress 1 (p x) (fderivWithin ℝ u (liftedClosedTube b) x) (ψ x))
          (liftedClosedTube b) :=
        (continuousOn_stress_one hp0 hDuClCont).clm_apply hψ1.continuousOn
      refine (hStress_n.comp (continuous_cylMap hcL).continuousOn
        (fun q hq => hSubU (hMaps_n hq))).congr fun q hq => ?_
      simp [W_int, hDuEq _ (hMaps_n hq)]
    have hG_cont : ContinuousOn (fun q : (ℝ × ℝ) × ℝ => DW_int (cylMap b q.1.1 q.1.2 q.2)) Box_n := by
      have hW_open : ContDiffOn ℝ 1 W_int (liftedTube b) := by
        have hDu_c : ContDiffOn ℝ 1 (fderivWithin ℝ u (liftedTube b)) (liftedTube b) :=
          hu2.fderivWithin hOpenU.uniqueDiffOn (m := 1) le_rfl
        have hDu_c' : ContDiffOn ℝ 1 (fderiv ℝ u) (liftedTube b) :=
          hDu_c.congr fun x hx => (hDuTube x hx).symm
        have hStress_c : ContDiffOn ℝ 1 (fun x => stress 1 (p x) (fderiv ℝ u x)) (liftedTube b) := by
          have h1 : ContDiffOn ℝ 1 (fun x => (-p x) • ContinuousLinearMap.id ℝ Cartesian) (liftedTube b) :=
            hp1.neg.smul contDiffOn_const
          have h2 : ContDiffOn ℝ 1 (fun x => (2 : ℝ) • strainCLM (fderiv ℝ u x)) (liftedTube b) :=
            (strainCLM.contDiff.comp_contDiffOn hDu_c').const_smul 2
          exact (h1.add h2).congr fun x _ => stress_one_eq (p x) (fderiv ℝ u x)
        exact hStress_c.clm_apply (hψ1.mono hSubU)
      have hDW_c : ContinuousOn DW_int (liftedTube b) :=
        (hW_open.continuousOn_fderivWithin hOpenU.uniqueDiffOn le_rfl).congr fun x hx => by
          rw [(hDW_int hx).1.hasFDerivWithinAt.fderivWithin (hOpenU.uniqueDiffWithinAt hx)]
      exact hDW_c.comp (continuous_cylMap hcL).continuousOn hMaps_n
    have hDivEq : ∀ θ ∈ Icc 0 (2 * Real.pi), ∀ z ∈ Icc c₁ c₂, ∀ s ∈ Icc 0 (r n),
        s * (liftCircle M b z) ^ 2 * F_bulk (cylMap b θ z s) =
          s * (liftCircle M b z) ^ 2 * divergenceOf (DW_int (cylMap b θ z s)) := by
      intro θ _ z _ s hs
      rw [(hDW_int (cylMap_mem_liftedTube hp hs.1 (hs.2.trans_lt (hr_lt n)))).2]
    have hLHS_congr :
        (∫ z in c₁..c₂, ∫ θ in 0..2 * Real.pi, ∫ s in 0..(r n),
          s * (liftCircle M b z) ^ 2 * F_bulk (cylMap b θ z s)) =
        (∫ z in c₁..c₂, ∫ θ in 0..2 * Real.pi, ∫ s in 0..(r n),
          s * (liftCircle M b z) ^ 2 * divergenceOf (DW_int (cylMap b θ z s))) := by
      refine intervalIntegral.integral_congr fun z hz => ?_
      rw [uIcc_of_le hc] at hz
      refine intervalIntegral.integral_congr fun θ hθ => ?_
      rw [uIcc_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)] at hθ
      refine intervalIntegral.integral_congr fun s hs => ?_
      rw [uIcc_of_le (hr_pos n).le] at hs
      exact hDivEq θ hθ z hz s hs
    have hEnd_zero : ∀ θ ∈ Icc 0 (2 * Real.pi), ∀ s ∈ Icc 0 (r n),
        W_int (cylMap b θ c₂ s) = 0 ∧ W_int (cylMap b θ c₁ s) = 0 := by
      intro θ _ s hs
      have hc2_cl : cylMap b θ c₂ s ∈ liftedClosedTube b :=
        cylMap_mem_liftedClosedTube hc_b hp hs.1 (hs.2.trans (hr_lt n).le)
      have hc1_cl : cylMap b θ c₁ s ∈ liftedClosedTube b :=
        cylMap_mem_liftedClosedTube hc_b hp hs.1 (hs.2.trans (hr_lt n).le)
      have hψc2 : ψ (cylMap b θ c₂ s) = 0 := hψSupp _ hc2_cl (fun h => lt_irrefl c₂ h.2)
      have hψc1 : ψ (cylMap b θ c₁ s) = 0 := hψSupp _ hc1_cl (fun h => lt_irrefl c₁ h.1)
      exact ⟨by simp [W_int, hψc2], by simp [W_int, hψc1]⟩
    have hRight_zero :
        (∫ θ in 0..2 * Real.pi, ∫ s in 0..(r n),
          s * ((liftCircle M b c₂) ^ 2 * ⟪W_int (cylMap b θ c₂ s), eAxial⟫_ℝ -
            (liftCircle M b c₁) ^ 2 * ⟪W_int (cylMap b θ c₁ s), eAxial⟫_ℝ)) = 0 := by
      rw [intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
      refine setIntegral_eq_zero_of_forall_eq_zero fun θ hθ => ?_
      rw [intervalIntegral.integral_of_le (hr_pos n).le]
      refine setIntegral_eq_zero_of_forall_eq_zero fun s hs => ?_
      have hZ := hEnd_zero θ (Ioc_subset_Icc_self hθ) s (Ioc_subset_Icc_self hs)
      simp [hZ.1, hZ.2]
    rw [hLHS_congr, integral_cylMap_divergenceOf_eq b (hb.of_le (by norm_num)) hc (hr_pos n).le
      hW_n hW_cont hG_cont, hRight_zero, add_zero]
  -- Dominated convergence for LHS as `n → ∞`
  let μθ : Measure ℝ := volume.restrict (Ioc 0 (2 * Real.pi))
  let μz : Measure ℝ := volume.restrict (Ioc c₁ c₂)
  let μs : Measure ℝ := volume.restrict (Ioc (0 : ℝ) 1)
  let μ₃ : Measure ((ℝ × ℝ) × ℝ) := (μθ.prod μz).prod μs
  have : IsFiniteMeasure μθ :=
    ⟨by dsimp only [μθ]; rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
  have : IsFiniteMeasure μz :=
    ⟨by dsimp only [μz]; rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
  have : IsFiniteMeasure μs :=
    ⟨by dsimp only [μs]; rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
  have : IsFiniteMeasure μ₃ := Measure.prod.instIsFiniteMeasure _ _
  let bulkIntegrand (q : (ℝ × ℝ) × ℝ) : ℝ :=
    q.2 * (liftCircle M b q.1.2) ^ 2 * F_bulk (cylMap b q.1.1 q.1.2 q.2)
  have hBulkCont : ContinuousOn bulkIntegrand Box₁ :=
    (continuousOn_snd.mul ((hcL.comp continuous_fst.snd).pow 2).continuousOn).mul
      (hF_bulk_cont.comp (continuous_cylMap hcL).continuousOn hBox₁_maps)
  obtain ⟨M_bulk, hM_bulk⟩ := hBox₁_compact.exists_bound_of_continuousOn hBulkCont
  let bulkSeq (n : ℕ) (q : (ℝ × ℝ) × ℝ) : ℝ := if q.2 ≤ r n then bulkIntegrand q else 0
  have hBulkLim : Integrable bulkIntegrand μ₃ := by
    have hBoxO_sub : (Ioc 0 (2 * Real.pi) ×ˢ Ioc c₁ c₂) ×ˢ Ioc (0 : ℝ) 1 ⊆ Box₁ :=
      prod_mono (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self) Ioc_subset_Icc_self
    have hOn : IntegrableOn bulkIntegrand
        ((Ioc 0 (2 * Real.pi) ×ˢ Ioc c₁ c₂) ×ˢ Ioc (0 : ℝ) 1) volume :=
      (hBulkCont.integrableOn_compact hBox₁_compact).mono_set hBoxO_sub
    have hVol : ((volume.prod volume).prod volume : Measure ((ℝ × ℝ) × ℝ)) = volume := by
      rw [Measure.volume_eq_prod, Measure.volume_eq_prod]
    dsimp only [μ₃, μθ, μz, μs]
    rw [Measure.prod_restrict, Measure.prod_restrict, hVol]
    exact hOn
  have hLHS_tend :
      Tendsto (fun n : ℕ => ∫ z in c₁..c₂, ∫ θ in 0..2 * Real.pi, ∫ s in 0..(r n),
          s * (liftCircle M b z) ^ 2 * F_bulk (cylMap b θ z s)) atTop
        (𝓝 (∫ x in AppC.Lemma03WallPolar.volumeCut (liftCircle M b) (Ico c₁ c₂), F_bulk x)) := by
    have hTend₃ : Tendsto (fun n : ℕ => ∫ q, bulkSeq n q ∂μ₃) atTop (𝓝 (∫ q, bulkIntegrand q ∂μ₃)) := by
      refine tendsto_integral_of_dominated_convergence (fun _ => max M_bulk 0) ?_
        (integrable_const _) ?_ ?_
      · intro n
        exact (hBulkLim.aestronglyMeasurable.indicator
          (measurableSet_le measurable_snd (measurable_const (a := r n)))).congr
          (Eventually.of_forall fun q => by
            by_cases hq : q.2 ≤ r n <;> simp [bulkSeq, Set.indicator, hq])
      · intro n
        have hMemAE : ∀ᵐ q ∂μ₃, q ∈ (Ioc 0 (2 * Real.pi) ×ˢ Ioc c₁ c₂) ×ˢ Ioc (0 : ℝ) 1 := by
          have hVol : ((volume.prod volume).prod volume : Measure ((ℝ × ℝ) × ℝ)) = volume := by
            rw [Measure.volume_eq_prod, Measure.volume_eq_prod]
          dsimp only [μ₃, μθ, μz, μs]
          rw [Measure.prod_restrict, Measure.prod_restrict, hVol]
          exact ae_restrict_mem (MeasurableSet.prod (MeasurableSet.prod measurableSet_Ioc measurableSet_Ioc)
            measurableSet_Ioc)
        filter_upwards [hMemAE] with q hq
        have hqBox : q ∈ Box₁ := ⟨⟨Ioc_subset_Icc_self hq.1.1, Ioc_subset_Icc_self hq.1.2⟩,
          Ioc_subset_Icc_self hq.2⟩
        change ‖bulkSeq n q‖ ≤ max M_bulk 0
        dsimp only [bulkSeq]
        split_ifs
        · exact (hM_bulk q hqBox).trans (le_max_left _ _)
        · rw [norm_zero]
          exact le_max_right _ _
      · have hAE_lt : ∀ᵐ q ∂μ₃, q.2 < 1 := by
          have h1 : μs {s : ℝ | ¬ s < 1} = 0 := by
            have hSub : {s : ℝ | ¬ s < 1} ∩ Ioc (0 : ℝ) 1 ⊆ {(1 : ℝ)} := by
              intro s ⟨hs2, hs1⟩; exact le_antisymm hs1.2 (le_of_not_gt hs2)
            change (volume.restrict (Ioc 0 1)) {s : ℝ | ¬ s < 1} = 0
            rw [Measure.restrict_apply' measurableSet_Ioc]
            exact measure_mono_null hSub (by simp)
          exact (Measure.quasiMeasurePreserving_snd (μ := μθ.prod μz) (ν := μs)).ae
            (ae_iff.mpr h1)
        filter_upwards [hAE_lt] with q hq1
        have hEv : ∀ᶠ n in atTop, q.2 ≤ r n :=
          (hr_tend.eventually (lt_mem_nhds hq1)).mono fun n hn => hn.le
        exact tendsto_const_nhds.congr' (hEv.mono fun n hn => by
          dsimp only [bulkSeq]
          split_ifs
          rfl)
    have hSeq_eq (n : ℕ) :
        (∫ q, bulkSeq n q ∂μ₃) =
          ∫ z in c₁..c₂, ∫ θ in 0..2 * Real.pi, ∫ s in 0..(r n),
            s * (liftCircle M b z) ^ 2 * F_bulk (cylMap b θ z s) := by
      have hSub : (Ioc 0 (2 * Real.pi) ×ˢ Ioc c₁ c₂) ×ˢ Ioc 0 (r n) ⊆ Box₁ :=
        prod_mono (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
          (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right (hr_lt n).le))
      have hInt_n : Integrable (bulkSeq n) μ₃ :=
        (hBulkLim.indicator (measurableSet_le measurable_snd (measurable_const (a := r n)))).congr
          (Eventually.of_forall fun q => by
            by_cases hq : q.2 ≤ r n <;> simp [bulkSeq, Set.indicator, hq])
      have hSwap : (∫ q, bulkSeq n q ∂μ₃) =
          ∫ z, ∫ θ, ∫ s, bulkSeq n ((θ, z), s) ∂μs ∂μθ ∂μz := by
        rw [integral_prod _ hInt_n, integral_prod_symm _ hInt_n.integral_prod_left]
      rw [hSwap, intervalIntegral.integral_of_le hc]
      refine setIntegral_congr_fun measurableSet_Ioc fun z _ => ?_
      rw [intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
      refine setIntegral_congr_fun measurableSet_Ioc fun θ _ => ?_
      rw [intervalIntegral.integral_of_le (hr_pos n).le]
      have hIoc : Ioc 0 (r n) = Ioc (0 : ℝ) 1 ∩ Iic (r n) := by
        ext s; simp only [mem_Ioc, mem_inter_iff, mem_Iic]
        exact ⟨fun ⟨h1, h2⟩ => ⟨⟨h1, h2.trans (hr_lt n).le⟩, h2⟩, fun ⟨⟨h1, _⟩, h2⟩ => ⟨h1, h2⟩⟩
      change (∫ s in Ioc (0 : ℝ) 1, bulkSeq n ((θ, z), s)) = _
      rw [hIoc, ← setIntegral_indicator measurableSet_Iic]
      refine setIntegral_congr_fun measurableSet_Ioc fun s _ => ?_
      by_cases hsr : s ≤ r n <;> simp [bulkSeq, bulkIntegrand, Set.indicator, hsr]
    have hLim_eq :
        (∫ q, bulkIntegrand q ∂μ₃) =
          ∫ x in AppC.Lemma03WallPolar.volumeCut (liftCircle M b) (Ico c₁ c₂), F_bulk x := by
      have hSwap : (∫ q, bulkIntegrand q ∂μ₃) =
          ∫ z, ∫ θ, ∫ s, bulkIntegrand ((θ, z), s) ∂μs ∂μθ ∂μz := by
        rw [integral_prod _ hBulkLim, integral_prod_symm _ hBulkLim.integral_prod_left]
      rw [hSwap, integral_volumeCut_eq_cylMap (hb.of_le (by norm_num)) hp hc hF_bulk_cont,
        intervalIntegral.integral_of_le hc]
      refine setIntegral_congr_fun measurableSet_Ioc fun z _ => ?_
      rw [intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
      refine setIntegral_congr_fun measurableSet_Ioc fun θ _ => ?_
      rw [intervalIntegral.integral_of_le zero_le_one]
    rw [← hLim_eq]
    exact hTend₃.congr fun n => hSeq_eq n
  -- Dominated convergence for RHS as `n → ∞`
  let μ₂ : Measure (ℝ × ℝ) := μθ.prod μz
  have : IsFiniteMeasure μ₂ := Measure.prod.instIsFiniteMeasure _ _
  let bdryFn (s θ z : ℝ) : ℝ :=
    let x := cylMap b θ z s
    s * liftCircle M b z * ⟪stress 1 (p x) (fderivWithin ℝ u (liftedClosedTube b) x) (ψ x), eRadial θ⟫_ℝ -
      s ^ 2 * liftCircle M b z * deriv (liftCircle M b) z *
        ⟪stress 1 (p x) (fderivWithin ℝ u (liftedClosedTube b) x) (ψ x), eAxial⟫_ℝ
  have hBdryCont : ContinuousOn (fun q : (ℝ × ℝ) × ℝ => bdryFn q.2 q.1.1 q.1.2) Box₁ := by
    have hdc : Continuous (deriv (liftCircle M b)) :=
      (hb.of_le (by norm_num)).continuous_deriv_one
    have hStressCont : ContinuousOn (fun x => stress 1 (p x) (fderivWithin ℝ u (liftedClosedTube b) x) (ψ x))
        (liftedClosedTube b) :=
      (continuousOn_stress_one hp0 hDuClCont).clm_apply hψ1.continuousOn
    have hW_cyl := hStressCont.comp (continuous_cylMap hcL).continuousOn hBox₁_maps
    have h1 := ((continuous_snd.mul (hcL.comp continuous_fst.snd)).continuousOn.mul
      (hW_cyl.inner (continuous_eRadial.comp continuous_fst.fst).continuousOn))
    have hScalar2 : Continuous (fun q : (ℝ × ℝ) × ℝ =>
        q.2 ^ 2 * liftCircle M b q.1.2 * deriv (liftCircle M b) q.1.2) :=
      ((continuous_snd.pow 2).mul (hcL.comp (continuous_snd.comp continuous_fst))).mul
        (hdc.comp (continuous_snd.comp continuous_fst))
    have h2 := hScalar2.continuousOn.mul
      (hW_cyl.inner (continuousOn_const : ContinuousOn (fun _ : (ℝ × ℝ) × ℝ => eAxial) Box₁))
    exact h1.sub h2
  obtain ⟨M_bdry, hM_bdry⟩ := hBox₁_compact.exists_bound_of_continuousOn hBdryCont
  let bdryLim (θ z : ℝ) : ℝ :=
    lateralAreaDensity (liftCircle M b) z / (2 * Real.pi) *
      ⟪g (wallPoint (liftCircle M b) (θ : Real.Angle) z),
        ψ (wallPoint (liftCircle M b) (θ : Real.Angle) z)⟫_ℝ
  have hBdry_eq_lim (θ z : ℝ) : bdryFn 1 θ z = bdryLim θ z := by
    have hMemS := cylMap_one_mem_liftedSurface hc_b hp θ z
    have hCyl1 := cylMap_one_eq_wallPoint b θ z
    have hWallNorm : eRadial θ - deriv (liftCircle M b) z • eAxial =
        normalFactor (liftCircle M b) z •
          outwardNormal b (periodicProjection M (cylMap b θ z 1)).1 ((cylMap b θ z 1) 2) := by
      have hProj1 : (periodicProjection M (cylMap b θ z 1)).1 =
          WithLp.toLp 2 ![liftCircle M b z * Real.cos θ, liftCircle M b z * Real.sin θ] := by
        ext i; fin_cases i <;> simp [periodicProjection, cylMap_eq]
      have hAx2 : (cylMap b θ z 1) 2 = z := by simp [cylMap_eq]
      rw [hProj1, hAx2, ← wallNormal_liftCircle b (hp (z : AddCircle M)) θ]
      change eRadial θ - deriv (liftCircle M b) z • eAxial =
        normalFactor (liftCircle M b) z • AppC.Prop01GraphBoundary.wallNormal (liftCircle M b) θ z
      have hNne : normalFactor (liftCircle M b) z ≠ 0 := (normalFactor_pos _ _).ne'
      ext i
      fin_cases i <;>
        simp [eRadial, eAxial, AppC.Prop01GraphBoundary.wallNormal, PiLp.smul_apply, smul_eq_mul] <;>
        field_simp [hNne]
    have hAdj := stress_selfAdjoint 1 (p (cylMap b θ z 1))
      (fderivWithin ℝ u (liftedClosedTube b) (cylMap b θ z 1))
    have hInner :
        ⟪stress 1 (p (cylMap b θ z 1)) (fderivWithin ℝ u (liftedClosedTube b) (cylMap b θ z 1))
          (ψ (cylMap b θ z 1)), eRadial θ⟫_ℝ -
        deriv (liftCircle M b) z *
          ⟪stress 1 (p (cylMap b θ z 1)) (fderivWithin ℝ u (liftedClosedTube b) (cylMap b θ z 1))
            (ψ (cylMap b θ z 1)), eAxial⟫_ℝ =
        normalFactor (liftCircle M b) z * ⟪g (cylMap b θ z 1), ψ (cylMap b θ z 1)⟫_ℝ := by
      calc
        _ = ⟪stress 1 (p (cylMap b θ z 1)) (fderivWithin ℝ u (liftedClosedTube b) (cylMap b θ z 1))
              (ψ (cylMap b θ z 1)), eRadial θ - deriv (liftCircle M b) z • eAxial⟫_ℝ := by
          rw [inner_sub_right, real_inner_smul_right]
        _ = ⟪ψ (cylMap b θ z 1),
              stress 1 (p (cylMap b θ z 1)) (fderivWithin ℝ u (liftedClosedTube b) (cylMap b θ z 1))
                (eRadial θ - deriv (liftCircle M b) z • eAxial)⟫_ℝ := by
          rw [← ContinuousLinearMap.adjoint_inner_right, hAdj]
        _ = ⟪ψ (cylMap b θ z 1),
              normalFactor (liftCircle M b) z •
                stress 1 (p (cylMap b θ z 1)) (fderivWithin ℝ u (liftedClosedTube b) (cylMap b θ z 1))
                  (outwardNormal b (periodicProjection M (cylMap b θ z 1)).1 ((cylMap b θ z 1) 2))⟫_ℝ := by
          rw [hWallNorm, map_smul]
        _ = normalFactor (liftCircle M b) z * ⟪g (cylMap b θ z 1), ψ (cylMap b θ z 1)⟫_ℝ := by
          rw [hTraction _ hMemS, real_inner_smul_right, real_inner_comm]
    have hDen : lateralAreaDensity (liftCircle M b) z / (2 * Real.pi) =
        liftCircle M b z * normalFactor (liftCircle M b) z := by
      unfold lateralAreaDensity normalFactor
      field_simp [Real.pi_ne_zero]
    dsimp only [bdryFn, bdryLim]
    rw [one_mul, one_pow, one_mul, mul_assoc (liftCircle M b z), ← mul_sub, hInner, hCyl1, hDen]
    ring
  have hRHS_tend :
      Tendsto (fun n : ℕ =>
          ∫ z in c₁..c₂, ∫ θ in 0..2 * Real.pi,
            r n * liftCircle M b z * ⟪W_int (cylMap b θ z (r n)), eRadial θ⟫_ℝ -
              (r n) ^ 2 * liftCircle M b z * deriv (liftCircle M b) z *
                ⟪W_int (cylMap b θ z (r n)), eAxial⟫_ℝ) atTop
        (𝓝 (∫ q in Ioo c₁ c₂ ×ˢ univ,
          ⟪g (wallPoint (liftCircle M b) q.2 q.1),
            ψ (wallPoint (liftCircle M b) q.2 q.1)⟫_ℝ ∂globalWallMeasure (liftCircle M b))) := by
    have hTend₂ :
        Tendsto (fun n : ℕ => ∫ p : ℝ × ℝ, bdryFn (r n) p.1 p.2 ∂μ₂) atTop
          (𝓝 (∫ p : ℝ × ℝ, bdryFn 1 p.1 p.2 ∂μ₂)) := by
      refine tendsto_integral_of_dominated_convergence (fun _ => max M_bdry 0) ?_
        (integrable_const _) ?_ ?_
      · intro n
        have hCont_n : ContinuousOn (fun p : ℝ × ℝ => bdryFn (r n) p.1 p.2)
            (Icc 0 (2 * Real.pi) ×ˢ Icc c₁ c₂) :=
          hBdryCont.comp (continuousOn_id.prodMk continuousOn_const)
            (fun p hp_p => ⟨hp_p, (hr_pos n).le, (hr_lt n).le⟩)
        have hOn_n : Integrable (fun p : ℝ × ℝ => bdryFn (r n) p.1 p.2) μ₂ := by
          have hI : Integrable (fun p : ℝ × ℝ => bdryFn (r n) p.1 p.2)
              (volume.restrict (Ioc 0 (2 * Real.pi) ×ˢ Ioc c₁ c₂)) :=
            (hCont_n.integrableOn_compact (μ := volume)
              ((isCompact_Icc (a := (0 : ℝ)) (b := 2 * Real.pi)).prod
                (isCompact_Icc (a := c₁) (b := c₂)))).mono_set
              (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
          simpa only [μ₂, μθ, μz, Measure.prod_restrict, ← Measure.volume_eq_prod] using hI
        exact hOn_n.aestronglyMeasurable
      · intro n
        have hMem2 : ∀ᵐ p ∂μ₂, p ∈ Ioc 0 (2 * Real.pi) ×ˢ Ioc c₁ c₂ := by
          dsimp only [μ₂, μθ, μz]
          rw [Measure.prod_restrict]
          exact ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)
        filter_upwards [hMem2] with p hp_p
        have hp_box : (p, r n) ∈ Box₁ :=
          ⟨⟨Ioc_subset_Icc_self hp_p.1, Ioc_subset_Icc_self hp_p.2⟩,
            ⟨(hr_pos n).le, (hr_lt n).le⟩⟩
        exact (hM_bdry (p, r n) hp_box).trans (le_max_left _ _)
      · have hMem2 : ∀ᵐ p ∂μ₂, p ∈ Ioc 0 (2 * Real.pi) ×ˢ Ioc c₁ c₂ := by
          dsimp only [μ₂, μθ, μz]
          rw [Measure.prod_restrict]
          exact ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)
        filter_upwards [hMem2] with p hp_p
        have hCont_s : ContinuousWithinAt (fun s : ℝ => bdryFn s p.1 p.2) (Icc 0 1) 1 :=
          (hBdryCont.comp (continuousOn_const.prodMk continuousOn_id)
            (fun s hs => ⟨⟨Ioc_subset_Icc_self hp_p.1, Ioc_subset_Icc_self hp_p.2⟩, hs⟩))
            1 ⟨zero_le_one, le_rfl⟩
        have hMem_r : ∀ n : ℕ, r n ∈ Icc (0 : ℝ) 1 := fun n => ⟨(hr_pos n).le, (hr_lt n).le⟩
        exact hCont_s.tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hr_tend
          (Eventually.of_forall hMem_r))
    have hSeq_eq (n : ℕ) :
        (∫ p : ℝ × ℝ, bdryFn (r n) p.1 p.2 ∂μ₂) =
          ∫ z in c₁..c₂, ∫ θ in 0..2 * Real.pi,
            r n * liftCircle M b z * ⟪W_int (cylMap b θ z (r n)), eRadial θ⟫_ℝ -
              (r n) ^ 2 * liftCircle M b z * deriv (liftCircle M b) z *
                ⟪W_int (cylMap b θ z (r n)), eAxial⟫_ℝ := by
      have hCont_n : ContinuousOn (fun p : ℝ × ℝ => bdryFn (r n) p.1 p.2)
          (Icc 0 (2 * Real.pi) ×ˢ Icc c₁ c₂) :=
        hBdryCont.comp (continuousOn_id.prodMk continuousOn_const)
          (fun p hp_p => ⟨hp_p, (hr_pos n).le, (hr_lt n).le⟩)
      have hInt_n : Integrable (fun p : ℝ × ℝ => bdryFn (r n) p.1 p.2) μ₂ := by
        have hI : Integrable (fun p : ℝ × ℝ => bdryFn (r n) p.1 p.2)
            (volume.restrict (Ioc 0 (2 * Real.pi) ×ˢ Ioc c₁ c₂)) :=
          (hCont_n.integrableOn_compact (μ := volume)
            ((isCompact_Icc (a := (0 : ℝ)) (b := 2 * Real.pi)).prod
              (isCompact_Icc (a := c₁) (b := c₂)))).mono_set
            (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
        simpa only [μ₂, μθ, μz, Measure.prod_restrict, ← Measure.volume_eq_prod] using hI
      rw [integral_prod_symm _ hInt_n, intervalIntegral.integral_of_le hc]
      refine setIntegral_congr_fun measurableSet_Ioc fun z _ => ?_
      rw [intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
      refine setIntegral_congr_fun measurableSet_Ioc fun θ _ => ?_
      have hMemU := cylMap_mem_liftedTube (θ := θ) (z := z) hp (hr_pos n).le (hr_lt n)
      simp [bdryFn, W_int, hDuEq _ hMemU]
    have hLim_eq :
        (∫ p : ℝ × ℝ, bdryFn 1 p.1 p.2 ∂μ₂) =
          ∫ q in Ioo c₁ c₂ ×ˢ univ,
            ⟪g (wallPoint (liftCircle M b) q.2 q.1),
              ψ (wallPoint (liftCircle M b) q.2 q.1)⟫_ℝ ∂globalWallMeasure (liftCircle M b) := by
      have hCont1 : ContinuousOn (fun p : ℝ × ℝ => bdryFn 1 p.1 p.2)
          (Icc 0 (2 * Real.pi) ×ˢ Icc c₁ c₂) :=
        hBdryCont.comp (continuousOn_id.prodMk continuousOn_const)
          (fun p hp_p => ⟨hp_p, zero_le_one, le_rfl⟩)
      have hInt1 : Integrable (fun p : ℝ × ℝ => bdryFn 1 p.1 p.2) μ₂ := by
        have hI : Integrable (fun p : ℝ × ℝ => bdryFn 1 p.1 p.2)
            (volume.restrict (Ioc 0 (2 * Real.pi) ×ˢ Ioc c₁ c₂)) :=
          (hCont1.integrableOn_compact (μ := volume)
            ((isCompact_Icc (a := (0 : ℝ)) (b := 2 * Real.pi)).prod
              (isCompact_Icc (a := c₁) (b := c₂)))).mono_set
            (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
        simpa only [μ₂, μθ, μz, Measure.prod_restrict, ← Measure.volume_eq_prod] using hI
      rw [integral_prod_symm _ hInt1]
      have hSlice (z : ℝ) :
          (∫ θ, bdryFn 1 θ z ∂μθ) =
            lateralAreaDensity (liftCircle M b) z *
              ∫ θ : Real.Angle, ⟪g (wallPoint (liftCircle M b) θ z),
                ψ (wallPoint (liftCircle M b) θ z)⟫_ℝ ∂angleHaar := by
        simp_rw [hBdry_eq_lim _ z]
        rw [integral_const_mul, ← intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi),
          angleHaar_integral_eq_interval
            (f := fun θ : Real.Angle =>
              ⟪g (wallPoint (liftCircle M b) θ z), ψ (wallPoint (liftCircle M b) θ z)⟫_ℝ),
          smul_eq_mul]
        field_simp [Real.pi_ne_zero]
      simp_rw [hSlice]
      let φ (z : ℝ) := ∫ θ : Real.Angle,
        ⟪g (wallPoint (liftCircle M b) θ z), ψ (wallPoint (liftCircle M b) θ z)⟫_ℝ ∂angleHaar
      let ν_ax : Measure ℝ := volume.withDensity (fun z => ENNReal.ofReal (lateralAreaDensity (liftCircle M b) z))
      have hWallProd :
          (globalWallMeasure (liftCircle M b)).restrict (Ioo c₁ c₂ ×ˢ univ) =
            (ν_ax.restrict (Ioo c₁ c₂)).prod angleHaar := by
        unfold globalWallMeasure
        rw [← Measure.prod_restrict, Measure.restrict_univ]
      have hContProd : Continuous (fun q : ℝ × Real.Angle =>
          ⟪g (wallPoint (liftCircle M b) q.2 q.1),
            ψ (wallPoint (liftCircle M b) q.2 q.1)⟫_ℝ) := by
        have hWallCont : Continuous (fun q : ℝ × Real.Angle => wallPoint (liftCircle M b) q.2 q.1) :=
          AppB.Lemma01LateralMeasure.continuous_wallPoint hcL
        have hMapsW : MapsTo (fun q : ℝ × Real.Angle => wallPoint (liftCircle M b) q.2 q.1)
            univ (liftedClosedTube b) := by
          intro q _
          rcases q with ⟨z, φ⟩
          induction φ using Real.Angle.induction_on with
          | h θ =>
            dsimp only
            rw [← cylMap_one_eq_wallPoint]
            exact cylMap_mem_liftedClosedTube hc_b hp zero_le_one le_rfl
        exact (continuousOn_univ.mp hgCont).inner
          (hψ1.continuousOn.comp_continuous hWallCont fun q => hMapsW (mem_univ q))
      have hCompactW : IsCompact (Icc c₁ c₂ ×ˢ (univ : Set Real.Angle)) :=
        isCompact_Icc.prod CompactSpace.isCompact_univ
      have hDensC : Continuous (lateralAreaDensity (liftCircle M b)) := by
        unfold lateralAreaDensity
        exact (continuous_const.mul hcL).mul
          (Real.continuous_sqrt.comp (continuous_const.add ((hb.of_le (by norm_num)).continuous_deriv_one.pow 2)))
      have hFiniteW : IsFiniteMeasure (ν_ax.restrict (Ioo c₁ c₂)) := by
        constructor
        obtain ⟨Md, hMd⟩ := isCompact_Icc.exists_bound_of_continuousOn hDensC.continuousOn
        rw [Measure.restrict_apply' measurableSet_Ioo, univ_inter]
        have hle : ν_ax (Ioo c₁ c₂) ≤ ENNReal.ofReal (max Md 0) * volume (Ioo c₁ c₂) := by
          unfold ν_ax
          rw [withDensity_apply _ measurableSet_Ioo]
          calc
            ∫⁻ z in Ioo c₁ c₂, ENNReal.ofReal (lateralAreaDensity (liftCircle M b) z)
              ≤ ∫⁻ _ in Ioo c₁ c₂, ENNReal.ofReal (max Md 0) := by
                  refine lintegral_mono_ae ?_
                  filter_upwards [ae_restrict_mem measurableSet_Ioo] with z hz
                  exact ENNReal.ofReal_le_ofReal
                    (((Real.norm_of_nonneg (by
                      unfold lateralAreaDensity
                      exact mul_nonneg (mul_nonneg (by positivity) (hp (z : AddCircle M)).le) (Real.sqrt_nonneg _))).symm.trans_le
                      (hMd z (Ioo_subset_Icc_self hz))).trans (le_max_left _ _))
            _ = ENNReal.ofReal (max Md 0) * volume (Ioo c₁ c₂) := by rw [setLIntegral_const]
        have hFinIoo : volume (Ioo c₁ c₂) < (⊤ : ℝ≥0∞) := by
          rw [Real.volume_Ioo]
          exact ENNReal.ofReal_lt_top
        exact hle.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hFinIoo)
      have hIntWall : Integrable (fun q : ℝ × Real.Angle =>
          ⟪g (wallPoint (liftCircle M b) q.2 q.1),
            ψ (wallPoint (liftCircle M b) q.2 q.1)⟫_ℝ)
          ((ν_ax.restrict (Ioo c₁ c₂)).prod angleHaar) := by
        obtain ⟨Mw, hMw⟩ := hCompactW.exists_bound_of_continuousOn hContProd.continuousOn
        refine Integrable.of_bound hContProd.aestronglyMeasurable (max Mw 0) ?_
        have hMem : ∀ᵐ q ∂((ν_ax.restrict (Ioo c₁ c₂)).prod angleHaar),
            q ∈ Ioo c₁ c₂ ×ˢ (univ : Set Real.Angle) := by
          have h1 : (ν_ax.restrict (Ioo c₁ c₂)) (Ioo c₁ c₂)ᶜ = 0 := by
            rw [Measure.restrict_apply' measurableSet_Ioo, compl_inter_self, measure_empty]
          exact (Measure.quasiMeasurePreserving_fst (μ := ν_ax.restrict (Ioo c₁ c₂))
            (ν := angleHaar)).ae (ae_iff.mpr h1) |>.mono fun q hq => ⟨hq, trivial⟩
        filter_upwards [hMem] with q hq
        exact (hMw q ⟨Ioo_subset_Icc_self hq.1, trivial⟩).trans (le_max_left _ _)
      rw [hWallProd, integral_prod _ hIntWall]
      have hν_eq : ν_ax.restrict (Ioo c₁ c₂) =
          (volume.restrict (Ioo c₁ c₂)).withDensity
            (fun z => ENNReal.ofReal (lateralAreaDensity (liftCircle M b) z)) := by
        unfold ν_ax
        exact restrict_withDensity measurableSet_Ioo _
      rw [hν_eq, integral_withDensity_eq_integral_toReal_smul₀
        (hDensC.measurable.ennreal_ofReal.aemeasurable)
        (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
      have hSetEq : (volume.restrict (Ioc c₁ c₂)) = (volume.restrict (Ioo c₁ c₂)) :=
        Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm
      change (∫ z in Ioc c₁ c₂, lateralAreaDensity (liftCircle M b) z * φ z) =
        ∫ z in Ioo c₁ c₂,
          (ENNReal.ofReal (lateralAreaDensity (liftCircle M b) z)).toReal • φ z
      rw [hSetEq]
      refine setIntegral_congr_fun measurableSet_Ioo fun z _ => ?_
      have hDensNN : 0 ≤ lateralAreaDensity (liftCircle M b) z := by
        unfold lateralAreaDensity
        exact mul_nonneg (mul_nonneg (by positivity) (hp (z : AddCircle M)).le)
          (Real.sqrt_nonneg _)
      rw [ENNReal.toReal_ofReal hDensNN, smul_eq_mul]
    rw [← hLim_eq]
    exact hTend₂.congr fun n => hSeq_eq n
  have hLimEq :
      (∫ x in AppC.Lemma03WallPolar.volumeCut (liftCircle M b) (Ico c₁ c₂), F_bulk x) =
        ∫ q in Ioo c₁ c₂ ×ˢ univ,
          ⟪g (wallPoint (liftCircle M b) q.2 q.1),
            ψ (wallPoint (liftCircle M b) q.2 q.1)⟫_ℝ ∂globalWallMeasure (liftCircle M b) :=
    tendsto_nhds_unique (hLHS_tend.congr fun n => hIBP_n n) hRHS_tend
  let Cut := AppC.Lemma03WallPolar.volumeCut (liftCircle M b) (Ico c₁ c₂)
  have hCutOpen : Cut ⊆ liftedTube b := volumeCut_subset_liftedTube hp _
  have hCutSub : Cut ⊆ liftedClosedTube b := hCutOpen.trans hSubU
  obtain ⟨Mh_raw, hMh_raw⟩ := isCompact_Icc.exists_bound_of_continuousOn hcL.continuousOn
  let R_box : ℝ := max Mh_raw 0 + max Mh_raw 0 + |c₁| + |c₂| + 1
  have hCutSubCompact : Cut ⊆ liftedClosedTube b ∩ Metric.closedBall (0 : Cartesian) R_box := by
    intro x hx
    refine ⟨hCutSub hx, ?_⟩
    have hxIco : x 2 ∈ Ico c₁ c₂ := hx.1
    have hxRad : ‖WithLp.toLp 2 ![x 0, x 1]‖ < liftCircle M b (x 2) := hx.2
    have hbx : liftCircle M b (x 2) ≤ max Mh_raw 0 :=
      (Real.norm_of_nonneg (hp (x 2 : AddCircle M)).le |>.symm.trans_le
        (hMh_raw (x 2) (Ico_subset_Icc_self hxIco))).trans (le_max_left _ _)
    have hx0 : |x 0| ≤ max Mh_raw 0 :=
      (transverse_coord_abs_le (x 0) (x 1)).1.trans (hxRad.le.trans hbx)
    have hx1 : |x 1| ≤ max Mh_raw 0 :=
      (transverse_coord_abs_le (x 0) (x 1)).2.trans (hxRad.le.trans hbx)
    have hx2 : |x 2| ≤ |c₁| + |c₂| := by
      rw [abs_le]
      exact ⟨by linarith [hxIco.1, neg_abs_le c₁, abs_nonneg c₂],
        by linarith [hxIco.2, le_abs_self c₂, abs_nonneg c₁]⟩
    have hNorm : ‖x‖ ≤ |x 0| + |x 1| + |x 2| := by
      have hsq : ‖x‖ ^ 2 ≤ (|x 0| + |x 1| + |x 2|) ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
        nlinarith [abs_nonneg (x 0), abs_nonneg (x 1), abs_nonneg (x 2),
          sq_abs (x 0), sq_abs (x 1), sq_abs (x 2)]
      exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq
    rw [Metric.mem_closedBall, dist_zero_right]
    linarith [hNorm, hx0, hx1, hx2]
  have hCompactBox : IsCompact (liftedClosedTube b ∩ Metric.closedBall (0 : Cartesian) R_box) :=
    (isCompact_closedBall 0 R_box).of_isClosed_subset
      (hClosedU.inter Metric.isClosed_closedBall) inter_subset_right
  have hStressCont : ContinuousOn (fun x =>
      frobeniusPairing (stress 1 (p x) (fderivWithin ℝ u (liftedClosedTube b) x))
        (fderivWithin ℝ ψ (liftedClosedTube b) x)) (liftedClosedTube b) := by
    have hS := continuousOn_stress_one hp0 hDuClCont
    unfold frobeniusPairing
    exact continuousOn_finsetSum Finset.univ fun i _ =>
      (hS.clm_apply continuousOn_const).inner (hDψClCont.clm_apply continuousOn_const)
  have hStressInt : IntegrableOn (fun x =>
      frobeniusPairing (stress 1 (p x) (fderivWithin ℝ u (liftedClosedTube b) x))
        (fderivWithin ℝ ψ (liftedClosedTube b) x)) Cut :=
    (hStressCont.mono inter_subset_left |>.integrableOn_compact hCompactBox).mono_set hCutSubCompact
  have hForceInt : IntegrableOn (fun x => ⟪f x, ψ x⟫_ℝ) Cut :=
    ((hfCont.inner hψ1.continuousOn).mono inter_subset_left |>.integrableOn_compact hCompactBox).mono_set
      hCutSubCompact
  have hCongr :
      (∫ x in Cut, F_bulk x) =
        -(∫ x in Cut, ⟪f x, ψ x⟫_ℝ) +
          ∫ x in Cut,
            frobeniusPairing (stress 1 (p x) (fderivWithin ℝ u (liftedTube b) x))
              (fderivWithin ℝ ψ (liftedTube b) x) := by
    have hNegInt : (∫ x in Cut, -⟪f x, ψ x⟫_ℝ) = -(∫ x in Cut, ⟪f x, ψ x⟫_ℝ) := integral_neg _
    have hSwapPair :
        (∫ x in Cut,
          frobeniusPairing (stress 1 (p x) (fderivWithin ℝ u (liftedClosedTube b) x))
            (fderivWithin ℝ ψ (liftedClosedTube b) x)) =
          ∫ x in Cut,
            frobeniusPairing (stress 1 (p x) (fderivWithin ℝ u (liftedTube b) x))
              (fderivWithin ℝ ψ (liftedTube b) x) := by
      refine setIntegral_congr_fun ?_ fun x hx => ?_
      · exact AppC.Lemma02RampCancellation.measurableSet_rampSlab hcL.measurable measurableSet_Ico
      · rw [hDuEq x (hCutOpen hx), ← hDuTube x (hCutOpen hx),
          hDψEq x (hCutOpen hx), ← hDψTube x (hCutOpen hx)]
    calc
      (∫ x in Cut, F_bulk x) =
          (∫ x in Cut, -⟪f x, ψ x⟫_ℝ) +
            ∫ x in Cut,
              frobeniusPairing (stress 1 (p x) (fderivWithin ℝ u (liftedClosedTube b) x))
                (fderivWithin ℝ ψ (liftedClosedTube b) x) :=
        integral_add hForceInt.neg hStressInt
      _ = _ := by rw [hNegInt, hSwapPair]
  rw [hCongr] at hLimEq
  linarith

/-! ### Continuity of comparison residuals, compact weak identity, and slice balances -/

theorem continuous_compMomentumResidual {b : ℝ → ℝ} (T : ℝ)
    (hb : ContDiff ℝ 4 b) (hp : ∀ z, 0 < b z) :
    Continuous (compMomentumResidual b T) := by
  have hv2 : ContDiff ℝ 2 (compVelocity b T) := contDiff_compVelocity T hb hp
  have hp2 : ContDiff ℝ 2 (compPressure b T) := contDiff_compPressure T hb hp
  have hD2 : Continuous (fderiv ℝ (fderiv ℝ (compVelocity b T))) :=
    (hv2.fderiv_right (m := 1) (by decide)).continuous_fderiv one_ne_zero
  let e := EuclideanSpace.basisFun (Fin 3) ℝ
  have hLap : Continuous (Laplacian.laplacian (compVelocity b T)) := by
    rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis (compVelocity b T) e]
    simp_rw [iteratedFDeriv_two_apply]
    exact continuous_finsetSum Finset.univ fun i _ =>
      (hD2.clm_apply continuous_const).clm_apply continuous_const
  have hGrad : Continuous (gradient (compPressure b T)) :=
    (InnerProductSpace.toDual ℝ Cartesian).symm.continuous.comp
      (hp2.continuous_fderiv (by norm_num))
  exact hLap.sub hGrad

theorem continuous_compTractionResidual_wall {L' : ℝ} {b : AddCircle L' → ℝ} (T : ℝ)
    (hb : ContDiff ℝ 4 (liftCircle L' b)) (hp : ∀ z, 0 < b z) :
    Continuous (fun q : ℝ × Real.Angle =>
      compTractionResidual (liftCircle L' b) T (wallPoint (liftCircle L' b) q.2 q.1)) := by
  let br := liftCircle L' b
  have hbp : ∀ z, 0 < br z := fun z => hp (z : AddCircle L')
  have hv2 : ContDiff ℝ 2 (compVelocity br T) := contDiff_compVelocity T hb hbp
  have hp2 : ContDiff ℝ 2 (compPressure br T) := contDiff_compPressure T hb hbp
  have hb1 : ContDiff ℝ 1 br := hb.of_le (by norm_num)
  have hb2 : ContDiff ℝ 2 br := hb.of_le (by norm_num)
  have hWall : Continuous (fun q : ℝ × Real.Angle => wallPoint br q.2 q.1) :=
    AppB.Lemma01LateralMeasure.continuous_wallPoint hb.continuous
  have hIota : Continuous (fun z => iota (deriv br z)) :=
    (Real.continuous_sqrt.comp (continuous_const.add (hb1.continuous_deriv_one.pow 2))).inv₀
      (fun z => (Real.sqrt_pos.2 (add_pos_of_pos_of_nonneg zero_lt_one (sq_nonneg _))).ne')
  have hWN : Continuous (fun x : Cartesian => wallNormal br x) := by
    have hZ : Continuous (fun x : Cartesian => x 2) := (EuclideanSpace.proj 2).continuous
    have hX0 : Continuous (fun x : Cartesian => x 0) := (EuclideanSpace.proj 0).continuous
    have hX1 : Continuous (fun x : Cartesian => x 1) := (EuclideanSpace.proj 1).continuous
    have hSc : Continuous (fun x : Cartesian => iota (deriv br (x 2))) := hIota.comp hZ
    have hVec : Continuous (fun x : Cartesian =>
        (!₂[x 0 / br (x 2), x 1 / br (x 2), -deriv br (x 2)] : Cartesian)) := by
      refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp (continuous_pi fun i => ?_)
      fin_cases i
      · exact hX0.div (hb.continuous.comp hZ) (fun x => (hbp _).ne')
      · exact hX1.div (hb.continuous.comp hZ) (fun x => (hbp _).ne')
      · exact (hb1.continuous_deriv_one.comp hZ).neg
    exact hSc.smul hVec
  have hCurv : Continuous (curvatureReal br) := by
    have hdd : Continuous (deriv (deriv br)) :=
      ((contDiff_succ_iff_deriv (n := 1)).mp hb2).2.2.continuous_deriv_one
    exact (hIota.div hb.continuous (fun z => (hbp z).ne')).sub (hdd.mul (hIota.pow 3))
  have hStress : Continuous (fun x : Cartesian =>
      stress 1 (compPressure br T x) (fderiv ℝ (compVelocity br T) x)) :=
    continuous_stress_one hp2.continuous (hv2.continuous_fderiv (by norm_num))
  have hCompT : Continuous (compTractionResidual br T) :=
    (hStress.clm_apply hWN).add ((hCurv.comp (EuclideanSpace.proj 2).continuous).smul hWN)
  exact hCompT.comp hWall

private theorem laplacianWithin_sub {u₁ u₂ : Cartesian → Cartesian} {U : Set Cartesian}
    (hOpen : IsOpen U) {x : Cartesian} (hx : x ∈ U)
    (hu₁ : ContDiffOn ℝ 2 u₁ U) (hu₂ : ContDiff ℝ 2 u₂) :
    InnerProductSpace.laplacianWithin (fun y => u₁ y - u₂ y) U x =
      InnerProductSpace.laplacianWithin u₁ U x - Laplacian.laplacian u₂ x := by
  let e := EuclideanSpace.basisFun (Fin 3) ℝ
  rw [InnerProductSpace.laplacianWithin_eq_iteratedFDerivWithin_orthonormalBasis _ hOpen.uniqueDiffOn hx e,
    InnerProductSpace.laplacianWithin_eq_iteratedFDerivWithin_orthonormalBasis _ hOpen.uniqueDiffOn hx e,
    InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis u₂ e]
  simp only [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h1At : ContDiffAt ℝ 2 u₁ x := hu₁.contDiffAt (hOpen.mem_nhds hx)
  have hEq1 : iteratedFDerivWithin ℝ 2 (fun y => u₁ y - u₂ y) U x =
      iteratedFDeriv ℝ 2 (fun y => u₁ y - u₂ y) x :=
    iteratedFDerivWithin_of_isOpen 2 hOpen hx
  have hEq2 : iteratedFDerivWithin ℝ 2 u₁ U x = iteratedFDeriv ℝ 2 u₁ x :=
    iteratedFDerivWithin_of_isOpen 2 hOpen hx
  rw [hEq1, hEq2, iteratedFDeriv_two_apply, iteratedFDeriv_two_apply, iteratedFDeriv_two_apply]
  have hFd : fderiv ℝ (fun y => u₁ y - u₂ y) =ᶠ[𝓝 x] fun y => fderiv ℝ u₁ y - fderiv ℝ u₂ y := by
    filter_upwards [hOpen.mem_nhds hx] with y hy
    exact fderiv_sub ((hu₁.contDiffAt (hOpen.mem_nhds hy)).differentiableAt (by decide))
      (hu₂.differentiable (by decide) y)
  have hd1 : DifferentiableAt ℝ (fderiv ℝ u₁) x :=
    ((h1At.fderiv_right (m := 1) (by decide)).differentiableAt one_ne_zero)
  have hd2 : DifferentiableAt ℝ (fderiv ℝ u₂) x :=
    ((hu₂.fderiv_right (m := 1) (by decide)).differentiable one_ne_zero x)
  have hSub : fderiv ℝ (fun y => fderiv ℝ u₁ y - fderiv ℝ u₂ y) x =
      fderiv ℝ (fderiv ℝ u₁) x - fderiv ℝ (fderiv ℝ u₂) x :=
    fderiv_sub hd1 hd2
  rw [hFd.fderiv_eq, hSub]
  simp

private theorem gradientWithin_sub {p₁ p₂ : Cartesian → ℝ} {U : Set Cartesian}
    (hOpen : IsOpen U) {x : Cartesian} (hx : x ∈ U)
    (hp₁ : ContDiffOn ℝ 1 p₁ U) (hp₂ : ContDiff ℝ 1 p₂) :
    gradientWithin (fun y => p₁ y - p₂ y) U x =
      gradientWithin p₁ U x - gradient p₂ x := by
  have hd1 : DifferentiableAt ℝ p₁ x := (hp₁.contDiffAt (hOpen.mem_nhds hx)).differentiableAt one_ne_zero
  have hd2 : DifferentiableAt ℝ p₂ x := hp₂.differentiable one_ne_zero x
  have hSub : fderiv ℝ (fun y => p₁ y - p₂ y) x = fderiv ℝ p₁ x - fderiv ℝ p₂ x :=
    fderiv_sub hd1 hd2
  unfold gradientWithin gradient
  rw [fderivWithin_of_isOpen hOpen hx, fderivWithin_of_isOpen hOpen hx, hSub, map_sub]

/-- Compactly supported weak balance for the difference `(W, Q)` on `rampSlab`. -/
theorem diff_weak_compact {L : ℝ} [Fact (0 < L)] {h : AddCircle L → ℝ}
    (hh : ContDiff ℝ 4 (liftCircle L h)) (hp : ∀ z, 0 < h z) {u : Velocity L} {p : Pressure L}
    (hs : ClassicalStokes 1 1 h u p) (Z ρ : ℝ) (hρ : 0 < ρ) {c₁ c₂ : ℝ} (hc : c₁ ≤ c₂) :
    let hL : 0 < L := Fact.out
    let L' : ℝ := ρ⁻¹ * L
    letI : Fact (0 < L') := ⟨mul_pos (inv_pos.mpr hρ) hL⟩
    let b := frameRadius h Z ρ hL hρ
    let br := liftCircle L' b
    let u_b := frameVelocity u Z ρ hL hρ
    let p_b := framePressure p Z ρ hL hρ
    let T_b := S02.Prop01.tension 1 1 (fun _ => h) (fun _ => u) (fun _ => p) 0 / ρ
    let W := fun x => liftField L' u_b x - compVelocity br T_b x
    let Q := fun x => liftField L' p_b x - compPressure br T_b x
    ∀ {v : Cartesian → Cartesian},
      ContDiffOn ℝ 1 v (liftedClosedTube b) →
      (∀ x ∈ liftedClosedTube b, x 2 ∉ Ioo c₁ c₂ → v x = 0) →
      (∫ x in rampSlab br (Ioo c₁ c₂),
        frobeniusPairing (stress 1 (Q x) (fderiv ℝ W x)) (fderiv ℝ v x)) =
      (∫ x in rampSlab br (Ioo c₁ c₂), ⟪compMomentumResidual br T_b x, v x⟫_ℝ) -
        (∫ q in Ioo c₁ c₂ ×ˢ univ,
          ⟪compTractionResidual br T_b (wallPoint br q.2 q.1),
            v (wallPoint br q.2 q.1)⟫_ℝ ∂globalWallMeasure br) := by
  intro hL L' b br u_b p_b T_b W Q v hv1 hvSupp
  have : Fact (0 < L') := ⟨mul_pos (inv_pos.mpr hρ) hL⟩
  have hFrame := frame_classicalStokes (hh.of_le (by norm_num)) hp hs Z ρ hρ
  have hbr4 : ContDiff ℝ 4 br := by
    change ContDiff ℝ 4 (liftCircle L' b)
    rw [show liftCircle L' b = fun t => radiusFrame (liftCircle L h) Z ρ t from
      funext (liftCircle_frameRadius h Z ρ hL hρ)]
    exact (hh.comp (contDiff_const.add (contDiff_const.mul contDiff_id))).div_const ρ
  have hbp : ∀ z, 0 < b z := fun z => mul_pos (inv_pos.mpr hρ) (hp _)
  have hbrp : ∀ z, 0 < br z := fun z => hbp (z : AddCircle L')
  have hcb : Continuous b := continuous_coinduced_dom.mpr hbr4.continuous
  have hOpenU : IsOpen (liftedTube b) := isOpen_liftedTube hcb
  have hSubU : liftedTube b ⊆ liftedClosedTube b := fun _ hx => subset_closure hx
  have hv2_comp : ContDiff ℝ 2 (compVelocity br T_b) := contDiff_compVelocity T_b hbr4 hbrp
  have hp2_comp : ContDiff ℝ 2 (compPressure br T_b) := contDiff_compPressure T_b hbr4 hbrp
  have hW2 : ContDiffOn ℝ 2 W (liftedTube b) :=
    hFrame.velocityInterior.sub (hv2_comp.contDiffOn)
  have hW1 : ContDiffOn ℝ 1 W (liftedClosedTube b) :=
    hFrame.velocityClosure.sub (hv2_comp.of_le (by norm_num)).contDiffOn
  have hQ1 : ContDiffOn ℝ 1 Q (liftedTube b) :=
    hFrame.pressureInterior.sub (hp2_comp.of_le (by norm_num)).contDiffOn
  have hQ0 : ContinuousOn Q (liftedClosedTube b) :=
    hFrame.pressureClosure.sub hp2_comp.continuous.continuousOn
  have hfCont : ContinuousOn (compMomentumResidual br T_b) (liftedClosedTube b) :=
    (continuous_compMomentumResidual T_b hbr4 hbrp).continuousOn
  have hMom : ∀ x ∈ liftedTube b,
      -InnerProductSpace.laplacianWithin W (liftedTube b) x +
        gradientWithin Q (liftedTube b) x = compMomentumResidual br T_b x := by
    intro x hx
    rw [laplacianWithin_sub hOpenU hx hFrame.velocityInterior hv2_comp,
      gradientWithin_sub hOpenU hx hFrame.pressureInterior (hp2_comp.of_le (by norm_num))]
    have hSt : -InnerProductSpace.laplacianWithin (liftField L' u_b) (liftedTube b) x +
        gradientWithin (liftField L' p_b) (liftedTube b) x = 0 := by
      simpa only [b, u_b, p_b, neg_smul, one_smul] using hFrame.momentum x hx
    calc
      -(InnerProductSpace.laplacianWithin (liftField L' u_b) (liftedTube b) x -
          Laplacian.laplacian (compVelocity br T_b) x) +
          (gradientWithin (liftField L' p_b) (liftedTube b) x - gradient (compPressure br T_b) x)
          = (-InnerProductSpace.laplacianWithin (liftField L' u_b) (liftedTube b) x +
              gradientWithin (liftField L' p_b) (liftedTube b) x) +
            (Laplacian.laplacian (compVelocity br T_b) x - gradient (compPressure br T_b) x) := by abel
      _ = 0 + compMomentumResidual br T_b x := by rw [hSt]; rfl
      _ = compMomentumResidual br T_b x := zero_add _
  have hIncomp : ∀ x ∈ liftedTube b, divergenceOf (fderivWithin ℝ W (liftedTube b) x) = 0 := by
    intro x hx
    have h1 : DifferentiableAt ℝ (liftField L' u_b) x :=
      ((hFrame.velocityInterior.of_le (by norm_num)).contDiffAt (hOpenU.mem_nhds hx)).differentiableAt one_ne_zero
    have h2 : DifferentiableAt ℝ (compVelocity br T_b) x := hv2_comp.differentiable (by decide) x
    rw [fderivWithin_of_isOpen hOpenU hx,
      show fderiv ℝ W x = fderiv ℝ (liftField L' u_b) x - fderiv ℝ (compVelocity br T_b) x from
        fderiv_sub h1 h2]
    have hdiv1 : divergenceOf (fderiv ℝ (liftField L' u_b) x) = 0 := by
      simpa only [b, u_b, fderivWithin_of_isOpen hOpenU hx] using hFrame.incompressible x hx
    have hdiv2 : divergenceOf (fderiv ℝ (compVelocity br T_b) x) = 0 := div_compVelocity T_b hbr4 hbrp x
    have hdivSub (A B : Cartesian →L[ℝ] Cartesian) :
        divergenceOf (A - B) = divergenceOf A - divergenceOf B := by
      unfold divergenceOf; simp [Finset.sum_sub_distrib]
    rw [hdivSub, hdiv1, hdiv2, sub_zero]
  have hgCont : ContinuousOn
      (fun q : ℝ × Real.Angle => -compTractionResidual br T_b (wallPoint br q.2 q.1)) univ :=
    (continuous_compTractionResidual_wall T_b hbr4 hbp).neg.continuousOn
  have hTraction : ∀ x ∈ liftedSurface b,
      stress 1 (Q x) (fderivWithin ℝ W (liftedClosedTube b) x)
        (outwardNormal b (periodicProjection L' x).1 (x 2)) =
      -compTractionResidual br T_b x := by
    intro x hx
    have hUniqueCl := uniqueDiffOn_liftedClosedTube hcb hbp (hbr4.of_le (by norm_num)).differentiable_one
    have hxCl : x ∈ liftedClosedTube b := mem_liftedClosedTube_of_mem_liftedSurface hx
    have hd1 : DifferentiableWithinAt ℝ (liftField L' u_b) (liftedClosedTube b) x :=
      hFrame.velocityClosure.differentiableOn one_ne_zero _ hxCl
    have hd2 : DifferentiableWithinAt ℝ (compVelocity br T_b) (liftedClosedTube b) x :=
      (hv2_comp.differentiable (by decide) x).differentiableWithinAt
    have hfW : fderivWithin ℝ W (liftedClosedTube b) x =
        fderivWithin ℝ (liftField L' u_b) (liftedClosedTube b) x -
          fderiv ℝ (compVelocity br T_b) x := by
      rw [show W = liftField L' u_b - compVelocity br T_b from rfl,
        fderivWithin_sub (hUniqueCl x hxCl) hd1 hd2,
        fderivWithin_eq_fderiv (hUniqueCl x hxCl) (hv2_comp.differentiable (by decide) x)]
    have hStressSub (p₁ p₂ : ℝ) (A₁ A₂ : Cartesian →L[ℝ] Cartesian) (n : Cartesian) :
        stress 1 (p₁ - p₂) (A₁ - A₂) n = stress 1 p₁ A₁ n - stress 1 p₂ A₂ n := by
      ext i
      simp only [stress, strain, add_apply, sub_apply, smul_apply, ContinuousLinearMap.id_apply,
        PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      have hadj : (A₁ - A₂).adjoint n i = A₁.adjoint n i - A₂.adjoint n i :=
        congrArg (fun M : Cartesian →L[ℝ] Cartesian => M n i) (realAdjointCLM.map_sub A₁ A₂)
      rw [hadj]
      ring
    have hNorm : outwardNormal b (periodicProjection L' x).1 (x 2) = wallNormal br x := by
      dsimp only [br, L']
      ext i
      fin_cases i <;>
        simp [outwardNormal, wallNormal, periodicProjection, iota, liftCircle, PiLp.smul_apply,
          smul_eq_mul, div_eq_mul_inv, mul_comm]
    have hCurv : curvature b (x 2) = curvatureReal br (x 2) := by
      dsimp only [br, L']
      unfold curvature curvatureReal
      have hι : iota (deriv (liftCircle (ρ⁻¹ * L) b) (x 2)) =
          (Real.sqrt (1 + deriv (liftCircle (ρ⁻¹ * L) b) (x 2) ^ 2))⁻¹ := rfl
      rw [hι]
      field_simp [(Real.sqrt_pos.2 (add_pos_of_pos_of_nonneg zero_lt_one (sq_nonneg _))).ne',
        (hbrp (x 2)).ne']
    have hFrameTr := hFrame.traction x hx
    dsimp only [b, u_b, p_b] at hFrameTr
    rw [hfW, hStressSub (liftField L' p_b x) (compPressure br T_b x), hFrameTr, hNorm, hCurv]
    simp only [compTractionResidual, sub_eq_add_neg, neg_smul, one_mul, neg_mul]
    module
  have hIBP := stress_ibp_on_volumeCut (hbr4.of_le (by norm_num)) hbp hW2 hW1 hQ1 hQ0 hfCont hMom hIncomp
    hgCont hTraction hc hv1 hvSupp
  have hAeSet : rampSlab br (Ioo c₁ c₂) =ᵐ[volume]
      AppC.Lemma03WallPolar.volumeCut br (Ico c₁ c₂) := rampSlab_Ioo_ae_eq_volumeCut_Ico b c₁ c₂
  have hCutSub : AppC.Lemma03WallPolar.volumeCut br (Ico c₁ c₂) ⊆ liftedTube b :=
    volumeCut_subset_liftedTube hbp _
  have hLHS_congr :
      (∫ x in rampSlab br (Ioo c₁ c₂),
        frobeniusPairing (stress 1 (Q x) (fderiv ℝ W x)) (fderiv ℝ v x)) =
      ∫ x in AppC.Lemma03WallPolar.volumeCut br (Ico c₁ c₂),
        frobeniusPairing (stress 1 (Q x) (fderivWithin ℝ W (liftedTube b) x))
          (fderivWithin ℝ v (liftedTube b) x) := by
    rw [setIntegral_congr_set hAeSet]
    refine setIntegral_congr_fun
      (AppC.Lemma02RampCancellation.measurableSet_rampSlab hbr4.continuous.measurable measurableSet_Ico)
      fun x hx => ?_
    rw [fderivWithin_of_isOpen hOpenU (hCutSub hx), fderivWithin_of_isOpen hOpenU (hCutSub hx)]
  have hForce_congr :
      (∫ x in rampSlab br (Ioo c₁ c₂), ⟪compMomentumResidual br T_b x, v x⟫_ℝ) =
        ∫ x in AppC.Lemma03WallPolar.volumeCut br (Ico c₁ c₂), ⟪compMomentumResidual br T_b x, v x⟫_ℝ :=
    setIntegral_congr_set hAeSet
  have hWall_congr :
      (∫ q in Ioo c₁ c₂ ×ˢ univ,
        ⟪-compTractionResidual br T_b (wallPoint br q.2 q.1), v (wallPoint br q.2 q.1)⟫_ℝ ∂globalWallMeasure br) =
      -(∫ q in Ioo c₁ c₂ ×ˢ univ,
        ⟪compTractionResidual br T_b (wallPoint br q.2 q.1), v (wallPoint br q.2 q.1)⟫_ℝ ∂globalWallMeasure br) := by
    simp_rw [inner_neg_left]
    exact integral_neg _
  rw [hLHS_congr, hForce_congr, hIBP, hWall_congr]
  ring

theorem diff_sliceAxialResidual_eq_zero {L : ℝ} [Fact (0 < L)] {h : AddCircle L → ℝ}
    (hh : ContDiff ℝ 4 (liftCircle L h)) (hp : ∀ z, 0 < h z) {u : Velocity L} {p : Pressure L}
    (hs : ClassicalStokes 1 1 h u p) (Z ρ : ℝ) (hρ : 0 < ρ) (z : ℝ) :
    let hL : 0 < L := Fact.out
    let L' : ℝ := ρ⁻¹ * L
    letI : Fact (0 < L') := ⟨mul_pos (inv_pos.mpr hρ) hL⟩
    let b := frameRadius h Z ρ hL hρ
    let br := liftCircle L' b
    let u_b := frameVelocity u Z ρ hL hρ
    let p_b := framePressure p Z ρ hL hρ
    let T_b := S02.Prop01.tension 1 1 (fun _ => h) (fun _ => u) (fun _ => p) 0 / ρ
    let W := fun x => liftField L' u_b x - compVelocity br T_b x
    let Q := fun x => liftField L' p_b x - compPressure br T_b x
    (∫ y in Metric.ball (0 : Transverse) (br z),
      axialStressColumn Q (fun x => fderiv ℝ W x) (sectionPoint y z) 2) = 0 := by
  intro hL L' b br u_b p_b T_b W Q
  have : Fact (0 < L') := ⟨mul_pos (inv_pos.mpr hρ) hL⟩
  have hFrame := frame_classicalStokes (hh.of_le (by norm_num)) hp hs Z ρ hρ
  have hbr4 : ContDiff ℝ 4 br := by
    change ContDiff ℝ 4 (liftCircle L' b)
    rw [show liftCircle L' b = fun t => radiusFrame (liftCircle L h) Z ρ t from
      funext (liftCircle_frameRadius h Z ρ hL hρ)]
    exact (hh.comp (contDiff_const.add (contDiff_const.mul contDiff_id))).div_const ρ
  have hbp : ∀ t, 0 < b t := fun t => mul_pos (inv_pos.mpr hρ) (hp _)
  have hbrp : ∀ t, 0 < br t := fun t => hbp (t : AddCircle L')
  have hcb : Continuous b := continuous_coinduced_dom.mpr hbr4.continuous
  have hOpenU : IsOpen (liftedTube b) := isOpen_liftedTube hcb
  have hSubU : liftedTube b ⊆ liftedClosedTube b := fun _ hx => subset_closure hx
  have hv2_comp : ContDiff ℝ 2 (compVelocity br T_b) := contDiff_compVelocity T_b hbr4 hbrp
  have hp2_comp : ContDiff ℝ 2 (compPressure br T_b) := contDiff_compPressure T_b hbr4 hbrp
  have hDiscComp := axialStressColumn_comp_disc T_b hbr4 hbrp z
  have hForce := frame_axialForce_eq (hh.of_le (by norm_num)) hp hs Z ρ hρ z
  have hAxEq := axialForce_eq hcb hbp (hbr4.of_le (by norm_num)) hFrame z z
  rw [hAxEq] at hForce
  have hDiscFrame :
      (∫ y in Metric.ball (0 : Transverse) (br z),
        (S02.Prop01Balance.axialStressColumn 1 b u_b p_b (sectionPoint y z)) 2) =
        Real.pi * T_b - 2 * Real.pi * br z * iota (deriv br z) := by
    have hIota : br z / Real.sqrt (1 + deriv br z ^ 2) = br z * iota (deriv br z) := by
      simp [iota, div_eq_mul_inv]
    change axialSectionIntegral b (S02.Prop01Balance.axialStressColumn 1 b u_b p_b) z = _
    unfold axialForce at hForce
    simp only [mul_one] at hForce
    have hT_eq : Real.pi * T_b =
        Real.pi * (S02.Prop01.tension 1 1 (fun _ => h) (fun _ => u) (fun _ => p) 0 / ρ) := rfl
    rw [← hT_eq] at hForce
    change axialSectionIntegral b (S02.Prop01Balance.axialStressColumn 1 b u_b p_b) z +
      2 * Real.pi * (liftCircle L' b z / Real.sqrt (1 + deriv (liftCircle L' b) z ^ 2)) =
      Real.pi * T_b at hForce
    rw [show liftCircle L' b z = br z from rfl, hIota] at hForce
    linarith
  have hEqPts : ∀ y ∈ Metric.ball (0 : Transverse) (br z),
      axialStressColumn Q (fun x => fderiv ℝ W x) (sectionPoint y z) 2 =
        (S02.Prop01Balance.axialStressColumn 1 b u_b p_b (sectionPoint y z)) 2 -
          (stress 1 (compPressure br T_b (sectionPoint y z))
            (fderiv ℝ (compVelocity br T_b) (sectionPoint y z)) (EuclideanSpace.single 2 1)).ofLp 2 := by
    intro y hy
    have hyTube : sectionPoint y z ∈ liftedTube b := by
      rw [mem_liftedTube_iff hbp]
      have hProj1 : (periodicProjection L' (sectionPoint y z)).1 = y := by
        ext i; fin_cases i <;> rfl
      have hAx2 : (sectionPoint y z) 2 = z := rfl
      rw [hProj1, hAx2]
      simpa [Metric.mem_ball, dist_zero_right] using hy
    have hFdB : fderivWithin ℝ (liftField L' u_b) (liftedClosedTube b) (sectionPoint y z) =
        fderiv ℝ (liftField L' u_b) (sectionPoint y z) :=
      (fderivWithin_subset hSubU (hOpenU.uniqueDiffWithinAt hyTube)
        (hFrame.velocityClosure.differentiableOn one_ne_zero _ (hSubU hyTube))).symm.trans
        (fderivWithin_of_isOpen hOpenU hyTube)
    have hd1 : DifferentiableAt ℝ (liftField L' u_b) (sectionPoint y z) :=
      ((hFrame.velocityInterior.of_le (by norm_num)).contDiffAt (hOpenU.mem_nhds hyTube)).differentiableAt one_ne_zero
    have hd2 : DifferentiableAt ℝ (compVelocity br T_b) (sectionPoint y z) :=
      hv2_comp.differentiable (by decide) (sectionPoint y z)
    have hWfd : fderiv ℝ W (sectionPoint y z) =
        fderiv ℝ (liftField L' u_b) (sectionPoint y z) -
          fderiv ℝ (compVelocity br T_b) (sectionPoint y z) :=
      fderiv_sub hd1 hd2
    unfold axialStressColumn S02.Prop01Balance.axialStressColumn
    dsimp only [L'] at hFdB hWfd ⊢
    simp only [hWfd, hFdB, Q, stress, strain, add_apply, sub_apply, smul_apply,
      ContinuousLinearMap.id_apply,
      PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    have hsub : ((fderiv ℝ (liftField (ρ⁻¹ * L) u_b) (sectionPoint y z) -
          fderiv ℝ (compVelocity br T_b) (sectionPoint y z)) (EuclideanSpace.single 2 1)) 2 =
        (fderiv ℝ (liftField (ρ⁻¹ * L) u_b) (sectionPoint y z) (EuclideanSpace.single 2 1)) 2 -
        (fderiv ℝ (compVelocity br T_b) (sectionPoint y z) (EuclideanSpace.single 2 1)) 2 := rfl
    have hadj : ((fderiv ℝ (liftField (ρ⁻¹ * L) u_b) (sectionPoint y z) -
          fderiv ℝ (compVelocity br T_b) (sectionPoint y z)).adjoint
        (EuclideanSpace.single 2 1)) 2 =
        (fderiv ℝ (liftField (ρ⁻¹ * L) u_b) (sectionPoint y z)).adjoint (EuclideanSpace.single 2 1) 2 -
        (fderiv ℝ (compVelocity br T_b) (sectionPoint y z)).adjoint (EuclideanSpace.single 2 1) 2 :=
      congrArg (fun M : Cartesian →L[ℝ] Cartesian => M (EuclideanSpace.single 2 1) 2)
        (realAdjointCLM.map_sub (fderiv ℝ (liftField (ρ⁻¹ * L) u_b) (sectionPoint y z))
          (fderiv ℝ (compVelocity br T_b) (sectionPoint y z)))
    change ((-(liftField (ρ⁻¹ * L) p_b (sectionPoint y z) - compPressure br T_b (sectionPoint y z))) *
        (EuclideanSpace.single (2 : Fin 3) (1 : ℝ) : Cartesian) 2 +
        (2 * 1) * ((1 / 2 : ℝ) * ((fderiv ℝ (liftField (ρ⁻¹ * L) u_b) (sectionPoint y z) -
          fderiv ℝ (compVelocity br T_b) (sectionPoint y z)) (EuclideanSpace.single 2 1) 2 +
          ((fderiv ℝ (liftField (ρ⁻¹ * L) u_b) (sectionPoint y z) -
            fderiv ℝ (compVelocity br T_b) (sectionPoint y z)).adjoint
            (EuclideanSpace.single 2 1)) 2))) = _
    rw [hsub, hadj]
    ring
  have hInt1 : IntegrableOn (fun y =>
      (S02.Prop01Balance.axialStressColumn 1 b u_b p_b (sectionPoint y z)) 2)
      (Metric.ball (0 : Transverse) (br z)) := by
    let K_ball : Set Transverse := Metric.closedBall 0 (br z)
    have hSubCl : Metric.ball (0 : Transverse) (br z) ⊆ K_ball := Metric.ball_subset_closedBall
    have hMapsCl : MapsTo (fun y : Transverse => sectionPoint y z) K_ball (liftedClosedTube b) := by
      intro y hy
      rw [mem_liftedClosedTube_iff_definingFunction_le hcb hbp]
      have hSq : y 0 ^ 2 + y 1 ^ 2 = ‖y‖ ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
      have hNorm : ‖y‖ ≤ br z := by simpa [K_ball, Metric.mem_closedBall, dist_zero_right] using hy
      change y 0 ^ 2 + y 1 ^ 2 - br z ^ 2 ≤ 0
      rw [hSq, sub_nonpos]
      exact pow_le_pow_left₀ (norm_nonneg _) hNorm 2
    have hDuCl : ContinuousOn (fderivWithin ℝ (liftField L' u_b) (liftedClosedTube b)) (liftedClosedTube b) :=
      hFrame.velocityClosure.continuousOn_fderivWithin
        (uniqueDiffOn_liftedClosedTube hcb hbp (hbr4.of_le (by norm_num)).differentiable_one) le_rfl
    have hSCont : ContinuousOn (fun x => stress 1 (liftField L' p_b x)
        (fderivWithin ℝ (liftField L' u_b) (liftedClosedTube b) x) (EuclideanSpace.single 2 1) 2)
        (liftedClosedTube b) :=
      (EuclideanSpace.proj 2).continuous.comp_continuousOn
        ((continuousOn_stress_one hFrame.pressureClosure hDuCl).clm_apply continuousOn_const)
    have hSecC : Continuous (fun y : Transverse => sectionPoint y z) :=
      (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp (continuous_pi fun i => by
        fin_cases i
        · exact (EuclideanSpace.proj 0).continuous
        · exact (EuclideanSpace.proj 1).continuous
        · exact continuous_const)
    exact ((hSCont.comp hSecC.continuousOn hMapsCl).integrableOn_compact
      (isCompact_closedBall 0 (br z))).mono_set hSubCl
  have hInt2 : IntegrableOn (fun y =>
      (stress 1 (compPressure br T_b (sectionPoint y z))
        (fderiv ℝ (compVelocity br T_b) (sectionPoint y z)) (EuclideanSpace.single 2 1)).ofLp 2)
      (Metric.ball (0 : Transverse) (br z)) := by
    have hSecC : Continuous (fun y : Transverse => sectionPoint y z) :=
      (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp (continuous_pi fun i => by
        fin_cases i
        · exact (EuclideanSpace.proj 0).continuous
        · exact (EuclideanSpace.proj 1).continuous
        · exact continuous_const)
    have hSCont2 : Continuous (fun x : Cartesian =>
        (stress 1 (compPressure br T_b x) (fderiv ℝ (compVelocity br T_b) x)
          (EuclideanSpace.single 2 1)).ofLp 2) :=
      (EuclideanSpace.proj 2).continuous.comp
        ((continuous_stress_one hp2_comp.continuous (hv2_comp.continuous_fderiv (by norm_num))).clm_apply
          continuous_const)
    exact ((hSCont2.comp hSecC).continuousOn.integrableOn_compact
      (isCompact_closedBall 0 (br z))).mono_set Metric.ball_subset_closedBall
  rw [setIntegral_congr_fun measurableSet_ball hEqPts, integral_sub hInt1 hInt2,
    hDiscFrame, hDiscComp, sub_self]

theorem compTractionResidual_wall_axial_eq (b : ℝ → ℝ) (T : ℝ)
    (hb : ContDiff ℝ 4 b) (hp : ∀ z, 0 < b z) (θ : Real.Angle) (z : ℝ) :
    compTractionResidual b T (wallPoint b θ z) 2 =
      compTractionResidual b T (wallPoint b 0 z) 2 := by
  have hSurf (φ : Real.Angle) :
      (wallPoint b φ z).ofLp 0 ^ 2 + (wallPoint b φ z).ofLp 1 ^ 2 = b ((wallPoint b φ z).ofLp 2) ^ 2 := by
    rw [wallPoint_eq]
    calc
      (b z * φ.cos) ^ 2 + (b z * φ.sin) ^ 2 = b z ^ 2 * (φ.cos ^ 2 + φ.sin ^ 2) := by ring
      _ = b z ^ 2 := by rw [Real.Angle.cos_sq_add_sin_sq, mul_one]
  have hz (φ : Real.Angle) : (wallPoint b φ z).ofLp 2 = z := by rw [wallPoint_eq]; rfl
  rw [compTractionResidual_eq T hb hp (hSurf θ), compTractionResidual_eq T hb hp (hSurf 0),
    hz θ, hz 0]
  rfl

set_option maxHeartbeats 800000 in
theorem slice_compMomentum_sub_compTraction_eq_zero {L : ℝ} [Fact (0 < L)] {b : AddCircle L → ℝ}
    (hb : ContDiff ℝ 4 (liftCircle L b)) (hp : ∀ z, 0 < b z) (T : ℝ) (z₀ : ℝ) :
    let br := liftCircle L b
    (∫ y in Metric.ball (0 : Transverse) (br z₀),
      compMomentumResidual br T (sectionPoint y z₀) 2) =
      lateralAreaDensity br z₀ * compTractionResidual br T (wallPoint br 0 z₀) 2 := by
  intro br
  have hbp : ∀ z, 0 < br z := fun z => hp (z : AddCircle L)
  have hcb : Continuous b := continuous_coinduced_dom.mpr hb.continuous
  have hOpenU : IsOpen (liftedTube b) := isOpen_liftedTube hcb
  have hSubU : liftedTube b ⊆ liftedClosedTube b := fun _ hx => subset_closure hx
  have hv2 : ContDiff ℝ 2 (compVelocity br T) := contDiff_compVelocity T hb hbp
  have hp2 : ContDiff ℝ 2 (compPressure br T) := contDiff_compPressure T hb hbp
  have hMomCont : Continuous (compMomentumResidual br T) := continuous_compMomentumResidual T hb hbp
  have hTrCont : Continuous (fun q : ℝ × Real.Angle =>
      compTractionResidual br T (wallPoint br q.2 q.1)) :=
    continuous_compTractionResidual_wall T hb hp
  let M_bulk (z : ℝ) : ℝ :=
    ∫ y in Metric.ball (0 : Transverse) (br z), compMomentumResidual br T (sectionPoint y z) 2
  let M_wall (z : ℝ) : ℝ :=
    lateralAreaDensity br z * compTractionResidual br T (wallPoint br 0 z) 2
  let R (z : ℝ) : ℝ := M_bulk z - M_wall z
  have hM_bulk_cont : Continuous M_bulk := by
    have hEq (z : ℝ) : M_bulk z = br z ^ 2 *
        ∫ u in Metric.ball (0 : Transverse) 1,
          compMomentumResidual br T (sectionPoint (br z • u) z) 2 := by
      have hBall : (br z) • Metric.ball (0 : Transverse) 1 = Metric.ball (0 : Transverse) (br z) := by
        ext y
        simp only [Set.mem_smul_set_iff_inv_smul_mem₀ (hbp z).ne', Metric.mem_ball,
          dist_zero_right, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (hbp z)]
        exact ⟨fun h => by simpa only [one_mul] using (inv_mul_lt_iff₀' (hbp z)).mp h,
          fun h => (inv_mul_lt_iff₀' (hbp z)).mpr (by simpa only [one_mul] using h)⟩
      have hSc := Measure.setIntegral_comp_smul_of_pos (volume : Measure Transverse)
        (fun y => compMomentumResidual br T (sectionPoint y z) 2)
        (Metric.ball (0 : Transverse) 1) (hbp z)
      rw [hBall, finrank_euclideanSpace_fin, smul_eq_mul] at hSc
      dsimp only [M_bulk]
      rw [hSc]
      field_simp [(hbp z).ne']
    rw [show M_bulk = fun z => br z ^ 2 *
        ∫ u in Metric.ball (0 : Transverse) 1,
          compMomentumResidual br T (sectionPoint (br z • u) z) 2 from funext hEq]
    refine (hb.continuous.pow 2).mul ?_
    refine continuous_iff_continuousAt.mpr fun z₁ => ?_
    have hSecC : Continuous (fun p : ℝ × Transverse => sectionPoint (br p.1 • p.2) p.1) :=
      (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp (continuous_pi fun i => by
        fin_cases i
        · exact (hb.continuous.comp continuous_fst).mul
            ((EuclideanSpace.proj 0).continuous.comp continuous_snd)
        · exact (hb.continuous.comp continuous_fst).mul
            ((EuclideanSpace.proj 1).continuous.comp continuous_snd)
        · exact continuous_fst)
    have hK_cont : Continuous (fun p : ℝ × Transverse =>
        compMomentumResidual br T (sectionPoint (br p.1 • p.2) p.1) 2) :=
      (EuclideanSpace.proj 2).continuous.comp (hMomCont.comp hSecC)
    have hLim : Tendsto (fun z => ∫ y in Metric.ball (0 : Transverse) 1,
        compMomentumResidual br T (sectionPoint (br z • y) z) 2) (𝓝 z₁)
        (𝓝 (∫ y in Metric.ball (0 : Transverse) 1,
          compMomentumResidual br T (sectionPoint (br z₁ • y) z₁) 2)) := by
      obtain ⟨C, hC⟩ := ((isCompact_Icc (a := z₁ - 1) (b := z₁ + 1)).prod
          (isCompact_closedBall (0 : Transverse) 1)).exists_bound_of_continuousOn
        hK_cont.continuousOn
      refine tendsto_integral_filter_of_dominated_convergence (fun _ => max C 0) ?_ ?_ ?_ ?_
      · exact Eventually.of_forall fun z =>
          (hK_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
      · filter_upwards [Ioo_mem_nhds (by linarith : z₁ - 1 < z₁) (by linarith : z₁ < z₁ + 1)] with z hz
        filter_upwards [ae_restrict_mem measurableSet_ball] with y hy
        exact (hC (z, y) ⟨Ioo_subset_Icc_self hz, Metric.ball_subset_closedBall hy⟩).trans (le_max_left _ _)
      · exact integrableOn_const measure_ball_lt_top.ne (by simp)
      · filter_upwards [ae_restrict_mem measurableSet_ball] with y _
        exact (hK_cont.comp (continuous_id.prodMk continuous_const)).continuousAt.tendsto
    exact hLim
  have hM_wall_cont : Continuous M_wall := by
    have hb1 : ContDiff ℝ 1 br := hb.of_le (by norm_num)
    have hDensC : Continuous (lateralAreaDensity br) := by
      unfold lateralAreaDensity
      exact (continuous_const.mul hb.continuous).mul
        (Real.continuous_sqrt.comp (continuous_const.add (hb1.continuous_deriv_one.pow 2)))
    have hTr0 : Continuous (fun z => compTractionResidual br T (wallPoint br 0 z) 2) :=
      (EuclideanSpace.proj 2).continuous.comp (hTrCont.comp (continuous_id.prodMk continuous_const))
    exact hDensC.mul hTr0
  have hR_cont : Continuous R := hM_bulk_cont.sub hM_wall_cont
  have hBumpZero : ∀ {c₁ c₂ z_mid : ℝ} (hc : c₁ ≤ c₂) (B : ContDiffBump z_mid)
      (hSupp : tsupport (B : ℝ → ℝ) ⊆ Ioo c₁ c₂),
      (∫ z in Ioo c₁ c₂, (B z : ℝ) * R z) = 0 := by
    intro c₁ c₂ z_mid hc B hSupp
    let ψ : Cartesian → Cartesian := fun x => (B (x 2) : ℝ) • eAxial
    have hψ1 : ContDiffOn ℝ 1 ψ (liftedClosedTube b) := by
      have hB1 : ContDiff ℝ 1 (B : ℝ → ℝ) := (B.contDiff : ContDiff ℝ 1 (B : ℝ → ℝ))
      exact ((hB1.comp (EuclideanSpace.proj 2 : Cartesian →L[ℝ] ℝ).contDiff).smul
        contDiff_const).contDiffOn
    have hψSupp : ∀ x ∈ liftedClosedTube b, x 2 ∉ Ioo c₁ c₂ → ψ x = 0 := by
      intro x _ hx
      have hxNot : x 2 ∉ tsupport (B : ℝ → ℝ) := fun hxT => hx (hSupp hxT)
      simp [ψ, image_eq_zero_of_notMem_tsupport hxNot]
    have hfCont : ContinuousOn (fun x => -compMomentumResidual br T x) (liftedClosedTube b) :=
      hMomCont.neg.continuousOn
    have hMom : ∀ x ∈ liftedTube b,
        -InnerProductSpace.laplacianWithin (compVelocity br T) (liftedTube b) x +
          gradientWithin (compPressure br T) (liftedTube b) x =
          -compMomentumResidual br T x := by
      intro x hx
      let e := EuclideanSpace.basisFun (Fin 3) ℝ
      rw [InnerProductSpace.laplacianWithin_eq_iteratedFDerivWithin_orthonormalBasis _ hOpenU.uniqueDiffOn hx e]
      have hLapEq : (∑ i, (iteratedFDerivWithin ℝ 2 (compVelocity br T) (liftedTube b) x) ![e i, e i]) =
          Laplacian.laplacian (compVelocity br T) x := by
        rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis (compVelocity br T) e]
        exact Finset.sum_congr rfl fun i _ => by rw [iteratedFDerivWithin_of_isOpen 2 hOpenU hx]
      unfold gradientWithin compMomentumResidual
      rw [hLapEq, fderivWithin_of_isOpen hOpenU hx]
      abel
    have hIncomp : ∀ x ∈ liftedTube b,
        divergenceOf (fderivWithin ℝ (compVelocity br T) (liftedTube b) x) = 0 := fun x hx => by
      rw [fderivWithin_of_isOpen hOpenU hx]
      exact div_compVelocity T hb hbp x
    let g_comp (x : Cartesian) : Cartesian :=
      compTractionResidual br T x - curvatureReal br (x 2) • wallNormal br x
    have hgCont : ContinuousOn
        (fun q : ℝ × Real.Angle => g_comp (wallPoint br q.2 q.1)) univ := by
      have hb1 : ContDiff ℝ 1 br := hb.of_le (by norm_num)
      have hb2 : ContDiff ℝ 2 br := hb.of_le (by norm_num)
      have hWall : Continuous (fun q : ℝ × Real.Angle => wallPoint br q.2 q.1) :=
        AppB.Lemma01LateralMeasure.continuous_wallPoint hb.continuous
      have hIota : Continuous (fun z => iota (deriv br z)) :=
        (Real.continuous_sqrt.comp (continuous_const.add (hb1.continuous_deriv_one.pow 2))).inv₀
          (fun z => (Real.sqrt_pos.2 (add_pos_of_pos_of_nonneg zero_lt_one (sq_nonneg _))).ne')
      have hCurv : Continuous (curvatureReal br) := by
        have hdd : Continuous (deriv (deriv br)) :=
          ((contDiff_succ_iff_deriv (n := 1)).mp hb2).2.2.continuous_deriv_one
        exact (hIota.div hb.continuous (fun z => (hbp z).ne')).sub (hdd.mul (hIota.pow 3))
      have hWN : Continuous (wallNormal br) := by
        have hZ : Continuous (fun x : Cartesian => x 2) := (EuclideanSpace.proj 2).continuous
        have hSc : Continuous (fun x : Cartesian => iota (deriv br (x 2))) := hIota.comp hZ
        have hVec : Continuous (fun x : Cartesian =>
            (!₂[x 0 / br (x 2), x 1 / br (x 2), -deriv br (x 2)] : Cartesian)) := by
          refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp (continuous_pi fun i => ?_)
          fin_cases i
          · exact (EuclideanSpace.proj 0).continuous.div (hb.continuous.comp hZ) (fun x => (hbp _).ne')
          · exact (EuclideanSpace.proj 1).continuous.div (hb.continuous.comp hZ) (fun x => (hbp _).ne')
          · exact (hb1.continuous_deriv_one.comp hZ).neg
        exact hSc.smul hVec
      exact (hTrCont.sub ((hCurv.comp (EuclideanSpace.proj 2).continuous).comp hWall |>.smul
        (hWN.comp hWall))).continuousOn
    have hTraction : ∀ x ∈ liftedSurface b,
        stress 1 (compPressure br T x) (fderivWithin ℝ (compVelocity br T) (liftedClosedTube b) x)
          (outwardNormal b (periodicProjection L x).1 (x 2)) = g_comp x := by
      intro x hx
      have hUniqueCl := uniqueDiffOn_liftedClosedTube hcb hp (hb.of_le (by norm_num)).differentiable_one
      rw [fderivWithin_eq_fderiv (hUniqueCl x (mem_liftedClosedTube_of_mem_liftedSurface hx)) (hv2.differentiable (by decide) x)]
      have hNorm : outwardNormal b (periodicProjection L x).1 (x 2) = wallNormal br x := by
        dsimp only [br]
        ext i
        fin_cases i <;>
          simp [outwardNormal, wallNormal, periodicProjection, iota, PiLp.smul_apply, smul_eq_mul,
            div_eq_mul_inv, mul_comm]
      rw [hNorm]
      unfold g_comp compTractionResidual
      abel
    have hIBP := stress_ibp_on_volumeCut (hb.of_le (by norm_num)) hp hv2.contDiffOn
      (hv2.of_le (by norm_num)).contDiffOn (hp2.of_le (by norm_num)).contDiffOn hp2.continuous.continuousOn
      hfCont hMom hIncomp hgCont hTraction hc hψ1 hψSupp
    have hLHS_1D :
        (∫ x in AppC.Lemma03WallPolar.volumeCut br (Ico c₁ c₂),
          frobeniusPairing (stress 1 (compPressure br T x) (fderivWithin ℝ (compVelocity br T) (liftedTube b) x))
            (fderivWithin ℝ ψ (liftedTube b) x)) =
        ∫ z in Ioo c₁ c₂,
          (B z : ℝ) * (2 * Real.pi * br z * deriv br z * curvatureReal br z) := by
      have hSub : AppC.Lemma03WallPolar.volumeCut br (Ico c₁ c₂) ⊆ liftedTube b :=
        volumeCut_subset_liftedTube hp _
      have hRamp : AppC.Lemma03WallPolar.volumeCut br (Ico c₁ c₂) = rampSlab br (Ico c₁ c₂) := rfl
      have hFDerivψ (x : Cartesian) :
          fderiv ℝ ψ x = (deriv (fun z => (B z : ℝ)) (x 2) • EuclideanSpace.proj (2 : Fin 3)).smulRight eAxial := by
        have hdB : HasDerivAt (fun z => (B z : ℝ)) (deriv (fun z => (B z : ℝ)) (x 2)) (x 2) :=
          ((B.contDiff : ContDiff ℝ 1 (B : ℝ → ℝ)).differentiable one_ne_zero (x 2)).hasDerivAt
        exact ((hdB.comp_hasFDerivAt x
          (EuclideanSpace.proj (2 : Fin 3) : Cartesian →L[ℝ] ℝ).hasFDerivAt).smul_const eAxial).fderiv
      have hPairEq (x : Cartesian) (hx : x ∈ AppC.Lemma03WallPolar.volumeCut br (Ico c₁ c₂)) :
          frobeniusPairing (stress 1 (compPressure br T x) (fderivWithin ℝ (compVelocity br T) (liftedTube b) x))
            (fderivWithin ℝ ψ (liftedTube b) x) =
          deriv (fun z => (B z : ℝ)) (x 2) *
            (stress 1 (compPressure br T x) (fderiv ℝ (compVelocity br T) x) eAxial) 2 := by
        rw [fderivWithin_of_isOpen hOpenU (hSub hx), fderivWithin_of_isOpen hOpenU (hSub hx), hFDerivψ]
        have hEq := AppC.Lemma02Stress.stress_pairing_rampTestGradient 0
          (deriv (fun z => (B z : ℝ)) (x 2)) (compPressure br T x) eAxial
          (fderiv ℝ (compVelocity br T) x) (div_compVelocity T hb hbp x)
        have hRampEq : AppC.Lemma02Stress.rampTestGradient 0 (deriv (fun z => (B z : ℝ)) (x 2))
            eAxial (fderiv ℝ (compVelocity br T) x) =
            (deriv (fun z => (B z : ℝ)) (x 2) • EuclideanSpace.proj (2 : Fin 3)).smulRight eAxial := by
          ext v
          simp [AppC.Lemma02Stress.rampTestGradient, smul_smul]
        rw [← hRampEq, hEq, zero_mul, mul_zero, zero_add]
        simp only [eAxial, EuclideanSpace.inner_single_right, conj_trivial, one_mul]
      have hIntVol : IntegrableOn (fun x =>
          deriv (fun z => (B z : ℝ)) (x 2) *
            (stress 1 (compPressure br T x) (fderiv ℝ (compVelocity br T) x) eAxial) 2)
          (rampSlab br (Ico c₁ c₂)) := by
        have hC : Continuous (fun x : Cartesian =>
            deriv (fun z => (B z : ℝ)) (x 2) *
              (stress 1 (compPressure br T x) (fderiv ℝ (compVelocity br T) x) eAxial) 2) := by
          have hdC : Continuous (deriv (fun z => (B z : ℝ))) :=
            (B.contDiff : ContDiff ℝ 1 (B : ℝ → ℝ)).continuous_deriv_one
          have hS : Continuous (fun x => stress 1 (compPressure br T x) (fderiv ℝ (compVelocity br T) x)) :=
            continuous_stress_one hp2.continuous (hv2.continuous_fderiv (by norm_num))
          exact (hdC.comp (EuclideanSpace.proj 2).continuous).mul
            ((EuclideanSpace.proj 2).continuous.comp (hS.clm_apply continuous_const))
        obtain ⟨Mb, hMb⟩ := isCompact_Icc.exists_bound_of_continuousOn hb.continuous.continuousOn
        let R_b := max Mb 0 + max Mb 0 + |c₁| + |c₂| + 1
        have hSubB : rampSlab br (Ico c₁ c₂) ⊆ Metric.closedBall (0 : Cartesian) R_b := by
          intro x hx
          have hbx : br (x 2) ≤ max Mb 0 :=
            (Real.norm_of_nonneg (hbp (x 2)).le |>.symm.trans_le
              (hMb (x 2) (Ico_subset_Icc_self hx.1))).trans (le_max_left _ _)
          have h0 : |x 0| ≤ max Mb 0 :=
            (transverse_coord_abs_le (x 0) (x 1)).1.trans (hx.2.le.trans hbx)
          have h1 : |x 1| ≤ max Mb 0 :=
            (transverse_coord_abs_le (x 0) (x 1)).2.trans (hx.2.le.trans hbx)
          have h2 : |x 2| ≤ |c₁| + |c₂| := by
            rw [abs_le]
            exact ⟨by linarith [hx.1.1, neg_abs_le c₁, abs_nonneg c₂],
              by linarith [hx.1.2, le_abs_self c₂, abs_nonneg c₁]⟩
          have hNorm : ‖x‖ ≤ |x 0| + |x 1| + |x 2| := by
            have hsq : ‖x‖ ^ 2 ≤ (|x 0| + |x 1| + |x 2|) ^ 2 := by
              rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
              nlinarith [abs_nonneg (x 0), abs_nonneg (x 1), abs_nonneg (x 2),
                sq_abs (x 0), sq_abs (x 1), sq_abs (x 2)]
            exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq
          rw [Metric.mem_closedBall, dist_zero_right]
          linarith [hNorm, h0, h1, h2]
        exact (hC.continuousOn.integrableOn_compact (isCompact_closedBall 0 R_b)).mono_set hSubB
      rw [setIntegral_congr_fun (by rw [hRamp]; exact AppC.Lemma02RampCancellation.measurableSet_rampSlab hb.continuous.measurable measurableSet_Ico) hPairEq,
        hRamp, AppC.Lemma02RampCancellation.setIntegral_rampSlab_eq_iterated hb.continuous.measurable measurableSet_Ico hIntVol]
      have hDiscFn (z : ℝ) :
          (∫ y in Metric.ball (0 : Transverse) (br z),
            deriv (fun t => (B t : ℝ)) ((sectionPoint y z) 2) *
              (stress 1 (compPressure br T (sectionPoint y z))
                (fderiv ℝ (compVelocity br T) (sectionPoint y z)) eAxial) 2) =
            deriv (fun t => (B t : ℝ)) z * (Real.pi * T - 2 * Real.pi * br z * iota (deriv br z)) := by
        simp_rw [show ∀ y : Transverse, (sectionPoint y z) 2 = z from fun _ => rfl]
        rw [integral_const_mul]
        congr 1
        dsimp only [br]
        exact axialStressColumn_comp_disc T hb hbp z
      have hEq_1D :
          (∫ z in Ico c₁ c₂, ∫ y in Metric.ball (0 : Transverse) (br z),
            deriv (fun z_1 => (B z_1 : ℝ)) ((sectionPoint y z) 2) *
              (stress 1 (compPressure br T (sectionPoint y z))
                (fderiv ℝ (compVelocity br T) (sectionPoint y z)) eAxial) 2) =
            ∫ z in Ico c₁ c₂,
              deriv (fun t => (B t : ℝ)) z * (Real.pi * T - 2 * Real.pi * br z * iota (deriv br z)) :=
        setIntegral_congr_fun measurableSet_Ico fun z _ => hDiscFn z
      rw [hEq_1D, Measure.restrict_congr_set Ico_ae_eq_Ioc, ← intervalIntegral.integral_of_le hc]
      let F_force (z : ℝ) : ℝ := Real.pi * T - 2 * Real.pi * br z * iota (deriv br z)
      have hF_deriv (z : ℝ) :
          HasDerivAt F_force (-(2 * Real.pi * br z * deriv br z * curvatureReal br z)) z := by
        have hb1 : ContDiff ℝ 1 br := hb.of_le (by norm_num)
        have hb2 : ContDiff ℝ 2 br := hb.of_le (by norm_num)
        have hd1 : HasDerivAt br (deriv br z) z := (hb1.differentiable one_ne_zero z).hasDerivAt
        have hd2 : HasDerivAt (deriv br) (deriv (deriv br) z) z :=
          ((contDiff_succ_iff_deriv (n := 1)).mp hb2).2.2.differentiable one_ne_zero z |>.hasDerivAt
        have hSqPos : 0 < 1 + deriv br z ^ 2 := by positivity
        have hIotaD : HasDerivAt (fun t => iota (deriv br t))
            (-(deriv br z * deriv (deriv br) z * iota (deriv br z) ^ 3)) z := by
          have hBase : HasDerivAt (fun t => 1 + deriv br t ^ 2) (2 * deriv br z * deriv (deriv br) z) z := by
            refine ((hasDerivAt_const z 1).add (hd2.pow 2)).congr_deriv ?_
            norm_num
          have hSqrt := hBase.sqrt hSqPos.ne'
          have hInv := hSqrt.inv (Real.sqrt_pos.2 hSqPos).ne'
          refine hInv.congr_deriv ?_
          unfold iota
          field_simp [Real.sqrt_pos.2 hSqPos |>.ne']
        have hProd := (hd1.const_mul (2 * Real.pi)).mul hIotaD
        refine ((hasDerivAt_const z (Real.pi * T)).sub hProd).congr_deriv ?_
        unfold curvatureReal
        field_simp [(hbp z).ne']
        ring
      have hB_deriv (z : ℝ) : HasDerivAt (fun t => (B t : ℝ)) (deriv (fun t => (B t : ℝ)) z) z :=
        ((B.contDiff : ContDiff ℝ 1 (B : ℝ → ℝ)).differentiable one_ne_zero z).hasDerivAt
      have hContB' : Continuous (deriv (fun t => (B t : ℝ))) :=
        (B.contDiff : ContDiff ℝ 1 (B : ℝ → ℝ)).continuous_deriv_one
      have hContF' : Continuous (fun z => -(2 * Real.pi * br z * deriv br z * curvatureReal br z)) := by
        have hb1 : ContDiff ℝ 1 br := hb.of_le (by norm_num)
        have hb2 : ContDiff ℝ 2 br := hb.of_le (by norm_num)
        have hIota : Continuous (fun z => iota (deriv br z)) :=
          (Real.continuous_sqrt.comp (continuous_const.add (hb1.continuous_deriv_one.pow 2))).inv₀
            (fun z => (Real.sqrt_pos.2 (add_pos_of_pos_of_nonneg zero_lt_one (sq_nonneg _))).ne')
        have hCurv : Continuous (curvatureReal br) := by
          have hdd : Continuous (deriv (deriv br)) :=
            ((contDiff_succ_iff_deriv (n := 1)).mp hb2).2.2.continuous_deriv_one
          exact (hIota.div hb.continuous (fun z => (hbp z).ne')).sub (hdd.mul (hIota.pow 3))
        exact (((continuous_const.mul hb.continuous).mul hb1.continuous_deriv_one).mul hCurv).neg
      have hIBP_1D := intervalIntegral.integral_mul_deriv_eq_deriv_mul
        (fun z _ => hB_deriv z) (fun z _ => hF_deriv z)
        (hContB'.intervalIntegrable c₁ c₂) (hContF'.intervalIntegrable c₁ c₂)
      have hB_c1 : (B c₁ : ℝ) = 0 := image_eq_zero_of_notMem_tsupport (fun h => lt_irrefl c₁ (hSupp h).1)
      have hB_c2 : (B c₂ : ℝ) = 0 := image_eq_zero_of_notMem_tsupport (fun h => lt_irrefl c₂ (hSupp h).2)
      have hIBP_eq :
          (∫ z in c₁..c₂, deriv (fun t => (B t : ℝ)) z * F_force z) =
            ∫ z in c₁..c₂, (B z : ℝ) * (2 * Real.pi * br z * deriv br z * curvatureReal br z) := by
        have h0 : (B c₂ : ℝ) * F_force c₂ - (B c₁ : ℝ) * F_force c₁ = 0 := by
          rw [hB_c1, hB_c2, zero_mul, zero_mul, sub_self]
        rw [h0] at hIBP_1D
        have h1 : (∫ z in c₁..c₂, deriv (fun t => (B t : ℝ)) z * F_force z) =
            -(∫ z in c₁..c₂, (B z : ℝ) * -(2 * Real.pi * br z * deriv br z * curvatureReal br z)) := by
          linarith
        rw [h1, ← intervalIntegral.integral_neg]
        refine intervalIntegral.integral_congr fun z _ => ?_
        ring
      rw [hIBP_eq, intervalIntegral.integral_of_le hc, Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
    have hForce_1D :
        (∫ x in AppC.Lemma03WallPolar.volumeCut br (Ico c₁ c₂),
          ⟪-compMomentumResidual br T x, ψ x⟫_ℝ) =
          -(∫ z in Ioo c₁ c₂, (B z : ℝ) * M_bulk z) := by
      have hRamp : AppC.Lemma03WallPolar.volumeCut br (Ico c₁ c₂) = rampSlab br (Ico c₁ c₂) := rfl
      have hInt : IntegrableOn (fun x => ⟪-compMomentumResidual br T x, ψ x⟫_ℝ) (rampSlab br (Ico c₁ c₂)) := by
        obtain ⟨Mb, hMb⟩ := isCompact_Icc.exists_bound_of_continuousOn hb.continuous.continuousOn
        let R_b := max Mb 0 + max Mb 0 + |c₁| + |c₂| + 1
        have hSubB : rampSlab br (Ico c₁ c₂) ⊆ Metric.closedBall (0 : Cartesian) R_b := by
          intro x hx
          have hbx : br (x 2) ≤ max Mb 0 :=
            (Real.norm_of_nonneg (hbp (x 2)).le |>.symm.trans_le
              (hMb (x 2) (Ico_subset_Icc_self hx.1))).trans (le_max_left _ _)
          have h0 : |x 0| ≤ max Mb 0 :=
            (transverse_coord_abs_le (x 0) (x 1)).1.trans (hx.2.le.trans hbx)
          have h1 : |x 1| ≤ max Mb 0 :=
            (transverse_coord_abs_le (x 0) (x 1)).2.trans (hx.2.le.trans hbx)
          have h2 : |x 2| ≤ |c₁| + |c₂| := by
            rw [abs_le]
            exact ⟨by linarith [hx.1.1, neg_abs_le c₁, abs_nonneg c₂],
              by linarith [hx.1.2, le_abs_self c₂, abs_nonneg c₁]⟩
          have hNorm : ‖x‖ ≤ |x 0| + |x 1| + |x 2| := by
            have hsq : ‖x‖ ^ 2 ≤ (|x 0| + |x 1| + |x 2|) ^ 2 := by
              rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
              nlinarith [abs_nonneg (x 0), abs_nonneg (x 1), abs_nonneg (x 2),
                sq_abs (x 0), sq_abs (x 1), sq_abs (x 2)]
            exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq
          rw [Metric.mem_closedBall, dist_zero_right]
          linarith [hNorm, h0, h1, h2]
        have hC : Continuous (fun x : Cartesian => ⟪-compMomentumResidual br T x, ψ x⟫_ℝ) :=
          hMomCont.neg.inner
            (((B.contDiff : ContDiff ℝ 1 (B : ℝ → ℝ)).continuous.comp
              (EuclideanSpace.proj 2).continuous).smul continuous_const)
        exact (hC.continuousOn.integrableOn_compact (isCompact_closedBall 0 R_b)).mono_set hSubB
      rw [hRamp, AppC.Lemma02RampCancellation.setIntegral_rampSlab_eq_iterated hb.continuous.measurable
        measurableSet_Ico hInt]
      have hSl (z : ℝ) :
          (∫ y in Metric.ball (0 : Transverse) (liftCircle L b z),
            ⟪-compMomentumResidual br T (sectionPoint y z), ψ (sectionPoint y z)⟫_ℝ) =
            -((B z : ℝ) * M_bulk z) := by
        have hPt (y : Transverse) :
            ⟪-compMomentumResidual br T (sectionPoint y z), ψ (sectionPoint y z)⟫_ℝ =
              -(B z : ℝ) * compMomentumResidual br T (sectionPoint y z) 2 := by
          have hSec2 : (sectionPoint y z) 2 = z := rfl
          simp [ψ, hSec2, inner_neg_left, real_inner_smul_right, eAxial, EuclideanSpace.inner_single_right]
        simp_rw [hPt, integral_const_mul]
        dsimp only [M_bulk, br]; ring
      simp_rw [hSl]
      rw [Measure.restrict_congr_set Ioo_ae_eq_Ico.symm, integral_neg]
    have hWall_1D :
        (∫ q in Ioo c₁ c₂ ×ˢ univ,
          ⟪g_comp (wallPoint br q.2 q.1), ψ (wallPoint br q.2 q.1)⟫_ℝ ∂globalWallMeasure br) =
          (∫ z in Ioo c₁ c₂, (B z : ℝ) * M_wall z) +
            ∫ z in Ioo c₁ c₂, (B z : ℝ) * (2 * Real.pi * br z * deriv br z * curvatureReal br z) := by
      have hWallProd :
          (globalWallMeasure br).restrict (Ioo c₁ c₂ ×ˢ univ) =
            ((volume.restrict (Ioo c₁ c₂)).withDensity
              (fun z => ENNReal.ofReal (lateralAreaDensity br z))).prod angleHaar := by
        unfold globalWallMeasure
        rw [← Measure.prod_restrict,
          restrict_withDensity measurableSet_Ioo, Measure.restrict_univ]
      have hb1 : ContDiff ℝ 1 br := hb.of_le (by norm_num)
      have hDensC : Continuous (lateralAreaDensity br) := by
        unfold lateralAreaDensity
        exact (continuous_const.mul hb.continuous).mul
          (Real.continuous_sqrt.comp (continuous_const.add (hb1.continuous_deriv_one.pow 2)))
      have hFiniteW : IsFiniteMeasure
          ((volume.restrict (Ioo c₁ c₂)).withDensity (fun z => ENNReal.ofReal (lateralAreaDensity br z))) := by
        constructor
        obtain ⟨Md, hMd⟩ := isCompact_Icc.exists_bound_of_continuousOn hDensC.continuousOn
        rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_restrict MeasurableSet.univ, univ_inter]
        have hle : (∫⁻ z in Ioo c₁ c₂, ENNReal.ofReal (lateralAreaDensity br z)) ≤
            ENNReal.ofReal (max Md 0) * volume (Ioo c₁ c₂) := by
          calc
            _ ≤ ∫⁻ _ in Ioo c₁ c₂, ENNReal.ofReal (max Md 0) := by
                  refine lintegral_mono_ae ?_
                  filter_upwards [ae_restrict_mem measurableSet_Ioo] with z hz
                  exact ENNReal.ofReal_le_ofReal
                    (((Real.norm_of_nonneg (by
                      unfold lateralAreaDensity
                      exact mul_nonneg (mul_nonneg (by positivity) (hbp z).le) (Real.sqrt_nonneg _))).symm.trans_le
                      (hMd z (Ioo_subset_Icc_self hz))).trans (le_max_left _ _))
            _ = _ := setLIntegral_const _ _
        have hFinIoo : volume (Ioo c₁ c₂) < (⊤ : ℝ≥0∞) := by
          rw [Real.volume_Ioo]
          exact ENNReal.ofReal_lt_top
        exact hle.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hFinIoo)
      have hContW : Continuous (fun q : ℝ × Real.Angle =>
          ⟪g_comp (wallPoint br q.2 q.1), ψ (wallPoint br q.2 q.1)⟫_ℝ) := by
        have hC := (continuousOn_univ.mp hgCont)
        have hψC : Continuous (fun q : ℝ × Real.Angle => ψ (wallPoint br q.2 q.1)) := by
          have hAx (q : ℝ × Real.Angle) : wallPoint br q.2 q.1 2 = q.1 := by rw [wallPoint_eq]; rfl
          simp_rw [ψ, hAx]
          exact ((B.contDiff : ContDiff ℝ 1 (B : ℝ → ℝ)).continuous.comp continuous_fst).smul continuous_const
        exact hC.inner hψC
      have hIntW : Integrable (fun q : ℝ × Real.Angle =>
          ⟪g_comp (wallPoint br q.2 q.1), ψ (wallPoint br q.2 q.1)⟫_ℝ)
          (((volume.restrict (Ioo c₁ c₂)).withDensity
            (fun z => ENNReal.ofReal (lateralAreaDensity br z))).prod angleHaar) := by
        obtain ⟨Mw, hMw⟩ := (isCompact_Icc.prod (CompactSpace.isCompact_univ : IsCompact (univ : Set Real.Angle))).exists_bound_of_continuousOn
          hContW.continuousOn
        refine Integrable.of_bound hContW.aestronglyMeasurable (max Mw 0) ?_
        have hAxMem : ∀ᵐ q ∂(((volume.restrict (Ioo c₁ c₂)).withDensity
            (fun z => ENNReal.ofReal (lateralAreaDensity br z))).prod angleHaar),
            q ∈ Ioo c₁ c₂ ×ˢ (univ : Set Real.Angle) := by
          have h1 : ((volume.restrict (Ioo c₁ c₂)).withDensity
              (fun z => ENNReal.ofReal (lateralAreaDensity br z))) {z | z ∉ Ioo c₁ c₂} = 0 := by
            rw [← ae_iff]
            exact withDensity_absolutelyContinuous _ _ (ae_restrict_mem measurableSet_Ioo)
          exact (Measure.quasiMeasurePreserving_fst (ν := angleHaar)).ae (ae_iff.mpr h1)
            |>.mono fun q hq => ⟨hq, trivial⟩
        filter_upwards [hAxMem] with q hq
        exact (hMw q ⟨Ioo_subset_Icc_self hq.1, trivial⟩).trans (le_max_left _ _)
      rw [hWallProd, integral_prod _ hIntW,
        integral_withDensity_eq_integral_toReal_smul₀
          hDensC.measurable.ennreal_ofReal.aemeasurable
          (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
      have hIntegrandEq (z : ℝ) :
          (ENNReal.ofReal (lateralAreaDensity br z)).toReal •
              (∫ θ : Real.Angle, ⟪g_comp (wallPoint br θ z), ψ (wallPoint br θ z)⟫_ℝ ∂angleHaar) =
            (B z : ℝ) * M_wall z + (B z : ℝ) * (2 * Real.pi * br z * deriv br z * curvatureReal br z) := by
        have hDensNN : 0 ≤ lateralAreaDensity br z := by
          unfold lateralAreaDensity
          exact mul_nonneg (mul_nonneg (by positivity) (hbp z).le) (Real.sqrt_nonneg _)
        rw [ENNReal.toReal_ofReal hDensNN, smul_eq_mul]
        have hConstθ : (fun θ : Real.Angle =>
            ⟪g_comp (wallPoint br θ z), ψ (wallPoint br θ z)⟫_ℝ) =
            fun _ : Real.Angle => (B z : ℝ) *
              (compTractionResidual br T (wallPoint br 0 z) 2 +
                deriv br z * iota (deriv br z) * curvatureReal br z) := by
          funext θ
          have hAx : wallPoint br θ z 2 = z := by rw [wallPoint_eq]; rfl
          have hWN2 : wallNormal br (wallPoint br θ z) 2 = -(deriv br z * iota (deriv br z)) := by
            simp [wallNormal, hAx, PiLp.smul_apply, smul_eq_mul]; ring
          have hComp2 : compTractionResidual br T (wallPoint br θ z) 2 =
              compTractionResidual br T (wallPoint br 0 z) 2 :=
            compTractionResidual_wall_axial_eq br T hb hbp θ z
          simp only [ψ, g_comp, hAx, real_inner_smul_right, eAxial, EuclideanSpace.inner_single_right,
            PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, hWN2, hComp2, conj_trivial]
          ring
        rw [hConstθ, integral_const, measureReal_def, measure_univ, ENNReal.toReal_one, one_smul]
        have hIotaDen : lateralAreaDensity br z * (deriv br z * iota (deriv br z)) =
            2 * Real.pi * br z * deriv br z := by
          unfold lateralAreaDensity iota
          have hSq : 0 < Real.sqrt (1 + deriv br z ^ 2) := Real.sqrt_pos.2 (by positivity)
          field_simp [hSq.ne']
        dsimp only [M_wall]
        linear_combination (B z : ℝ) * curvatureReal br z * hIotaDen
      simp_rw [hIntegrandEq]
      have hC1 : Continuous (fun z => (B z : ℝ) * M_wall z) :=
        (B.contDiff : ContDiff ℝ 1 (B : ℝ → ℝ)).continuous.mul hM_wall_cont
      have hC2 : Continuous (fun z => (B z : ℝ) * (2 * Real.pi * br z * deriv br z * curvatureReal br z)) := by
        have hb2 : ContDiff ℝ 2 br := hb.of_le (by norm_num)
        have hIota : Continuous (fun z => iota (deriv br z)) := by
          unfold iota
          have hBase : Continuous (fun z : ℝ => (1 : ℝ) + deriv br z ^ 2) :=
            continuous_const.add (hb1.continuous_deriv_one.pow 2)
          exact (Real.continuous_sqrt.comp hBase).inv₀
            (fun z => (Real.sqrt_pos.2 (show 0 < (1 : ℝ) + deriv br z ^ 2 by positivity)).ne')
        have hCurv : Continuous (curvatureReal br) := by
          have hdd : Continuous (deriv (deriv br)) :=
            ((contDiff_succ_iff_deriv (n := 1)).mp hb2).2.2.continuous_deriv_one
          exact (hIota.div hb.continuous (fun z => (hbp z).ne')).sub (hdd.mul (hIota.pow 3))
        exact (B.contDiff : ContDiff ℝ 1 (B : ℝ → ℝ)).continuous.mul
          ((((continuous_const.mul hb.continuous).mul hb1.continuous_deriv_one).mul hCurv))
      exact integral_add (hC1.continuousOn.integrableOn_compact isCompact_Icc |>.mono_set Ioo_subset_Icc_self)
        (hC2.continuousOn.integrableOn_compact isCompact_Icc |>.mono_set Ioo_subset_Icc_self)
    rw [hLHS_1D, hForce_1D, hWall_1D] at hIBP
    have hI1 : IntegrableOn (fun z => (B z : ℝ) * M_bulk z) (Ioo c₁ c₂) :=
      (((B.contDiff : ContDiff ℝ 1 (B : ℝ → ℝ)).continuous.mul hM_bulk_cont).continuousOn.integrableOn_compact isCompact_Icc).mono_set
        Ioo_subset_Icc_self
    have hI2 : IntegrableOn (fun z => (B z : ℝ) * M_wall z) (Ioo c₁ c₂) :=
      (((B.contDiff : ContDiff ℝ 1 (B : ℝ → ℝ)).continuous.mul hM_wall_cont).continuousOn.integrableOn_compact isCompact_Icc).mono_set
        Ioo_subset_Icc_self
    have hSubI : (∫ z in Ioo c₁ c₂, (B z : ℝ) * R z) =
        (∫ z in Ioo c₁ c₂, (B z : ℝ) * M_bulk z) - ∫ z in Ioo c₁ c₂, (B z : ℝ) * M_wall z := by
      have hFun : (fun z => (B z : ℝ) * R z) = fun z => (B z : ℝ) * M_bulk z - (B z : ℝ) * M_wall z := by
        funext z; dsimp [R]; ring
      rw [hFun, integral_sub hI1 hI2]
    linarith
  by_contra hNe
  let s : ℝ := if 0 < R z₀ then 1 else -1
  have hs_pos : 0 < s * R z₀ := by
    rcases lt_or_gt_of_ne hNe with hNeg | hPos
    · have hs_eq : s = -1 := by
        dsimp only [s]
        split_ifs with hlt
        · exact absurd hlt (not_lt.mpr (sub_nonpos.mpr hNeg.le))
        · rfl
      rw [hs_eq]; linarith
    · have hs_eq : s = 1 := by
        dsimp only [s]
        split_ifs with hlt
        · rfl
        · exact absurd (sub_pos.mpr hPos) hlt
      rw [hs_eq, one_mul]
      exact sub_pos.mpr hPos
  obtain ⟨δ, hδ, hBall⟩ := Metric.continuousAt_iff.mp hR_cont.continuousAt (s * R z₀ / 2)
    (by linarith)
  have hGood : ∀ z ∈ Metric.ball z₀ δ, s * R z₀ / 2 ≤ s * R z := by
    intro z hz
    have hDist := hBall hz
    rw [Real.dist_eq] at hDist
    rcases lt_or_gt_of_ne hNe with hNeg | hPos
    · have hs_eq : s = -1 := by
        dsimp only [s]
        split_ifs with hlt
        · exact absurd hlt (not_lt.mpr (sub_nonpos.mpr hNeg.le))
        · rfl
      rw [hs_eq] at hDist ⊢
      linarith [(abs_lt.mp hDist).1, (abs_lt.mp hDist).2]
    · have hs_eq : s = 1 := by
        dsimp only [s]
        split_ifs with hlt
        · rfl
        · exact absurd (sub_pos.mpr hPos) hlt
      rw [hs_eq] at hDist ⊢
      linarith [(abs_lt.mp hDist).1, (abs_lt.mp hDist).2]
  let B : ContDiffBump z₀ :=
    { rIn := δ / 4
      rOut := δ / 2
      rIn_pos := by linarith
      rIn_lt_rOut := by linarith }
  have hSupp : tsupport (B : ℝ → ℝ) ⊆ Ioo (z₀ - δ) (z₀ + δ) := by
    rw [B.tsupport_eq]
    intro z hz
    rw [Metric.mem_closedBall, Real.dist_eq, abs_le] at hz
    dsimp only [B] at hz
    exact ⟨by linarith, by linarith⟩
  have hZ : (∫ z in Ioo (z₀ - δ) (z₀ + δ), (B z : ℝ) * R z) = 0 :=
    hBumpZero (by linarith) B hSupp
  have hPosInt : 0 < ∫ z in Ioo (z₀ - δ) (z₀ + δ), (B z : ℝ) * (s * R z) := by
    have hNN : ∀ z ∈ Ioo (z₀ - δ) (z₀ + δ), 0 ≤ (B z : ℝ) * (s * R z) := by
      intro z hz
      refine mul_nonneg B.nonneg ?_
      have hzBall : z ∈ Metric.ball z₀ δ := by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        exact ⟨by linarith [hz.1], by linarith [hz.2]⟩
      linarith [hGood z hzBall]
    have hSubIn : Icc (z₀ - δ / 4) (z₀ + δ / 4) ⊆ Ioo (z₀ - δ) (z₀ + δ) := fun z hz =>
      ⟨by linarith [hz.1], by linarith [hz.2]⟩
    have hIntOn : IntegrableOn (fun z => (B z : ℝ) * (s * R z)) (Ioo (z₀ - δ) (z₀ + δ)) :=
      (((B.contDiff : ContDiff ℝ 1 (B : ℝ → ℝ)).continuous.mul (continuous_const.mul hR_cont)).continuousOn.integrableOn_compact
        isCompact_Icc).mono_set Ioo_subset_Icc_self
    have hLower :
        (∫ z in Icc (z₀ - δ / 4) (z₀ + δ / 4), (s * R z₀ / 2)) ≤
          ∫ z in Ioo (z₀ - δ) (z₀ + δ), (B z : ℝ) * (s * R z) := by
      calc
        (∫ z in Icc (z₀ - δ / 4) (z₀ + δ / 4), (s * R z₀ / 2))
            ≤ ∫ z in Icc (z₀ - δ / 4) (z₀ + δ / 4), (B z : ℝ) * (s * R z) := by
              refine setIntegral_mono_on continuousOn_const.integrableOn_Icc
                (hIntOn.mono_set hSubIn) measurableSet_Icc fun z hz => ?_
              have hMemIn : z ∈ Metric.closedBall z₀ B.rIn := by
                rw [Metric.mem_closedBall, Real.dist_eq, abs_le]
                dsimp only [B]
                exact ⟨by linarith [hz.1], by linarith [hz.2]⟩
              have hB1 : (B z : ℝ) = 1 := B.one_of_mem_closedBall hMemIn
              have hzBall : z ∈ Metric.ball z₀ δ := by
                rw [Metric.mem_ball, Real.dist_eq, abs_lt]
                exact ⟨by linarith [hz.1], by linarith [hz.2]⟩
              rw [hB1, one_mul]
              exact hGood z hzBall
        _ ≤ ∫ z in Ioo (z₀ - δ) (z₀ + δ), (B z : ℝ) * (s * R z) :=
            setIntegral_mono_set hIntOn (Eventually.of_forall fun z => by
              by_cases hzm : z ∈ Ioo (z₀ - δ) (z₀ + δ)
              · exact hNN z hzm
              · have h0 : (B z : ℝ) = 0 :=
                  image_eq_zero_of_notMem_tsupport (fun hT => hzm (hSupp hT))
                simp [h0]) hSubIn.eventuallyLE
    have hConst : 0 < ∫ z in Icc (z₀ - δ / 4) (z₀ + δ / 4), (s * R z₀ / 2) := by
      rw [setIntegral_const, measureReal_def, Real.volume_Icc,
        ENNReal.toReal_ofReal (by linarith), smul_eq_mul]
      have hLen : 0 < z₀ + δ / 4 - (z₀ - δ / 4) := by linarith
      nlinarith
    exact lt_of_lt_of_le hConst hLower
  have hZero2 : (∫ z in Ioo (z₀ - δ) (z₀ + δ), (B z : ℝ) * (s * R z)) = 0 := by
    have hFun : (fun z => (B z : ℝ) * (s * R z)) = fun z => s * ((B z : ℝ) * R z) := by
      funext z; ring
    rw [hFun, integral_const_mul, hZ, mul_zero]
  linarith

/-! ### Global screened energy identity and integrability bounds -/

private theorem liftCircle_periodic {L' : ℝ} (b : AddCircle L' → ℝ) :
    Function.Periodic (liftCircle L' b) L' := by
  intro z
  change b ((z + L' : ℝ) : AddCircle L') = b (z : AddCircle L')
  simp

private theorem periodic_cartesian_shift {M : ℝ} [Fact (0 < M)] {E : Type*} {f : Cartesian → E}
    (hf : ∀ x : Cartesian, f (x + M • eAxial) = f x) (n : ℤ) (y : Cartesian) :
    f (y + (n : ℝ) • (M • eAxial)) = f y := by
  have hNat : ∀ (k : ℕ) (w : Cartesian), f (w + (k : ℝ) • (M • eAxial)) = f w := by
    intro k w
    induction k generalizing w with
    | zero => simp
    | succ k ih =>
      rw [Nat.cast_succ, add_smul, one_smul, ← add_assoc]
      calc
        f ((w + (k : ℝ) • (M • eAxial)) + M • eAxial) =
            f (w + (k : ℝ) • (M • eAxial)) := hf _
        _ = f w := ih w
  cases n with
  | ofNat k => simpa using hNat k y
  | negSucc k =>
    have hk : ((Int.negSucc k : ℤ) : ℝ) = -((k + 1 : ℕ) : ℝ) := by simp
    rw [hk, neg_smul]
    symm
    calc
      f y = f ((y - ((k + 1 : ℕ) : ℝ) • (M • eAxial)) +
          ((k + 1 : ℕ) : ℝ) • (M • eAxial)) := by rw [sub_add_cancel]
      _ = f (y - ((k + 1 : ℕ) : ℝ) • (M • eAxial)) := hNat (k + 1) _
      _ = f (y + -(((k + 1 : ℕ) : ℝ) • (M • eAxial))) := by rw [sub_eq_add_neg]

private theorem exists_fundamental_shift {M : ℝ} [Fact (0 < M)] (b : AddCircle M → ℝ) (x : Cartesian) :
    ∃ n : ℤ, (x + (n : ℝ) • (M • eAxial)) 2 ∈ Ico (0 : ℝ) M ∧
      (x ∈ liftedClosedTube b → x + (n : ℝ) • (M • eAxial) ∈ liftedClosedTube b) := by
  let y₀ := AddCircle.equivIco M 0 (x 2 : AddCircle M)
  have hCoe : ((y₀ : ℝ) : AddCircle M) = (x 2 : AddCircle M) := AddCircle.coe_equivIco
  have hSub : (y₀ : ℝ) - x 2 ∈ AddSubgroup.zmultiples M := by
    rw [sub_eq_neg_add]
    exact QuotientAddGroup.eq.mp hCoe.symm
  rcases AddSubgroup.mem_zmultiples_iff.mp hSub with ⟨n, hn⟩
  have hyIco : (y₀ : ℝ) ∈ Ico (0 : ℝ) M := ⟨y₀.2.1, by linarith [y₀.2.2]⟩
  refine ⟨n, ?_, ?_⟩
  · have h2 : (x + (n : ℝ) • (M • eAxial)) 2 = (y₀ : ℝ) := by
      have hn' : (n : ℝ) * M = (y₀ : ℝ) - x 2 := by simpa [zsmul_eq_mul] using hn
      simp [eAxial, PiLp.add_apply, PiLp.smul_apply]
      linarith
    rw [h2]
    exact hyIco
  · intro hx
    have hProj : periodicProjection M (x + (n : ℝ) • (M • eAxial)) = periodicProjection M x := by
      apply Prod.ext
      · ext i; fin_cases i <;> simp [periodicProjection, eAxial, PiLp.add_apply, PiLp.smul_apply]
      · simp only [periodicProjection, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        rw [show (eAxial : Cartesian) 2 = 1 from rfl, mul_one]
        have hn' : (n : ℝ) * M = (y₀ : ℝ) - x 2 := by simpa [zsmul_eq_mul] using hn
        have hsum : x 2 + (n : ℝ) * M = (y₀ : ℝ) := by linarith
        rw [hsum]
        exact hCoe
    change periodicProjection M (x + (n : ℝ) • (M • eAxial)) ∈ closure (tube b)
    rw [hProj]
    exact hx

private theorem integrable_screeningWeight_linear {b : ℝ → ℝ} {m H μ z₀ : ℝ}
    (hb : Continuous b) (hpos : ∀ z, 0 < b z) (_hm : 0 < m) (hH : 0 < H)
    (hBound : ∀ z, m ≤ b z ∧ b z ≤ H) (hμ : 0 < μ) :
    Integrable (fun z : ℝ => screeningWeight b μ z₀ z * (1 + |z|)) := by
  have hw := AppB.ScreenedWeight.integrable_screeningWeight_inv_radius (z₀ := z₀) hb hpos hH
    (fun z => (hBound z).2) (div_pos hμ (by norm_num : (0 : ℝ) < 2))
  let C := (1 + |z₀| + 2 * H / μ) * H
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hDom : Integrable (fun z => C * (screeningWeight b (μ / 2) z₀ z * (b z)⁻¹)) :=
    hw.1.const_mul C
  have hCont : Continuous (fun z : ℝ => screeningWeight b μ z₀ z * (1 + |z|)) := by
    have hNat : Continuous (naturalCoordinate b z₀) := continuous_iff_continuousAt.mpr fun z =>
      (hasDerivAt_naturalCoordinate hb hpos z₀ z).continuousAt
    exact (Real.continuous_exp.comp (hNat.abs.const_mul (-μ))).mul (continuous_const.add continuous_abs)
  refine hDom.mono' hCont.aestronglyMeasurable (Eventually.of_forall fun z => ?_)
  have hw0 : 0 ≤ screeningWeight b μ z₀ z := (Real.exp_pos _).le
  rw [Real.norm_of_nonneg (mul_nonneg hw0 (by positivity))]
  let d := naturalDistance b z₀ z
  have hd_lower : |z - z₀| / H ≤ d := by
    have hInv : Continuous (fun t => (b t)⁻¹) := hb.inv₀ fun t => (hpos t).ne'
    rcases le_total z₀ z with hle | hle
    · have hMono := intervalIntegral.integral_mono_on (μ := volume) hle intervalIntegrable_const
        (hInv.intervalIntegrable z₀ z) (fun t _ => inv_anti₀ (hpos t) (hBound t).2)
      rw [intervalIntegral.integral_const, smul_eq_mul] at hMono
      have hd_eq : d = ∫ t in z₀..z, (b t)⁻¹ := by
        dsimp only [d]; unfold naturalDistance
        exact abs_of_nonneg (intervalIntegral.integral_nonneg hle fun t _ => inv_nonneg.mpr (hpos t).le)
      rw [hd_eq, abs_of_nonneg (sub_nonneg.mpr hle)]
      linarith [div_eq_mul_inv (z - z₀) H, mul_comm (z - z₀) H⁻¹]
    · have hMono := intervalIntegral.integral_mono_on (μ := volume) hle intervalIntegrable_const
        (hInv.intervalIntegrable z z₀) (fun t _ => inv_anti₀ (hpos t) (hBound t).2)
      rw [intervalIntegral.integral_const, smul_eq_mul] at hMono
      have hd_eq : d = ∫ t in z..z₀, (b t)⁻¹ := by
        dsimp only [d]; unfold naturalDistance
        rw [intervalIntegral.integral_symm z z₀, abs_neg]
        exact abs_of_nonneg (intervalIntegral.integral_nonneg hle fun t _ => inv_nonneg.mpr (hpos t).le)
      rw [hd_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)]
      linarith [div_eq_mul_inv (z₀ - z) H, mul_comm (z₀ - z) H⁻¹]
  have hz_le : |z| ≤ |z₀| + H * d := by
    have htri : |z| ≤ |z - z₀| + |z₀| := by
      have := abs_add_le (z - z₀) z₀
      simpa using this
    have hHd : |z - z₀| ≤ H * d := (div_le_iff₀ hH).mp hd_lower |>.trans_eq (mul_comm _ _)
    linarith
  have hd_exp : (μ / 2 * d) * Real.exp (-(μ / 2) * d) ≤ 1 := by
    have h1 := Real.add_one_le_exp (μ / 2 * d)
    have h2 : μ / 2 * d ≤ Real.exp (μ / 2 * d) := by linarith
    have hPos := Real.exp_pos (-(μ / 2) * d)
    calc
      (μ / 2 * d) * Real.exp (-(μ / 2) * d) ≤ Real.exp (μ / 2 * d) * Real.exp (-(μ / 2) * d) :=
        mul_le_mul_of_nonneg_right h2 hPos.le
      _ = Real.exp 0 := by rw [← Real.exp_add]; congr 1; ring
      _ = 1 := Real.exp_zero
  have hd_exp' : d * Real.exp (-(μ / 2) * d) ≤ 2 / μ := by
    have h2 : (μ / 2) * (d * Real.exp (-(μ / 2) * d)) ≤ 1 := by linarith
    calc
      d * Real.exp (-(μ / 2) * d) ≤ 1 / (μ / 2) := (le_div_iff₀ (half_pos hμ)).mpr (by linarith)
      _ = 2 / μ := by ring
  have hSplit : screeningWeight b μ z₀ z =
      screeningWeight b (μ / 2) z₀ z * Real.exp (-(μ / 2) * d) := by
    unfold screeningWeight
    rw [← Real.exp_add]
    congr 1; change -μ * d = -(μ / 2) * d + -(μ / 2) * d; ring
  have hOneB : (1 : ℝ) ≤ H * (b z)⁻¹ := by
    rw [← div_eq_mul_inv, le_div_iff₀ (hpos z), one_mul]
    exact (hBound z).2
  calc
    screeningWeight b μ z₀ z * (1 + |z|)
        ≤ screeningWeight b μ z₀ z * (1 + |z₀| + H * d) :=
          mul_le_mul_of_nonneg_left (by linarith) hw0
    _ = screeningWeight b (μ / 2) z₀ z *
          ((1 + |z₀|) * Real.exp (-(μ / 2) * d) + H * (d * Real.exp (-(μ / 2) * d))) := by
          rw [hSplit]; ring
    _ ≤ screeningWeight b (μ / 2) z₀ z * ((1 + |z₀|) * 1 + H * (2 / μ)) := by
          refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (Real.exp_pos _).le
          · refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            rw [← Real.exp_zero, Real.exp_le_exp]
            exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (half_pos hμ).le) (abs_nonneg _)
          · exact mul_le_mul_of_nonneg_left hd_exp' hH.le
    _ = (1 + |z₀| + 2 * H / μ) * screeningWeight b (μ / 2) z₀ z := by ring
    _ ≤ (1 + |z₀| + 2 * H / μ) * (screeningWeight b (μ / 2) z₀ z * (H * (b z)⁻¹)) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact le_mul_of_one_le_right (Real.exp_pos _).le hOneB
    _ = C * (screeningWeight b (μ / 2) z₀ z * (b z)⁻¹) := by dsimp [C]; ring

private theorem integrableOn_liftedTube_of_screeningWeight {L' : ℝ} {b : AddCircle L' → ℝ}
    {m H μ z₀ C_F : ℝ} (hb : Continuous (liftCircle L' b)) (hp : ∀ z, 0 < b z)
    (hm : 0 < m) (hH : 0 < H) (hBound : ∀ z, m ≤ liftCircle L' b z ∧ liftCircle L' b z ≤ H)
    (hμ : 0 < μ) (hC : 0 ≤ C_F) {F : Cartesian → ℝ}
    (hMeas : AEStronglyMeasurable F (volume.restrict (liftedTube b)))
    (hLE : ∀ x ∈ liftedTube b, ‖F x‖ ≤ C_F * (screeningWeight (liftCircle L' b) μ z₀ (x 2) * (1 + |x 2|))) :
    IntegrableOn F (liftedTube b) := by
  let br := liftCircle L' b
  have hbp : ∀ z, 0 < br z := fun z => hp (z : AddCircle L')
  have hInt1D := integrable_screeningWeight_linear (z₀ := z₀) hb hbp hm hH hBound hμ
  classical
  let w (z : ℝ) := screeningWeight br μ z₀ z * (1 + |z|)
  have hProdInt : Integrable (fun p : ℝ × Transverse =>
      if p.2 ∈ Metric.ball (0 : Transverse) H then C_F * w p.1 else 0) volume := by
    rw [Measure.volume_eq_prod]
    let f₁ (z : ℝ) : ℝ := C_F * w z
    let f₂ (y : Transverse) : ℝ := if y ∈ Metric.ball (0 : Transverse) H then 1 else 0
    have hf₁ : Integrable f₁ volume := hInt1D.const_mul C_F
    have hBall1 : IntegrableOn (fun _ : Transverse => (1 : ℝ)) (Metric.ball (0 : Transverse) H) volume :=
      integrableOn_const measure_ball_lt_top.ne (by simp)
    have hf₂ : Integrable f₂ volume :=
      (hBall1.integrable_indicator measurableSet_ball).congr
        (Eventually.of_forall fun y => by
          dsimp only [f₂]
          by_cases hy : y ∈ Metric.ball (0 : Transverse) H <;> simp [Set.indicator, hy])
    exact (hf₁.mul_prod hf₂).congr (Eventually.of_forall fun p => by
      dsimp [f₁, f₂]
      split_ifs <;> ring)
  have hMP := measurePreserving_axialTransverse
  have hEq : (fun x : Cartesian => F x) = F := rfl
  refine ⟨hMeas, ?_⟩
  dsimp only [HasFiniteIntegral]
  rw [← lintegral_indicator (isOpen_liftedTube (continuous_coinduced_dom.mpr hb)).measurableSet]
  have hPush := hMP.lintegral_comp_emb (MeasurableEquiv.measurableEmbedding _)
    (fun p : ℝ × Transverse =>
      if axialTransverse.symm p ∈ liftedTube b then (‖F (axialTransverse.symm p)‖ₑ) else 0)
  have hInd : ∀ x : Cartesian,
      (liftedTube b).indicator (fun x => ‖F x‖ₑ) x =
        (fun p : ℝ × Transverse =>
          if axialTransverse.symm p ∈ liftedTube b then ‖F (axialTransverse.symm p)‖ₑ else 0)
          (axialTransverse x) := fun x => by
    by_cases h : x ∈ liftedTube b <;> simp [Set.indicator, axialTransverse.symm_apply_apply, h]
  have hLiftInt : (∫⁻ x : Cartesian, (liftedTube b).indicator (fun x => ‖F x‖ₑ) x) ≤
      ∫⁻ p : ℝ × Transverse,
        ‖if p.2 ∈ Metric.ball (0 : Transverse) H then C_F * w p.1 else 0‖ₑ := by
    calc
      (∫⁻ x, (liftedTube b).indicator (fun x => ‖F x‖ₑ) x)
          = ∫⁻ p : ℝ × Transverse,
              if axialTransverse.symm p ∈ liftedTube b then ‖F (axialTransverse.symm p)‖ₑ else 0 := by
            simp_rw [hInd]
            rw [hPush]
      _ ≤ ∫⁻ p : ℝ × Transverse, ‖if p.2 ∈ Metric.ball (0 : Transverse) H then C_F * w p.1 else 0‖ₑ := by
            refine lintegral_mono fun p => ?_
            rw [axialTransverse_symm_apply]
            by_cases hp_in : sectionPoint p.2 p.1 ∈ liftedTube b
            · have hNormBall : p.2 ∈ Metric.ball (0 : Transverse) H := by
                rw [mem_liftedTube_iff hp] at hp_in
                have hTrans : (periodicProjection L' (sectionPoint p.2 p.1)).1 = p.2 := by
                  ext i; fin_cases i <;> rfl
                rw [hTrans] at hp_in
                have hp_lt : ‖p.2‖ < br p.1 := hp_in
                simpa [Metric.mem_ball, dist_zero_right] using hp_lt.trans_le (hBound p.1).2
              split_ifs
              · have hw_nn : 0 ≤ C_F * w p.1 := by
                  dsimp only [w]
                  exact mul_nonneg hC (mul_nonneg (Real.exp_pos _).le (by positivity))
                rw [← ofReal_norm (F _), ← ofReal_norm (C_F * w p.1),
                  Real.norm_of_nonneg hw_nn]
                exact ENNReal.ofReal_le_ofReal (by
                  simpa only [show (sectionPoint p.2 p.1) 2 = p.1 from rfl] using hLE _ hp_in)
            · split_ifs <;> simp
  exact hLiftInt.trans_lt hProdInt.hasFiniteIntegral

private theorem contDiff_naturalCoordinate {b : ℝ → ℝ} (hb : ContDiff ℝ 1 b) (hp : ∀ z, 0 < b z)
    (z₀ : ℝ) : ContDiff ℝ 1 (naturalCoordinate b z₀) := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun z => (hasDerivAt_naturalCoordinate hb.continuous hp z₀ z).differentiableAt, ?_⟩
  have hDerivEq : deriv (naturalCoordinate b z₀) = fun z => (b z)⁻¹ := funext fun z =>
    (hasDerivAt_naturalCoordinate hb.continuous hp z₀ z).deriv
  rw [hDerivEq]
  exact hb.continuous.inv₀ fun z => (hp z).ne'

set_option maxHeartbeats 1000000 in
theorem diff_screenedEnergy_identity {L : ℝ} [Fact (0 < L)] {h : AddCircle L → ℝ}
    (hh : ContDiff ℝ 4 (liftCircle L h)) (hp : ∀ z, 0 < h z) {u : Velocity L} {p : Pressure L}
    (hs : ClassicalStokes 1 1 h u p) (Z ρ μ z₀ : ℝ) (hρ : 0 < ρ) (hμ : 0 < μ) :
    let hL : 0 < L := Fact.out
    let L' : ℝ := ρ⁻¹ * L
    letI : Fact (0 < L') := ⟨mul_pos (inv_pos.mpr hρ) hL⟩
    let b := frameRadius h Z ρ hL hρ
    let br := liftCircle L' b
    let u_b := frameVelocity u Z ρ hL hρ
    let p_b := framePressure p Z ρ hL hρ
    let T_b := S02.Prop01.tension 1 1 (fun _ => h) (fun _ => u) (fun _ => p) 0 / ρ
    let W := fun x => liftField L' u_b x - compVelocity br T_b x
    let Q := fun x => liftField L' p_b x - compPressure br T_b x
    IntegrableOn (fun x => screeningWeight br μ z₀ (x 2) * strainDensity (fderiv ℝ W x)) (liftedTube b) ∧
    IntegrableOn (fun x => screeningWeight br μ z₀ (x 2) * ⟪compMomentumResidual br T_b x, W x⟫_ℝ) (liftedTube b) ∧
    Integrable (fun q : ℝ × Real.Angle => screeningWeight br μ z₀ q.1 *
      ⟪compTractionResidual br T_b (wallPoint br q.2 q.1), W (wallPoint br q.2 q.1)⟫_ℝ) (globalWallMeasure br) ∧
    IntegrableOn (fun x => deriv (screeningWeight br μ z₀) (x 2) *
      ⟪axialStressColumn Q (fun y => fderiv ℝ W y) x, W x⟫_ℝ) (liftedTube b) ∧
    (2 * (∫ x in liftedTube b, screeningWeight br μ z₀ (x 2) * strainDensity (fderiv ℝ W x)) =
      (∫ x in liftedTube b, screeningWeight br μ z₀ (x 2) * ⟪compMomentumResidual br T_b x, W x⟫_ℝ) -
      (∫ q : ℝ × Real.Angle, screeningWeight br μ z₀ q.1 *
        ⟪compTractionResidual br T_b (wallPoint br q.2 q.1),
          W (wallPoint br q.2 q.1)⟫_ℝ ∂globalWallMeasure br) -
      (∫ x in liftedTube b, deriv (screeningWeight br μ z₀) (x 2) *
        ⟪axialStressColumn Q (fun y => fderiv ℝ W y) x, W x⟫_ℝ)) := by
  intro hL L' b br u_b p_b T_b W Q
  have : Fact (0 < L') := ⟨mul_pos (inv_pos.mpr hρ) hL⟩
  have hFrame := frame_classicalStokes (hh.of_le (by norm_num)) hp hs Z ρ hρ
  have hbr4 : ContDiff ℝ 4 br := by
    change ContDiff ℝ 4 (liftCircle L' b)
    rw [show liftCircle L' b = fun t => radiusFrame (liftCircle L h) Z ρ t from
      funext (liftCircle_frameRadius h Z ρ hL hρ)]
    exact (hh.comp (contDiff_const.add (contDiff_const.mul contDiff_id))).div_const ρ
  have hbp : ∀ z, 0 < b z := fun z => mul_pos (inv_pos.mpr hρ) (hp _)
  have hbrp : ∀ z, 0 < br z := fun z => hbp (z : AddCircle L')
  have hcb : Continuous b := continuous_coinduced_dom.mpr hbr4.continuous
  have hOpenU : IsOpen (liftedTube b) := isOpen_liftedTube hcb
  have hClosedU : IsClosed (liftedClosedTube b) :=
    isClosed_closure.preimage (continuous_periodicProjection L')
  have hSubU : liftedTube b ⊆ liftedClosedTube b := fun _ hx => subset_closure hx
  have hUniqueCl := uniqueDiffOn_liftedClosedTube hcb hbp (hbr4.of_le (by norm_num)).differentiable_one
  have hv2_comp : ContDiff ℝ 2 (compVelocity br T_b) := contDiff_compVelocity T_b hbr4 hbrp
  have hp2_comp : ContDiff ℝ 2 (compPressure br T_b) := contDiff_compPressure T_b hbr4 hbrp
  have hW1 : ContDiffOn ℝ 1 W (liftedClosedTube b) :=
    hFrame.velocityClosure.sub (hv2_comp.of_le (by norm_num)).contDiffOn
  have hDWClCont : ContinuousOn (fderivWithin ℝ W (liftedClosedTube b)) (liftedClosedTube b) :=
    hW1.continuousOn_fderivWithin hUniqueCl le_rfl
  have hQ0 : ContinuousOn Q (liftedClosedTube b) :=
    hFrame.pressureClosure.sub hp2_comp.continuous.continuousOn
  -- Uniform periodic bounds on the fundamental box `0 ≤ x 2 ≤ L'`
  have hPerB : Function.Periodic br L' := liftCircle_periodic b
  obtain ⟨m_b, hmb_pos, hm_min⟩ : ∃ m_b > 0, ∀ z : ℝ, m_b ≤ br z := by
    obtain ⟨z_min, _, hz_min⟩ := isCompact_Icc.exists_isMinOn
      ⟨(0 : ℝ), left_mem_Icc.mpr (Fact.out : 0 < L').le⟩ hbr4.continuous.continuousOn
    refine ⟨br z_min, hbrp z_min, fun z => ?_⟩
    let y₀ := AddCircle.equivIco L' 0 (z : AddCircle L')
    have hCoe : ((y₀ : ℝ) : AddCircle L') = (z : AddCircle L') := AddCircle.coe_equivIco
    have hEq : br z = br (y₀ : ℝ) := (congrArg b hCoe).symm
    rw [hEq]
    exact hz_min ⟨y₀.2.1, by linarith [y₀.2.2]⟩
  obtain ⟨H_raw, hH_raw⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hbr4.continuous.continuousOn : ContinuousOn br (Icc 0 L'))
  let H_b := max H_raw m_b
  have hHb_pos : 0 < H_b := lt_of_lt_of_le hmb_pos (le_max_right _ _)
  have hB_band : ∀ z : ℝ, m_b ≤ br z ∧ br z ≤ H_b := by
    intro z
    refine ⟨hm_min z, ?_⟩
    let y₀ := AddCircle.equivIco L' 0 (z : AddCircle L')
    have hCoe : ((y₀ : ℝ) : AddCircle L') = (z : AddCircle L') := AddCircle.coe_equivIco
    have hEq : br z = br (y₀ : ℝ) := (congrArg b hCoe).symm
    rw [hEq]
    exact (Real.norm_of_nonneg (hbrp (y₀ : ℝ)).le |>.symm.trans_le
      (hH_raw (y₀ : ℝ) ⟨y₀.2.1, by linarith [y₀.2.2]⟩)).trans
      (le_max_left _ _)
  let R_fund : ℝ := H_b + H_b + L' + 1
  let K_fund : Set Cartesian := liftedClosedTube b ∩ Metric.closedBall (0 : Cartesian) R_fund
  have hK_fund : IsCompact K_fund :=
    (isCompact_closedBall 0 R_fund).of_isClosed_subset
      (hClosedU.inter Metric.isClosed_closedBall) inter_subset_right
  have hMemK_fund : ∀ x ∈ liftedClosedTube b, x 2 ∈ Ico (0 : ℝ) L' → x ∈ K_fund := by
    intro x hx hx2
    refine ⟨hx, ?_⟩
    change periodicProjection L' x ∈ closure (tube b) at hx
    rw [closure_eq_self_union_frontier, ← surface, surface_eq_radiusGraph hcb hbp] at hx
    have hxRad : ‖WithLp.toLp 2 ![x 0, x 1]‖ ≤ br (x 2) := by
      rcases hx with hIn | hSurf
      · rw [mem_tube_iff (hbp _)] at hIn
        have hSq : ‖WithLp.toLp 2 ![x 0, x 1]‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
          rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; rfl
        exact (sq_le_sq₀ (norm_nonneg _) (hbrp _).le).mp (by rw [hSq]; exact hIn.le)
      · exact (hSurf : ‖WithLp.toLp 2 ![x 0, x 1]‖ = br (x 2)).le
    have hbx := (hB_band (x 2)).2
    have h0 : |x 0| ≤ H_b :=
      (transverse_coord_abs_le (x 0) (x 1)).1.trans (hxRad.trans hbx)
    have h1 : |x 1| ≤ H_b :=
      (transverse_coord_abs_le (x 0) (x 1)).2.trans (hxRad.trans hbx)
    have h2 : |x 2| ≤ L' := by
      rw [abs_of_nonneg hx2.1]; exact hx2.2.le
    have hNorm : ‖x‖ ≤ |x 0| + |x 1| + |x 2| := by
      have hsq : ‖x‖ ^ 2 ≤ (|x 0| + |x 1| + |x 2|) ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
        nlinarith [abs_nonneg (x 0), abs_nonneg (x 1), abs_nonneg (x 2),
          sq_abs (x 0), sq_abs (x 1), sq_abs (x 2)]
      exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq
    rw [Metric.mem_closedBall, dist_zero_right]
    linarith [hNorm, h0, h1, h2]
  let a : ℝ := -(compDrift br T_b L')
  let W_com := comovingField a W
  have hW_com_cont : ContinuousOn W_com (liftedClosedTube b) := by
    have haCont : Continuous (fun x : Cartesian => (a * x 2) • eAxial) :=
      (continuous_const.mul (EuclideanSpace.proj 2).continuous).smul continuous_const
    exact (hW1.continuousOn.sub haCont.continuousOn).congr fun x _ => by
      dsimp only [W_com, eAxial]; rw [Pi.sub_apply, comovingField_eq a W x]
  have hW_com_per : ∀ x : Cartesian, W_com (x + L' • eAxial) = W_com x := by
    intro x
    have hAx : (x + L' • eAxial) 2 = x 2 + L' := by simp [eAxial, PiLp.add_apply, PiLp.smul_apply]
    have hLF : liftField L' u_b (x + L' • eAxial) = liftField L' u_b x := by
      change u_b (WithLp.toLp 2 ![(x + L' • eAxial) 0, (x + L' • eAxial) 1],
          ((x + L' • eAxial) 2 : AddCircle L')) =
        u_b (WithLp.toLp 2 ![x 0, x 1], (x 2 : AddCircle L'))
      congr 1
      apply Prod.ext
      · ext i; fin_cases i <;> simp [eAxial, PiLp.add_apply, PiLp.smul_apply]
      · simp [hAx]
    have hComp := periodic_comoving_compVelocity (T := T_b) (Fact.out : 0 < L') hPerB
      (hbr4.of_le (by norm_num)) hbrp x
    simp only [W_com, comovingField_eq, a, W, hAx]
    have hEq1 : liftField L' u_b (x + L' • eAxial) - compVelocity br T_b (x + L' • eAxial) -
        (-compDrift br T_b L' * (x 2 + L')) • eAxial =
        liftField L' u_b x - (compVelocity br T_b (x + L' • eAxial) -
          (compDrift br T_b L' * (x 2 + L')) • eAxial) := by
      rw [hLF, neg_mul, neg_smul, sub_neg_eq_add]; abel
    have hEq2 : liftField L' u_b x - compVelocity br T_b x - (-compDrift br T_b L' * x 2) • eAxial =
        liftField L' u_b x - (compVelocity br T_b x - (compDrift br T_b L' * x 2) • eAxial) := by
      rw [neg_mul, neg_smul, sub_neg_eq_add]; abel
    dsimp only [eAxial] at hEq1 hEq2 ⊢
    rw [hEq1, hEq2, hComp]
  have hDW_per : ∀ x ∈ liftedClosedTube b,
      fderivWithin ℝ W (liftedClosedTube b) (x + L' • eAxial) =
        fderivWithin ℝ W (liftedClosedTube b) x := by
    intro x hx
    have hmem : ∀ y, y ∈ liftedClosedTube b ↔ y + L' • eAxial ∈ liftedClosedTube b := by
      intro y
      have hProj : periodicProjection L' (y + L' • eAxial) = periodicProjection L' y := by
        apply Prod.ext
        · ext i; fin_cases i <;> simp [periodicProjection, eAxial, PiLp.add_apply, PiLp.smul_apply]
        · simp [periodicProjection, eAxial, PiLp.add_apply, PiLp.smul_apply]
      change periodicProjection L' y ∈ closure (tube b) ↔
        periodicProjection L' (y + L' • eAxial) ∈ closure (tube b)
      rw [hProj]
    have hx' : x + L' • eAxial ∈ liftedClosedTube b := (hmem x).1 hx
    have h1 := fderivWithin_comp_add_right (liftField L' u_b) (L' • eAxial) x
      (hUniqueCl x hx) (fun y hy => (hmem y).1 hy)
      (hFrame.velocityClosure.differentiableOn one_ne_zero _ hx')
    have hU_eq : (fun y => liftField L' u_b (y + L' • eAxial)) = liftField L' u_b := by
      funext y
      have hProj : periodicProjection L' (y + L' • eAxial) = periodicProjection L' y := by
        apply Prod.ext
        · ext i; fin_cases i <;> simp [periodicProjection, eAxial, PiLp.add_apply, PiLp.smul_apply]
        · simp [periodicProjection, eAxial, PiLp.add_apply, PiLp.smul_apply]
      change u_b (periodicProjection L' (y + L' • eAxial)) = u_b (periodicProjection L' y)
      rw [hProj]
    rw [hU_eq] at h1
    have hfd_u : fderivWithin ℝ (liftField L' u_b) (liftedClosedTube b) (x + L' • eAxial) =
        fderivWithin ℝ (liftField L' u_b) (liftedClosedTube b) x := h1.symm
    have hfd_c : fderiv ℝ (compVelocity br T_b) (x + L' • eAxial) =
        fderiv ℝ (compVelocity br T_b) x :=
      periodic_fderiv_compVelocity (T := T_b) hPerB hbr4 hbrp x
    have h1d : DifferentiableWithinAt ℝ (liftField L' u_b) (liftedClosedTube b) x :=
      hFrame.velocityClosure.differentiableOn one_ne_zero _ hx
    have h1d' : DifferentiableWithinAt ℝ (liftField L' u_b) (liftedClosedTube b) (x + L' • eAxial) :=
      hFrame.velocityClosure.differentiableOn one_ne_zero _ hx'
    have h2d : DifferentiableAt ℝ (compVelocity br T_b) x := hv2_comp.differentiable (by decide) x
    have h2d' : DifferentiableAt ℝ (compVelocity br T_b) (x + L' • eAxial) :=
      hv2_comp.differentiable (by decide) (x + L' • eAxial)
    rw [show W = liftField L' u_b - compVelocity br T_b from rfl,
      fderivWithin_sub (hUniqueCl _ hx') h1d' h2d'.differentiableWithinAt,
      fderivWithin_sub (hUniqueCl _ hx) h1d h2d.differentiableWithinAt,
      fderivWithin_eq_fderiv (hUniqueCl _ hx') h2d',
      fderivWithin_eq_fderiv (hUniqueCl _ hx) h2d,
      hfd_u, hfd_c]
  have hQ_per : ∀ x : Cartesian, Q (x + L' • eAxial) = Q x := by
    intro x
    have hLF : liftField L' p_b (x + L' • eAxial) = liftField L' p_b x := by
      have hProj : periodicProjection L' (x + L' • eAxial) = periodicProjection L' x := by
        apply Prod.ext
        · ext i; fin_cases i <;> simp [periodicProjection, eAxial, PiLp.add_apply, PiLp.smul_apply]
        · simp [periodicProjection, eAxial, PiLp.add_apply, PiLp.smul_apply]
      change p_b (periodicProjection L' (x + L' • eAxial)) = p_b (periodicProjection L' x)
      rw [hProj]
    simp only [Q, hLF]
    dsimp only [eAxial]
    rw [periodic_compPressure hPerB x]
  have hQ_shift (n : ℤ) (x : Cartesian) : Q (x + (n : ℝ) • (L' • eAxial)) = Q x :=
    periodic_cartesian_shift hQ_per n x
  have hW_com_shift (n : ℤ) (x : Cartesian) : W_com (x + (n : ℝ) • (L' • eAxial)) = W_com x :=
    periodic_cartesian_shift hW_com_per n x
  have hDW_shift (n : ℤ) (x : Cartesian) (hx : x ∈ liftedClosedTube b) :
      fderivWithin ℝ W (liftedClosedTube b) (x + (n : ℝ) • (L' • eAxial)) =
        fderivWithin ℝ W (liftedClosedTube b) x := by
    have hPerCl : ∀ y, y ∈ liftedClosedTube b →
        y + L' • eAxial ∈ liftedClosedTube b ∧ y - L' • eAxial ∈ liftedClosedTube b := by
      intro y hy
      have hEq1 : periodicProjection L' (y + L' • eAxial) = periodicProjection L' y := by
        apply Prod.ext
        · ext i; fin_cases i <;> simp [periodicProjection, eAxial, PiLp.add_apply, PiLp.smul_apply]
        · simp [periodicProjection, eAxial, PiLp.add_apply, PiLp.smul_apply]
      have hEq2 : periodicProjection L' (y - L' • eAxial) = periodicProjection L' y := by
        apply Prod.ext
        · ext i; fin_cases i <;> simp [periodicProjection, eAxial, PiLp.sub_apply, PiLp.smul_apply]
        · simp [periodicProjection, eAxial, PiLp.sub_apply, PiLp.smul_apply]
      exact ⟨by change periodicProjection L' _ ∈ closure (tube b); rw [hEq1]; exact hy,
        by change periodicProjection L' _ ∈ closure (tube b); rw [hEq2]; exact hy⟩
    have hNat : ∀ (k : ℕ) (y : Cartesian), y ∈ liftedClosedTube b →
        fderivWithin ℝ W (liftedClosedTube b) (y + (k : ℝ) • (L' • eAxial)) =
          fderivWithin ℝ W (liftedClosedTube b) y := by
      intro k y hy
      induction k generalizing y with
      | zero => simp
      | succ k ih =>
        rw [Nat.cast_succ, add_smul, one_smul, ← add_assoc]
        have hy1 : y + L' • eAxial ∈ liftedClosedTube b := (hPerCl y hy).1
        have hComm : (y + (k : ℝ) • (L' • eAxial)) + L' • eAxial =
            (y + L' • eAxial) + (k : ℝ) • (L' • eAxial) := by abel
        rw [hComm, ih _ hy1, hDW_per y hy]
    cases n with
    | ofNat k => simpa using hNat k x hx
    | negSucc k =>
      have hk : ((Int.negSucc k : ℤ) : ℝ) = -((k + 1 : ℕ) : ℝ) := by simp
      rw [hk, neg_smul]
      let z := x + -(((k + 1 : ℕ) : ℝ) • (L' • eAxial))
      have hz_mem : z ∈ liftedClosedTube b := by
        have hProj : periodicProjection L' z = periodicProjection L' x := by
          apply Prod.ext
          · ext i; fin_cases i <;> simp [z, periodicProjection, eAxial, PiLp.add_apply, PiLp.smul_apply]
          · simp only [z, periodicProjection, PiLp.add_apply, PiLp.smul_apply, PiLp.neg_apply,
              smul_eq_mul]
            rw [show (eAxial : Cartesian) 2 = 1 from rfl, mul_one]
            have hSub : -(↑(k + 1) * L') = (-(k + 1 : ℤ) : ℝ) * L' := by push_cast; ring
            rw [hSub]
            symm
            rw [QuotientAddGroup.eq]
            exact AddSubgroup.mem_zmultiples_iff.mpr ⟨-(k + 1 : ℤ), by simp [zsmul_eq_mul]⟩
        change periodicProjection L' z ∈ closure (tube b)
        rw [hProj]; exact hx
      have hx_eq : z + ((k + 1 : ℕ) : ℝ) • (L' • eAxial) = x := by
        dsimp [z]; abel
      calc
        fderivWithin ℝ W (liftedClosedTube b) z =
            fderivWithin ℝ W (liftedClosedTube b) (z + ((k + 1 : ℕ) : ℝ) • (L' • eAxial)) :=
          (hNat (k + 1) z hz_mem).symm
        _ = fderivWithin ℝ W (liftedClosedTube b) x := by rw [hx_eq]
  have hMomCont : Continuous (compMomentumResidual br T_b) := continuous_compMomentumResidual T_b hbr4 hbrp
  have hMom_per : ∀ x : Cartesian,
      compMomentumResidual br T_b (x + L' • eAxial) = compMomentumResidual br T_b x := by
    intro x
    have hAx : (x + L' • eAxial) 2 = x 2 + L' := by simp [eAxial, PiLp.add_apply, PiLp.smul_apply]
    have hx0 : (x + L' • eAxial) 0 = x 0 := by simp [eAxial, PiLp.add_apply, PiLp.smul_apply]
    have hx1 : (x + L' • eAxial) 1 = x 1 := by simp [eAxial, PiLp.add_apply, PiLp.smul_apply]
    rw [compMomentumResidual_eq T_b hbr4 hbrp (x + L' • eAxial),
      compMomentumResidual_eq T_b hbr4 hbrp x]
    have hB : br (x 2 + L') = br (x 2) := hPerB _
    have hD1 : deriv br (x 2 + L') = deriv br (x 2) := by
      have hFun : (fun t => br (t + L')) = br := funext hPerB
      rw [← deriv_comp_add_const br L', hFun]
    have hD2 : deriv (deriv br) (x 2 + L') = deriv (deriv br) (x 2) := by
      have hFun : (fun t => deriv br (t + L')) = deriv br := funext fun t => by
        rw [← deriv_comp_add_const br L', show (fun s => br (s + L')) = br from funext hPerB]
      rw [← deriv_comp_add_const (deriv br) L', hFun]
    have hJet1 : Lemma03WindowEnergyForm.jet br 1 (x 2 + L') = Lemma03WindowEnergyForm.jet br 1 (x 2) := by
      simp [Lemma03WindowEnergyForm.jet, hD1]
    have hJet2 : Lemma03WindowEnergyForm.jet br 2 (x 2 + L') = Lemma03WindowEnergyForm.jet br 2 (x 2) := by
      simp [Lemma03WindowEnergyForm.jet, iteratedDeriv_succ (n := 1), iteratedDeriv_one, hB, hD2]
    have hE1 := evalZ_periodic (T := T_b) hPerB (Lemma03ComparisonField.coeffAt 1 (S05.Prop01ComparisonRecursion.radialMomentum (S05.Prop01ComparisonRecursion.comparison 3))) (x 2)
    have hE3 := evalZ_periodic (T := T_b) hPerB (Lemma03ComparisonField.coeffAt 3 (S05.Prop01ComparisonRecursion.radialMomentum (S05.Prop01ComparisonRecursion.comparison 3))) (x 2)
    have hE0 := evalZ_periodic (T := T_b) hPerB (Lemma03ComparisonField.coeffAt 0 (S05.Prop01ComparisonRecursion.axialMomentum (S05.Prop01ComparisonRecursion.comparison 3))) (x 2)
    have hE2 := evalZ_periodic (T := T_b) hPerB (Lemma03ComparisonField.coeffAt 2 (S05.Prop01ComparisonRecursion.axialMomentum (S05.Prop01ComparisonRecursion.comparison 3))) (x 2)
    simp only [hAx, hx0, hx1, hB, hJet1, hJet2, hE1, hE3, hE0, hE2]
  have hMom_shift (n : ℤ) (x : Cartesian) :
      compMomentumResidual br T_b (x + (n : ℝ) • (L' • eAxial)) = compMomentumResidual br T_b x :=
    periodic_cartesian_shift hMom_per n x
  have hStressCont : ContinuousOn (fun x => stress 1 (Q x) (fderivWithin ℝ W (liftedClosedTube b) x))
      (liftedClosedTube b) :=
    continuousOn_stress_one hQ0 hDWClCont
  have hTrCont : Continuous (fun q : ℝ × Real.Angle =>
      compTractionResidual br T_b (wallPoint br q.2 q.1)) :=
    continuous_compTractionResidual_wall T_b hbr4 hbp
  have hDensCont : Continuous (lateralAreaDensity br) := by
    unfold lateralAreaDensity
    exact (continuous_const.mul hbr4.continuous).mul
      (Real.continuous_sqrt.comp (continuous_const.add ((hbr4.of_le (by norm_num)).continuous_deriv_one.pow 2)))
  obtain ⟨Cw_raw, hCw_raw⟩ := hK_fund.exists_bound_of_continuousOn (hW_com_cont.mono inter_subset_left)
  obtain ⟨Cdw_raw, hCdw_raw⟩ := hK_fund.exists_bound_of_continuousOn (hDWClCont.mono inter_subset_left)
  obtain ⟨Cs_raw, hCs_raw⟩ := hK_fund.exists_bound_of_continuousOn (hStressCont.mono inter_subset_left)
  obtain ⟨Cf_raw, hCf_raw⟩ := hK_fund.exists_bound_of_continuousOn (hMomCont.continuousOn.mono inter_subset_left)
  obtain ⟨Cg_raw, hCg_raw⟩ := ((isCompact_Icc (a := (0 : ℝ)) (b := L')).prod
      (CompactSpace.isCompact_univ : IsCompact (univ : Set Real.Angle))).exists_bound_of_continuousOn
    hTrCont.continuousOn
  obtain ⟨Cdens_raw, hCdens_raw⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := L')).exists_bound_of_continuousOn hDensCont.continuousOn
  let Cw := max Cw_raw 0
  let Cdw := max Cdw_raw 0
  let Cs := max Cs_raw 0
  let Cf := max Cf_raw 0
  let Cg := max Cg_raw 0
  let Cdens := max Cdens_raw 0
  have hCw_bd : ∀ x ∈ liftedClosedTube b, ‖W_com x‖ ≤ Cw := fun x hx => by
    obtain ⟨n, hnIco, hnCl⟩ := exists_fundamental_shift b x
    rw [← hW_com_shift n x]
    exact (hCw_raw _ (hMemK_fund _ (hnCl hx) hnIco)).trans (le_max_left _ _)
  have hW_lin_bd : ∀ x ∈ liftedClosedTube b, ‖W x‖ ≤ (Cw + |a|) * (1 + |x 2|) := fun x hx => by
    have hEq : W x = W_com x + (a * x 2) • eAxial := by
      simp [W_com, comovingField_eq, eAxial]
    have hAxN : ‖(a * x 2) • eAxial‖ = |a| * |x 2| := by
      rw [norm_smul, Real.norm_eq_abs, abs_mul]
      have he : ‖eAxial‖ = 1 := by simp [eAxial]
      rw [he, mul_one]
    have hle := (norm_add_le _ _).trans (add_le_add (hCw_bd x hx) hAxN.le)
    rw [← hEq] at hle
    nlinarith [abs_nonneg (x 2), abs_nonneg a, show 0 ≤ Cw from le_max_right _ _]
  have hDW_bd : ∀ x ∈ liftedClosedTube b, ‖fderivWithin ℝ W (liftedClosedTube b) x‖ ≤ Cdw := fun x hx => by
    obtain ⟨n, hnIco, hnCl⟩ := exists_fundamental_shift b x
    rw [← hDW_shift n x hx]
    exact (hCdw_raw _ (hMemK_fund _ (hnCl hx) hnIco)).trans (le_max_left _ _)
  have hS_bd : ∀ x ∈ liftedClosedTube b,
      ‖stress 1 (Q x) (fderivWithin ℝ W (liftedClosedTube b) x)‖ ≤ Cs := fun x hx => by
    obtain ⟨n, hnIco, hnCl⟩ := exists_fundamental_shift b x
    have hEq : stress 1 (Q x) (fderivWithin ℝ W (liftedClosedTube b) x) =
        stress 1 (Q (x + (n : ℝ) • (L' • eAxial)))
          (fderivWithin ℝ W (liftedClosedTube b) (x + (n : ℝ) • (L' • eAxial))) := by
      rw [hQ_shift n x, hDW_shift n x hx]
    rw [hEq]
    exact (hCs_raw _ (hMemK_fund _ (hnCl hx) hnIco)).trans (le_max_left _ _)
  have hF_bd : ∀ x ∈ liftedClosedTube b, ‖compMomentumResidual br T_b x‖ ≤ Cf := fun x hx => by
    obtain ⟨n, hnIco, hnCl⟩ := exists_fundamental_shift b x
    rw [← hMom_shift n x]
    exact (hCf_raw _ (hMemK_fund _ (hnCl hx) hnIco)).trans (le_max_left _ _)
  have hG_bd : ∀ q : ℝ × Real.Angle, ‖compTractionResidual br T_b (wallPoint br q.2 q.1)‖ ≤ Cg := by
    intro q
    let y₀s := AddCircle.equivIco L' 0 (q.1 : AddCircle L')
    let y₀ : ℝ := (y₀s : ℝ)
    have hCoe : (y₀ : AddCircle L') = (q.1 : AddCircle L') := AddCircle.coe_equivIco
    have hSub : q.1 - y₀ ∈ AddSubgroup.zmultiples L' := by
      rw [← neg_add_eq_sub]
      exact QuotientAddGroup.eq.mp hCoe
    rcases AddSubgroup.mem_zmultiples_iff.mp hSub with ⟨n, hn⟩
    have hn' : q.1 = y₀ + (n : ℝ) * L' := by
      have := congrArg (· + y₀) (show (n : ℝ) * L' = q.1 - y₀ by simpa [zsmul_eq_mul] using hn)
      linarith
    have hWp : wallPoint br q.2 q.1 = wallPoint br q.2 y₀ + (n : ℝ) • (L' • eAxial) := by
      rw [wallPoint_eq, wallPoint_eq, show br q.1 = br y₀ from (congrArg b hCoe).symm]
      ext i
      fin_cases i <;> simp [eAxial, PiLp.add_apply, PiLp.smul_apply, hn']
    have hTrEq : compTractionResidual br T_b (wallPoint br q.2 q.1) =
        compTractionResidual br T_b (wallPoint br q.2 y₀) := by
      -- Since `wallPoint` lies on `liftedSurface`, compute directly from periodicity of `br` and `fderiv compVelocity`
      have hPerTr : ∀ w : Cartesian, compTractionResidual br T_b (w + L' • eAxial) =
          compTractionResidual br T_b w := by
        intro w
        have hAx : (w + L' • eAxial) 2 = w 2 + L' := by simp [eAxial, PiLp.add_apply, PiLp.smul_apply]
        have hx0 : (w + L' • eAxial) 0 = w 0 := by simp [eAxial, PiLp.add_apply, PiLp.smul_apply]
        have hx1 : (w + L' • eAxial) 1 = w 1 := by simp [eAxial, PiLp.add_apply, PiLp.smul_apply]
        have hB : br (w 2 + L') = br (w 2) := hPerB _
        have hD1 : deriv br (w 2 + L') = deriv br (w 2) := by
          rw [← deriv_comp_add_const br L', show (fun t => br (t + L')) = br from funext hPerB]
        have hD2 : deriv (deriv br) (w 2 + L') = deriv (deriv br) (w 2) := by
          have hFun : (fun t => deriv br (t + L')) = deriv br := funext fun t => by
            rw [← deriv_comp_add_const br L', show (fun s => br (s + L')) = br from funext hPerB]
          rw [← deriv_comp_add_const (deriv br) L', hFun]
        have hWN : wallNormal br (w + L' • eAxial) = wallNormal br w := by
          ext i; fin_cases i <;> simp [wallNormal, hAx, hx0, hx1, hB, hD1]
        have hCurv : curvatureReal br (w 2 + L') = curvatureReal br (w 2) := by
          simp [curvatureReal, hB, hD1, hD2]
        unfold compTractionResidual
        rw [hAx, hWN, hCurv]
        dsimp only [eAxial]
        rw [periodic_compPressure hPerB w, periodic_fderiv_compVelocity hPerB hbr4 hbrp w]
      rw [hWp]
      exact periodic_cartesian_shift hPerTr n _
    rw [hTrEq]
    exact (hCg_raw (y₀, q.2) ⟨Ico_subset_Icc_self ⟨y₀s.2.1, by linarith [y₀s.2.2]⟩, trivial⟩).trans
      (le_max_left _ _)
  have hDens_bd : ∀ z : ℝ, lateralAreaDensity br z ≤ Cdens := fun z => by
    let y₀s := AddCircle.equivIco L' 0 (z : AddCircle L')
    let y₀ : ℝ := (y₀s : ℝ)
    have hCoe : (y₀ : AddCircle L') = (z : AddCircle L') := AddCircle.coe_equivIco
    have hSub : z - y₀ ∈ AddSubgroup.zmultiples L' := by
      rw [← neg_add_eq_sub]
      exact QuotientAddGroup.eq.mp hCoe
    rcases AddSubgroup.mem_zmultiples_iff.mp hSub with ⟨n, hn⟩
    have hz_eq : z = y₀ + (n : ℝ) * L' := by
      have := congrArg (· + y₀) (show (n : ℝ) * L' = z - y₀ by simpa [zsmul_eq_mul] using hn)
      linarith
    have hPerD : ∀ t, lateralAreaDensity br (t + L') = lateralAreaDensity br t := by
      intro t
      have hD1 : deriv br (t + L') = deriv br t := by
        rw [← deriv_comp_add_const br L', show (fun s => br (s + L')) = br from funext hPerB]
      simp [lateralAreaDensity, hPerB t, hD1]
    have hShiftD : ∀ (m : ℤ) (t : ℝ), lateralAreaDensity br (t + (m : ℝ) * L') = lateralAreaDensity br t := by
      intro m t
      have := periodic_cartesian_shift (M := L') (f := fun x : Cartesian => lateralAreaDensity br (x 2))
        (fun x => by simp [eAxial, PiLp.add_apply, PiLp.smul_apply, hPerD]) m (sectionPoint 0 t)
      simpa [sectionPoint, eAxial, PiLp.add_apply, PiLp.smul_apply] using this
    rw [hz_eq, hShiftD n y₀]
    exact (Real.norm_of_nonneg (by unfold lateralAreaDensity; exact mul_nonneg (mul_nonneg (by positivity) (hbrp y₀).le) (Real.sqrt_nonneg _)) |>.symm.trans_le
      (hCdens_raw y₀ (Ico_subset_Icc_self ⟨y₀s.2.1, by linarith [y₀s.2.2]⟩))).trans
      (le_max_left _ _)
  -- Establish the 4 global integrability statements
  have hScrCont : Continuous (screeningWeight br μ z₀) := by
    have hNat : Continuous (naturalCoordinate br z₀) := continuous_iff_continuousAt.mpr fun z =>
      (hasDerivAt_naturalCoordinate hbr4.continuous hbrp z₀ z).continuousAt
    exact Real.continuous_exp.comp (hNat.abs.const_mul (-μ))
  have hWallMeas : ∀ q : ℝ × Real.Angle, wallPoint br q.2 q.1 ∈ liftedClosedTube b := fun q => by
    induction q.2 using Real.Angle.induction_on with
    | h θ => rw [← cylMap_one_eq_wallPoint]; exact cylMap_mem_liftedClosedTube hcb hbp zero_le_one le_rfl
  have hWallAx : ∀ q : ℝ × Real.Angle, wallPoint br q.2 q.1 2 = q.1 := fun q => by rw [wallPoint_eq]; rfl
  have hInt1 : IntegrableOn (fun x => screeningWeight br μ z₀ (x 2) * strainDensity (fderiv ℝ W x)) (liftedTube b) := by
    have hStrainBd : ∀ x ∈ liftedTube b, strainDensity (fderiv ℝ W x) ≤ 9 * Cdw ^ 2 := by
      intro x hx
      have hfd : fderiv ℝ W x = fderivWithin ℝ W (liftedClosedTube b) x := by
        rw [← fderivWithin_of_isOpen hOpenU hx,
          ← fderivWithin_subset hSubU (hOpenU.uniqueDiffWithinAt hx)
            (hW1.differentiableOn one_ne_zero _ (hSubU hx))]
      have hNorm : ‖fderiv ℝ W x‖ ≤ Cdw := hfd ▸ hDW_bd x (hSubU hx)
      have hCdw0 : 0 ≤ Cdw := le_max_right _ _
      have hStrainLe (A : Cartesian →L[ℝ] Cartesian) : strainDensity A ≤ 9 * ‖A‖ ^ 2 := by
        have hCoord (i j : Fin 3) : |strain A (EuclideanSpace.single j 1) i| ≤ ‖A‖ := by
          have hE : strain A (EuclideanSpace.single j 1) i =
              (A (EuclideanSpace.single j 1) i + A (EuclideanSpace.single i 1) j) / 2 :=
            AppA.Lemma02Korn.strain_entry A i j
          rw [hE]
          have h1 : |A (EuclideanSpace.single j 1) i| ≤ ‖A‖ := by
            have ha := PiLp.norm_apply_le (A (EuclideanSpace.single j 1)) i
            have hb := A.le_opNorm (EuclideanSpace.single j (1 : ℝ))
            have hc : ‖(EuclideanSpace.single j (1 : ℝ) : Cartesian)‖ = 1 := by
              rw [PiLp.norm_single]; norm_num
            exact ha.trans (hb.trans (by rw [hc, mul_one]))
          have h2 : |A (EuclideanSpace.single i 1) j| ≤ ‖A‖ := by
            have ha := PiLp.norm_apply_le (A (EuclideanSpace.single i 1)) j
            have hb := A.le_opNorm (EuclideanSpace.single i (1 : ℝ))
            have hc : ‖(EuclideanSpace.single i (1 : ℝ) : Cartesian)‖ = 1 := by
              rw [PiLp.norm_single]; norm_num
            exact ha.trans (hb.trans (by rw [hc, mul_one]))
          linarith [abs_add_le (A (EuclideanSpace.single j 1) i) (A (EuclideanSpace.single i 1) j),
            show |(A (EuclideanSpace.single j 1) i + A (EuclideanSpace.single i 1) j) / 2| =
              |A (EuclideanSpace.single j 1) i + A (EuclideanSpace.single i 1) j| / 2 by
              rw [abs_div, abs_two]
          ]
        change (∑ j : Fin 3, ‖strain A (EuclideanSpace.single j 1)‖ ^ 2) ≤ 9 * ‖A‖ ^ 2
        simp only [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
        have hSq (i j : Fin 3) : strain A (EuclideanSpace.single j 1) i ^ 2 ≤ ‖A‖ ^ 2 := by
          simpa [sq_abs] using sq_le_sq₀ (abs_nonneg _) (norm_nonneg _) |>.mpr (hCoord i j)
        linarith [hSq 0 0, hSq 1 0, hSq 2 0, hSq 0 1, hSq 1 1, hSq 2 1, hSq 0 2, hSq 1 2, hSq 2 2]
      exact (hStrainLe _).trans (mul_le_mul_of_nonneg_left (sq_le_sq₀ (norm_nonneg _) hCdw0 |>.mpr hNorm) (by norm_num))
    have hContOn : ContinuousOn (fun x => screeningWeight br μ z₀ (x 2) * strainDensity (fderiv ℝ W x)) (liftedTube b) := by
      have hSc : Continuous (fun x : Cartesian => screeningWeight br μ z₀ (x 2)) :=
        hScrCont.comp (EuclideanSpace.proj 2).continuous
      have hDW_open : ContinuousOn (fderiv ℝ W) (liftedTube b) :=
        (hDWClCont.mono hSubU).congr fun x hx => by
          rw [← fderivWithin_of_isOpen hOpenU hx,
            ← fderivWithin_subset hSubU (hOpenU.uniqueDiffWithinAt hx)
              (hW1.differentiableOn one_ne_zero _ (hSubU hx))]
      have hSt : ContinuousOn (fun x => strainDensity (fderiv ℝ W x)) (liftedTube b) := by
        unfold strainDensity gradientDensity
        exact continuousOn_finsetSum Finset.univ fun j _ =>
          ((strainCLM.continuous.comp_continuousOn hDW_open).clm_apply continuousOn_const).norm.pow 2
      exact hSc.continuousOn.mul hSt
    refine integrableOn_liftedTube_of_screeningWeight (z₀ := z₀) (C_F := 9 * Cdw ^ 2)
      hbr4.continuous hbp hmb_pos hHb_pos hB_band hμ
      (by positivity) (hContOn.aestronglyMeasurable hOpenU.measurableSet) fun x hx => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ screeningWeight br μ z₀ (x 2) * strainDensity (fderiv ℝ W x) from
      mul_nonneg (Real.exp_pos _).le (AppC.Lemma02Stress.strainDensity_nonneg _))]
    calc
      screeningWeight br μ z₀ (x 2) * strainDensity (fderiv ℝ W x)
          ≤ screeningWeight br μ z₀ (x 2) * (9 * Cdw ^ 2) :=
            mul_le_mul_of_nonneg_left (hStrainBd x hx) (Real.exp_pos _).le
      _ ≤ (9 * Cdw ^ 2) * (screeningWeight br μ z₀ (x 2) * (1 + |x 2|)) := by
            have h1 : (1 : ℝ) ≤ 1 + |x 2| := le_add_of_nonneg_right (abs_nonneg _)
            have hW₀ : 0 ≤ screeningWeight br μ z₀ (x 2) := (Real.exp_pos _).le
            calc
              screeningWeight br μ z₀ (x 2) * (9 * Cdw ^ 2)
                  = (9 * Cdw ^ 2) * (screeningWeight br μ z₀ (x 2) * 1) := by ring
              _ ≤ (9 * Cdw ^ 2) * (screeningWeight br μ z₀ (x 2) * (1 + |x 2|)) := by gcongr
  have hInt2 : IntegrableOn (fun x => screeningWeight br μ z₀ (x 2) * ⟪compMomentumResidual br T_b x, W x⟫_ℝ) (liftedTube b) := by
    have hContOn : ContinuousOn (fun x => screeningWeight br μ z₀ (x 2) * ⟪compMomentumResidual br T_b x, W x⟫_ℝ) (liftedTube b) :=
      (hScrCont.comp (EuclideanSpace.proj 2).continuous).continuousOn.mul
        (hMomCont.continuousOn.inner (hW1.continuousOn.mono hSubU))
    refine integrableOn_liftedTube_of_screeningWeight (z₀ := z₀) (C_F := Cf * (Cw + |a|))
      hbr4.continuous hbp hmb_pos hHb_pos hB_band hμ
      (mul_nonneg (le_max_right _ _) (by positivity)) (hContOn.aestronglyMeasurable hOpenU.measurableSet) fun x hx => ?_
    rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ screeningWeight br μ z₀ (x 2) from (Real.exp_pos _).le)]
    have hInn := (abs_real_inner_le_norm (compMomentumResidual br T_b x) (W x)).trans
      (mul_le_mul (hF_bd x (hSubU hx)) (hW_lin_bd x (hSubU hx)) (norm_nonneg _) (le_max_right _ _))
    calc
      screeningWeight br μ z₀ (x 2) * ‖⟪compMomentumResidual br T_b x, W x⟫_ℝ‖
          ≤ screeningWeight br μ z₀ (x 2) * (Cf * ((Cw + |a|) * (1 + |x 2|))) :=
            mul_le_mul_of_nonneg_left hInn (Real.exp_pos _).le
      _ = (Cf * (Cw + |a|)) * (screeningWeight br μ z₀ (x 2) * (1 + |x 2|)) := by ring
  have hInt3 : Integrable (fun q : ℝ × Real.Angle => screeningWeight br μ z₀ q.1 *
      ⟪compTractionResidual br T_b (wallPoint br q.2 q.1), W (wallPoint br q.2 q.1)⟫_ℝ) (globalWallMeasure br) := by
    have hContW : Continuous (fun q : ℝ × Real.Angle =>
        screeningWeight br μ z₀ q.1 *
          ⟪compTractionResidual br T_b (wallPoint br q.2 q.1), W (wallPoint br q.2 q.1)⟫_ℝ) :=
      (hScrCont.comp continuous_fst).mul (hTrCont.inner
        (hW1.continuousOn.comp_continuous (AppB.Lemma01LateralMeasure.continuous_wallPoint hbr4.continuous) hWallMeas))
    have hIntLin := integrable_screeningWeight_linear (z₀ := z₀) hbr4.continuous hbrp hmb_pos hHb_pos hB_band hμ
    refine ⟨hContW.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    unfold globalWallMeasure
    let ν_ax := volume.withDensity (fun z => ENNReal.ofReal (lateralAreaDensity br z))
    have hBoundW : ∀ q : ℝ × Real.Angle,
        ‖screeningWeight br μ z₀ q.1 *
          ⟪compTractionResidual br T_b (wallPoint br q.2 q.1), W (wallPoint br q.2 q.1)⟫_ℝ‖ₑ ≤
        ENNReal.ofReal (Cg * (Cw + |a|) * (screeningWeight br μ z₀ q.1 * (1 + |q.1|))) := by
      intro q
      rw [Real.enorm_eq_ofReal_abs, ← Real.norm_eq_abs, norm_mul, Real.norm_eq_abs,
        abs_of_nonneg (show 0 ≤ screeningWeight br μ z₀ q.1 from (Real.exp_pos _).le)]
      have hInn := (abs_real_inner_le_norm (compTractionResidual br T_b (wallPoint br q.2 q.1))
          (W (wallPoint br q.2 q.1))).trans
        (mul_le_mul (hG_bd q) (by simpa only [hWallAx] using hW_lin_bd _ (hWallMeas q))
          (norm_nonneg _) (le_max_right _ _))
      exact ENNReal.ofReal_le_ofReal (by
        calc
          screeningWeight br μ z₀ q.1 * ‖⟪_, _⟫_ℝ‖
              ≤ screeningWeight br μ z₀ q.1 * (Cg * ((Cw + |a|) * (1 + |q.1|))) :=
                mul_le_mul_of_nonneg_left hInn (Real.exp_pos _).le
          _ = Cg * (Cw + |a|) * (screeningWeight br μ z₀ q.1 * (1 + |q.1|)) := by ring)
    calc
      (∫⁻ q : ℝ × Real.Angle, ‖screeningWeight br μ z₀ q.1 *
          ⟪compTractionResidual br T_b (wallPoint br q.2 q.1), W (wallPoint br q.2 q.1)⟫_ℝ‖ₑ ∂(ν_ax.prod angleHaar))
          ≤ ∫⁻ q : ℝ × Real.Angle, ENNReal.ofReal (Cg * (Cw + |a|) *
              (screeningWeight br μ z₀ q.1 * (1 + |q.1|))) ∂(ν_ax.prod angleHaar) :=
            lintegral_mono hBoundW
      _ = ∫⁻ z : ℝ, ∫⁻ _ : Real.Angle, ENNReal.ofReal (Cg * (Cw + |a|) *
              (screeningWeight br μ z₀ z * (1 + |z|))) ∂angleHaar ∂ν_ax := by
            have hAEM : AEMeasurable (fun q : ℝ × Real.Angle =>
                ENNReal.ofReal (Cg * (Cw + |a|) * (screeningWeight br μ z₀ q.1 * (1 + |q.1|))))
                (ν_ax.prod angleHaar) :=
              ((continuous_const.mul ((hScrCont.comp continuous_fst).mul
                (continuous_const.add (continuous_abs.comp continuous_fst)))).measurable.ennreal_ofReal).aemeasurable
            rw [lintegral_prod _ hAEM]
      _ = ∫⁻ z : ℝ, ENNReal.ofReal (Cg * (Cw + |a|) * (screeningWeight br μ z₀ z * (1 + |z|))) ∂ν_ax := by
            refine lintegral_congr fun z => ?_
            rw [lintegral_const, measure_univ, mul_one]
      _ = ∫⁻ z : ℝ, ENNReal.ofReal (lateralAreaDensity br z) *
            ENNReal.ofReal (Cg * (Cw + |a|) * (screeningWeight br μ z₀ z * (1 + |z|))) := by
            have hMz : Measurable (fun z : ℝ =>
                ENNReal.ofReal (Cg * (Cw + |a|) * (screeningWeight br μ z₀ z * (1 + |z|)))) :=
              (continuous_const.mul (hScrCont.mul (continuous_const.add continuous_abs))).measurable.ennreal_ofReal
            dsimp only [ν_ax]
            rw [lintegral_withDensity_eq_lintegral_mul _ hDensCont.measurable.ennreal_ofReal hMz]
            rfl
      _ ≤ ∫⁻ z : ℝ, ENNReal.ofReal (Cdens * (Cg * (Cw + |a|)) * (screeningWeight br μ z₀ z * (1 + |z|))) := by
            refine lintegral_mono fun z => ?_
            have hLatNN : 0 ≤ lateralAreaDensity br z := by
              unfold lateralAreaDensity
              exact mul_nonneg (mul_nonneg (by positivity) (hbrp z).le) (Real.sqrt_nonneg _)
            have hTailNN : 0 ≤ Cg * (Cw + |a|) * (screeningWeight br μ z₀ z * (1 + |z|)) :=
              mul_nonneg (mul_nonneg (le_max_right _ _) (by positivity))
                (mul_nonneg (Real.exp_pos _).le (by positivity))
            rw [← ENNReal.ofReal_mul hLatNN]
            exact ENNReal.ofReal_le_ofReal (by
              calc
                lateralAreaDensity br z * (Cg * (Cw + |a|) * (screeningWeight br μ z₀ z * (1 + |z|)))
                    ≤ Cdens * (Cg * (Cw + |a|) * (screeningWeight br μ z₀ z * (1 + |z|))) :=
                      mul_le_mul_of_nonneg_right (hDens_bd z) hTailNN
                _ = Cdens * (Cg * (Cw + |a|)) * (screeningWeight br μ z₀ z * (1 + |z|)) := by ring)
      _ < ⊤ := by
            have hFin := (hIntLin.const_mul (Cdens * (Cg * (Cw + |a|)))).hasFiniteIntegral
            rw [HasFiniteIntegral] at hFin
            refine lt_of_eq_of_lt (lintegral_congr fun z => ?_) hFin
            have hNN : 0 ≤ Cdens * (Cg * (Cw + |a|)) * (screeningWeight br μ z₀ z * (1 + |z|)) :=
              mul_nonneg (mul_nonneg (le_max_right _ _) (mul_nonneg (le_max_right _ _) (by positivity)))
                (mul_nonneg (Real.exp_pos _).le (by positivity))
            rw [Real.enorm_eq_ofReal_abs, abs_of_nonneg hNN]
  have hInt4 : IntegrableOn (fun x => deriv (screeningWeight br μ z₀) (x 2) *
      ⟪axialStressColumn Q (fun y => fderiv ℝ W y) x, W x⟫_ℝ) (liftedTube b) := by
    have hAE_ne : ∀ᵐ x ∂(volume.restrict (liftedTube b)), x 2 ≠ z₀ :=
      ae_restrict_of_ae (AppC.Lemma02RampCancellation.ae_axial_ne z₀)
    have hMeas4 : AEStronglyMeasurable (fun x => deriv (screeningWeight br μ z₀) (x 2) *
        ⟪axialStressColumn Q (fun y => fderiv ℝ W y) x, W x⟫_ℝ) (volume.restrict (liftedTube b)) := by
      have hD_meas : Measurable (fun z => deriv (screeningWeight br μ z₀) z) :=
        measurable_deriv (screeningWeight br μ z₀)
      have hS_cont : ContinuousOn (fun x => axialStressColumn Q (fun y => fderiv ℝ W y) x) (liftedTube b) :=
        (hStressCont.mono hSubU |>.congr fun x hx => by
          dsimp only
          rw [← fderivWithin_of_isOpen hOpenU hx,
            ← fderivWithin_subset hSubU (hOpenU.uniqueDiffWithinAt hx)
              (hW1.differentiableOn one_ne_zero _ (hSubU hx))]).clm_apply continuousOn_const
      have hInnMeas : AEStronglyMeasurable (fun x => ⟪axialStressColumn Q (fun y => fderiv ℝ W y) x, W x⟫_ℝ)
          (volume.restrict (liftedTube b)) :=
        (hS_cont.inner (hW1.continuousOn.mono hSubU)).aestronglyMeasurable hOpenU.measurableSet
      exact ((hD_meas.comp (EuclideanSpace.proj 2).continuous.measurable).aestronglyMeasurable).mul hInnMeas
    have hC4 : 0 ≤ (μ / m_b) * (Cs * (Cw + |a|)) :=
      mul_nonneg (div_pos hμ hmb_pos).le (mul_nonneg (le_max_right _ _) (by positivity))
    -- Note: use `hAE_ne` cleanly: on `x 2 ≠ z₀`, `|deriv screeningWeight| = μ * (br (x 2))⁻¹ * screeningWeight ≤ (μ / m_b) * screeningWeight`,
    -- and on `x 2 = z₀` (`ae_null`) replace by an a.e.-equal bounded function if needed, or even easier:
    -- `x ↦ if x 2 ≠ z₀ then ... else 0` is integrable by `integrableOn_liftedTube_of_screeningWeight`!
    let F4_alt (x : Cartesian) : ℝ :=
      if x 2 ≠ z₀ then deriv (screeningWeight br μ z₀) (x 2) *
        ⟪axialStressColumn Q (fun y => fderiv ℝ W y) x, W x⟫_ℝ else 0
    have hAE_eq4 : (fun x => deriv (screeningWeight br μ z₀) (x 2) *
        ⟪axialStressColumn Q (fun y => fderiv ℝ W y) x, W x⟫_ℝ) =ᵐ[volume.restrict (liftedTube b)] F4_alt := by
      filter_upwards [hAE_ne] with x hx
      simp [F4_alt, hx]
    have hInt4_alt : IntegrableOn F4_alt (liftedTube b) := by
      refine integrableOn_liftedTube_of_screeningWeight (z₀ := z₀) hbr4.continuous hbp hmb_pos hHb_pos hB_band hμ hC4
        (hMeas4.congr hAE_eq4) fun x hx => ?_
      dsimp only [F4_alt]
      split_ifs with hxz
      · rw [norm_mul]
        have hRate := abs_deriv_screeningWeight hbr4.continuous hbrp hμ.le hxz
        have hDeriv_le : |deriv (screeningWeight br μ z₀) (x 2)| ≤
            (μ / m_b) * screeningWeight br μ z₀ (x 2) := by
          have hInv : (br (x 2))⁻¹ ≤ m_b⁻¹ := inv_anti₀ hmb_pos (hm_min (x 2))
          have hEq : |deriv (screeningWeight br μ z₀) (x 2)| =
              μ * (br (x 2))⁻¹ * screeningWeight br μ z₀ (x 2) := by
            have := congrArg (· * (br (x 2))⁻¹) hRate
            field_simp [(hbrp (x 2)).ne'] at this ⊢
            linarith
          rw [hEq]
          calc
            μ * (br (x 2))⁻¹ * screeningWeight br μ z₀ (x 2)
                ≤ μ * m_b⁻¹ * screeningWeight br μ z₀ (x 2) :=
                  mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hInv hμ.le) (Real.exp_pos _).le
            _ = (μ / m_b) * screeningWeight br μ z₀ (x 2) := by ring
        have hS1 : ‖axialStressColumn Q (fun y => fderiv ℝ W y) x‖ ≤ Cs := by
          have hfd : fderiv ℝ W x = fderivWithin ℝ W (liftedClosedTube b) x := by
            rw [← fderivWithin_of_isOpen hOpenU hx,
              ← fderivWithin_subset hSubU (hOpenU.uniqueDiffWithinAt hx)
                (hW1.differentiableOn one_ne_zero _ (hSubU hx))]
          have hNorm1 : ‖(EuclideanSpace.single (2 : Fin 3) (1 : ℝ) : Cartesian)‖ = 1 := by
            rw [PiLp.norm_single]; norm_num
          rw [show axialStressColumn Q (fun y => fderiv ℝ W y) x =
            (stress 1 (Q x) (fderiv ℝ W x)) (EuclideanSpace.single 2 1) from rfl, hfd]
          exact ((stress 1 (Q x) (fderivWithin ℝ W (liftedClosedTube b) x)).le_opNorm _).trans
            (by rw [hNorm1, mul_one]; exact hS_bd x (hSubU hx))
        have hInn := (abs_real_inner_le_norm (axialStressColumn Q (fun y => fderiv ℝ W y) x) (W x)).trans
          (mul_le_mul hS1 (hW_lin_bd x (hSubU hx)) (norm_nonneg _) (le_max_right _ _))
        rw [Real.norm_eq_abs]
        calc
          |deriv (screeningWeight br μ z₀) (x 2)| * ‖⟪axialStressColumn Q (fun y => fderiv ℝ W y) x, W x⟫_ℝ‖
              ≤ ((μ / m_b) * screeningWeight br μ z₀ (x 2)) * (Cs * ((Cw + |a|) * (1 + |x 2|))) :=
                mul_le_mul hDeriv_le hInn (norm_nonneg _) (mul_nonneg (div_pos hμ hmb_pos).le (Real.exp_pos _).le)
          _ = (μ / m_b) * (Cs * (Cw + |a|)) * (screeningWeight br μ z₀ (x 2) * (1 + |x 2|)) := by ring
      · rw [norm_zero]
        exact mul_nonneg hC4 (mul_nonneg (Real.exp_pos _).le (by positivity))
    exact hInt4_alt.congr hAE_eq4.symm
  -- Smooth compactly supported cutoff sequence `φ n z → screeningWeight br μ z₀ z`
  let B0 : ContDiffBump (0 : ℝ) := ⟨1, 2, zero_lt_one, one_lt_two⟩
  have hB0_deriv_bd : ∃ Cχ > (0 : ℝ), ∀ t : ℝ, |deriv (B0 : ℝ → ℝ) t| ≤ Cχ := by
    have hContD : Continuous (deriv (B0 : ℝ → ℝ)) :=
      (B0.contDiff : ContDiff ℝ 1 (B0 : ℝ → ℝ)).continuous_deriv_one
    obtain ⟨C, hC⟩ := isCompact_closedBall (0 : ℝ) 2 |>.exists_bound_of_continuousOn hContD.continuousOn
    refine ⟨max C 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun t => ?_⟩
    by_cases ht : t ∈ Metric.closedBall (0 : ℝ) 2
    · exact (hC t ht).trans (le_max_left _ _)
    · have hNotT : t ∉ tsupport (B0 : ℝ → ℝ) := by
        rw [B0.tsupport_eq]
        exact ht
      have hEv : (B0 : ℝ → ℝ) =ᶠ[𝓝 t] 0 := by
        filter_upwards [(isClosed_tsupport (f := (B0 : ℝ → ℝ))).isOpen_compl.mem_nhds hNotT] with y hy
        exact image_eq_zero_of_notMem_tsupport hy
      have hd0 : deriv (B0 : ℝ → ℝ) t = 0 := by rw [hEv.deriv_eq]; exact congrFun (deriv_const' (0 : ℝ)) t
      rw [hd0, abs_zero]
      exact (lt_of_lt_of_le zero_lt_one (le_max_right _ _)).le
  rcases hB0_deriv_bd with ⟨Cχ, hCχ_pos, hB0_deriv⟩
  let χ (n : ℕ) (z : ℝ) : ℝ := B0 (z / ((n : ℝ) + 1))
  let R_seq (n : ℕ) : ℝ := 2 * ((n : ℝ) + 1) + 1
  let ε_seq (n : ℕ) : ℝ := ((n : ℝ) + 1)⁻¹
  let E_seq (n : ℕ) (z : ℝ) : ℝ :=
    Real.exp (-μ * Real.sqrt (naturalCoordinate br z₀ z ^ 2 + ε_seq n ^ 2))
  let φ (n : ℕ) (z : ℝ) : ℝ := χ n z * E_seq n z
  have hNatCD : ContDiff ℝ 1 (naturalCoordinate br z₀) :=
    contDiff_naturalCoordinate (hbr4.of_le (by norm_num)) hbrp z₀
  have hφ_cd (n : ℕ) : ContDiff ℝ 1 (φ n) := by
    have hχ : ContDiff ℝ 1 (χ n) :=
      (B0.contDiff : ContDiff ℝ 1 (B0 : ℝ → ℝ)).comp (contDiff_id.div_const _)
    have hInnerPos (z : ℝ) : naturalCoordinate br z₀ z ^ 2 + ε_seq n ^ 2 ≠ 0 := by
      have hε : 0 < ε_seq n := by dsimp [ε_seq]; positivity
      positivity
    have hSq : ContDiff ℝ 1 (fun z => Real.sqrt (naturalCoordinate br z₀ z ^ 2 + ε_seq n ^ 2)) :=
      ((hNatCD.pow 2).add contDiff_const).sqrt hInnerPos
    exact hχ.mul (contDiff_const.mul hSq).exp
  have hφ_supp (n : ℕ) (z : ℝ) (hz : z ∉ Ioo (-R_seq n) (R_seq n)) :
      φ n z = 0 ∧ deriv (φ n) z = 0 := by
    have hOut : 2 * ((n : ℝ) + 1) < |z| := by
      have h1 : R_seq n ≤ |z| := by
        by_contra hlt
        rw [not_le, abs_lt] at hlt
        exact hz hlt
      dsimp [R_seq] at h1
      linarith
    have hEv : χ n =ᶠ[𝓝 z] 0 := by
      have hDiv : 2 < |z / ((n : ℝ) + 1)| := by
        rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < (n : ℝ) + 1)]
        exact (lt_div_iff₀ (by positivity)).mpr (by linarith)
      have hNot : z / ((n : ℝ) + 1) ∉ Metric.closedBall (0 : ℝ) 2 := by
        rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs]; linarith
      have hOpenOut : IsOpen {t : ℝ | t / ((n : ℝ) + 1) ∉ Metric.closedBall (0 : ℝ) 2} :=
        Metric.isClosed_closedBall.isOpen_compl.preimage (continuous_id.div_const _)
      filter_upwards [hOpenOut.mem_nhds hNot] with t ht
      change (B0 (t / ((n : ℝ) + 1)) : ℝ) = 0
      refine image_eq_zero_of_notMem_tsupport ?_
      rw [B0.tsupport_eq]
      exact ht
    have hEvφ : φ n =ᶠ[𝓝 z] 0 := hEv.mono fun t ht => by simp [φ, ht]
    exact ⟨hEvφ.self_of_nhds, by rw [hEvφ.deriv_eq]; exact congrFun (deriv_const' (0 : ℝ)) z⟩
  have hφ_le (n : ℕ) (z : ℝ) : 0 ≤ φ n z ∧ φ n z ≤ screeningWeight br μ z₀ z := by
    refine ⟨mul_nonneg B0.nonneg (Real.exp_pos _).le, ?_⟩
    have hE_le : E_seq n z ≤ screeningWeight br μ z₀ z := by
      unfold E_seq screeningWeight naturalDistance
      rw [Real.exp_le_exp]
      have hSq : |naturalCoordinate br z₀ z| ≤ Real.sqrt (naturalCoordinate br z₀ z ^ 2 + ε_seq n ^ 2) := by
        rw [← Real.sqrt_sq_eq_abs]
        exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))
      exact mul_le_mul_of_nonpos_left hSq (neg_nonpos.mpr hμ.le)
    calc
      χ n z * E_seq n z ≤ 1 * E_seq n z := mul_le_mul_of_nonneg_right B0.le_one (Real.exp_pos _).le
      _ ≤ screeningWeight br μ z₀ z := by simpa using hE_le
  have hφ_deriv_le (n : ℕ) (z : ℝ) :
      |deriv (φ n) z| ≤ (Cχ + μ / m_b) * screeningWeight br μ z₀ z := by
    have hχD : HasDerivAt (χ n) (((n : ℝ) + 1)⁻¹ * deriv (B0 : ℝ → ℝ) (z / ((n : ℝ) + 1))) z := by
      have hB := ((B0.contDiff : ContDiff ℝ 1 (B0 : ℝ → ℝ)).differentiable one_ne_zero
        (z / ((n : ℝ) + 1))).hasDerivAt
      have hDiv : HasDerivAt (fun t : ℝ => t / ((n : ℝ) + 1)) (((n : ℝ) + 1)⁻¹) z := by
        simpa using (hasDerivAt_id z).div_const ((n : ℝ) + 1)
      change HasDerivAt (fun t : ℝ => (B0 : ℝ → ℝ) (t / ((n : ℝ) + 1))) _ z
      exact (hB.comp z hDiv).congr_deriv (mul_comm _ _)
    let r_z := Real.sqrt (naturalCoordinate br z₀ z ^ 2 + ε_seq n ^ 2)
    have hr_pos : 0 < r_z := Real.sqrt_pos.2 (by dsimp [ε_seq]; positivity)
    have hE_deriv : HasDerivAt (E_seq n)
        (-μ * (naturalCoordinate br z₀ z / r_z * (br z)⁻¹) * E_seq n z) z := by
      have hNat := hasDerivAt_naturalCoordinate hbr4.continuous hbrp z₀ z
      have hSq : HasDerivAt (fun t => naturalCoordinate br z₀ t ^ 2 + ε_seq n ^ 2)
          (2 * naturalCoordinate br z₀ z * (br z)⁻¹) z := by
        refine ((hNat.pow 2).add_const (ε_seq n ^ 2)).congr_deriv ?_
        norm_num
      have hRt := hSq.sqrt (by positivity)
      have hMul := hRt.const_mul (-μ)
      refine hMul.exp.congr_deriv ?_
      change Real.exp (-μ * r_z) * (-μ * (2 * naturalCoordinate br z₀ z * (br z)⁻¹ / (2 * r_z))) = _
      have hEqE : Real.exp (-μ * r_z) = E_seq n z := rfl
      rw [hEqE]
      field_simp [hr_pos.ne']
    have hProd := hχD.mul hE_deriv
    change |deriv (χ n * E_seq n) z| ≤ (Cχ + μ / m_b) * screeningWeight br μ z₀ z
    rw [hProd.deriv]
    have hB1 : |deriv (χ n) z| ≤ Cχ := by
      rw [hχD.deriv, abs_mul, abs_of_pos (by positivity : 0 < ((n : ℝ) + 1)⁻¹)]
      have hn1 : ((n : ℝ) + 1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
      calc
        ((n : ℝ) + 1)⁻¹ * |deriv (B0 : ℝ → ℝ) (z / ((n : ℝ) + 1))|
            ≤ 1 * Cχ := mul_le_mul hn1 (hB0_deriv _) (abs_nonneg _) zero_le_one
        _ = Cχ := one_mul _
    have hRatio : |naturalCoordinate br z₀ z / r_z| ≤ 1 := by
      rw [abs_div, abs_of_pos hr_pos, div_le_one hr_pos, ← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))
    have hE_bd : E_seq n z ≤ screeningWeight br μ z₀ z := by
      have := (hφ_le n z).2
      -- directly use `|d| ≤ r_z`
      unfold E_seq screeningWeight naturalDistance
      rw [Real.exp_le_exp]
      have hSq : |naturalCoordinate br z₀ z| ≤ r_z := by
        rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))
      exact mul_le_mul_of_nonpos_left hSq (neg_nonpos.mpr hμ.le)
    have hED_bd : |-μ * (naturalCoordinate br z₀ z / r_z * (br z)⁻¹) * E_seq n z| ≤
        (μ / m_b) * screeningWeight br μ z₀ z := by
      rw [abs_mul, abs_mul, abs_neg, abs_of_nonneg hμ.le, abs_mul,
        abs_of_pos (inv_pos.mpr (hbrp z)), abs_of_pos (Real.exp_pos _)]
      have hInv : (br z)⁻¹ ≤ m_b⁻¹ := inv_anti₀ hmb_pos (hm_min z)
      calc
        μ * (|naturalCoordinate br z₀ z / r_z| * (br z)⁻¹) * E_seq n z
            ≤ μ * (1 * m_b⁻¹) * screeningWeight br μ z₀ z :=
              mul_le_mul (mul_le_mul_of_nonneg_left (mul_le_mul hRatio hInv (inv_nonneg.mpr (hbrp z).le) zero_le_one) hμ.le)
                hE_bd (Real.exp_pos _).le (by positivity)
        _ = (μ / m_b) * screeningWeight br μ z₀ z := by ring
    calc
      |(((n : ℝ) + 1)⁻¹ * deriv (B0 : ℝ → ℝ) (z / ((n : ℝ) + 1))) * E_seq n z +
          χ n z * (-μ * (naturalCoordinate br z₀ z / r_z * (br z)⁻¹) * E_seq n z)|
          ≤ |((n : ℝ) + 1)⁻¹ * deriv (B0 : ℝ → ℝ) (z / ((n : ℝ) + 1))| * |E_seq n z| +
              |χ n z| * |-μ * (naturalCoordinate br z₀ z / r_z * (br z)⁻¹) * E_seq n z| := by
            have := abs_add_le
              ((((n : ℝ) + 1)⁻¹ * deriv (B0 : ℝ → ℝ) (z / ((n : ℝ) + 1))) * E_seq n z)
              (χ n z * (-μ * (naturalCoordinate br z₀ z / r_z * (br z)⁻¹) * E_seq n z))
            simpa only [abs_mul] using this
      _ ≤ Cχ * screeningWeight br μ z₀ z + 1 * ((μ / m_b) * screeningWeight br μ z₀ z) := by
            refine add_le_add
              (mul_le_mul (by simpa only [hχD.deriv] using hB1)
                (by rw [abs_of_pos (Real.exp_pos _)]; exact hE_bd) (abs_nonneg _) hCχ_pos.le)
              (mul_le_mul (by rw [abs_of_nonneg B0.nonneg]; exact B0.le_one) hED_bd (abs_nonneg _) zero_le_one)
      _ = (Cχ + μ / m_b) * screeningWeight br μ z₀ z := by ring
  have hφ_tend (z : ℝ) : Tendsto (fun n : ℕ => φ n z) atTop (𝓝 (screeningWeight br μ z₀ z)) := by
    have hχ_tend : ∀ᶠ n : ℕ in atTop, χ n z = 1 := by
      refine (Filter.eventually_atTop.2 ⟨Nat.ceil |z| + 1, fun n hn => ?_⟩)
      have hn' : |z| < (n : ℝ) + 1 := by
        have := Nat.le_of_lt (Nat.lt_of_ceil_lt (by omega : Nat.ceil |z| < n + 1))
        have hCeil : |z| ≤ (Nat.ceil |z| : ℝ) := Nat.le_ceil _
        have hLt : (Nat.ceil |z| : ℝ) < (n : ℝ) + 1 := by exact_mod_cast (by omega : Nat.ceil |z| < n + 1)
        exact hCeil.trans_lt hLt
      have hMem : z / ((n : ℝ) + 1) ∈ Metric.closedBall (0 : ℝ) B0.rIn := by
        rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, abs_div,
          abs_of_pos (by positivity : (0 : ℝ) < (n : ℝ) + 1)]
        exact (div_le_one (by positivity)).mpr hn'.le
      exact B0.one_of_mem_closedBall hMem
    have hε_tend : Tendsto (fun n : ℕ => ε_seq n) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hSqrt : Tendsto (fun n : ℕ => Real.sqrt (naturalCoordinate br z₀ z ^ 2 + ε_seq n ^ 2)) atTop
        (𝓝 (naturalDistance br z₀ z)) := by
      have h0 : Tendsto (fun n : ℕ => naturalCoordinate br z₀ z ^ 2 + ε_seq n ^ 2) atTop
          (𝓝 (naturalCoordinate br z₀ z ^ 2 + 0 ^ 2)) :=
        tendsto_const_nhds.add (hε_tend.pow 2)
      have h1 : Tendsto (fun n : ℕ => Real.sqrt (naturalCoordinate br z₀ z ^ 2 + ε_seq n ^ 2))
          atTop (𝓝 (Real.sqrt (naturalCoordinate br z₀ z ^ 2 + 0 ^ 2))) :=
        Real.continuous_sqrt.continuousAt.tendsto.comp h0
      simpa only [zero_mul, add_zero, pow_two, Real.sqrt_mul_self_eq_abs,
        AppB.ScreenedWeight.naturalDistance_eq_abs_naturalCoordinate] using h1
    have hE_tend : Tendsto (E_seq · z) atTop (𝓝 (screeningWeight br μ z₀ z)) :=
      (Real.continuous_exp.continuousAt.tendsto.comp (hSqrt.const_mul (-μ)))
    simpa only [one_mul] using
      ((tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1)).congr'
        (hχ_tend.mono fun n hn => hn.symm) |>.mul hE_tend)
  have hφ_deriv_tend {z : ℝ} (hz : z ≠ z₀) :
      Tendsto (fun n : ℕ => deriv (φ n) z) atTop (𝓝 (deriv (screeningWeight br μ z₀) z)) := by
    have hMono : StrictMono (naturalCoordinate br z₀) := strictMono_of_deriv_pos fun x => by
      rw [(hasDerivAt_naturalCoordinate hbr4.continuous hbrp z₀ x).deriv]; exact inv_pos.mpr (hbrp x)
    have hd_ne : naturalCoordinate br z₀ z ≠ 0 := by
      rw [show (0 : ℝ) = naturalCoordinate br z₀ z₀ by simp [naturalCoordinate] ]
      exact fun h => hz (hMono.injective h)
    have hχ_const : ∀ᶠ n : ℕ in atTop, χ n z = 1 ∧ deriv (χ n) z = 0 := by
      refine Filter.eventually_atTop.2 ⟨Nat.ceil |z| + 2, fun n hn => ?_⟩
      have hn' : |z| + 1 < (n : ℝ) + 1 := by
        have h1 : |z| ≤ (Nat.ceil |z| : ℝ) := Nat.le_ceil _
        have h2 : (Nat.ceil |z| : ℝ) + 1 < (n : ℝ) + 1 := by exact_mod_cast (by omega : Nat.ceil |z| + 1 < n + 1)
        linarith
      have hEv : χ n =ᶠ[𝓝 z] 1 := by
        have hOpen : IsOpen {t : ℝ | |t| < (n : ℝ) + 1} := isOpen_lt continuous_abs continuous_const
        have hzIn : z ∈ {t : ℝ | |t| < (n : ℝ) + 1} := (lt_add_one |z|).trans hn'
        filter_upwards [hOpen.mem_nhds hzIn] with t ht
        refine B0.one_of_mem_closedBall ?_
        rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, abs_div,
          abs_of_pos (by positivity : (0 : ℝ) < (n : ℝ) + 1)]
        exact (div_le_one (by positivity)).mpr ht.le
      exact ⟨hEv.self_of_nhds, by rw [hEv.deriv_eq]; exact congrFun (deriv_const' (1 : ℝ)) z⟩
    have hSign : Tendsto (fun n : ℕ => naturalCoordinate br z₀ z /
        Real.sqrt (naturalCoordinate br z₀ z ^ 2 + ε_seq n ^ 2)) atTop
        (𝓝 (if 0 < naturalCoordinate br z₀ z then 1 else -1)) := by
      have hε_tend : Tendsto (fun n : ℕ => ε_seq n) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      have hSqrt : Tendsto (fun n : ℕ => Real.sqrt (naturalCoordinate br z₀ z ^ 2 + ε_seq n ^ 2)) atTop
          (𝓝 |naturalCoordinate br z₀ z|) := by
        have h0 : Tendsto (fun n : ℕ => Real.sqrt (naturalCoordinate br z₀ z ^ 2 + ε_seq n ^ 2)) atTop
            (𝓝 (Real.sqrt (naturalCoordinate br z₀ z ^ 2 + (0 : ℝ) ^ 2))) :=
          Real.continuous_sqrt.continuousAt.tendsto.comp
            ((tendsto_const_nhds (x := naturalCoordinate br z₀ z ^ 2)).add (hε_tend.pow 2))
        rwa [zero_pow two_ne_zero, add_zero, Real.sqrt_sq_eq_abs] at h0
      have hDiv := (tendsto_const_nhds (x := naturalCoordinate br z₀ z)).div hSqrt (abs_ne_zero.mpr hd_ne)
      refine hDiv.trans_eq ?_
      split_ifs with hp
      · rw [abs_of_pos hp, div_self hd_ne]
      · rw [abs_of_neg (lt_of_le_of_ne (not_lt.mp hp) hd_ne), div_neg, div_self hd_ne]
    have hDerivSW : deriv (screeningWeight br μ z₀) z =
        -μ * ((if 0 < naturalCoordinate br z₀ z then (1 : ℝ) else -1) * (br z)⁻¹) *
          screeningWeight br μ z₀ z := by
      have hNat := hasDerivAt_naturalCoordinate hbr4.continuous hbrp z₀ z
      split_ifs with hp
      · have hEq : screeningWeight br μ z₀ =ᶠ[𝓝 z] fun x => Real.exp (-μ * naturalCoordinate br z₀ x) :=
          (hNat.continuousAt.eventually (lt_mem_nhds hp)).mono fun x hx => by
            simp [screeningWeight, AppB.ScreenedWeight.naturalDistance_eq_abs_naturalCoordinate, abs_of_pos hx]
        rw [hEq.deriv_eq, (hNat.const_mul (-μ)).exp.deriv]
        simp only [screeningWeight, AppB.ScreenedWeight.naturalDistance_eq_abs_naturalCoordinate, abs_of_pos hp]
        ring
      · have hNeg := lt_of_le_of_ne (not_lt.mp hp) hd_ne
        have hEq : screeningWeight br μ z₀ =ᶠ[𝓝 z] fun x => Real.exp (μ * naturalCoordinate br z₀ x) :=
          (hNat.continuousAt.eventually (gt_mem_nhds hNeg)).mono fun x hx => by
            simp [screeningWeight, AppB.ScreenedWeight.naturalDistance_eq_abs_naturalCoordinate, abs_of_neg hx]
        rw [hEq.deriv_eq, (hNat.const_mul μ).exp.deriv]
        simp only [screeningWeight, AppB.ScreenedWeight.naturalDistance_eq_abs_naturalCoordinate, abs_of_neg hNeg]
        ring
    have hE_tend : Tendsto (E_seq · z) atTop (𝓝 (screeningWeight br μ z₀ z)) := by
      have hε_tend : Tendsto (fun n : ℕ => ε_seq n) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      have hSqrt : Tendsto (fun n : ℕ => Real.sqrt (naturalCoordinate br z₀ z ^ 2 + ε_seq n ^ 2)) atTop
          (𝓝 (naturalDistance br z₀ z)) := by
        have h0 : Tendsto (fun n : ℕ => Real.sqrt (naturalCoordinate br z₀ z ^ 2 + ε_seq n ^ 2)) atTop
            (𝓝 (Real.sqrt (naturalCoordinate br z₀ z ^ 2 + (0 : ℝ) ^ 2))) :=
          Real.continuous_sqrt.continuousAt.tendsto.comp
            ((tendsto_const_nhds (x := naturalCoordinate br z₀ z ^ 2)).add (hε_tend.pow 2))
        rwa [zero_pow two_ne_zero, add_zero, Real.sqrt_sq_eq_abs,
          ← AppB.ScreenedWeight.naturalDistance_eq_abs_naturalCoordinate] at h0
      exact Real.continuous_exp.continuousAt.tendsto.comp (hSqrt.const_mul (-μ))
    have hDerivForm (n : ℕ) : deriv (φ n) z =
        deriv (χ n) z * E_seq n z +
          χ n z * (-μ * (naturalCoordinate br z₀ z /
            Real.sqrt (naturalCoordinate br z₀ z ^ 2 + ε_seq n ^ 2) * (br z)⁻¹) * E_seq n z) := by
      have hχDiff : DifferentiableAt ℝ (χ n) z :=
        ((B0.contDiff : ContDiff ℝ 1 (B0 : ℝ → ℝ)).comp
          (contDiff_id.div_const ((n : ℝ) + 1))).differentiable one_ne_zero z
      have hNat := hasDerivAt_naturalCoordinate hbr4.continuous hbrp z₀ z
      have hr_pos : 0 < Real.sqrt (naturalCoordinate br z₀ z ^ 2 + ε_seq n ^ 2) :=
        Real.sqrt_pos.2 (by dsimp [ε_seq]; positivity)
      have hSq : HasDerivAt (fun t => naturalCoordinate br z₀ t ^ 2 + ε_seq n ^ 2)
          (2 * naturalCoordinate br z₀ z * (br z)⁻¹) z := by
        refine ((hNat.pow 2).add_const (ε_seq n ^ 2)).congr_deriv ?_; norm_num
      have hE_d : HasDerivAt (E_seq n)
          (-μ * (naturalCoordinate br z₀ z /
            Real.sqrt (naturalCoordinate br z₀ z ^ 2 + ε_seq n ^ 2) * (br z)⁻¹) * E_seq n z) z := by
        refine (hSq.sqrt (by positivity)).const_mul (-μ) |>.exp.congr_deriv ?_
        change Real.exp (-μ * Real.sqrt (naturalCoordinate br z₀ z ^ 2 + ε_seq n ^ 2)) *
            (-μ * (2 * naturalCoordinate br z₀ z * (br z)⁻¹ /
              (2 * Real.sqrt (naturalCoordinate br z₀ z ^ 2 + ε_seq n ^ 2)))) = _
        have hEqE : Real.exp (-μ * Real.sqrt (naturalCoordinate br z₀ z ^ 2 + ε_seq n ^ 2)) =
            E_seq n z := rfl
        rw [hEqE]
        field_simp [hr_pos.ne']
      exact (hχDiff.hasDerivAt.mul hE_d).deriv
    rw [hDerivSW]
    have hT :=
      (((tendsto_const_nhds (x := (0 : ℝ))).congr' (hχ_const.mono fun n hn => hn.2.symm)).mul hE_tend).add
        (((tendsto_const_nhds (x := (1 : ℝ))).congr' (hχ_const.mono fun n hn => hn.1.symm)).mul
          (((hSign.mul (tendsto_const_nhds (x := (br z)⁻¹))).const_mul (-μ)).mul hE_tend))
    have hSimp := hT.congr' (Eventually.of_forall fun n => (hDerivForm n).symm)
    simpa only [zero_mul, one_mul, zero_add] using hSimp
  -- Weak identity for each `v_n = (φ n ∘ proj 2) • W`
  have hStep_n (n : ℕ) :
      2 * (∫ x in liftedTube b, φ n (x 2) * strainDensity (fderiv ℝ W x)) =
        (∫ x in liftedTube b, φ n (x 2) * ⟪compMomentumResidual br T_b x, W x⟫_ℝ) -
        (∫ q : ℝ × Real.Angle, φ n q.1 *
          ⟪compTractionResidual br T_b (wallPoint br q.2 q.1), W (wallPoint br q.2 q.1)⟫_ℝ ∂globalWallMeasure br) -
        (∫ x in liftedTube b, deriv (φ n) (x 2) *
          ⟪axialStressColumn Q (fun y => fderiv ℝ W y) x, W x⟫_ℝ) := by
    let v_n : Cartesian → Cartesian := AppB.ScreenedWeakBalance.screenedTest (φ n) 0 W
    have hv_eq (x : Cartesian) : v_n x = φ n (x 2) • W x := by
      simp [v_n, AppB.ScreenedWeakBalance.screenedTest, AppB.ScreenedWeakBalance.comovingField_eq]
    have hv_cd : ContDiffOn ℝ 1 v_n (liftedClosedTube b) := by
      have hv_fun : v_n = fun x => φ n (x 2) • W x := funext hv_eq
      rw [hv_fun]
      exact (((hφ_cd n).comp (EuclideanSpace.proj 2 : Cartesian →L[ℝ] ℝ).contDiff).contDiffOn).smul hW1
    have hv_supp : ∀ x ∈ liftedClosedTube b, x 2 ∉ Ioo (-R_seq n) (R_seq n) → v_n x = 0 := by
      intro x _ hx
      simp [hv_eq x, (hφ_supp n (x 2) hx).1]
    have hWeak := diff_weak_compact hh hp hs Z ρ hρ (by dsimp [R_seq]; linarith) hv_cd hv_supp
    have hPair_n (x : Cartesian) (hx : x ∈ rampSlab br (Ioo (-R_seq n) (R_seq n))) :
        frobeniusPairing (stress 1 (Q x) (fderiv ℝ W x)) (fderiv ℝ v_n x) =
          2 * (φ n (x 2) * strainDensity (fderiv ℝ W x)) +
            deriv (φ n) (x 2) * ⟪axialStressColumn Q (fun y => fderiv ℝ W y) x, W x⟫_ℝ := by
      have hxTube : x ∈ liftedTube b := by rw [mem_liftedTube_iff hbp]; exact hx.2
      have hd1 : DifferentiableAt ℝ (liftField L' u_b) x :=
        ((hFrame.velocityInterior.of_le (by norm_num)).contDiffAt (hOpenU.mem_nhds hxTube)).differentiableAt one_ne_zero
      have hd2 : DifferentiableAt ℝ (compVelocity br T_b) x := hv2_comp.differentiable (by decide) x
      have hWDiff : HasFDerivAt W (fderiv ℝ W x) x := (hd1.sub hd2).hasFDerivAt
      have hDv := AppB.ScreenedWeakBalance.hasFDerivAt_screenedTest (a := 0)
        (((hφ_cd n).differentiable one_ne_zero (x 2))) hWDiff
      rw [hDv.fderiv]
      have hDivW : divergenceOf (fderiv ℝ W x) = 0 := by
        have hWfd : fderiv ℝ W x = fderiv ℝ (liftField L' u_b) x - fderiv ℝ (compVelocity br T_b) x :=
          fderiv_sub hd1 hd2
        rw [hWfd]
        have hdiv1 : divergenceOf (fderiv ℝ (liftField L' u_b) x) = 0 := by
          have hIncomp : divergenceOf (fderivWithin ℝ (liftField L' u_b) (liftedTube b) x) = 0 :=
            hFrame.incompressible x hxTube
          rwa [fderivWithin_of_isOpen hOpenU hxTube] at hIncomp
        have hdiv2 : divergenceOf (fderiv ℝ (compVelocity br T_b) x) = 0 := div_compVelocity T_b hbr4 hbrp x
        have hdivSub (A B : Cartesian →L[ℝ] Cartesian) :
            divergenceOf (A - B) = divergenceOf A - divergenceOf B := by
          unfold divergenceOf; simp [Finset.sum_sub_distrib]
        rw [hdivSub, hdiv1, hdiv2, sub_zero]
      have hPair := AppB.ScreenedWeakBalance.stress_pairing_screenedTestGradient (φ n) 0 W Q
        (fun y => fderiv ℝ W y) x hDivW
      simp only [zero_mul, sub_zero, AppB.ScreenedWeakBalance.comovingField_eq, zero_smul] at hPair
      exact hPair
    have hSlab : rampSlab br (Ioo (-R_seq n) (R_seq n)) ⊆ liftedTube b := fun x hx => by
      rw [mem_liftedTube_iff hbp]; exact hx.2
    have hMeasSlab : MeasurableSet (rampSlab br (Ioo (-R_seq n) (R_seq n))) :=
      AppC.Lemma02RampCancellation.measurableSet_rampSlab hbr4.continuous.measurable measurableSet_Ioo
    have hExtBulk : ∀ {G : Cartesian → ℝ} (hGInt : IntegrableOn G (liftedTube b))
        (hGSupp : ∀ x ∈ liftedTube b, x 2 ∉ Ioo (-R_seq n) (R_seq n) → G x = 0),
        (∫ x in rampSlab br (Ioo (-R_seq n) (R_seq n)), G x) = ∫ x in liftedTube b, G x := by
      intro G _hGInt hGSupp
      rw [← integral_indicator hMeasSlab, ← integral_indicator hOpenU.measurableSet]
      congr 1; ext x
      by_cases hx : x ∈ liftedTube b
      · by_cases h2 : x 2 ∈ Ioo (-R_seq n) (R_seq n)
        · have hxs : x ∈ rampSlab br (Ioo (-R_seq n) (R_seq n)) :=
            ⟨h2, (mem_liftedTube_iff hbp).mp hx⟩
          rw [Set.indicator_of_mem hxs, Set.indicator_of_mem hx]
        · have hxs : x ∉ rampSlab br (Ioo (-R_seq n) (R_seq n)) := fun h => h2 h.1
          rw [Set.indicator_of_notMem hxs, Set.indicator_of_mem hx, hGSupp x hx h2]
      · have hxs : x ∉ rampSlab br (Ioo (-R_seq n) (R_seq n)) := fun h => hx (hSlab h)
        rw [Set.indicator_of_notMem hxs, Set.indicator_of_notMem hx]
    have hDW_openCont : ContinuousOn (fun x => fderiv ℝ W x) (liftedTube b) :=
      (hDWClCont.mono hSubU).congr fun x hx => by
        rw [← fderivWithin_of_isOpen hOpenU hx,
          ← fderivWithin_subset hSubU (hOpenU.uniqueDiffWithinAt hx)
            (hW1.differentiableOn one_ne_zero _ (hSubU hx))]
    have hStrainCont : ContinuousOn (fun x => strainDensity (fderiv ℝ W x)) (liftedTube b) := by
      unfold strainDensity gradientDensity
      exact continuousOn_finsetSum Finset.univ fun j _ =>
        ((strainCLM.continuous.comp_continuousOn hDW_openCont).clm_apply continuousOn_const).norm.pow 2
    have hAxStressCont : ContinuousOn (fun x => axialStressColumn Q (fun y => fderiv ℝ W y) x) (liftedTube b) :=
      (hStressCont.mono hSubU |>.congr fun x hx => by
        dsimp only
        rw [← fderivWithin_of_isOpen hOpenU hx,
          ← fderivWithin_subset hSubU (hOpenU.uniqueDiffWithinAt hx)
            (hW1.differentiableOn one_ne_zero _ (hSubU hx))]).clm_apply continuousOn_const
    have hDom2_int : IntegrableOn (fun x => Cf * (Cw + |a|) *
        (screeningWeight br μ z₀ (x 2) * (1 + |x 2|))) (liftedTube b) :=
      integrableOn_liftedTube_of_screeningWeight (z₀ := z₀) (C_F := Cf * (Cw + |a|))
        hbr4.continuous hbp hmb_pos hHb_pos hB_band hμ
        (mul_nonneg (le_max_right _ _) (by positivity))
        ((continuous_const.mul ((hScrCont.comp (EuclideanSpace.proj 2).continuous).mul
          (continuous_const.add (continuous_abs.comp (EuclideanSpace.proj 2).continuous)))).continuousOn.aestronglyMeasurable
          hOpenU.measurableSet)
        fun x _ => le_of_eq (Real.norm_of_nonneg (show 0 ≤ Cf * (Cw + |a|) *
          (screeningWeight br μ z₀ (x 2) * (1 + |x 2|)) from
          mul_nonneg (mul_nonneg (le_max_right _ _) (by positivity))
            (mul_nonneg (Real.exp_pos _).le (by positivity))))
    have hDom4_int : IntegrableOn (fun x => (Cχ + μ / m_b) * (Cs * (Cw + |a|)) *
        (screeningWeight br μ z₀ (x 2) * (1 + |x 2|))) (liftedTube b) :=
      integrableOn_liftedTube_of_screeningWeight (z₀ := z₀) (C_F := (Cχ + μ / m_b) * (Cs * (Cw + |a|)))
        hbr4.continuous hbp hmb_pos hHb_pos hB_band hμ
        (mul_nonneg (by positivity) (mul_nonneg (le_max_right _ _) (by positivity)))
        ((continuous_const.mul ((hScrCont.comp (EuclideanSpace.proj 2).continuous).mul
          (continuous_const.add (continuous_abs.comp (EuclideanSpace.proj 2).continuous)))).continuousOn.aestronglyMeasurable
          hOpenU.measurableSet)
        fun x _ => le_of_eq (Real.norm_of_nonneg (show 0 ≤ (Cχ + μ / m_b) * (Cs * (Cw + |a|)) *
          (screeningWeight br μ z₀ (x 2) * (1 + |x 2|)) from
          mul_nonneg (mul_nonneg (by positivity) (mul_nonneg (le_max_right _ _) (by positivity)))
            (mul_nonneg (Real.exp_pos _).le (by positivity))))
    have hInt1_n : IntegrableOn (fun x => φ n (x 2) * strainDensity (fderiv ℝ W x)) (liftedTube b) :=
      hInt1.mono'
        (((hφ_cd n).continuous.comp (EuclideanSpace.proj 2).continuous).continuousOn.mul
          hStrainCont |>.aestronglyMeasurable hOpenU.measurableSet)
        (Eventually.of_forall fun x => by
          rw [norm_mul, Real.norm_of_nonneg (hφ_le n (x 2)).1,
            Real.norm_of_nonneg (AppC.Lemma02Stress.strainDensity_nonneg _)]
          exact mul_le_mul_of_nonneg_right (hφ_le n (x 2)).2 (AppC.Lemma02Stress.strainDensity_nonneg _))
    have hInt2_n : IntegrableOn (fun x => φ n (x 2) * ⟪compMomentumResidual br T_b x, W x⟫_ℝ) (liftedTube b) :=
      hDom2_int.mono'
        ((((hφ_cd n).continuous.comp (EuclideanSpace.proj 2).continuous).continuousOn.mul
          (hMomCont.continuousOn.inner (hW1.continuousOn.mono hSubU))).aestronglyMeasurable hOpenU.measurableSet)
        (ae_restrict_of_forall_mem hOpenU.measurableSet fun x hx => by
          rw [norm_mul, Real.norm_of_nonneg (hφ_le n (x 2)).1]
          have hInn := (abs_real_inner_le_norm (compMomentumResidual br T_b x) (W x)).trans
            (mul_le_mul (hF_bd x (hSubU hx)) (hW_lin_bd x (hSubU hx)) (norm_nonneg _) (le_max_right _ _))
          calc
            φ n (x 2) * ‖⟪compMomentumResidual br T_b x, W x⟫_ℝ‖
                ≤ screeningWeight br μ z₀ (x 2) * (Cf * ((Cw + |a|) * (1 + |x 2|))) :=
                  mul_le_mul (hφ_le n (x 2)).2 hInn (norm_nonneg _) (Real.exp_pos _).le
            _ = Cf * (Cw + |a|) * (screeningWeight br μ z₀ (x 2) * (1 + |x 2|)) := by ring)
    have hInt4_n : IntegrableOn (fun x => deriv (φ n) (x 2) *
        ⟪axialStressColumn Q (fun y => fderiv ℝ W y) x, W x⟫_ℝ) (liftedTube b) :=
      hDom4_int.mono'
        ((((((hφ_cd n).continuous_deriv_one).comp (EuclideanSpace.proj 2).continuous).continuousOn).mul
          (hAxStressCont.inner (hW1.continuousOn.mono hSubU))).aestronglyMeasurable hOpenU.measurableSet)
        (ae_restrict_of_forall_mem hOpenU.measurableSet fun x hx => by
          rw [norm_mul, Real.norm_eq_abs]
          have hS1 : ‖axialStressColumn Q (fun y => fderiv ℝ W y) x‖ ≤ Cs := by
            have hfd : fderiv ℝ W x = fderivWithin ℝ W (liftedClosedTube b) x := by
              rw [← fderivWithin_of_isOpen hOpenU hx,
                ← fderivWithin_subset hSubU (hOpenU.uniqueDiffWithinAt hx)
                  (hW1.differentiableOn one_ne_zero _ (hSubU hx))]
            have hNorm1 : ‖(EuclideanSpace.single (2 : Fin 3) (1 : ℝ) : Cartesian)‖ = 1 := by
              rw [PiLp.norm_single]; norm_num
            rw [show axialStressColumn Q (fun y => fderiv ℝ W y) x =
              (stress 1 (Q x) (fderiv ℝ W x)) (EuclideanSpace.single 2 1) from rfl, hfd]
            exact ((stress 1 (Q x) (fderivWithin ℝ W (liftedClosedTube b) x)).le_opNorm _).trans
              (by rw [hNorm1, mul_one]; exact hS_bd x (hSubU hx))
          have hInn := (abs_real_inner_le_norm (axialStressColumn Q (fun y => fderiv ℝ W y) x) (W x)).trans
            (mul_le_mul hS1 (hW_lin_bd x (hSubU hx)) (norm_nonneg _) (le_max_right _ _))
          calc
            |deriv (φ n) (x 2)| * ‖⟪axialStressColumn Q (fun y => fderiv ℝ W y) x, W x⟫_ℝ‖
                ≤ ((Cχ + μ / m_b) * screeningWeight br μ z₀ (x 2)) * (Cs * ((Cw + |a|) * (1 + |x 2|))) :=
                  mul_le_mul (hφ_deriv_le n (x 2)) hInn (norm_nonneg _) (mul_nonneg (by positivity) (Real.exp_pos _).le)
            _ = (Cχ + μ / m_b) * (Cs * (Cw + |a|)) * (screeningWeight br μ z₀ (x 2) * (1 + |x 2|)) := by ring)
    have hInt3_n : Integrable (fun q : ℝ × Real.Angle => φ n q.1 *
        ⟪compTractionResidual br T_b (wallPoint br q.2 q.1), W (wallPoint br q.2 q.1)⟫_ℝ) (globalWallMeasure br) := by
      have hContW3 : Continuous (fun q : ℝ × Real.Angle =>
          φ n q.1 * ⟪compTractionResidual br T_b (wallPoint br q.2 q.1), W (wallPoint br q.2 q.1)⟫_ℝ) :=
        ((hφ_cd n).continuous.comp continuous_fst).mul (hTrCont.inner
          (hW1.continuousOn.comp_continuous (AppB.Lemma01LateralMeasure.continuous_wallPoint hbr4.continuous) hWallMeas))
      refine hInt3.norm.mono' hContW3.aestronglyMeasurable ?_
      -- Use absolute bound from `screeningWeight` since `φ n q.1 ≤ screeningWeight br μ z₀ q.1`
      exact Eventually.of_forall fun q => by
        rw [norm_mul, Real.norm_of_nonneg (hφ_le n q.1).1, norm_mul,
          Real.norm_of_nonneg (show 0 ≤ screeningWeight br μ z₀ q.1 from (Real.exp_pos _).le)]
        exact mul_le_mul_of_nonneg_right (hφ_le n q.1).2 (norm_nonneg _)
    have hExt1 : (∫ x in rampSlab br (Ioo (-R_seq n) (R_seq n)),
        φ n (x 2) * strainDensity (fderiv ℝ W x)) =
        ∫ x in liftedTube b, φ n (x 2) * strainDensity (fderiv ℝ W x) :=
      hExtBulk hInt1_n fun x _ hx => by simp [(hφ_supp n (x 2) hx).1]
    have hExt2 : (∫ x in rampSlab br (Ioo (-R_seq n) (R_seq n)),
        φ n (x 2) * ⟪compMomentumResidual br T_b x, W x⟫_ℝ) =
        ∫ x in liftedTube b, φ n (x 2) * ⟪compMomentumResidual br T_b x, W x⟫_ℝ :=
      hExtBulk hInt2_n fun x _ hx => by simp [(hφ_supp n (x 2) hx).1]
    have hExt4 : (∫ x in rampSlab br (Ioo (-R_seq n) (R_seq n)),
        deriv (φ n) (x 2) * ⟪axialStressColumn Q (fun y => fderiv ℝ W y) x, W x⟫_ℝ) =
        ∫ x in liftedTube b, deriv (φ n) (x 2) *
          ⟪axialStressColumn Q (fun y => fderiv ℝ W y) x, W x⟫_ℝ :=
      hExtBulk hInt4_n fun x _ hx => by simp [(hφ_supp n (x 2) hx).2]
    have hExt3 : (∫ q in Ioo (-R_seq n) (R_seq n) ×ˢ univ,
        φ n q.1 * ⟪compTractionResidual br T_b (wallPoint br q.2 q.1),
          W (wallPoint br q.2 q.1)⟫_ℝ ∂globalWallMeasure br) =
        ∫ q : ℝ × Real.Angle, φ n q.1 *
          ⟪compTractionResidual br T_b (wallPoint br q.2 q.1),
            W (wallPoint br q.2 q.1)⟫_ℝ ∂globalWallMeasure br := by
      refine setIntegral_eq_integral_of_forall_compl_eq_zero fun q hq => ?_
      have hq1 : q.1 ∉ Ioo (-R_seq n) (R_seq n) := fun h => hq ⟨h, trivial⟩
      simp [(hφ_supp n q.1 hq1).1]
    have hLHS_n :
        (∫ x in rampSlab br (Ioo (-R_seq n) (R_seq n)),
          frobeniusPairing (stress 1 (Q x) (fderiv ℝ W x)) (fderiv ℝ v_n x)) =
          2 * (∫ x in liftedTube b, φ n (x 2) * strainDensity (fderiv ℝ W x)) +
            ∫ x in liftedTube b, deriv (φ n) (x 2) *
              ⟪axialStressColumn Q (fun y => fderiv ℝ W y) x, W x⟫_ℝ := by
      rw [setIntegral_congr_fun hMeasSlab hPair_n,
        integral_add ((hInt1_n.mono_set hSlab).const_mul 2) (hInt4_n.mono_set hSlab),
        integral_const_mul, hExt1, hExt4]
    have hBulk_n :
        (∫ x in rampSlab br (Ioo (-R_seq n) (R_seq n)),
          ⟪compMomentumResidual br T_b x, v_n x⟫_ℝ) =
          ∫ x in liftedTube b, φ n (x 2) * ⟪compMomentumResidual br T_b x, W x⟫_ℝ := by
      have hEqFun : ∀ x, ⟪compMomentumResidual br T_b x, v_n x⟫_ℝ =
          φ n (x 2) * ⟪compMomentumResidual br T_b x, W x⟫_ℝ := fun x => by
        simp [hv_eq x, real_inner_smul_right]
      simp_rw [hEqFun]
      exact hExt2
    have hWall_n :
        (∫ q in Ioo (-R_seq n) (R_seq n) ×ˢ univ,
          ⟪compTractionResidual br T_b (wallPoint br q.2 q.1),
            v_n (wallPoint br q.2 q.1)⟫_ℝ ∂globalWallMeasure br) =
          ∫ q : ℝ × Real.Angle, φ n q.1 *
            ⟪compTractionResidual br T_b (wallPoint br q.2 q.1),
              W (wallPoint br q.2 q.1)⟫_ℝ ∂globalWallMeasure br := by
      have hEqFun : ∀ q : ℝ × Real.Angle,
          ⟪compTractionResidual br T_b (wallPoint br q.2 q.1), v_n (wallPoint br q.2 q.1)⟫_ℝ =
            φ n q.1 * ⟪compTractionResidual br T_b (wallPoint br q.2 q.1),
              W (wallPoint br q.2 q.1)⟫_ℝ := fun q => by
        simp [hv_eq _, hWallAx q, real_inner_smul_right]
      simp_rw [hEqFun]
      exact hExt3
    have hWeak' :
        (∫ x in rampSlab br (Ioo (-R_seq n) (R_seq n)),
          frobeniusPairing (stress 1 (Q x) (fderiv ℝ W x)) (fderiv ℝ v_n x)) =
          (∫ x in rampSlab br (Ioo (-R_seq n) (R_seq n)), ⟪compMomentumResidual br T_b x, v_n x⟫_ℝ) -
            (∫ q in Ioo (-R_seq n) (R_seq n) ×ˢ univ,
              ⟪compTractionResidual br T_b (wallPoint br q.2 q.1),
                v_n (wallPoint br q.2 q.1)⟫_ℝ ∂globalWallMeasure br) := hWeak
    rw [hLHS_n, hBulk_n, hWall_n] at hWeak'
    linarith
  -- Dominated convergence for the 4 integrals
  have hDW_openCont : ContinuousOn (fun x => fderiv ℝ W x) (liftedTube b) :=
    (hDWClCont.mono hSubU).congr fun x hx => by
      rw [← fderivWithin_of_isOpen hOpenU hx,
        ← fderivWithin_subset hSubU (hOpenU.uniqueDiffWithinAt hx)
          (hW1.differentiableOn one_ne_zero _ (hSubU hx))]
  have hStrainCont : ContinuousOn (fun x => strainDensity (fderiv ℝ W x)) (liftedTube b) := by
    unfold strainDensity gradientDensity
    exact continuousOn_finsetSum Finset.univ fun j _ =>
      ((strainCLM.continuous.comp_continuousOn hDW_openCont).clm_apply continuousOn_const).norm.pow 2
  have hAxStressCont : ContinuousOn (fun x => axialStressColumn Q (fun y => fderiv ℝ W y) x) (liftedTube b) :=
    (hStressCont.mono hSubU |>.congr fun x hx => by
      dsimp only
      rw [← fderivWithin_of_isOpen hOpenU hx,
        ← fderivWithin_subset hSubU (hOpenU.uniqueDiffWithinAt hx)
          (hW1.differentiableOn one_ne_zero _ (hSubU hx))]).clm_apply continuousOn_const
  have hDom2_int : IntegrableOn (fun x => Cf * (Cw + |a|) *
      (screeningWeight br μ z₀ (x 2) * (1 + |x 2|))) (liftedTube b) :=
    integrableOn_liftedTube_of_screeningWeight (z₀ := z₀) (C_F := Cf * (Cw + |a|))
      hbr4.continuous hbp hmb_pos hHb_pos hB_band hμ
      (mul_nonneg (le_max_right _ _) (by positivity))
      ((continuous_const.mul ((hScrCont.comp (EuclideanSpace.proj 2).continuous).mul
        (continuous_const.add (continuous_abs.comp (EuclideanSpace.proj 2).continuous)))).continuousOn.aestronglyMeasurable
        hOpenU.measurableSet)
      fun x _ => le_of_eq (Real.norm_of_nonneg (show 0 ≤ Cf * (Cw + |a|) *
        (screeningWeight br μ z₀ (x 2) * (1 + |x 2|)) from
        mul_nonneg (mul_nonneg (le_max_right _ _) (by positivity))
          (mul_nonneg (Real.exp_pos _).le (by positivity))))
  have hDom4_int : IntegrableOn (fun x => (Cχ + μ / m_b) * (Cs * (Cw + |a|)) *
      (screeningWeight br μ z₀ (x 2) * (1 + |x 2|))) (liftedTube b) :=
    integrableOn_liftedTube_of_screeningWeight (z₀ := z₀) (C_F := (Cχ + μ / m_b) * (Cs * (Cw + |a|)))
      hbr4.continuous hbp hmb_pos hHb_pos hB_band hμ
      (mul_nonneg (by positivity) (mul_nonneg (le_max_right _ _) (by positivity)))
      ((continuous_const.mul ((hScrCont.comp (EuclideanSpace.proj 2).continuous).mul
        (continuous_const.add (continuous_abs.comp (EuclideanSpace.proj 2).continuous)))).continuousOn.aestronglyMeasurable
        hOpenU.measurableSet)
      fun x _ => le_of_eq (Real.norm_of_nonneg (show 0 ≤ (Cχ + μ / m_b) * (Cs * (Cw + |a|)) *
        (screeningWeight br μ z₀ (x 2) * (1 + |x 2|)) from
        mul_nonneg (mul_nonneg (by positivity) (mul_nonneg (le_max_right _ _) (by positivity)))
          (mul_nonneg (Real.exp_pos _).le (by positivity))))
  have hLim1 : Tendsto (fun n : ℕ => 2 * (∫ x in liftedTube b, φ n (x 2) * strainDensity (fderiv ℝ W x)))
      atTop (𝓝 (2 * (∫ x in liftedTube b, screeningWeight br μ z₀ (x 2) * strainDensity (fderiv ℝ W x)))) := by
    refine tendsto_const_nhds.mul ?_
    refine tendsto_integral_of_dominated_convergence
      (fun x => screeningWeight br μ z₀ (x 2) * strainDensity (fderiv ℝ W x)) ?_ hInt1 ?_ ?_
    · intro n
      exact (((hφ_cd n).continuous.comp (EuclideanSpace.proj 2).continuous).continuousOn.mul
        hStrainCont).aestronglyMeasurable hOpenU.measurableSet
    · intro n
      filter_upwards with x
      rw [norm_mul, Real.norm_of_nonneg (hφ_le n (x 2)).1,
        Real.norm_of_nonneg (AppC.Lemma02Stress.strainDensity_nonneg _)]
      exact mul_le_mul_of_nonneg_right (hφ_le n (x 2)).2 (AppC.Lemma02Stress.strainDensity_nonneg _)
    · filter_upwards with x
      exact (hφ_tend (x 2)).mul tendsto_const_nhds
  have hLim2 : Tendsto (fun n : ℕ => ∫ x in liftedTube b, φ n (x 2) * ⟪compMomentumResidual br T_b x, W x⟫_ℝ)
      atTop (𝓝 (∫ x in liftedTube b, screeningWeight br μ z₀ (x 2) * ⟪compMomentumResidual br T_b x, W x⟫_ℝ)) := by
    refine tendsto_integral_of_dominated_convergence
      (fun x => Cf * (Cw + |a|) * (screeningWeight br μ z₀ (x 2) * (1 + |x 2|))) ?_ hDom2_int ?_ ?_
    · intro n
      exact (((hφ_cd n).continuous.comp (EuclideanSpace.proj 2).continuous).continuousOn.mul
        (hMomCont.continuousOn.inner (hW1.continuousOn.mono hSubU))).aestronglyMeasurable hOpenU.measurableSet
    · intro n
      filter_upwards [ae_restrict_mem hOpenU.measurableSet] with x hx
      rw [norm_mul, Real.norm_of_nonneg (hφ_le n (x 2)).1]
      have hInn := (abs_real_inner_le_norm (compMomentumResidual br T_b x) (W x)).trans
        (mul_le_mul (hF_bd x (hSubU hx)) (hW_lin_bd x (hSubU hx)) (norm_nonneg _) (le_max_right _ _))
      calc
        φ n (x 2) * ‖⟪compMomentumResidual br T_b x, W x⟫_ℝ‖
            ≤ screeningWeight br μ z₀ (x 2) * (Cf * ((Cw + |a|) * (1 + |x 2|))) :=
              mul_le_mul (hφ_le n (x 2)).2 hInn (norm_nonneg _) (Real.exp_pos _).le
        _ = Cf * (Cw + |a|) * (screeningWeight br μ z₀ (x 2) * (1 + |x 2|)) := by ring
    · filter_upwards with x
      exact (hφ_tend (x 2)).mul tendsto_const_nhds
  have hLim3 : Tendsto (fun n : ℕ => ∫ q : ℝ × Real.Angle, φ n q.1 *
      ⟪compTractionResidual br T_b (wallPoint br q.2 q.1), W (wallPoint br q.2 q.1)⟫_ℝ ∂globalWallMeasure br)
      atTop (𝓝 (∫ q : ℝ × Real.Angle, screeningWeight br μ z₀ q.1 *
        ⟪compTractionResidual br T_b (wallPoint br q.2 q.1), W (wallPoint br q.2 q.1)⟫_ℝ ∂globalWallMeasure br)) := by
    refine tendsto_integral_of_dominated_convergence
      (fun q => screeningWeight br μ z₀ q.1 *
        ‖⟪compTractionResidual br T_b (wallPoint br q.2 q.1), W (wallPoint br q.2 q.1)⟫_ℝ‖) ?_ ?_ ?_ ?_
    · intro n
      have hContW3 : Continuous (fun q : ℝ × Real.Angle =>
          φ n q.1 * ⟪compTractionResidual br T_b (wallPoint br q.2 q.1), W (wallPoint br q.2 q.1)⟫_ℝ) :=
        ((hφ_cd n).continuous.comp continuous_fst).mul (hTrCont.inner
          (hW1.continuousOn.comp_continuous (AppB.Lemma01LateralMeasure.continuous_wallPoint hbr4.continuous) hWallMeas))
      exact hContW3.aestronglyMeasurable
    · exact hInt3.norm.congr (Eventually.of_forall fun q => by
        dsimp only
        rw [norm_mul, Real.norm_of_nonneg (show 0 ≤ screeningWeight br μ z₀ q.1 from (Real.exp_pos _).le)])
    · intro n
      filter_upwards with q
      rw [norm_mul, Real.norm_of_nonneg (hφ_le n q.1).1]
      exact mul_le_mul_of_nonneg_right (hφ_le n q.1).2 (norm_nonneg _)
    · filter_upwards with q
      exact (hφ_tend q.1).mul tendsto_const_nhds
  have hLim4 : Tendsto (fun n : ℕ => ∫ x in liftedTube b, deriv (φ n) (x 2) *
      ⟪axialStressColumn Q (fun y => fderiv ℝ W y) x, W x⟫_ℝ)
      atTop (𝓝 (∫ x in liftedTube b, deriv (screeningWeight br μ z₀) (x 2) *
        ⟪axialStressColumn Q (fun y => fderiv ℝ W y) x, W x⟫_ℝ)) := by
    refine tendsto_integral_of_dominated_convergence
      (fun x => (Cχ + μ / m_b) * (Cs * (Cw + |a|)) * (screeningWeight br μ z₀ (x 2) * (1 + |x 2|)))
      ?_ hDom4_int ?_ ?_
    · intro n
      exact (((((hφ_cd n).continuous_deriv_one).comp (EuclideanSpace.proj 2).continuous).continuousOn).mul
        (hAxStressCont.inner (hW1.continuousOn.mono hSubU))).aestronglyMeasurable hOpenU.measurableSet
    · intro n
      filter_upwards [ae_restrict_mem hOpenU.measurableSet] with x hx
      rw [norm_mul, Real.norm_eq_abs]
      have hS1 : ‖axialStressColumn Q (fun y => fderiv ℝ W y) x‖ ≤ Cs := by
        have hfd : fderiv ℝ W x = fderivWithin ℝ W (liftedClosedTube b) x := by
          rw [← fderivWithin_of_isOpen hOpenU hx,
            ← fderivWithin_subset hSubU (hOpenU.uniqueDiffWithinAt hx)
              (hW1.differentiableOn one_ne_zero _ (hSubU hx))]
        have hNorm1 : ‖(EuclideanSpace.single (2 : Fin 3) (1 : ℝ) : Cartesian)‖ = 1 := by
          rw [PiLp.norm_single]; norm_num
        rw [show axialStressColumn Q (fun y => fderiv ℝ W y) x =
          (stress 1 (Q x) (fderiv ℝ W x)) (EuclideanSpace.single 2 1) from rfl, hfd]
        exact ((stress 1 (Q x) (fderivWithin ℝ W (liftedClosedTube b) x)).le_opNorm _).trans
          (by rw [hNorm1, mul_one]; exact hS_bd x (hSubU hx))
      have hInn := (abs_real_inner_le_norm (axialStressColumn Q (fun y => fderiv ℝ W y) x) (W x)).trans
        (mul_le_mul hS1 (hW_lin_bd x (hSubU hx)) (norm_nonneg _) (le_max_right _ _))
      calc
        |deriv (φ n) (x 2)| * ‖⟪axialStressColumn Q (fun y => fderiv ℝ W y) x, W x⟫_ℝ‖
            ≤ ((Cχ + μ / m_b) * screeningWeight br μ z₀ (x 2)) * (Cs * ((Cw + |a|) * (1 + |x 2|))) :=
              mul_le_mul (hφ_deriv_le n (x 2)) hInn (norm_nonneg _) (mul_nonneg (by positivity) (Real.exp_pos _).le)
        _ = (Cχ + μ / m_b) * (Cs * (Cw + |a|)) * (screeningWeight br μ z₀ (x 2) * (1 + |x 2|)) := by ring
    · filter_upwards [ae_restrict_of_ae (AppC.Lemma02RampCancellation.ae_axial_ne z₀)] with x hx
      exact (hφ_deriv_tend hx).mul tendsto_const_nhds
  exact ⟨hInt1, hInt2, hInt3, hInt4,
    tendsto_nhds_unique (hLim1.congr fun n => hStep_n n) ((hLim2.sub hLim3).sub hLim4)⟩

end

end DropFormation.Manuscript.AppF.Lemma03WeakBalance

