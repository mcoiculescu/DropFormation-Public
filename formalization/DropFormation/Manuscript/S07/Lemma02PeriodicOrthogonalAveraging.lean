import DropFormation.Manuscript.S07.Lemma02HaarAverage
import DropFormation.Manuscript.S07.Lemma02PeriodicBulkAction
import DropFormation.Manuscript.S07.Lemma02PeriodicOrthogonalWeakTraction
import DropFormation.Manuscript.S07.Lemma02PeriodicWallTraceAction

/-!
The physical velocity and pressure averages are the Haar averages of the
quotient actions. Divergence intertwines the two averages, and the axial
integral, viscous stress form and equivariant loads have the required
invariance identities.
-/

namespace DropFormation.Manuscript.S07.Lemma02PeriodicOrthogonalAveraging

open Function MeasureTheory Set
open AppA.Lemma01JetIdentity AppA.Lemma01PeriodicAxialMode AppA.Lemma01PeriodicFullInverse
open AppA.Lemma01PeriodicGraph AppA.Lemma01PeriodicH1Graph AppA.Lemma01PeriodicInverse
open AppA.Lemma01ZeroTraceGraph
open AppB.Lemma01OrthogonalAction
open Lemma02HaarAverage Lemma02PeriodicAveraging Lemma02PeriodicBulkAction
open Lemma02PeriodicBulkPull Lemma02PeriodicBulkWeakPull Lemma02PeriodicOrthogonalFields
open Lemma02PeriodicOrthogonalWeakTraction Lemma02PeriodicPhysicalWeakTraction
open Lemma02PeriodicStrain Lemma02PeriodicTractionLoad Lemma02PeriodicWallAction
open Lemma02PeriodicWallRadialTrace Lemma02PeriodicWallTraceAction
open Lemma02PeriodicWeakTraction
open scoped ENNReal InnerProductSpace

noncomputable section

variable {L : ℝ} [Fact (0 < L)] {h : AddCircle L → ℝ}

private abbrev tubeMeasure (h : AddCircle L → ℝ) : Measure (PeriodicSpace L) :=
  volume.restrict (tube h)

/-- The genuine `O(2)` action on the physical periodic velocity space. -/
def periodicVelocityAction (hc : Continuous h) : OrthogonalAction (periodicH1Graph hc) where
  rotation := periodicRotationJet hc
  rotation_zero := periodicRotationJet_zero hc
  rotation_add := periodicRotationJet_add hc
  continuous_orbit := continuous_periodicRotationJet_orbit hc
  reflection := periodicReflectionJet hc
  reflection_involutive := periodicReflectionJet_involutive hc
  reflection_rotation := periodicReflectionJet_rotation hc

/-- The genuine `O(2)` action on the physical periodic pressure space. -/
def periodicPressureAction (hc : Continuous h) : OrthogonalAction (PeriodicSourceLp h) where
  rotation := periodicRotationScalar hc
  rotation_zero := periodicRotationScalar_zero hc
  rotation_add := periodicRotationScalar_add hc
  continuous_orbit := continuous_periodicRotationScalar_orbit hc
  reflection := periodicReflectionScalar hc
  reflection_involutive := periodicReflectionScalar_involutive hc
  reflection_rotation := periodicReflectionScalar_rotation hc

variable (hc : Continuous h)

private theorem equivariant_velocity_fixed_iff (w : periodicH1Graph hc) :
    orthogonalAverage (periodicVelocityAction hc) w = w ↔
      VelocityEquivariantAE h (w : PeriodicSobolevJet h).fst := by
  rw [orthogonalAverage_eq_self_iff]
  have hR (θ : Real.Angle) : periodicRotationJet hc θ w = w ↔
      (fun x ↦ (w : PeriodicSobolevJet h).fst (periodicRotation L θ x)) =ᵐ[tubeMeasure h]
        fun x ↦ rotation θ ((w : PeriodicSobolevJet h).fst x) := by
    rw [← (periodicH1Graph_value_injective hc).eq_iff]
    exact velocityPull_eq_self_iff (measurePreserving_periodicRotation_tube hc θ) (rotation θ) _
  have hS : periodicReflectionJet hc w = w ↔
      (fun x ↦ (w : PeriodicSobolevJet h).fst (periodicReflection L x)) =ᵐ[tubeMeasure h]
        fun x ↦ reflection ((w : PeriodicSobolevJet h).fst x) := by
    rw [← (periodicH1Graph_value_injective hc).eq_iff]
    exact velocityPull_eq_self_iff (measurePreserving_periodicReflection_tube hc) reflection _
  change (∀ θ, periodicRotationJet hc θ w = w) ∧ periodicReflectionJet hc w = w ↔ _
  exact and_congr (forall_congr' hR) hS

private theorem invariant_pressure_fixed_iff (q : PeriodicSourceLp h) :
    orthogonalAverage (periodicPressureAction hc) q = q ↔ ScalarInvariantAE h q := by
  rw [orthogonalAverage_eq_self_iff]
  change (∀ θ, periodicRotationScalar hc θ q = q) ∧ periodicReflectionScalar hc q = q ↔ _
  exact and_congr (forall_congr' fun θ ↦ scalarPull_eq_self_iff
    (measurePreserving_periodicRotation_tube hc θ) q)
    (scalarPull_eq_self_iff (measurePreserving_periodicReflection_tube hc) q)

private theorem divergence_periodicJetPull {g : PeriodicSpace L → PeriodicSpace L}
    (A : Cartesian ≃ₗᵢ[ℝ] Cartesian) (hAx : ∀ x : Cartesian, A x 2 = x 2)
    (hg : MeasurePreserving g (tubeMeasure h) (tubeMeasure h))
    (hProjection : ∀ x, g (periodicProjection L x) = periodicProjection L (A x))
    (w : periodicH1Graph hc) :
    periodicDivergence h (periodicJetPull hc A hAx hg hProjection w) =
      scalarPull hg (periodicDivergence h w) := by
  change gradientTrace.compLpL 2 (tubeMeasure h)
    ((periodicJetPull hc A hAx hg hProjection w : PeriodicSobolevJet h).snd) =
    scalarPull hg (gradientTrace.compLpL 2 (tubeMeasure h) (w : PeriodicSobolevJet h).snd)
  rw [periodicJetPull_snd, gradientTrace_gradientPull]

private theorem axialIntegral_periodicJetPull {g : PeriodicSpace L → PeriodicSpace L}
    (A : Cartesian ≃ₗᵢ[ℝ] Cartesian) (hAx : ∀ x : Cartesian, A x 2 = x 2)
    (hg : MeasurePreserving g (tubeMeasure h) (tubeMeasure h))
    (hProjection : ∀ x, g (periodicProjection L x) = periodicProjection L (A x))
    (w : periodicH1Graph hc) :
    periodicAxialIntegral hc (periodicJetPull hc A hAx hg hProjection w) = periodicAxialIntegral hc w := by
  let μ := tubeMeasure h
  let v := (w : PeriodicSobolevJet h).fst
  have hAxInv (x : Cartesian) : A.symm x 2 = x 2 := by
    simpa only [A.apply_symm_apply] using (hAx (A.symm x)).symm
  have hRep := (velocityPull_coeFn hg A v).mono fun x hx ↦
    (congrArg (fun z : Cartesian ↦ z 2) hx).trans (hAxInv (v (g x)))
  have hV : AEStronglyMeasurable (fun x ↦ v x 2) μ :=
    (EuclideanSpace.proj (2 : Fin 3)).continuous.comp_aestronglyMeasurable (Lp.aestronglyMeasurable v)
  rw [periodicAxialIntegral_apply, periodicAxialIntegral_apply, periodicJetPull_fst]
  calc
    _ = ∫ x, v (g x) 2 ∂μ := integral_congr_ae hRep
    _ = ∫ x, v x 2 ∂Measure.map g μ :=
      (integral_map hg.measurable.aemeasurable (by rwa [hg.map_eq])).symm
    _ = _ := by rw [hg.map_eq]

private theorem strain_periodicJetPull {g : PeriodicSpace L → PeriodicSpace L}
    (A : Cartesian ≃ₗᵢ[ℝ] Cartesian) (hAx : ∀ x : Cartesian, A x 2 = x 2)
    (hg : MeasurePreserving g (tubeMeasure h) (tubeMeasure h))
    (hProjection : ∀ x, g (periodicProjection L x) = periodicProjection L (A x))
    (w : periodicH1Graph hc) :
    periodicStrain hc (periodicJetPull hc A hAx hg hProjection w) = gradientPull hg A (periodicStrain hc w) := by
  let v := periodicJetPull hc A hAx hg hProjection w
  let D := (w : PeriodicSobolevJet h).snd
  have hV := periodicStrain_coeFn hc v
  have hGrad : (v : PeriodicSobolevJet h).snd =ᵐ[tubeMeasure h] fun x ↦ pullFrobenius A (D (g x)) :=
    gradientPull_coeFn hg A D
  have hPulled := gradientPull_coeFn hg A (periodicStrain hc w)
  have hW := hg.quasiMeasurePreserving.ae_eq_comp (periodicStrain_coeFn hc w)
  apply Lp.ext
  filter_upwards [hV, hGrad, hPulled, hW] with x hxV hxD hxP hxW
  dsimp only [Function.comp_apply] at hxW
  rw [hxV, hxD, hxP, hxW, pullFrobenius_strain]

set_option maxHeartbeats 800000 in
private theorem viscousForm_periodicJetPull {g : PeriodicSpace L → PeriodicSpace L}
    (A : Cartesian ≃ₗᵢ[ℝ] Cartesian) (hAx : ∀ x : Cartesian, A x 2 = x 2)
    (hg : MeasurePreserving g (tubeMeasure h) (tubeMeasure h))
    (hProjection : ∀ x, g (periodicProjection L x) = periodicProjection L (A x))
    (η : ℝ) (v w : periodicH1Graph hc) :
    periodicViscousForm hc η (periodicJetPull hc A hAx hg hProjection v)
      (periodicJetPull hc A hAx hg hProjection w) = periodicViscousForm hc η v w := by
  have hsv := strain_periodicJetPull hc A hAx hg hProjection v
  have hsw := strain_periodicJetPull hc A hAx hg hProjection w
  rw [periodicViscousForm_apply, periodicViscousForm_apply]
  refine congrArg (2 * η * ·) ?_
  rw [hsv, hsw]
  exact (gradientPullIsometry hg A).inner_map_map (periodicStrain hc v) (periodicStrain hc w)

private theorem axialTranslation_equivariant :
    VelocityEquivariantAE h (periodicAxialTranslation hc : PeriodicSobolevJet h).fst := by
  let e := EuclideanSpace.single (2 : Fin 3) (1 : ℝ)
  have hRotation (θ : Real.Angle) : rotation θ e = e := by
    rw [rotation_apply]
    ext i
    fin_cases i <;> simp [e]
  have hReflection : reflection e = e := by
    rw [reflection_apply]
    ext i
    fin_cases i <;> simp [e]
  have hE : VelocityEquivariantAE h (fun _ ↦ e) :=
    ⟨fun θ ↦ ae_of_all _ (fun _ ↦ (hRotation θ).symm), ae_of_all _ (fun _ ↦ hReflection.symm)⟩
  exact hE.congr hc (periodicAxialTranslation_fst_ae hc).symm

set_option maxHeartbeats 1300000 in
/-- The averaging used in the periodic weak inverse comes from the actual
Haar rotation and meridian reflection pulls. -/
def actualOrthogonalAveraging : OrthogonalAveraging hc where
  velocity := orthogonalAverage (periodicVelocityAction hc)
  pressure := orthogonalAverage (periodicPressureAction hc)
  velocity_idempotent := orthogonalAverage_idempotent (periodicVelocityAction hc)
  pressure_idempotent := orthogonalAverage_idempotent (periodicPressureAction hc)
  pressure_adjoint := inner_orthogonalAverage (periodicPressureAction hc)
  divergence_avg := by
    intro u
    let D := (periodicDivergence h).comp (periodicH1Graph hc).subtypeL
    exact map_orthogonalAverage (periodicVelocityAction hc) (periodicPressureAction hc) D
      (fun θ w ↦ divergence_periodicJetPull hc (rotation θ) (rotation_axial θ)
        (measurePreserving_periodicRotation_tube hc θ) (periodicRotation_projection L θ) w)
      (fun w ↦ divergence_periodicJetPull hc reflection reflection_axial
        (measurePreserving_periodicReflection_tube hc) (periodicReflection_projection L) w) u
  axial_avg := by
    intro u
    exact map_orthogonalAverage_eq_of_invariant (periodicVelocityAction hc) (periodicAxialIntegral hc)
      (fun θ w ↦ axialIntegral_periodicJetPull hc (rotation θ) (rotation_axial θ)
        (measurePreserving_periodicRotation_tube hc θ) (periodicRotation_projection L θ) w)
      (fun w ↦ axialIntegral_periodicJetPull hc reflection reflection_axial
        (measurePreserving_periodicReflection_tube hc) (periodicReflection_projection L) w) u
  axial_fixed := (equivariant_velocity_fixed_iff hc _).2 (axialTranslation_equivariant hc)
  velocity_characterization := equivariant_velocity_fixed_iff hc
  scalar_characterization := invariant_pressure_fixed_iff hc

set_option maxHeartbeats 1100000 in
/-- The viscous form moves the genuine orthogonal average across the two
physical velocity arguments. -/
theorem periodicViscousForm_actualAveraging (η : ℝ) (u v : periodicH1Graph hc) :
    periodicViscousForm hc η ((actualOrthogonalAveraging hc).velocity u) v =
      periodicViscousForm hc η u ((actualOrthogonalAveraging hc).velocity v) :=
  orthogonalAverage_pairing (periodicVelocityAction hc) (periodicVelocityAction hc)
    (periodicViscousForm hc η)
    (fun θ w w' ↦ viscousForm_periodicJetPull hc (rotation θ) (rotation_axial θ)
      (measurePreserving_periodicRotation_tube hc θ) (periodicRotation_projection L θ) η w w')
    (fun w w' ↦ viscousForm_periodicJetPull hc reflection reflection_axial
      (measurePreserving_periodicReflection_tube hc) (periodicReflection_projection L) η w w') u v

set_option maxHeartbeats 1100000 in
/-- Actual equivariant bulk force and wall traction pair in the same way
against a test and its Haar average. -/
theorem periodicTractionLoad_actualAveraging (h₁ : ContDiff ℝ 1 (liftCircle L h))
    (hp : ∀ z, 0 < h z) (F : PeriodicBulkLp h) (b : PeriodicWallLp h)
    (hF : VelocityEquivariantAE h F)
    (hbR : ∀ θ : Real.Angle, (fun p ↦ b (angularWallAction (rotationAngleAction θ) p))
      =ᵐ[periodicWallMeasure h] fun p ↦ rotation θ (b p))
    (hbS : (fun p ↦ b (angularWallAction Neg.neg p))
      =ᵐ[periodicWallMeasure h] fun p ↦ reflection (b p)) (u : periodicH1Graph hc) :
    periodicTractionLoad (periodicWallTrace hc h₁ hp) (F, b) ((actualOrthogonalAveraging hc).velocity u) =
      periodicTractionLoad (periodicWallTrace hc h₁ hp) (F, b) u := by
  apply map_orthogonalAverage_eq_of_invariant (periodicVelocityAction hc)
  · intro θ w
    exact (periodicTractionLoad_rotation_eq hc h₁ hp θ F b (periodicRotationJet hc θ w) w
      (hF.1 θ) (hbR θ) (periodicRotationJet_covariant hc θ w)).symm
  · intro w
    exact (periodicTractionLoad_reflection_eq hc h₁ hp F b (periodicReflectionJet hc w) w
      hF.2 hbS (periodicReflectionJet_covariant hc w)).symm

/-- Geometric equivariance places the physical bulk and wall loads in the
domain of the weak traction inverse. -/
theorem mem_equivariantTractionLoads_of_geometric (h₁ : ContDiff ℝ 1 (liftCircle L h))
    (hp : ∀ z, 0 < h z) (F : PeriodicBulkLp h) (b : PeriodicWallLp h)
    (hF : VelocityEquivariantAE h F)
    (hbR : ∀ θ : Real.Angle, (fun p ↦ b (angularWallAction (rotationAngleAction θ) p))
      =ᵐ[periodicWallMeasure h] fun p ↦ rotation θ (b p))
    (hbS : (fun p ↦ b (angularWallAction Neg.neg p))
      =ᵐ[periodicWallMeasure h] fun p ↦ reflection (b p)) :
    (F, b) ∈ equivariantTractionLoads (actualOrthogonalAveraging hc).toPeriodicAveraging
      (periodicWallTrace hc h₁ hp) := by
  let load := periodicTractionLoad (periodicWallTrace hc h₁ hp) (F, b)
  change load.comp (actualOrthogonalAveraging hc).velocity - load = 0
  apply sub_eq_zero.mpr
  ext u : 1
  exact periodicTractionLoad_actualAveraging hc h₁ hp F b hF hbR hbS u

/-- The divergence datum is in the solver domain exactly when it is
geometrically invariant. -/
theorem mem_fixedPressure_actualAveraging_iff (q : PeriodicSourceLp h) :
    q ∈ fixedPressure (actualOrthogonalAveraging hc).toPeriodicAveraging ↔ ScalarInvariantAE h q := by
  change (actualOrthogonalAveraging hc).pressure q - q = 0 ↔ _
  rw [sub_eq_zero]
  exact (actualOrthogonalAveraging hc).scalar_characterization q

end

end DropFormation.Manuscript.S07.Lemma02PeriodicOrthogonalAveraging
