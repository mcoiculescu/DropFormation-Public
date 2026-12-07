import DropFormation.Manuscript.AppA.Lemma01PeriodicFullInverse
import DropFormation.Manuscript.AppA.Lemma03WeakUniqueness
import DropFormation.Manuscript.S07.Lemma02PeriodicBulkWeakPull
import DropFormation.Manuscript.S07.Lemma02PeriodicOrthogonalFields
import DropFormation.Manuscript.S07.Lemma02PeriodicPullContinuity

/-!
The physical periodic `H¹` and scalar `L²` actions are the quotient pulls.
They preserve the norms and have strongly continuous angular orbits.
-/

namespace DropFormation.Manuscript.S07.Lemma02PeriodicBulkAction

open Function MeasureTheory Set
open AppA.Lemma01PeriodicFullInverse AppA.Lemma01PeriodicGraph AppA.Lemma01PeriodicH1Graph
open AppA.Lemma01PeriodicInverse AppA.Lemma01ZeroTraceGraph
open AppA.Lemma03EndExtension AppA.Lemma03PhysicalGradient AppA.Lemma03WeakUniqueness
open AppB.Lemma01OrthogonalAction AppB.Lemma01TensorAverage
open Lemma02PeriodicBulkPull Lemma02PeriodicBulkWeakPull Lemma02PeriodicOrthogonalFields
open Lemma02PeriodicPullContinuity
open scoped ENNReal

noncomputable section

variable {L : ℝ} [Fact (0 < L)] {h : AddCircle L → ℝ}

private abbrev tubeMeasure (h : AddCircle L → ℝ) : Measure (PeriodicSpace L) :=
  volume.restrict (tube h)

set_option maxHeartbeats 1000000 in
/-- The value component determines a periodic weak jet by uniqueness of the
distributional derivative on the physical cut. -/
theorem periodicH1Graph_value_injective (hc : Continuous h) :
    Injective (fun w : periodicH1Graph hc ↦ (w : PeriodicSobolevJet h).fst) := by
  intro v w hValue
  let V := (v : PeriodicSobolevJet h)
  let W := (w : PeriodicSobolevJet h)
  let D := fun x ↦ gradientOperator (liftField L V.snd x)
  let E := fun x ↦ gradientOperator (liftField L W.snd x)
  have hP := measurePreserving_periodicProjection_cut hc
  have hD := gradientOperator.comp_memLp' ((Lp.memLp V.snd).comp_measurePreserving hP)
  have hE := gradientOperator.comp_memLp' ((Lp.memLp W.snd).comp_measurePreserving hP)
  have hCut : cutTube h ⊆ liftedTube h := inter_subset_left
  have hDv := weakDerivative_restrict hCut (periodicH1Graph_weakDerivative hc v)
  have hEw := weakDerivative_restrict hCut (periodicH1Graph_weakDerivative hc w)
  dsimp only at hValue
  rw [← hValue] at hEw
  have hDerivative : D =ᵐ[volume.restrict (cutTube h)] E :=
    weakDerivative_unique (isOpen_cutTube hc) hDv hEw hD hE
  apply Subtype.ext
  apply WithLp.ofLp_injective 2
  apply Prod.ext hValue
  change V.snd = W.snd
  apply Lp.ext
  have hAE : (V.snd : PeriodicSpace L → FrobeniusGradient) =ᵐ[Measure.map (periodicProjection L) (volume.restrict (cutTube h))]
      (W.snd : PeriodicSpace L → FrobeniusGradient) := by
    apply (ae_map_iff hP.measurable.aemeasurable (measurableSet_eq_fun
      (Lp.stronglyMeasurable V.snd).measurable (Lp.stronglyMeasurable W.snd).measurable)).2
    filter_upwards [hDerivative] with x hx
    change gradientOperator (V.snd (periodicProjection L x)) =
      gradientOperator (W.snd (periodicProjection L x)) at hx
    rw [gradientOperator_eq_frobenius_symm, gradientOperator_eq_frobenius_symm] at hx
    exact cartesianFrobenius.symm.injective hx
  rwa [hP.map_eq] at hAE

/-- Orthogonal pullback as an isometry of the entire weak periodic jet. -/
def periodicJetPullIsometry (hc : Continuous h) {g : PeriodicSpace L → PeriodicSpace L}
    (A : Cartesian ≃ₗᵢ[ℝ] Cartesian) (hAx : ∀ x : Cartesian, A x 2 = x 2)
    (hg : MeasurePreserving g (tubeMeasure h) (tubeMeasure h))
    (hProjection : ∀ x, g (periodicProjection L x) = periodicProjection L (A x)) :
    periodicH1Graph hc →ₗᵢ[ℝ] periodicH1Graph hc where
  toLinearMap := (periodicJetPull hc A hAx hg hProjection).toLinearMap
  norm_map' := norm_periodicJetPull hc A hAx hg hProjection

/-- Pull an `H¹` velocity jet back by a horizontal rotation. -/
def periodicRotationJet (hc : Continuous h) (θ : Real.Angle) :
    periodicH1Graph hc →ₗᵢ[ℝ] periodicH1Graph hc :=
  periodicJetPullIsometry hc (rotation θ) (rotation_axial θ)
    (measurePreserving_periodicRotation_tube hc θ) (periodicRotation_projection L θ)

/-- Pull an `H¹` velocity jet back by reflection in the meridian. -/
def periodicReflectionJet (hc : Continuous h) : periodicH1Graph hc →ₗᵢ[ℝ] periodicH1Graph hc :=
  periodicJetPullIsometry hc reflection reflection_axial
    (measurePreserving_periodicReflection_tube hc) (periodicReflection_projection L)

/-- Pull a physical scalar by a horizontal rotation. -/
def periodicRotationScalar (hc : Continuous h) (θ : Real.Angle) :
    PeriodicSourceLp h →ₗᵢ[ℝ] PeriodicSourceLp h :=
  scalarPullIsometry (measurePreserving_periodicRotation_tube hc θ)

/-- Pull a physical scalar by reflection in the meridian. -/
def periodicReflectionScalar (hc : Continuous h) : PeriodicSourceLp h →ₗᵢ[ℝ] PeriodicSourceLp h :=
  scalarPullIsometry (measurePreserving_periodicReflection_tube hc)

theorem periodicRotationJet_value_ae (hc : Continuous h) (θ : Real.Angle) (w : periodicH1Graph hc) :
    (periodicRotationJet hc θ w : PeriodicSobolevJet h).fst =ᵐ[tubeMeasure h]
      fun x ↦ rotation (-θ) ((w : PeriodicSobolevJet h).fst (periodicRotation L θ x)) := by
  have h0 := velocityPull_coeFn (measurePreserving_periodicRotation_tube hc θ)
    (rotation θ) (w : PeriodicSobolevJet h).fst
  rw [rotation_symm] at h0
  exact h0

theorem periodicReflectionJet_value_ae (hc : Continuous h) (w : periodicH1Graph hc) :
    (periodicReflectionJet hc w : PeriodicSobolevJet h).fst =ᵐ[tubeMeasure h]
      fun x ↦ reflection ((w : PeriodicSobolevJet h).fst (periodicReflection L x)) := by
  have h0 := velocityPull_coeFn (measurePreserving_periodicReflection_tube hc)
    reflection (w : PeriodicSobolevJet h).fst
  rw [reflection_symm] at h0
  exact h0

theorem periodicRotationScalar_ae (hc : Continuous h) (θ : Real.Angle) (q : PeriodicSourceLp h) :
    periodicRotationScalar hc θ q =ᵐ[tubeMeasure h] fun x ↦ q (periodicRotation L θ x) :=
  scalarPull_coeFn (measurePreserving_periodicRotation_tube hc θ) q

theorem periodicReflectionScalar_ae (hc : Continuous h) (q : PeriodicSourceLp h) :
    periodicReflectionScalar hc q =ᵐ[tubeMeasure h] fun x ↦ q (periodicReflection L x) :=
  scalarPull_coeFn (measurePreserving_periodicReflection_tube hc) q

theorem periodicRotationJet_covariant (hc : Continuous h) (θ : Real.Angle) (w : periodicH1Graph hc) :
    (fun x ↦ (w : PeriodicSobolevJet h).fst (periodicRotation L θ x)) =ᵐ[tubeMeasure h]
      fun x ↦ rotation θ ((periodicRotationJet hc θ w : PeriodicSobolevJet h).fst x) := by
  have hRep := periodicRotationJet_value_ae hc θ w
  filter_upwards [hRep] with x hx
  rw [hx, ← rotation_symm, LinearIsometryEquiv.apply_symm_apply]

theorem periodicReflectionJet_covariant (hc : Continuous h) (w : periodicH1Graph hc) :
    (fun x ↦ (w : PeriodicSobolevJet h).fst (periodicReflection L x)) =ᵐ[tubeMeasure h]
      fun x ↦ reflection ((periodicReflectionJet hc w : PeriodicSobolevJet h).fst x) := by
  filter_upwards [periodicReflectionJet_value_ae hc w] with x hx
  rw [hx, reflection_involution]

theorem periodicRotationJet_zero (hc : Continuous h) (w : periodicH1Graph hc) :
    periodicRotationJet hc 0 w = w := by
  apply periodicH1Graph_value_injective hc
  apply Lp.ext
  simpa only [neg_zero, periodicRotation_zero, rotation_zero] using periodicRotationJet_value_ae hc 0 w

theorem periodicRotationScalar_zero (hc : Continuous h) (q : PeriodicSourceLp h) :
    periodicRotationScalar hc 0 q = q := by
  apply Lp.ext
  simpa only [periodicRotation_zero] using periodicRotationScalar_ae hc 0 q

set_option maxHeartbeats 900000 in
theorem periodicRotationJet_add (hc : Continuous h) (θ φ : Real.Angle) (w : periodicH1Graph hc) :
    periodicRotationJet hc (θ + φ) w = periodicRotationJet hc θ (periodicRotationJet hc φ w) := by
  apply periodicH1Graph_value_injective hc
  apply Lp.ext
  have hPres := (measurePreserving_periodicRotation_tube hc θ).quasiMeasurePreserving
  filter_upwards [periodicRotationJet_value_ae hc (θ + φ) w,
    periodicRotationJet_value_ae hc θ (periodicRotationJet hc φ w),
    hPres.ae_eq_comp (periodicRotationJet_value_ae hc φ w)] with x hx hy hz
  dsimp only [Function.comp_apply] at hz
  rw [hx, hy, hz, neg_add, rotation_add, add_comm θ φ, periodicRotation_add]

theorem periodicRotationScalar_add (hc : Continuous h) (θ φ : Real.Angle) (q : PeriodicSourceLp h) :
    periodicRotationScalar hc (θ + φ) q = periodicRotationScalar hc θ (periodicRotationScalar hc φ q) := by
  apply Lp.ext
  have hPres := (measurePreserving_periodicRotation_tube hc θ).quasiMeasurePreserving
  filter_upwards [periodicRotationScalar_ae hc (θ + φ) q,
    periodicRotationScalar_ae hc θ (periodicRotationScalar hc φ q),
    hPres.ae_eq_comp (periodicRotationScalar_ae hc φ q)] with x hx hy hz
  dsimp only [Function.comp_apply] at hz
  rw [hx, hy, hz, add_comm θ φ, periodicRotation_add]

theorem periodicReflectionJet_involutive (hc : Continuous h) (w : periodicH1Graph hc) :
    periodicReflectionJet hc (periodicReflectionJet hc w) = w := by
  apply periodicH1Graph_value_injective hc
  apply Lp.ext
  have hPres := (measurePreserving_periodicReflection_tube hc).quasiMeasurePreserving
  filter_upwards [periodicReflectionJet_value_ae hc (periodicReflectionJet hc w),
    hPres.ae_eq_comp (periodicReflectionJet_value_ae hc w)] with x hx hy
  dsimp only [Function.comp_apply] at hy
  rw [hx, hy, periodicReflection_involution, reflection_involution]

theorem periodicReflectionScalar_involutive (hc : Continuous h) (q : PeriodicSourceLp h) :
    periodicReflectionScalar hc (periodicReflectionScalar hc q) = q := by
  apply Lp.ext
  have hPres := (measurePreserving_periodicReflection_tube hc).quasiMeasurePreserving
  filter_upwards [periodicReflectionScalar_ae hc (periodicReflectionScalar hc q),
    hPres.ae_eq_comp (periodicReflectionScalar_ae hc q)] with x hx hy
  dsimp only [Function.comp_apply] at hy
  rw [hx, hy, periodicReflection_involution]

set_option maxHeartbeats 900000 in
theorem periodicReflectionJet_rotation (hc : Continuous h) (θ : Real.Angle) (w : periodicH1Graph hc) :
    periodicReflectionJet hc (periodicRotationJet hc θ w) =
      periodicRotationJet hc (-θ) (periodicReflectionJet hc w) := by
  apply periodicH1Graph_value_injective hc
  apply Lp.ext
  have hR := (measurePreserving_periodicRotation_tube hc (-θ)).quasiMeasurePreserving
  have hS := (measurePreserving_periodicReflection_tube hc).quasiMeasurePreserving
  filter_upwards [periodicReflectionJet_value_ae hc (periodicRotationJet hc θ w),
    periodicRotationJet_value_ae hc (-θ) (periodicReflectionJet hc w),
    hS.ae_eq_comp (periodicRotationJet_value_ae hc θ w),
    hR.ae_eq_comp (periodicReflectionJet_value_ae hc w)] with x h₁ h₂ h₃ h₄
  dsimp only [Function.comp_apply] at h₃ h₄
  simp only [h₁, h₂, h₃, h₄, reflection_rotation, periodicReflection_rotation, neg_neg]

theorem periodicReflectionScalar_rotation (hc : Continuous h) (θ : Real.Angle) (q : PeriodicSourceLp h) :
    periodicReflectionScalar hc (periodicRotationScalar hc θ q) =
      periodicRotationScalar hc (-θ) (periodicReflectionScalar hc q) := by
  apply Lp.ext
  have hR := (measurePreserving_periodicRotation_tube hc (-θ)).quasiMeasurePreserving
  have hS := (measurePreserving_periodicReflection_tube hc).quasiMeasurePreserving
  filter_upwards [periodicReflectionScalar_ae hc (periodicRotationScalar hc θ q),
    periodicRotationScalar_ae hc (-θ) (periodicReflectionScalar hc q),
    hS.ae_eq_comp (periodicRotationScalar_ae hc θ q),
    hR.ae_eq_comp (periodicReflectionScalar_ae hc q)] with x h₁ h₂ h₃ h₄
  dsimp only [Function.comp_apply] at h₃ h₄
  rw [h₁, h₂, h₃, h₄, periodicReflection_rotation, neg_neg]

theorem continuous_periodicRotationScalar_orbit (hc : Continuous h) (q : PeriodicSourceLp h) :
    Continuous (fun θ ↦ periodicRotationScalar hc θ q) := by
  exact continuous_periodicLpPull_orbit hc (periodicRotation L) (continuous_periodicRotation_uncurry L)
    (measurePreserving_periodicRotation_tube hc) (fun (_ : Real.Angle) (z : ℝ) ↦ z) continuous_snd
    (fun θ ↦ scalarPull (measurePreserving_periodicRotation_tube hc θ))
    (fun θ v ↦ (norm_scalarPull (measurePreserving_periodicRotation_tube hc θ) v).le)
    (periodicRotationScalar_ae hc) q

set_option maxHeartbeats 1000000 in
theorem continuous_periodicRotationJet_orbit (hc : Continuous h) (w : periodicH1Graph hc) :
    Continuous (fun θ ↦ periodicRotationJet hc θ w) := by
  let V := (w : PeriodicSobolevJet h)
  let hG := measurePreserving_periodicRotation_tube hc
  have hValue : Continuous (fun θ : Real.Angle ↦ velocityPull (hG θ) (rotation θ) V.fst) := by
    have hA : Continuous (fun p : Real.Angle × Cartesian ↦ (rotation p.1).symm p.2) := by
      simpa only [Function.comp_def, rotation_symm] using
        continuous_rotation_uncurry.comp ((continuous_neg.comp continuous_fst).prodMk continuous_snd)
    exact continuous_periodicLpPull_orbit hc (periodicRotation L) (continuous_periodicRotation_uncurry L)
      hG (fun θ u ↦ (rotation θ).symm u) hA (fun θ ↦ velocityPull (hG θ) (rotation θ))
      (fun θ u ↦ (norm_velocityPull (hG θ) (rotation θ) u).le)
      (fun θ u ↦ velocityPull_coeFn (hG θ) (rotation θ) u) V.fst
  have hGrad : Continuous (fun θ : Real.Angle ↦ gradientPull (hG θ) (rotation θ) V.snd) := by
    have hA : Continuous (fun p : Real.Angle × FrobeniusGradient ↦ pullFrobenius (rotation p.1) p.2) := by
      simpa only [Function.comp_def, pullFrobenius_apply] using
        cartesianFrobenius.continuous.comp (continuous_rotation_tensorConjugation.comp
          (continuous_fst.prodMk (gradientOperator.continuous.comp continuous_snd)))
    exact continuous_periodicLpPull_orbit hc (periodicRotation L) (continuous_periodicRotation_uncurry L)
      hG (fun θ D ↦ pullFrobenius (rotation θ) D) hA (fun θ ↦ gradientPull (hG θ) (rotation θ))
      (fun θ D ↦ (norm_gradientPull (hG θ) (rotation θ) D).le)
      (fun θ D ↦ gradientPull_coeFn (hG θ) (rotation θ) D) V.snd
  refine Continuous.subtype_mk ?_ _
  exact (WithLp.prod_continuous_toLp 2 _ _).comp (Continuous.prodMk hValue hGrad)

end

end DropFormation.Manuscript.S07.Lemma02PeriodicBulkAction
