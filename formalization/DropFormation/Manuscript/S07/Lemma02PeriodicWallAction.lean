import DropFormation.Manuscript.S07.Lemma02PeriodicWallMeasure
import DropFormation.Manuscript.S07.Lemma02PeriodicOrthogonalFields
import DropFormation.Manuscript.AppB.Lemma01PolarAverage

/-!
# Rotation and reflection in the real one-turn wall coordinates

The real angular representative returns to the same half-open interval
after applying the corresponding action on the additive angle circle.
-/

namespace DropFormation.Manuscript.S07.Lemma02PeriodicWallAction

open MeasureTheory Set
open DropFormation.Manuscript.AppB.Lemma01OrthogonalAction
open DropFormation.Manuscript.AppB.Lemma01PolarAverage
open DropFormation.Manuscript.AppC.Prop01GraphBoundary
open Lemma02PeriodicTractionLoad Lemma02PeriodicWallPolar Lemma02PeriodicWallMeasure
open Lemma02PeriodicOrthogonalFields
open scoped ENNReal

noncomputable section

local instance : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

abbrev WallAngleCircle := AddCircle (2 * Real.pi)

/-- Addition of a physical rotation angle on the angle circle with its Haar measure. -/
def rotationAngleAction (φ : Real.Angle) (θ : WallAngleCircle) : WallAngleCircle :=
  (show WallAngleCircle from φ) + θ

/-- A circle action expressed in the chosen real one-turn representative. -/
def realAngularAction (A : WallAngleCircle → WallAngleCircle) (t : ℝ) : ℝ :=
  ((AddCircle.equivIoc (2 * Real.pi) 0) (A (t : WallAngleCircle))).val

@[simp] theorem coe_realAngularAction (A : WallAngleCircle → WallAngleCircle) (t : ℝ) :
    (realAngularAction A t : WallAngleCircle) = A (t : WallAngleCircle) :=
  AddCircle.coe_equivIoc

@[simp] theorem coe_realAngularAction_rotation (φ : Real.Angle) (t : ℝ) :
    (realAngularAction (rotationAngleAction φ) t : Real.Angle) = φ + (t : Real.Angle) :=
  coe_realAngularAction (rotationAngleAction φ) t

@[simp] theorem coe_realAngularAction_reflection (t : ℝ) :
    (realAngularAction Neg.neg t : Real.Angle) = -(t : Real.Angle) :=
  coe_realAngularAction Neg.neg t

theorem measurePreserving_realAngularAction {A : WallAngleCircle → WallAngleCircle}
    (hA : MeasurePreserving A volume volume) :
    MeasurePreserving (realAngularAction A)
      (volume.restrict (Ioc 0 (2 * Real.pi))) (volume.restrict (Ioc 0 (2 * Real.pi))) := by
  have hCast := AddCircle.measurePreserving_mk (2 * Real.pi) 0
  have hRep := AddCircle.measurePreserving_equivIoc (2 * Real.pi) (a := 0)
  have hSubtype := measurePreserving_subtype_coe (μa := (volume : Measure ℝ))
    (measurableSet_Ioc (a := (0 : ℝ)) (b := 0 + 2 * Real.pi))
  have hComp := hSubtype.comp (hRep.comp (hA.comp hCast))
  change MeasurePreserving (realAngularAction A)
    (volume.restrict (Ioc 0 (0 + 2 * Real.pi))) (volume.restrict (Ioc 0 (0 + 2 * Real.pi))) at hComp
  simpa only [zero_add] using hComp

/-- Apply the real angular action while keeping the same axial coordinate. -/
def angularWallAction (A : WallAngleCircle → WallAngleCircle) (p : ℝ × ℝ) : ℝ × ℝ :=
  (realAngularAction A p.1, p.2)

@[simp] theorem angularWallAction_snd (A : WallAngleCircle → WallAngleCircle) (p : ℝ × ℝ) :
    (angularWallAction A p).2 = p.2 := rfl

theorem measurePreserving_angularWallAction {A : WallAngleCircle → WallAngleCircle}
    (hA : MeasurePreserving A volume volume) (L : ℝ) :
    MeasurePreserving (angularWallAction A) (wallParameterMeasure L) (wallParameterMeasure L) :=
  (measurePreserving_realAngularAction hA).prod
    (MeasurePreserving.id ((volume : Measure ℝ).restrict (Ico 0 L)))

private theorem measurePreserving_angularWallAction_withDensity
    {A : WallAngleCircle → WallAngleCircle} (hA : MeasurePreserving A volume volume) (L : ℝ)
    {d : ℝ → ℝ≥0∞} (hd : Measurable d) :
    MeasurePreserving (angularWallAction A)
      ((wallParameterMeasure L).withDensity (fun p => d p.2))
      ((wallParameterMeasure L).withDensity (fun p => d p.2)) := by
  have h := measurePreserving_angularWallAction hA L
  refine ⟨h.measurable, Measure.ext ?_⟩
  intro s hs
  rw [Measure.map_apply h.measurable hs, withDensity_apply _ (h.measurable hs), withDensity_apply _ hs]
  simpa only [Function.comp_apply, angularWallAction_snd] using
    h.setLIntegral_comp_preimage hs (hd.comp measurable_snd)

theorem measurePreserving_angularWallAction_radialBase {L : ℝ} {h : AddCircle L → ℝ}
    {A : WallAngleCircle → WallAngleCircle} (hA : MeasurePreserving A volume volume)
    (hh : Continuous (liftCircle L h)) :
    MeasurePreserving (angularWallAction A) (radialBaseMeasure h) (radialBaseMeasure h) := by
  unfold radialBaseMeasure
  exact measurePreserving_angularWallAction_withDensity hA L
    (d := fun z => ENNReal.ofReal (liftCircle L h z ^ 2)) (hh.pow 2).measurable.ennreal_ofReal

theorem measurePreserving_angularWallAction_wall {L : ℝ} {h : AddCircle L → ℝ}
    {A : WallAngleCircle → WallAngleCircle} (hA : MeasurePreserving A volume volume)
    (hh : ContDiff ℝ 1 (liftCircle L h)) (hp : ∀ z, 0 ≤ h z) :
    MeasurePreserving (angularWallAction A) (periodicWallMeasure h) (periodicWallMeasure h) := by
  rw [periodicWallMeasure_eq_wallParameterDensity hp]
  have hN : Continuous (normalFactor (liftCircle L h)) :=
    (continuous_const.add ((hh.continuous_deriv (by simp)).pow 2)).sqrt
  exact measurePreserving_angularWallAction_withDensity hA L
    (d := fun z => ENNReal.ofReal (liftCircle L h z * normalFactor (liftCircle L h) z))
    (hh.continuous.mul hN).measurable.ennreal_ofReal


theorem measurePreserving_angularRotation_wall {L : ℝ} {h : AddCircle L → ℝ}
    (φ : Real.Angle) (hh : ContDiff ℝ 1 (liftCircle L h)) (hp : ∀ z, 0 ≤ h z) :
    MeasurePreserving (angularWallAction (rotationAngleAction φ))
      (periodicWallMeasure h) (periodicWallMeasure h) :=
  measurePreserving_angularWallAction_wall
    (measurePreserving_add_left (volume : Measure WallAngleCircle) (show WallAngleCircle from φ)) hh hp

theorem measurePreserving_angularReflection_wall {L : ℝ} {h : AddCircle L → ℝ}
    (hh : ContDiff ℝ 1 (liftCircle L h)) (hp : ∀ z, 0 ≤ h z) :
    MeasurePreserving (angularWallAction Neg.neg)
      (periodicWallMeasure h) (periodicWallMeasure h) :=
  measurePreserving_angularWallAction_wall
    (Measure.measurePreserving_neg (volume : Measure WallAngleCircle)) hh hp

private theorem wallParam_eq_wallPoint (H : ℝ → ℝ) (t z : ℝ) :
    wallParam H t z = wallPoint H (t : Real.Angle) z := by
  simp only [wallParam, wallPoint_eq, Real.Angle.cos_coe, Real.Angle.sin_coe]

/-- Rotation of the physical Cartesian graph point at a fixed axial coordinate. -/
theorem wallParam_angularRotation (H : ℝ → ℝ) (φ : Real.Angle) (p : WallParameter) :
    wallParam H (angularWallAction (rotationAngleAction φ) p).1 p.2 = rotation φ (wallParam H p.1 p.2) := by
  change wallParam H (realAngularAction (rotationAngleAction φ) p.1) p.2 = _
  simp only [wallParam_eq_wallPoint, coe_realAngularAction_rotation, wallPoint_rotation]

/-- Reflection of the physical Cartesian graph point at a fixed axial coordinate. -/
theorem wallParam_angularReflection (H : ℝ → ℝ) (p : WallParameter) :
    wallParam H (angularWallAction Neg.neg p).1 p.2 = reflection (wallParam H p.1 p.2) := by
  change wallParam H (realAngularAction Neg.neg p.1) p.2 = _
  simp only [wallParam_eq_wallPoint, coe_realAngularAction_reflection, wallPoint_reflection]

theorem wallPoint_angularRotation {L : ℝ} (h : AddCircle L → ℝ)
    (φ : Real.Angle) (p : ℝ × ℝ) :
    periodicWallPoint h (angularWallAction (rotationAngleAction φ) p) =
      periodicRotation L φ (periodicWallPoint h p) := by
  rw [periodicWallPoint, angularWallAction_snd, wallParam_angularRotation]
  exact (periodicRotation_projection L φ _).symm

theorem wallPoint_angularReflection {L : ℝ} (h : AddCircle L → ℝ) (p : ℝ × ℝ) :
    periodicWallPoint h (angularWallAction Neg.neg p) =
      periodicReflection L (periodicWallPoint h p) := by
  rw [periodicWallPoint, angularWallAction_snd, wallParam_angularReflection]
  exact (periodicReflection_projection L _).symm

/-- Pull a vector field back by the angular action and the inverse value isometry. -/
def periodicWallPull {L : ℝ} {h : AddCircle L → ℝ} (A : Cartesian ≃ₗᵢ[ℝ] Cartesian)
    {a : WallParameter → WallParameter}
    (ha : MeasurePreserving a (periodicWallMeasure h) (periodicWallMeasure h)) :
    PeriodicWallLp h →L[ℝ] PeriodicWallLp h :=
  (A.symm.toContinuousLinearEquiv.toContinuousLinearMap.compLpL 2 (periodicWallMeasure h)).comp
    (Lp.compMeasurePreservingₗᵢ ℝ a ha).toContinuousLinearMap

theorem periodicWallPull_ae {L : ℝ} {h : AddCircle L → ℝ} (A : Cartesian ≃ₗᵢ[ℝ] Cartesian)
    {a : WallParameter → WallParameter}
    (ha : MeasurePreserving a (periodicWallMeasure h) (periodicWallMeasure h))
    (v : PeriodicWallLp h) :
    periodicWallPull A ha v =ᵐ[periodicWallMeasure h] fun p => A.symm (v (a p)) := by
  let f := Lp.compMeasurePreserving a ha v
  have hF := Lp.coeFn_compMeasurePreserving v ha
  have hA := A.symm.toContinuousLinearEquiv.toContinuousLinearMap.coeFn_compLpL f
  exact hA.trans (hF.mono fun p hp => congrArg A.symm hp)

end

end DropFormation.Manuscript.S07.Lemma02PeriodicWallAction
