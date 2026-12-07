import DropFormation.Manuscript.AppA.Lemma01PeriodicAxialMode
import DropFormation.Manuscript.AppC.Prop01GraphSurfaceMeasure
import Mathlib.MeasureTheory.Function.L2Space

/-!
# The bulk and wall load in Lemma 7.2

The wall measure is the angular graph surface measure on one period.
The trace pairs physical wall data with the boundary values of the test field.
Testing with the constant axial translation gives the two axial integrals.
-/

namespace DropFormation.Manuscript.S07.Lemma02PeriodicTractionLoad

open ContinuousLinearMap InnerProductSpace MeasureTheory Set
open DropFormation.Manuscript.AppA.Lemma01PeriodicAxialMode
open DropFormation.Manuscript.AppA.Lemma01PeriodicGraph
open DropFormation.Manuscript.AppA.Lemma01PeriodicH1Graph
open DropFormation.Manuscript.AppA.Lemma01PeriodicMeanField
open DropFormation.Manuscript.AppC.Prop01GraphBoundary
open DropFormation.Manuscript.AppC.Prop01GraphSurfaceMeasure
open scoped InnerProductSpace

noncomputable section

/-- Physical surface area in angular and axial coordinates over one period. -/
def periodicWallMeasure {L : ℝ} (h : AddCircle L → ℝ) : Measure (ℝ × ℝ) :=
  (graphWallMeasure (liftCircle L h)).restrict {p : ℝ × ℝ | p.2 ∈ Ico 0 L}

abbrev PeriodicWallLp {L : ℝ} (h : AddCircle L → ℝ) :=
  Lp Cartesian 2 (periodicWallMeasure h)

/-- The physical point on the periodic wall represented by angle and height. -/
def periodicWallPoint {L : ℝ} (h : AddCircle L → ℝ) (p : ℝ × ℝ) : PeriodicSpace L :=
  periodicProjection L (wallParam (liftCircle L h) p.1 p.2)

variable {L : ℝ} [Fact (0 < L)] {h : AddCircle L → ℝ}

abbrev PeriodicBulkLp (h : AddCircle L → ℝ) :=
  Lp Cartesian 2 (volume.restrict (tube h))

/-- A bounded physical trace with its classical restriction property, as
supplied by the wall trace estimate in Lemma A.3. -/
structure PeriodicWallTrace (hc : Continuous h) where
  trace : periodicH1Graph hc →L[ℝ] PeriodicWallLp h
  trace_eq_of_contDiff (v : periodicH1Graph hc) (u : PeriodicSpace L → Cartesian)
      (hu : ContDiff ℝ 1 (liftField L u))
      (hRep : ⇑(v : PeriodicSobolevJet h).fst =ᵐ[volume.restrict (tube h)] u) :
      ⇑(trace v) =ᵐ[periodicWallMeasure h] u ∘ periodicWallPoint h

private def bulkField (hc : Continuous h) : periodicH1Graph hc →L[ℝ] PeriodicBulkLp h :=
  (WithLp.fstL 2 ℝ _ _).comp (periodicH1Graph hc).subtypeL

private def loadPairing {V G : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G] (P : V →L[ℝ] G) :
    G →L[ℝ] V →L[ℝ] ℝ :=
  ((compL ℝ V G ℝ).flip P).comp (innerSL ℝ)

/-- The bulk force and the wall traction define a bounded linear load on the
physical periodic test space. -/
def periodicTractionLoad {hc : Continuous h} (T : PeriodicWallTrace hc) :
    (PeriodicBulkLp h × PeriodicWallLp h) →L[ℝ] (periodicH1Graph hc →L[ℝ] ℝ) :=
  (loadPairing (bulkField hc)).comp (fst ℝ _ _) + (loadPairing T.trace).comp (snd ℝ _ _)

theorem periodicTractionLoad_apply {hc : Continuous h} (T : PeriodicWallTrace hc)
    (F : PeriodicBulkLp h) (b : PeriodicWallLp h) (v : periodicH1Graph hc) :
    periodicTractionLoad T (F, b) v =
      (∫ x in tube h, ⟪F x, (v : PeriodicSobolevJet h).fst x⟫_ℝ) +
        ∫ p, ⟪b p, T.trace v p⟫_ℝ ∂periodicWallMeasure h := by
  change ⟪F, (v : PeriodicSobolevJet h).fst⟫_ℝ + ⟪b, T.trace v⟫_ℝ = _
  rw [L2.inner_def, L2.inner_def]

/-- The bulk representative of the rigid axial test is the axial unit vector. -/
theorem periodicAxialTranslation_fst_ae (hc : Continuous h) :
    ⇑(periodicAxialTranslation hc : PeriodicSobolevJet h).fst =ᵐ[volume.restrict (tube h)]
      fun _ ↦ EuclideanSpace.single (2 : Fin 3) (1 : ℝ) := by
  let : IsFiniteMeasure (volume.restrict (tube h)) := isFiniteMeasure_restrict_periodicTube hc
  have he : MemLp (fun _ : PeriodicSpace L ↦ EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) 2
      (volume.restrict (tube h)) := memLp_const _
  exact he.coeFn_toLp

/-- The trace of the rigid axial test is the same axial unit vector. -/
theorem trace_periodicAxialTranslation_ae {hc : Continuous h} (T : PeriodicWallTrace hc) :
    ⇑(T.trace (periodicAxialTranslation hc)) =ᵐ[periodicWallMeasure h]
      fun _ ↦ EuclideanSpace.single (2 : Fin 3) (1 : ℝ) := by
  refine T.trace_eq_of_contDiff (periodicAxialTranslation hc)
    (fun _ ↦ EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) ?_ (periodicAxialTranslation_fst_ae hc)
  exact contDiff_const

/-- The rigid axial translation tests the sum of the bulk and wall axial resultants. -/
theorem periodicTractionLoad_axialTranslation {hc : Continuous h} (T : PeriodicWallTrace hc)
    (F : PeriodicBulkLp h) (b : PeriodicWallLp h) :
    periodicTractionLoad T (F, b) (periodicAxialTranslation hc) =
      (∫ x in tube h, F x 2) + ∫ p, b p 2 ∂periodicWallMeasure h := by
  rw [periodicTractionLoad_apply]
  apply congrArg₂ (· + ·)
  · apply integral_congr_ae
    filter_upwards [periodicAxialTranslation_fst_ae hc] with x hx
    simp only [hx, EuclideanSpace.inner_single_right, RCLike.conj_to_real, one_mul]
  · apply integral_congr_ae
    filter_upwards [trace_periodicAxialTranslation_ae T] with p hp
    simp only [hp, EuclideanSpace.inner_single_right, RCLike.conj_to_real, one_mul]

end

end DropFormation.Manuscript.S07.Lemma02PeriodicTractionLoad
