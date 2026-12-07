import DropFormation.Manuscript.AppA.Lemma01PhysicalCutInverse
import DropFormation.Manuscript.AppA.Lemma01MeanZeroDensity

/-!
# The periodic mean-zero divergence lift

Pull the datum to the cut cell, solve on that cell, and periodize the
zero-trace velocity and its gradient. The trace of the periodized
gradient recovers the original quotient datum.
-/

namespace DropFormation.Manuscript.AppA.Lemma01PeriodicInverse

open Bornology MeasureTheory Set
open DropFormation.Manuscript.AppA.Lemma01JetIdentity
open DropFormation.Manuscript.AppA.Lemma01LiftExtension
open DropFormation.Manuscript.AppA.Lemma01LpRestriction
open DropFormation.Manuscript.AppA.Lemma01MeanZeroDensity
open DropFormation.Manuscript.AppA.Lemma01MeanZeroInverse
open DropFormation.Manuscript.AppA.Lemma01PeriodicGraph
open DropFormation.Manuscript.AppA.Lemma01Periodization
open DropFormation.Manuscript.AppA.Lemma01PhysicalCutInverse
open DropFormation.Manuscript.AppA.Lemma01PiolaCommute
open DropFormation.Manuscript.AppA.Lemma01ZeroTraceGraph

noncomputable section

variable {L : ℝ} [Fact (0 < L)] {h : AddCircle L → ℝ}

/-- The covering projection preserves volume when restricted to the
open cut tube. -/
theorem measurePreserving_periodicProjection_cut (hc : Continuous h) :
    MeasurePreserving (periodicProjection L) (volume.restrict (cutTube h))
      (volume.restrict (tube h)) := by
  rw [restrict_cutTube_eq_fundamentalTube]
  exact measurePreserving_periodicProjection_tube hc

private abbrev PeriodicSource := Lp ℝ 2 (volume.restrict (tube h))

private def sourceCut (hc : Continuous h) :
    PeriodicSource (h := h) →L[ℝ] Lp ℝ 2 (volume.restrict (cutTube h)) :=
  (Lp.compMeasurePreservingₗᵢ ℝ (periodicProjection L)
    (measurePreserving_periodicProjection_cut hc)).toContinuousLinearMap

private theorem sourceCut_coeFn (hc : Continuous h) (q : PeriodicSource (h := h)) :
    ⇑(sourceCut hc q) =ᵐ[volume.restrict (cutTube h)] liftField L q :=
  Lp.coeFn_compMeasurePreserving q (measurePreserving_periodicProjection_cut hc)

private theorem integral_sourceCut (hc : Continuous h) (q : PeriodicSource (h := h)) :
    (∫ x in cutTube h, sourceCut hc q x) = ∫ x in tube h, q x := by
  let hPres := measurePreserving_periodicProjection_cut hc
  let f : PeriodicSpace L → ℝ := q
  have hf : AEStronglyMeasurable f ((volume.restrict (cutTube h)).map (periodicProjection L)) := by
    rw [hPres.map_eq]
    exact (Lp.stronglyMeasurable q).aestronglyMeasurable
  calc
    _ = ∫ x in cutTube h, f (periodicProjection L x) :=
      integral_congr_ae (sourceCut_coeFn hc q)
    _ = ∫ y, f y ∂(volume.restrict (cutTube h)).map (periodicProjection L) :=
      (integral_map hPres.measurable.aemeasurable hf).symm
    _ = _ := by rw [hPres.map_eq]

/-- Divergence on the periodic Sobolev jet is the trace of its gradient. -/
def periodicDivergence (h : AddCircle L → ℝ) :
    PeriodicSobolevJet h →L[ℝ] PeriodicSource (h := h) :=
  (gradientTrace.compLpL 2 (volume.restrict (tube h))).comp (WithLp.sndL 2 ℝ _ _)

private theorem periodicDivergence_periodizeZeroTraceGraph (hc : Continuous h)
    (w : zeroTraceGraph (cutTube h)) :
    periodicDivergence h (periodizeZeroTraceGraph hc w) =
      periodizeLp hc (divergenceClass (cutTube h) w) := by
  exact (periodizeLp_compLpL hc gradientTrace (w : SobolevJet).snd).symm

/-- The open cut inverse yields a bounded mean-zero periodic inverse,
whose range has a distributional gradient across the axial seam. -/
theorem exists_periodic_meanZeroDivergenceLift
    (hc : Continuous h) (hp : ∀ z, 0 < h z) (h₂ : ContDiff ℝ 2 (liftCircle L h)) :
    ∃ hFinite : IsFiniteMeasure ((volume : Measure (PeriodicSpace L)).restrict (tube h)),
      letI : IsFiniteMeasure ((volume : Measure (PeriodicSpace L)).restrict (tube h)) := hFinite
      ∃ B : (l2IntegralCLM ((volume : Measure (PeriodicSpace L)).restrict (tube h))).ker
        →L[ℝ] periodicZeroTraceGraph hc,
        ∀ q, periodicDivergence h (B q) = (q : PeriodicSource (h := h)) := by
  obtain ⟨hBound, B, hB⟩ := exists_physicalCutTube_meanZeroDivergenceLift Fact.out hc hp h₂
  let hPres := measurePreserving_periodicProjection_cut hc
  have hFinite : IsFiniteMeasure ((volume : Measure (PeriodicSpace L)).restrict (tube h)) := by
    refine ⟨?_⟩
    rw [← hPres.map_eq, Measure.map_apply hPres.measurable MeasurableSet.univ, preimage_univ]
    simpa only [Measure.restrict_apply_univ] using
      (hBound.measure_lt_top : (volume : Measure Cartesian) (cutTube h) < ⊤)
  let : IsFiniteMeasure ((volume : Measure (PeriodicSpace L)).restrict (tube h)) := hFinite
  let M := (l2IntegralCLM ((volume : Measure (PeriodicSpace L)).restrict (tube h))).ker
  let Q : M →L[ℝ] meanZeroL2 (cutTube h) hBound :=
    ((sourceCut hc).comp M.subtypeL).codRestrict (meanZeroL2 (cutTube h) hBound) fun q ↦
      (mem_meanZeroL2_iff hBound _).2 ((integral_sourceCut hc q).trans q.property)
  let T := periodizeZeroTraceGraph hc
  refine ⟨hFinite, T.comp (B.comp Q), ?_⟩
  intro q
  change periodicDivergence h (T (B (Q q))) = _
  rw [periodicDivergence_periodizeZeroTraceGraph hc]
  apply periodizeLp_eq_of_liftField_ae hc
  rw [← restrict_cutTube_eq_fundamentalTube]
  have hRep := (restrictionLp_coeFn (cutTube h) (divergenceClass (cutTube h) (B (Q q)))).symm
  change ⇑(divergenceClass (cutTube h) (B (Q q))) =ᵐ[volume.restrict (cutTube h)]
    ⇑(restrictedDivergence (cutTube h) (B (Q q))) at hRep
  rw [hB] at hRep
  exact hRep.trans (sourceCut_coeFn hc q)

end

end DropFormation.Manuscript.AppA.Lemma01PeriodicInverse
