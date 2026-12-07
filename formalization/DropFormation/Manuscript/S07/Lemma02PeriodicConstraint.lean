import DropFormation.Manuscript.AppA.Lemma01PeriodicAxialMode
import DropFormation.Manuscript.AppA.Lemma01PeriodicFullInverse

/-!
# The divergence and axial-integral constraint in Lemma 7.2

The divergence lift on the periodic tube is adjusted by a constant
axial translation to prescribe the axial integral.
-/

namespace DropFormation.Manuscript.S07.Lemma02PeriodicConstraint

open Function MeasureTheory
open DropFormation.Manuscript.AppA.Lemma01JetIdentity
open DropFormation.Manuscript.AppA.Lemma01PeriodicAxialMode
open DropFormation.Manuscript.AppA.Lemma01PeriodicFullInverse
open DropFormation.Manuscript.AppA.Lemma01PeriodicGraph
open DropFormation.Manuscript.AppA.Lemma01PeriodicH1Graph
open DropFormation.Manuscript.AppA.Lemma01PeriodicInverse
open DropFormation.Manuscript.AppA.Lemma01PeriodicMeanField
open DropFormation.Manuscript.AppA.Lemma01Piola
open scoped ContDiff

noncomputable section

variable {L : ℝ} [Fact (0 < L)] {h : AddCircle L → ℝ}

/-- The divergence and axial integral of a physical periodic H¹ field. -/
def periodicWeakConstraint (hc : Continuous h) :
    periodicH1Graph hc →L[ℝ] WithLp 2 (PeriodicSourceLp h × ℝ) :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ (PeriodicSourceLp h) ℝ).symm.toContinuousLinearMap.comp
    (((periodicDivergence h).comp (periodicH1Graph hc).subtypeL).prod (periodicAxialIntegral hc))

theorem periodicWeakConstraint_apply (hc : Continuous h) (u : periodicH1Graph hc) :
    WithLp.ofLp (periodicWeakConstraint hc u) =
      (periodicDivergence h u, ∫ x in tube h, (u : PeriodicSobolevJet h).fst x 2) :=
  Prod.ext rfl (periodicAxialIntegral_apply hc u)

/-- The unrestricted periodic weak constraint has a bounded linear right
inverse. The adjustment of the axial integral leaves the divergence fixed. -/
theorem exists_periodic_weakConstraintRightInverse (hc : Continuous h)
    (hp : ∀ z, 0 < h z) (h₂ : ContDiff ℝ 2 (liftCircle L h)) :
    ∃ B : WithLp 2 (PeriodicSourceLp h × ℝ) →L[ℝ] periodicH1Graph hc,
      RightInverse B (periodicWeakConstraint hc) := by
  obtain ⟨E, hE⟩ := exists_periodic_divergenceLift hc hp h₂
  let D := (periodicDivergence h).comp (periodicH1Graph hc).subtypeL
  let M := periodicAxialIntegral hc
  let e := periodicAxialTranslation hc
  have hRight : RightInverse E D := hE
  have hD : D e = 0 := by
    change (gradientTrace.compLpL 2 (volume.restrict (tube h)))
      ((periodicAxialTranslation hc : PeriodicSobolevJet h).snd) = 0
    rw [periodicAxialTranslation_snd, map_zero]
  have hM : M e ≠ 0 := by
    change periodicAxialIntegral hc (periodicAxialTranslation hc) ≠ 0
    rw [periodicAxialIntegral_periodicAxialTranslation]
    let : IsFiniteMeasure ((volume : Measure (PeriodicSpace L)).restrict (tube h)) :=
      isFiniteMeasure_restrict_periodicTube hc
    exact (periodicTubeVolume_pos hc hp).ne'
  let J := WithLp.prodContinuousLinearEquiv 2 ℝ (PeriodicSourceLp h) ℝ
  refine ⟨(augmentedLift E M e).comp J.toContinuousLinearMap, ?_⟩
  exact hilbertAugmentedLift_rightInverse D E M e hRight hD hM

end

end DropFormation.Manuscript.S07.Lemma02PeriodicConstraint
