import DropFormation.Manuscript.S07.Lemma02PeriodicEquivariantKorn
import DropFormation.Manuscript.S07.Lemma02PeriodicOrthogonalAveraging
import DropFormation.Manuscript.S07.Lemma02PeriodicWeakTractionOnTube

/-!
The Hilbert-space step of Lemma 7.2 on the positive periodic tube with the
actual orthogonal average, physical trace and equivariant Korn inequality.
-/

namespace DropFormation.Manuscript.S07.Lemma02ActualPeriodicWeakInverse

open MeasureTheory Set
open AppA.Lemma01PeriodicFullInverse AppA.Lemma01PeriodicGraph AppA.Lemma01PeriodicH1Graph
open Lemma02PeriodicAveraging Lemma02PeriodicEquivariantKorn Lemma02PeriodicOrthogonalAveraging
open Lemma02PeriodicOrthogonalFields Lemma02PeriodicPhysicalWeakTraction
open Lemma02PeriodicTractionLoad Lemma02PeriodicWallRadialTrace
open Lemma02PeriodicWeakTraction Lemma02PeriodicWeakTractionOnTube

noncomputable section

variable {L : ℝ} [Fact (0 < L)] {h : AddCircle L → ℝ}

set_option maxHeartbeats 1350000 in
/-- A bounded weak inverse for the augmented traction equations on the
physical periodic tube. The formula for the axial multiplier uses the actual
surface and volume measures over one axial period. -/
theorem exists_actualPeriodicWeakInverse (hc : Continuous h) {η : ℝ} (hη : 0 < η)
    (hp : ∀ z, 0 < h z) (h₂ : ContDiff ℝ 2 (liftCircle L h)) :
    let A := (actualOrthogonalAveraging hc).toPeriodicAveraging
    let T := periodicWallTrace hc (h₂.of_le (by norm_num)) hp
    ∃ S : (equivariantTractionLoads A T × FixedDatum A) →L[ℝ] (fixedVelocity A × FixedDatum A),
      ∀ x : equivariantTractionLoads A T × FixedDatum A,
        let load := (x.1 : PeriodicBulkLp h × PeriodicWallLp h)
        IsPeriodicWeakTraction A η (periodicTractionLoad T load) x.2 (S x) ∧
        VelocityEquivariantAE h (((S x).1 : periodicH1Graph hc) : PeriodicSobolevJet h).fst ∧
        ScalarInvariantAE h ((S x).2.fst : PeriodicSourceLp h) ∧
        (S x).2.snd = -((∫ y in tube h, load.1 y 2) +
          ∫ p, load.2 p 2 ∂periodicWallMeasure h) / (volume.restrict (tube h)).real univ ∧
        ∀ w, IsPeriodicWeakTraction A η (periodicTractionLoad T load) x.2 w → w = S x :=
  exists_periodicWeakTractionOnTube (actualOrthogonalAveraging hc) hη hp h₂
    (periodicKorn_of_orthogonalAveraging (actualOrthogonalAveraging hc) hp h₂)
    (periodicViscousForm_actualAveraging hc η)

end

end DropFormation.Manuscript.S07.Lemma02ActualPeriodicWeakInverse
