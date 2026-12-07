import DropFormation.Manuscript.S07.Lemma02PeriodicOrthogonalWeakTraction
import DropFormation.Manuscript.S07.Lemma02PeriodicWallRadialTrace

/-!
# The weak traction inverse with the physical wall trace

The volume and wall integrals run over one axial period with unnormalized
physical measures. The bulk datum is the effective force
$F = f - \eta\nabla d$. The axial datum is the integral of the axial
velocity over the tube.
-/

namespace DropFormation.Manuscript.S07.Lemma02PeriodicWeakTractionOnTube

open MeasureTheory Set
open DropFormation.Manuscript.AppA.Lemma01PeriodicFullInverse
open DropFormation.Manuscript.AppA.Lemma01PeriodicGraph
open DropFormation.Manuscript.AppA.Lemma01PeriodicH1Graph
open DropFormation.Manuscript.S07.Lemma02PeriodicAveraging
open DropFormation.Manuscript.S07.Lemma02PeriodicOrthogonalFields
open DropFormation.Manuscript.S07.Lemma02PeriodicOrthogonalWeakTraction
open DropFormation.Manuscript.S07.Lemma02PeriodicPhysicalWeakTraction
open DropFormation.Manuscript.S07.Lemma02PeriodicStrain
open DropFormation.Manuscript.S07.Lemma02PeriodicTractionLoad
open DropFormation.Manuscript.S07.Lemma02PeriodicWallRadialTrace
open DropFormation.Manuscript.S07.Lemma02PeriodicWeakTraction

noncomputable section

variable {L : ℝ} [Fact (0 < L)] {h : AddCircle L → ℝ} {hc : Continuous h}

set_option maxHeartbeats 1400000 in
/-- The equivariant weak inverse on the actual fixed periodic tube, with
the wall trace supplied by the radial collar. -/
theorem exists_periodicWeakTractionOnTube (A : OrthogonalAveraging hc) {η : ℝ} (hη : 0 < η)
    (hp : ∀ z, 0 < h z) (h₂ : ContDiff ℝ 2 (liftCircle L h))
    (hK : PeriodicKorn A.toPeriodicAveraging)
    (hSym : ∀ u v : periodicH1Graph hc,
      periodicViscousForm hc η (A.velocity u) v = periodicViscousForm hc η u (A.velocity v)) :
    let T := periodicWallTrace hc (h₂.of_le (by norm_num)) hp
    ∃ S : (equivariantTractionLoads A.toPeriodicAveraging T × FixedDatum A.toPeriodicAveraging)
        →L[ℝ] (fixedVelocity A.toPeriodicAveraging × FixedDatum A.toPeriodicAveraging),
      ∀ x : equivariantTractionLoads A.toPeriodicAveraging T × FixedDatum A.toPeriodicAveraging,
        let load := (x.1 : PeriodicBulkLp h × PeriodicWallLp h)
        IsPeriodicWeakTraction A.toPeriodicAveraging η (periodicTractionLoad T load) x.2 (S x) ∧
        VelocityEquivariantAE h (((S x).1 : periodicH1Graph hc) : PeriodicSobolevJet h).fst ∧
        ScalarInvariantAE h ((S x).2.fst : PeriodicSourceLp h) ∧
        (S x).2.snd = -((∫ y in tube h, load.1 y 2) +
          ∫ p, load.2 p 2 ∂periodicWallMeasure h) / (volume.restrict (tube h)).real univ ∧
        ∀ w, IsPeriodicWeakTraction A.toPeriodicAveraging η (periodicTractionLoad T load) x.2 w →
          w = S x := by
  let T := periodicWallTrace hc (h₂.of_le (by norm_num)) hp
  refine Exists.elim (@exists_periodicOrthogonalWeakTractionInverse L ‹Fact (0 < L)› h hc
    A T η hη hp h₂ hK hSym) (fun S hS ↦ ⟨S, ?_⟩)
  intro x
  have hx := hS x
  let load := (x.1 : PeriodicBulkLp h × PeriodicWallLp h)
  exact ⟨hx.1, hx.2.1, hx.2.2.1,
    periodicWeakTraction_axialResultant A.toPeriodicAveraging T η hp load.1 load.2 hx.1,
    hx.2.2.2⟩

end

end DropFormation.Manuscript.S07.Lemma02PeriodicWeakTractionOnTube
