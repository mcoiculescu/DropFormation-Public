import DropFormation.Manuscript.S07.Lemma02PeriodicOrthogonalFields
import DropFormation.Manuscript.S07.Lemma02PeriodicPhysicalWeakTraction

/-!
# Horizontal equivariance in the periodic weak traction problem

The fixed-point realization of the averaging operators is identified
by their almost-everywhere rotation and reflection conditions on the
physical quotient.
-/

namespace DropFormation.Manuscript.S07.Lemma02PeriodicOrthogonalWeakTraction

open MeasureTheory
open DropFormation.Manuscript.AppA.Lemma01PeriodicFullInverse
open DropFormation.Manuscript.AppA.Lemma01PeriodicGraph
open DropFormation.Manuscript.AppA.Lemma01PeriodicH1Graph
open DropFormation.Manuscript.S07.Lemma02PeriodicAveraging
open DropFormation.Manuscript.S07.Lemma02PeriodicOrthogonalFields
open DropFormation.Manuscript.S07.Lemma02PeriodicPhysicalWeakTraction
open DropFormation.Manuscript.S07.Lemma02PeriodicStrain
open DropFormation.Manuscript.S07.Lemma02PeriodicTractionLoad
open DropFormation.Manuscript.S07.Lemma02PeriodicWeakTraction

noncomputable section

variable {L : ℝ} [Fact (0 < L)] {h : AddCircle L → ℝ} {hc : Continuous h}

/-- The fixed fields of the orthogonal averages are characterized in the
physical volume measure by rotations and the meridian reflection. -/
structure OrthogonalAveraging (hc : Continuous h) extends PeriodicAveraging hc where
  velocity_characterization : ∀ u : periodicH1Graph hc, velocity u = u ↔
    VelocityEquivariantAE h (u : PeriodicSobolevJet h).fst
  scalar_characterization : ∀ p : PeriodicSourceLp h, pressure p = p ↔ ScalarInvariantAE h p

theorem fixedVelocity_equivariant (A : OrthogonalAveraging hc)
    (u : fixedVelocity A.toPeriodicAveraging) :
    VelocityEquivariantAE h ((u : periodicH1Graph hc) : PeriodicSobolevJet h).fst :=
  (A.velocity_characterization _).1 (velocity_fixed A.toPeriodicAveraging u)

theorem fixedPressure_invariant (A : OrthogonalAveraging hc)
    (p : fixedPressure A.toPeriodicAveraging) :
    ScalarInvariantAE h (p : PeriodicSourceLp h) :=
  (A.scalar_characterization _).1 (pressure_fixed A.toPeriodicAveraging p)

/-- The invariant pressure space includes the constant pressure mode. -/
theorem constant_mem_fixedPressure (A : OrthogonalAveraging hc) (p : PeriodicSourceLp h)
    (c : ℝ) (hp : ⇑p =ᵐ[volume.restrict (tube h)] fun _ ↦ c) :
    p ∈ fixedPressure A.toPeriodicAveraging := by
  have hConst : ScalarInvariantAE h (fun _ ↦ c) :=
    ⟨fun _ ↦ Filter.EventuallyEq.rfl, Filter.EventuallyEq.rfl⟩
  have hFix := (A.scalar_characterization p).2 (hConst.congr hc hp.symm)
  change A.pressure p - p = 0
  exact sub_eq_zero.mpr hFix

set_option maxHeartbeats 1350000 in
/-- The fixed-tube weak inverse gives horizontally equivariant velocity
and invariant pressure in the physical volume measure. -/
theorem exists_periodicOrthogonalWeakTractionInverse
    (A : OrthogonalAveraging hc) (T : PeriodicWallTrace hc) {η : ℝ} (hη : 0 < η)
    (hp : ∀ z, 0 < h z) (h₂ : ContDiff ℝ 2 (liftCircle L h))
    (hK : PeriodicKorn A.toPeriodicAveraging)
    (hSym : ∀ u v : periodicH1Graph hc,
      periodicViscousForm hc η (A.velocity u) v = periodicViscousForm hc η u (A.velocity v)) :
    ∃ S : (equivariantTractionLoads A.toPeriodicAveraging T × FixedDatum A.toPeriodicAveraging)
        →L[ℝ] (fixedVelocity A.toPeriodicAveraging × FixedDatum A.toPeriodicAveraging),
      ∀ x, IsPeriodicWeakTraction A.toPeriodicAveraging η (periodicTractionLoad T x.1) x.2 (S x) ∧
        VelocityEquivariantAE h (((S x).1 : periodicH1Graph hc) : PeriodicSobolevJet h).fst ∧
        ScalarInvariantAE h ((S x).2.fst : PeriodicSourceLp h) ∧
        ∀ w, IsPeriodicWeakTraction A.toPeriodicAveraging η (periodicTractionLoad T x.1) x.2 w →
          w = S x := by
  exact Exists.elim (@exists_periodicPhysicalWeakTractionInverse L ‹Fact (0 < L)› h hc
    A.toPeriodicAveraging T η hη hp h₂ hK hSym) (fun S hS ↦
      ⟨S, fun x ↦ ⟨(hS x).1, fixedVelocity_equivariant A (S x).1,
        fixedPressure_invariant A (S x).2.fst, (hS x).2⟩⟩)

end

end DropFormation.Manuscript.S07.Lemma02PeriodicOrthogonalWeakTraction
