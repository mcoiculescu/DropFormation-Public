import DropFormation.Manuscript.S07.Lemma02PeriodicTractionLoad
import DropFormation.Manuscript.S07.Lemma02PeriodicWeakTraction

/-!
# The physical weak stress and the axial resultant in Lemma 7.2

The bulk and lateral loads use the volume and surface measures of the
fixed periodic tube. The axial translation evaluates the load at the sum
of its two axial resultants.
-/

namespace DropFormation.Manuscript.S07.Lemma02PeriodicPhysicalWeakTraction

open ContinuousLinearMap InnerProductSpace MeasureTheory
open DropFormation.Manuscript.AppA.Lemma01JetIdentity
open DropFormation.Manuscript.AppA.Lemma01PeriodicAxialMode
open DropFormation.Manuscript.AppA.Lemma01PeriodicFullInverse
open DropFormation.Manuscript.AppA.Lemma01PeriodicGraph
open DropFormation.Manuscript.AppA.Lemma01PeriodicH1Graph
open DropFormation.Manuscript.AppA.Lemma01PeriodicInverse
open DropFormation.Manuscript.S07.Lemma02PeriodicAveraging
open DropFormation.Manuscript.S07.Lemma02PeriodicStrain
open DropFormation.Manuscript.S07.Lemma02PeriodicTractionLoad
open DropFormation.Manuscript.S07.Lemma02PeriodicWeakTraction
open scoped InnerProductSpace

noncomputable section

variable {L : ℝ} [Fact (0 < L)] {h : AddCircle L → ℝ} {hc : Continuous h}

set_option maxHeartbeats 500000 in
theorem periodicPressurePairing_eq_integral (p : PeriodicSourceLp h) (v : periodicH1Graph hc) :
    ⟪p, periodicDivergence h v⟫_ℝ =
      ∫ x in tube h, p x * divergenceOf (gradientOperator ((v : PeriodicSobolevJet h).snd x)) := by
  rw [L2.inner_def]
  apply integral_congr_ae
  have hDiv := gradientTrace.coeFn_compLpL (v : PeriodicSobolevJet h).snd
  filter_upwards [hDiv] with x hx
  change ⟪p x, periodicDivergence h v x⟫_ℝ =
    p x * divergenceOf (gradientOperator ((v : PeriodicSobolevJet h).snd x))
  rw [Real.inner_apply, divergenceOf_gradientOperator, ← gradientTrace_apply]
  exact congrArg (p x * ·) hx

set_option maxHeartbeats 650000 in
/-- The physical weak stress equation with effective body force `F = f - η ∇d`. -/
theorem periodicWeakTraction_integrals (A : PeriodicAveraging hc) (T : PeriodicWallTrace hc)
    (η : ℝ) (F : PeriodicBulkLp h) (b : PeriodicWallLp h)
    {d : FixedDatum A} {w : fixedVelocity A × FixedDatum A}
    (hw : IsPeriodicWeakTraction A η (periodicTractionLoad T (F, b)) d w)
    (v : periodicH1Graph hc) :
    periodicViscousForm hc η (w.1 : periodicH1Graph hc) v -
        (∫ x in tube h, (w.2.fst : PeriodicSourceLp h) x *
          divergenceOf (gradientOperator ((v : PeriodicSobolevJet h).snd x))) =
      (∫ x in tube h, ⟪F x, (v : PeriodicSobolevJet h).fst x⟫_ℝ) +
      (∫ p, ⟪b p, T.trace v p⟫_ℝ ∂periodicWallMeasure h) +
      w.2.snd * ∫ x in tube h, (v : PeriodicSobolevJet h).fst x 2 := by
  have hW := hw.2 v
  rw [periodicPressurePairing_eq_integral, periodicTractionLoad_apply, periodicAxialIntegral_apply] at hW
  linarith only [hW]

/-- The unnormalized physical axial resultant determines the multiplier. -/
theorem periodicWeakTraction_axialResultant (A : PeriodicAveraging hc) (T : PeriodicWallTrace hc)
    (η : ℝ) (hp : ∀ z, 0 < h z) (F : PeriodicBulkLp h) (b : PeriodicWallLp h)
    {d : FixedDatum A} {w : fixedVelocity A × FixedDatum A}
    (hw : IsPeriodicWeakTraction A η (periodicTractionLoad T (F, b)) d w) :
    w.2.snd = -((∫ x in tube h, F x 2) + ∫ p, b p 2 ∂periodicWallMeasure h) /
      (volume.restrict (tube h)).real Set.univ := by
  rw [periodicWeakTraction_axialMultiplier A η hp (periodicTractionLoad T (F, b)) hw,
    periodicTractionLoad_axialTranslation]

/-- The actual volume and wall data whose work is invariant under averaging. -/
def equivariantTractionLoads (A : PeriodicAveraging hc) (T : PeriodicWallTrace hc) :
    Submodule ℝ (PeriodicBulkLp h × PeriodicWallLp h) :=
  (invariantLoad A).comap (periodicTractionLoad T).toLinearMap

private def tractionLoadInclusion (A : PeriodicAveraging hc) (T : PeriodicWallTrace hc) :
    equivariantTractionLoads A T →L[ℝ] invariantLoad A :=
  ((periodicTractionLoad T).comp (equivariantTractionLoads A T).subtypeL).codRestrict
    (invariantLoad A) fun x ↦ x.property

set_option maxHeartbeats 850000 in
/-- The bounded weak inverse for volume and wall loads with the geometric
trace, projected data, and the zero-axial Korn bound. -/
theorem exists_periodicPhysicalWeakTractionInverse (A : PeriodicAveraging hc)
    (T : PeriodicWallTrace hc) {η : ℝ} (hη : 0 < η) (hp : ∀ z, 0 < h z)
    (h₂ : ContDiff ℝ 2 (liftCircle L h)) (hK : PeriodicKorn A)
    (hSym : ∀ u v : periodicH1Graph hc,
      periodicViscousForm hc η (A.velocity u) v = periodicViscousForm hc η u (A.velocity v)) :
    ∃ S : (equivariantTractionLoads A T × FixedDatum A) →L[ℝ] (fixedVelocity A × FixedDatum A),
      ∀ x, IsPeriodicWeakTraction A η (periodicTractionLoad T x.1) x.2 (S x) ∧
        ∀ w, IsPeriodicWeakTraction A η (periodicTractionLoad T x.1) x.2 w → w = S x := by
  obtain ⟨S, hS⟩ := exists_periodicWeakTractionInverse A hη hp h₂ hK hSym
  let J : (equivariantTractionLoads A T × FixedDatum A) →L[ℝ]
      (invariantLoad A × FixedDatum A) :=
    ((tractionLoadInclusion A T).comp (fst ℝ _ _)).prod (snd ℝ _ _)
  exact ⟨S.comp J, fun x ↦ hS (J x)⟩

end

end DropFormation.Manuscript.S07.Lemma02PeriodicPhysicalWeakTraction
