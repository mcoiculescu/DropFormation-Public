import DropFormation.Manuscript.S07.Lemma02PeriodicConstraint

/-!
# The periodic symmetry reduction for Lemma 7.2

The projections on equivariant velocity and scalar fields intertwine
divergence and preserve the axial integral. These identities restrict the
full periodic lift to the fixed subspaces.
-/

namespace DropFormation.Manuscript.S07.Lemma02PeriodicAveraging

open Function MeasureTheory
open DropFormation.Manuscript.AppA.Lemma01PeriodicAxialMode
open DropFormation.Manuscript.AppA.Lemma01PeriodicFullInverse
open DropFormation.Manuscript.AppA.Lemma01PeriodicGraph
open DropFormation.Manuscript.AppA.Lemma01PeriodicH1Graph
open DropFormation.Manuscript.AppA.Lemma01PeriodicInverse
open DropFormation.Manuscript.S07.Lemma02PeriodicConstraint
open scoped InnerProductSpace

noncomputable section

variable {L : ℝ} [Fact (0 < L)] {h : AddCircle L → ℝ}

/-- The identities needed from the horizontal orthogonal averaging operators. -/
structure PeriodicAveraging (hc : Continuous h) where
  velocity : periodicH1Graph hc →L[ℝ] periodicH1Graph hc
  pressure : PeriodicSourceLp h →L[ℝ] PeriodicSourceLp h
  velocity_idempotent : ∀ u, velocity (velocity u) = velocity u
  pressure_idempotent : ∀ q, pressure (pressure q) = pressure q
  pressure_adjoint : ∀ p q, ⟪pressure p, q⟫_ℝ = ⟪p, pressure q⟫_ℝ
  divergence_avg : ∀ u, periodicDivergence h (velocity u) = pressure (periodicDivergence h u)
  axial_avg : ∀ u, periodicAxialIntegral hc (velocity u) = periodicAxialIntegral hc u
  axial_fixed : velocity (periodicAxialTranslation hc) = periodicAxialTranslation hc

private def fixedSubspace {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (A : X →L[ℝ] X) : Submodule ℝ X :=
  (A - ContinuousLinearMap.id ℝ X).ker

private theorem mem_fixedSubspace {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (A : X →L[ℝ] X) (x : X) : x ∈ fixedSubspace A ↔ A x = x :=
  sub_eq_zero

variable {hc : Continuous h}

/-- Equivariant periodic velocities represented by fixed points of averaging. -/
def fixedVelocity (A : PeriodicAveraging hc) : Submodule ℝ (periodicH1Graph hc) :=
  fixedSubspace A.velocity

/-- Equivariant periodic pressures and scalar data. -/
def fixedPressure (A : PeriodicAveraging hc) : Submodule ℝ (PeriodicSourceLp h) :=
  fixedSubspace A.pressure

theorem isClosed_fixedVelocity (A : PeriodicAveraging hc) :
    IsClosed (fixedVelocity A : Set (periodicH1Graph hc)) :=
  (A.velocity - ContinuousLinearMap.id ℝ _).isClosed_ker

theorem isClosed_fixedPressure (A : PeriodicAveraging hc) :
    IsClosed (fixedPressure A : Set (PeriodicSourceLp h)) :=
  (A.pressure - ContinuousLinearMap.id ℝ _).isClosed_ker

theorem velocity_fixed (A : PeriodicAveraging hc) (u : fixedVelocity A) :
    A.velocity u = (u : periodicH1Graph hc) :=
  (mem_fixedSubspace A.velocity _).1 u.property

theorem pressure_fixed (A : PeriodicAveraging hc) (q : fixedPressure A) :
    A.pressure q = (q : PeriodicSourceLp h) :=
  (mem_fixedSubspace A.pressure _).1 q.property

def averagedVelocity (A : PeriodicAveraging hc) : periodicH1Graph hc →L[ℝ] fixedVelocity A :=
  A.velocity.codRestrict (fixedVelocity A) fun u ↦
    (mem_fixedSubspace A.velocity _).2 (A.velocity_idempotent u)

theorem coe_averagedVelocity (A : PeriodicAveraging hc) (u : periodicH1Graph hc) :
    (averagedVelocity A u : periodicH1Graph hc) = A.velocity u :=
  rfl

/-- The axial test is equivariant. -/
def fixedAxialTranslation (A : PeriodicAveraging hc) : fixedVelocity A :=
  ⟨periodicAxialTranslation hc, (mem_fixedSubspace A.velocity _).2 A.axial_fixed⟩

def fixedDivergence (A : PeriodicAveraging hc) : fixedVelocity A →L[ℝ] fixedPressure A :=
  (((periodicDivergence h).comp (periodicH1Graph hc).subtypeL).comp
    (fixedVelocity A).subtypeL).codRestrict (fixedPressure A) fun u ↦
    (mem_fixedSubspace A.pressure _).2
      ((A.divergence_avg u).symm.trans (congrArg (fun v : periodicH1Graph hc ↦
        periodicDivergence h v) (velocity_fixed A u)))

abbrev FixedDatum (A : PeriodicAveraging hc) := WithLp 2 (fixedPressure A × ℝ)

/-- The divergence and axial integral on equivariant velocities. -/
def fixedConstraint (A : PeriodicAveraging hc) : fixedVelocity A →L[ℝ] FixedDatum A :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ (fixedPressure A) ℝ).symm.toContinuousLinearMap.comp
    ((fixedDivergence A).prod ((periodicAxialIntegral hc).comp (fixedVelocity A).subtypeL))

theorem fixedConstraint_fst (A : PeriodicAveraging hc) (u : fixedVelocity A) :
    ((fixedConstraint A u).fst : PeriodicSourceLp h) = periodicDivergence h (u : periodicH1Graph hc) :=
  rfl

theorem fixedConstraint_snd (A : PeriodicAveraging hc) (u : fixedVelocity A) :
    (fixedConstraint A u).snd = periodicAxialIntegral hc (u : periodicH1Graph hc) :=
  rfl

private def fixedDatumInclusion (A : PeriodicAveraging hc) :
    FixedDatum A →L[ℝ] WithLp 2 (PeriodicSourceLp h × ℝ) :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ (PeriodicSourceLp h) ℝ).symm.toContinuousLinearMap.comp
    (((fixedPressure A).subtypeL.comp (WithLp.fstL 2 ℝ _ _)).prod (WithLp.sndL 2 ℝ _ _))

set_option maxHeartbeats 700000 in
/-- Average the full periodic lift to obtain the equivariant lift. -/
theorem exists_fixedConstraintRightInverse (A : PeriodicAveraging hc)
    (hp : ∀ z, 0 < h z) (h₂ : ContDiff ℝ 2 (liftCircle L h)) :
    ∃ E : FixedDatum A →L[ℝ] fixedVelocity A, RightInverse E (fixedConstraint A) := by
  obtain ⟨E, hE⟩ := exists_periodic_weakConstraintRightInverse hc hp h₂
  let S := fixedDatumInclusion A
  refine ⟨(averagedVelocity A).comp (E.comp S), ?_⟩
  intro q
  let u := E (S q)
  have hLift := hE (S q)
  have hD : periodicDivergence h u = (q.fst : PeriodicSourceLp h) :=
    congrArg WithLp.fst hLift
  have hM : periodicAxialIntegral hc u = q.snd :=
    congrArg WithLp.snd hLift
  change fixedConstraint A (averagedVelocity A u) = q
  apply (WithLp.ofLp_injective 2)
  apply Prod.ext
  · apply Subtype.ext
    change ((fixedConstraint A (averagedVelocity A u)).fst : PeriodicSourceLp h) =
      (q.fst : PeriodicSourceLp h)
    rw [fixedConstraint_fst, coe_averagedVelocity, A.divergence_avg, hD, pressure_fixed]
  · change (fixedConstraint A (averagedVelocity A u)).snd = q.snd
    rw [fixedConstraint_snd, coe_averagedVelocity, A.axial_avg, hM]

end

end DropFormation.Manuscript.S07.Lemma02PeriodicAveraging
