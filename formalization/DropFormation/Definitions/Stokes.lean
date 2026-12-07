import DropFormation.Definitions.Geometry
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Laplacian
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# The classical Stokes traction problem

These definitions encode (1) and (2) of the reference manuscript. Fields on the
periodic spatial quotient are differentiated on the Euclidean covering space.
-/

open MeasureTheory Set

namespace DropFormation

/-- The Euclidean lift of a field on the periodic spatial quotient. -/
def liftField (L : ℝ) {E : Type*} (f : PeriodicSpace L → E) : Cartesian → E :=
  f ∘ periodicProjection L

/-- The lifted open liquid domain. -/
def liftedTube {L : ℝ} (h : AddCircle L → ℝ) : Set Cartesian :=
  periodicProjection L ⁻¹' tube h

/-- The lifted closure of the liquid domain. -/
def liftedClosedTube {L : ℝ} (h : AddCircle L → ℝ) : Set Cartesian :=
  periodicProjection L ⁻¹' closure (tube h)

/-- The lifted free surface. -/
def liftedSurface {L : ℝ} (h : AddCircle L → ℝ) : Set Cartesian :=
  periodicProjection L ⁻¹' surface h

/-- One axial period of the open liquid domain, used for the volume integral. -/
def fundamentalTube {L : ℝ} (h : AddCircle L → ℝ) : Set Cartesian :=
  liftedTube h ∩ {x | x 2 ∈ Ico 0 L}

theorem isOpen_liftedTube {L : ℝ} {h : AddCircle L → ℝ} (hh : Continuous h) :
    IsOpen (liftedTube h) :=
  (isOpen_tube hh).preimage (continuous_periodicProjection L)

theorem measurableSet_fundamentalTube {L : ℝ} {h : AddCircle L → ℝ}
    (hh : Continuous h) : MeasurableSet (fundamentalTube h) :=
  (isOpen_liftedTube hh).measurableSet.inter <|
    measurableSet_Ico.preimage (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 2).measurable

/-- The axial integral is well-defined for continuous fields on the closed liquid tube. -/
theorem axialIntegrable_of_continuous {L : ℝ} [Fact (0 < L)]
    {h : AddCircle L → ℝ} (hh : Continuous h) {u : Velocity L}
    (hu : ContinuousOn (liftField L u) (liftedClosedTube h)) :
    IntegrableOn (fun x => liftField L u x 2) (fundamentalTube h) := by
  obtain ⟨C, hC⟩ := (isCompact_range hh).isBounded.exists_norm_le
  have hCnonneg : 0 ≤ C := (norm_nonneg (h 0)).trans (hC _ (mem_range_self 0))
  have hL : 0 < L := Fact.out
  let K : Set Cartesian := Metric.closedBall 0 (C + L) ∩ liftedClosedTube h
  have hK : IsCompact K :=
    (isCompact_closedBall _ _).inter_right <|
      isClosed_closure.preimage (continuous_periodicProjection L)
  have ht : fundamentalTube h ⊆ K := by
    intro x hx
    refine ⟨?_, subset_closure hx.1⟩
    have hx0 : 0 ≤ x 2 := hx.2.1
    have hxL : x 2 ≤ L := hx.2.2.le
    have hxy : ‖(periodicProjection L x).1‖ ≤ C :=
      (le_of_lt hx.1).trans
        ((Real.le_norm_self _).trans (hC _ (mem_range_self (periodicProjection L x).2)))
    have hxsq : ‖x‖ ^ 2 = ‖(periodicProjection L x).1‖ ^ 2 + (x 2) ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
      simp [Fin.sum_univ_three, Fin.sum_univ_two, periodicProjection]
    rw [Metric.mem_closedBall, dist_zero_right, ← sq_le_sq₀ (norm_nonneg x)
      (add_nonneg hCnonneg hL.le), hxsq]
    have hxySq := (sq_le_sq₀ (norm_nonneg _) hCnonneg).2 hxy
    have hzSq := (sq_le_sq₀ hx0 hL.le).2 hxL
    nlinarith [mul_nonneg hCnonneg hL.le]
  have hc : ContinuousOn (fun x => liftField L u x 2) K :=
    (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 2).comp_continuousOn
      (hu.mono fun _ hx => hx.2)
  exact hc.integrableOn_of_subset_isCompact hK (measurableSet_fundamentalTube hh) ht
    (ne_top_of_le_ne_top hK.measure_ne_top (measure_mono ht))

/-- Divergence in Cartesian coordinates, evaluated on the derivative of a vector field. -/
noncomputable def divergenceOf (A : Cartesian →L[ℝ] Cartesian) : ℝ :=
  ∑ i : Fin 3, A (EuclideanSpace.single i 1) i

/-- The strain tensor associated to the spatial velocity gradient. -/
noncomputable def strain (A : Cartesian →L[ℝ] Cartesian) : Cartesian →L[ℝ] Cartesian :=
  (1 / 2 : ℝ) • (A + ContinuousLinearMap.adjoint A)

/-- Cauchy stress at viscosity `η`, pressure `p`, and spatial velocity gradient `A`. -/
noncomputable def stress (η p : ℝ) (A : Cartesian →L[ℝ] Cartesian) :
    Cartesian →L[ℝ] Cartesian :=
  (-p) • ContinuousLinearMap.id ℝ Cartesian + (2 * η) • strain A

/-- The instantaneous classical traction problem, with traces from inside the liquid. -/
structure ClassicalStokes {L : ℝ} (η γ : ℝ) (h : AddCircle L → ℝ)
    (u : Velocity L) (p : Pressure L) : Prop where
  velocityInterior : ContDiffOn ℝ 2 (liftField L u) (liftedTube h)
  velocityClosure : ContDiffOn ℝ 1 (liftField L u) (liftedClosedTube h)
  pressureInterior : ContDiffOn ℝ 1 (liftField L p) (liftedTube h)
  pressureClosure : ContinuousOn (liftField L p) (liftedClosedTube h)
  axisymmetric : AxisymmetricOn (closure (tube h)) u
  swirlFree : SwirlFreeOn (closure (tube h)) u
  momentum : ∀ x ∈ liftedTube h,
    (-η) • InnerProductSpace.laplacianWithin (liftField L u) (liftedTube h) x +
      gradientWithin (liftField L p) (liftedTube h) x = 0
  incompressible : ∀ x ∈ liftedTube h,
    divergenceOf (fderivWithin ℝ (liftField L u) (liftedTube h) x) = 0
  traction : ∀ x ∈ liftedSurface h,
    let n := outwardNormal h (periodicProjection L x).1 (x 2)
    stress η (liftField L p x) (fderivWithin ℝ (liftField L u) (liftedClosedTube h) x) n =
      (-γ * curvature h (x 2)) • n
  axialNormalization : (∫ x in fundamentalTube h, liftField L u x 2) = 0

theorem ClassicalStokes.axialIntegrable {L η γ : ℝ} [Fact (0 < L)]
    {h : AddCircle L → ℝ} (hh : Continuous h) {u : Velocity L} {p : Pressure L}
    (hs : ClassicalStokes η γ h u p) :
    IntegrableOn (fun x => liftField L u x 2) (fundamentalTube h) :=
  axialIntegrable_of_continuous hh hs.velocityClosure.continuousOn

/-- Equality of classical fields on the closed liquid domain. -/
def SameStokesFields {L : ℝ} (h : AddCircle L → ℝ) (u u' : Velocity L)
    (p p' : Pressure L) : Prop :=
  EqOn u u' (closure (tube h)) ∧ EqOn p p' (closure (tube h))

/-- The wall velocity in the graph equation, evaluated at the meridian `x₂ = 0`. -/
noncomputable def kinematicVelocity {L : ℝ} (h : AddCircle L → ℝ)
    (u : Velocity L) (z : ℝ) : ℝ :=
  let wall : PeriodicSpace L := (WithLp.toLp 2 ![liftCircle L h z, 0], (z : AddCircle L))
  radialVelocity u wall - deriv (liftCircle L h) z * axialVelocity u wall

/-- The graph equation on a time domain. At its initial point the derivative is one-sided. -/
def KinematicOn {L : ℝ} (times : Set ℝ) (h : ℝ → AddCircle L → ℝ)
    (u : ℝ → Velocity L) : Prop :=
  ∀ t ∈ times, ∀ z : ℝ,
    HasDerivWithinAt (fun τ => liftCircle L (h τ) z)
      (kinematicVelocity (h t) (u t) z) times t

end DropFormation
