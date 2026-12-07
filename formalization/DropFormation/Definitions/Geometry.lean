import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Topology.Instances.AddCircle.Real

/-!
# Periodic tube geometry

The spatial setting of §1 of the reference manuscript. The tube is a subset of the
periodic product. Spatial derivatives of fields on it use the Euclidean covering space.
-/

namespace DropFormation

open Set

/-- A transverse plane with Cartesian coordinates numbered 0 and 1. -/
abbrev Transverse := EuclideanSpace ℝ (Fin 2)

/-- Cartesian space with axial coordinate numbered 2. -/
abbrev Cartesian := EuclideanSpace ℝ (Fin 3)

/-- The spatial quotient ℝ² × 𝕋_L. -/
abbrev PeriodicSpace (L : ℝ) := Transverse × AddCircle L

/-- Cartesian coordinates paired with the periodic axial coordinate. -/
def periodicProjection (L : ℝ) (x : Cartesian) : PeriodicSpace L :=
  (WithLp.toLp 2 ![x 0, x 1], (x 2 : AddCircle L))

theorem continuous_periodicProjection (L : ℝ) : Continuous (periodicProjection L) := by
  apply Continuous.prodMk
  · apply (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).comp
    apply continuous_pi
    intro i
    fin_cases i <;> exact PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) _
  · exact (AddCircle.continuous_mk' L).comp (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 2)

/-- The open fluid tube at a fixed time. -/
def tube {L : ℝ} (h : AddCircle L → ℝ) : Set (PeriodicSpace L) :=
  {x | ‖x.1‖ < h x.2}

/-- The free boundary of the fluid tube. -/
def surface {L : ℝ} (h : AddCircle L → ℝ) : Set (PeriodicSpace L) :=
  frontier (tube h)

/-- The peripheral circle at each axial coordinate. -/
def radiusGraph {L : ℝ} (h : AddCircle L → ℝ) : Set (PeriodicSpace L) :=
  {x | ‖x.1‖ = h x.2}

theorem mem_tube_iff {L : ℝ} {h : AddCircle L → ℝ} {x : PeriodicSpace L}
    (hx : 0 < h x.2) :
    x ∈ tube h ↔ x.1 0 ^ 2 + x.1 1 ^ 2 < h x.2 ^ 2 := by
  change ‖x.1‖ < h x.2 ↔ _
  rw [← sq_lt_sq₀ (norm_nonneg x.1) hx.le, EuclideanSpace.real_norm_sq_eq]
  simp [Fin.sum_univ_two]

theorem isOpen_tube {L : ℝ} {h : AddCircle L → ℝ} (hh : Continuous h) :
    IsOpen (tube h) :=
  isOpen_lt continuous_fst.norm (hh.comp continuous_snd)

/-- For a positive continuous radius the topological boundary is its radius graph. -/
theorem surface_eq_radiusGraph {L : ℝ} {h : AddCircle L → ℝ}
    (hh : Continuous h) (hp : ∀ z, 0 < h z) :
    surface h = radiusGraph h := by
  have hc : closure (tube h) ⊆ {x : PeriodicSpace L | ‖x.1‖ ≤ h x.2} := by
    apply closure_minimal _ (isClosed_le continuous_fst.norm (hh.comp continuous_snd))
    intro x hx
    change ‖x.1‖ ≤ h x.2
    exact le_of_lt (show ‖x.1‖ < h x.2 from hx)
  rw [surface, frontier, (isOpen_tube hh).interior_eq]
  ext x
  constructor
  · intro hx
    exact le_antisymm (hc hx.1) (le_of_not_gt hx.2)
  · intro hx
    change ‖x.1‖ = h x.2 at hx
    constructor
    · have hm : MapsTo (fun s : ℝ => (s • x.1, x.2)) (Ioo 0 1) (tube h) := by
        intro s hs
        change ‖s • x.1‖ < h x.2
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hs.1, hx]
        simpa only [one_mul] using mul_lt_mul_of_pos_right hs.2 (hp x.2)
      have ht : (1 : ℝ) ∈ closure (Ioo (0 : ℝ) 1) := by
        rw [closure_Ioo zero_ne_one]
        exact ⟨zero_le_one, le_rfl⟩
      simpa only [one_smul] using
        hm.closure ((continuous_id.smul continuous_const).prodMk continuous_const) ht
    · change ¬ ‖x.1‖ < h x.2
      exact hx.not_lt

/-- A function on the axial circle lifted to the real line. -/
def liftCircle (L : ℝ) {E : Type*} (f : AddCircle L → E) (z : ℝ) : E :=
  f (z : AddCircle L)

theorem liftCircle_periodic {L : ℝ} {E : Type*} (f : AddCircle L → E) :
    Function.Periodic (liftCircle L f) L := by
  intro z
  simp only [liftCircle, AddCircle.coe_add_period]

private theorem periodic_deriv {f : ℝ → ℝ} {L : ℝ}
    (hf : Function.Periodic f L) : Function.Periodic (deriv f) L := by
  intro z
  rw [← deriv_comp_add_const f L z, show (fun w ↦ f (w + L)) = f from funext hf]

/-- The nonlinear curvature in §1, evaluated at a real axial coordinate. -/
noncomputable def curvature {L : ℝ} (h : AddCircle L → ℝ) (z : ℝ) : ℝ :=
  let slope := deriv (liftCircle L h) z
  let normalFactor := Real.sqrt (1 + slope ^ 2)
  1 / (liftCircle L h z * normalFactor) - deriv (deriv (liftCircle L h)) z / normalFactor ^ 3

/-- The outward unit normal on the lifted radius graph. Its third coordinate is axial. -/
noncomputable def outwardNormal {L : ℝ} (h : AddCircle L → ℝ)
    (x : Transverse) (z : ℝ) : Cartesian :=
  let slope := deriv (liftCircle L h) z
  let normalFactor := Real.sqrt (1 + slope ^ 2)
  WithLp.toLp 2 ![
    (x 0 / liftCircle L h z) / normalFactor,
    (x 1 / liftCircle L h z) / normalFactor,
    -slope / normalFactor]

theorem curvature_periodic {L : ℝ} (h : AddCircle L → ℝ) :
    Function.Periodic (curvature h) L := by
  have h₀ := liftCircle_periodic h
  have h₁ := periodic_deriv h₀
  have h₂ := periodic_deriv h₁
  intro z
  simp only [curvature, h₀ z, h₁ z, h₂ z]

theorem outwardNormal_periodic {L : ℝ} (h : AddCircle L → ℝ) (x : Transverse) :
    Function.Periodic (outwardNormal h x) L := by
  have h₀ := liftCircle_periodic h
  have h₁ := periodic_deriv h₀
  intro z
  simp only [outwardNormal, h₀ z, h₁ z]

/-- Periodic Cartesian velocity field. -/
abbrev Velocity (L : ℝ) := PeriodicSpace L → Cartesian

/-- Periodic scalar pressure field. -/
abbrev Pressure (L : ℝ) := PeriodicSpace L → ℝ

/-- Rotation by angle θ in the transverse plane. -/
noncomputable def rotateTransverse (θ : ℝ) (x : Transverse) : Transverse :=
  WithLp.toLp 2 ![
    Real.cos θ * x 0 - Real.sin θ * x 1,
    Real.sin θ * x 0 + Real.cos θ * x 1]

/-- The same rotation acting on a Cartesian vector with the axial component fixed. -/
noncomputable def rotateCartesian (θ : ℝ) (v : Cartesian) : Cartesian :=
  WithLp.toLp 2 ![
    Real.cos θ * v 0 - Real.sin θ * v 1,
    Real.sin θ * v 0 + Real.cos θ * v 1,
    v 2]

/-- Axisymmetry is equivariance of the velocity under all transverse rotations. -/
def AxisymmetricOn {L : ℝ} (s : Set (PeriodicSpace L)) (u : Velocity L) : Prop :=
  ∀ x ∈ s, ∀ θ : ℝ, u (rotateTransverse θ x.1, x.2) = rotateCartesian θ (u x)

/-- Zero azimuthal velocity, expressed by pairing with the azimuthal direction. -/
def SwirlFreeOn {L : ℝ} (s : Set (PeriodicSpace L)) (u : Velocity L) : Prop :=
  ∀ x ∈ s, -(x.1 1) * u x 0 + x.1 0 * u x 1 = 0

/-- The axial component of a Cartesian velocity. -/
def axialVelocity {L : ℝ} (u : Velocity L) (x : PeriodicSpace L) : ℝ :=
  u x 2

/-- The radial component of a Cartesian velocity at nonzero transverse radius. -/
noncomputable def radialVelocity {L : ℝ} (u : Velocity L) (x : PeriodicSpace L) : ℝ :=
  (x.1 0 * u x 0 + x.1 1 * u x 1) / ‖x.1‖

end DropFormation
