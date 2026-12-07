import DropFormation.Definitions.TubeGeometryLemmas
import Mathlib.Analysis.Calculus.Deriv.CompMul
import Mathlib.Analysis.Calculus.FDeriv.Equiv
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Parameter dilation in §8

The new period is a * L. A point in the rescaled tube is contracted by a⁻¹
to evaluate the normalized radius, velocity and pressure. The speed factor
is γ/η and the pressure factor is γ/a. This file supplies the geometry,
chain rules, and the transport of the kinematic equation.
-/

namespace DropFormation.Manuscript.S08.ParameterDilation

open MeasureTheory Set
open scoped InnerProductSpace Pointwise

noncomputable section

def contractCircle {a L : ℝ} (ha : 0 < a) (hL : 0 < L) :
    AddCircle (a * L) ≃ₜ AddCircle L :=
  AddCircle.homeomorphAddCircle (a * L) L (mul_ne_zero ha.ne' hL.ne') hL.ne'

theorem contractCircle_coe {a L : ℝ} (ha : 0 < a) (hL : 0 < L) (z : ℝ) :
    contractCircle ha hL (z : AddCircle (a * L)) = (a⁻¹ * z : ℝ) := by
  rw [contractCircle, AddCircle.homeomorphAddCircle_apply_mk]
  congr 1
  field_simp [ha.ne', hL.ne']

def contractPoint {a L : ℝ} (ha : 0 < a) (hL : 0 < L)
    (x : PeriodicSpace (a * L)) : PeriodicSpace L :=
  (a⁻¹ • x.1, contractCircle ha hL x.2)

theorem contractPoint_projection {a L : ℝ} (ha : 0 < a) (hL : 0 < L) (x : Cartesian) :
    contractPoint ha hL (periodicProjection (a * L) x) = periodicProjection L (a⁻¹ • x) := by
  apply Prod.ext
  · ext i
    fin_cases i <;> rfl
  · exact contractCircle_coe ha hL (x 2)

def scaledRadius {a L : ℝ} (ha : 0 < a) (hL : 0 < L) (h : AddCircle L → ℝ) :
    AddCircle (a * L) → ℝ :=
  fun z ↦ a * h (contractCircle ha hL z)

def scaledVelocity {a L : ℝ} (ha : 0 < a) (hL : 0 < L) (ν : ℝ)
    (u : Velocity L) : Velocity (a * L) :=
  fun x ↦ ν • u (contractPoint ha hL x)

def scaledPressure {a L : ℝ} (ha : 0 < a) (hL : 0 < L) (γ : ℝ)
    (p : Pressure L) : Pressure (a * L) :=
  fun x ↦ (γ / a) * p (contractPoint ha hL x)

theorem liftCircle_scaledRadius {a L : ℝ} (ha : 0 < a) (hL : 0 < L)
    (h : AddCircle L → ℝ) (z : ℝ) :
    liftCircle (a * L) (scaledRadius ha hL h) z = a * liftCircle L h (a⁻¹ * z) := by
  simp only [liftCircle, scaledRadius, contractCircle_coe]

theorem liftField_scaledVelocity {a L : ℝ} (ha : 0 < a) (hL : 0 < L)
    (ν : ℝ) (u : Velocity L) (x : Cartesian) :
    liftField (a * L) (scaledVelocity ha hL ν u) x = ν • liftField L u (a⁻¹ • x) := by
  simp only [liftField, Function.comp_apply, scaledVelocity, contractPoint_projection]

theorem liftField_scaledPressure {a L : ℝ} (ha : 0 < a) (hL : 0 < L)
    (γ : ℝ) (p : Pressure L) (x : Cartesian) :
    liftField (a * L) (scaledPressure ha hL γ p) x = (γ / a) * liftField L p (a⁻¹ • x) := by
  simp only [liftField, Function.comp_apply, scaledPressure, contractPoint_projection]

theorem deriv_scaledRadius {a L : ℝ} (ha : 0 < a) (hL : 0 < L) (h : AddCircle L → ℝ)
    (z : ℝ) :
    deriv (liftCircle (a * L) (scaledRadius ha hL h)) z = deriv (liftCircle L h) (a⁻¹ * z) := by
  rw [show liftCircle (a * L) (scaledRadius ha hL h) =
    (fun w ↦ a * liftCircle L h (a⁻¹ * w)) from funext (liftCircle_scaledRadius ha hL h)]
  rw [deriv_const_mul_field, deriv_comp_mul_left, smul_eq_mul, ← mul_assoc,
    mul_inv_cancel₀ ha.ne', one_mul]

theorem second_deriv_scaledRadius {a L : ℝ} (ha : 0 < a) (hL : 0 < L)
    (h : AddCircle L → ℝ) (z : ℝ) :
    deriv (deriv (liftCircle (a * L) (scaledRadius ha hL h))) z =
      a⁻¹ * deriv (deriv (liftCircle L h)) (a⁻¹ * z) := by
  rw [show deriv (liftCircle (a * L) (scaledRadius ha hL h)) =
    (fun w ↦ deriv (liftCircle L h) (a⁻¹ * w)) from funext (deriv_scaledRadius ha hL h)]
  exact deriv_comp_mul_left a⁻¹ (deriv (liftCircle L h)) z

theorem curvature_scaledRadius {a L : ℝ} (ha : 0 < a) (hL : 0 < L)
    (h : AddCircle L → ℝ) (z : ℝ) :
    curvature (scaledRadius ha hL h) z = a⁻¹ * curvature h (a⁻¹ * z) := by
  simp only [curvature, liftCircle_scaledRadius, deriv_scaledRadius, second_deriv_scaledRadius]
  have hn : 0 < Real.sqrt (1 + deriv (liftCircle L h) (a⁻¹ * z) ^ 2) := by positivity
  field_simp [ha.ne', hn.ne']

theorem outwardNormal_scaledRadius {a L : ℝ} (ha : 0 < a) (hL : 0 < L)
    (h : AddCircle L → ℝ) (x : Transverse) (z : ℝ) :
    outwardNormal (scaledRadius ha hL h) x z = outwardNormal h (a⁻¹ • x) (a⁻¹ * z) := by
  have hn : 0 < Real.sqrt (1 + deriv (liftCircle L h) (a⁻¹ * z) ^ 2) := by positivity
  ext i
  fin_cases i <;> simp [outwardNormal, liftCircle_scaledRadius, deriv_scaledRadius, smul_eq_mul] <;>
    field_simp [ha.ne', hn.ne']

theorem mem_tube_scaledRadius_iff {a L : ℝ} (ha : 0 < a) (hL : 0 < L)
    (h : AddCircle L → ℝ) (x : PeriodicSpace (a * L)) :
    x ∈ tube (scaledRadius ha hL h) ↔ contractPoint ha hL x ∈ tube h := by
  change ‖x.1‖ < a * h (contractCircle ha hL x.2) ↔
    ‖a⁻¹ • x.1‖ < h (contractCircle ha hL x.2)
  rw [norm_smul_of_nonneg (inv_nonneg.mpr ha.le), inv_mul_lt_iff₀ ha]

theorem mem_surface_scaledRadius_iff {a L : ℝ} (ha : 0 < a) (hL : 0 < L)
    {h : AddCircle L → ℝ} (hc : Continuous h) (hp : ∀ z, 0 < h z)
    (x : PeriodicSpace (a * L)) :
    x ∈ surface (scaledRadius ha hL h) ↔ contractPoint ha hL x ∈ surface h := by
  have hscaled : Continuous (scaledRadius ha hL h) :=
    continuous_const.mul (hc.comp (contractCircle ha hL).continuous)
  rw [surface_eq_radiusGraph hscaled (fun z ↦ mul_pos ha (hp _)),
    surface_eq_radiusGraph hc hp]
  change ‖x.1‖ = a * h (contractCircle ha hL x.2) ↔
    ‖a⁻¹ • x.1‖ = h (contractCircle ha hL x.2)
  rw [norm_smul_of_nonneg (inv_nonneg.mpr ha.le), inv_mul_eq_iff_eq_mul₀ ha.ne']

theorem continuous_scaledRadius {a L : ℝ} (ha : 0 < a) (hL : 0 < L)
    {h : AddCircle L → ℝ} (hc : Continuous h) :
    Continuous (scaledRadius ha hL h) :=
  continuous_const.mul (hc.comp (contractCircle ha hL).continuous)

theorem mem_liftedTube_scaledRadius_iff {a L : ℝ} (ha : 0 < a) (hL : 0 < L)
    (h : AddCircle L → ℝ) (x : Cartesian) :
    x ∈ liftedTube (scaledRadius ha hL h) ↔ a⁻¹ • x ∈ liftedTube h := by
  change periodicProjection (a * L) x ∈ tube (scaledRadius ha hL h) ↔
    periodicProjection L (a⁻¹ • x) ∈ tube h
  rw [mem_tube_scaledRadius_iff, contractPoint_projection]

theorem mem_liftedSurface_scaledRadius_iff {a L : ℝ} (ha : 0 < a) (hL : 0 < L)
    {h : AddCircle L → ℝ} (hc : Continuous h) (hp : ∀ z, 0 < h z) (x : Cartesian) :
    x ∈ liftedSurface (scaledRadius ha hL h) ↔ a⁻¹ • x ∈ liftedSurface h := by
  change periodicProjection (a * L) x ∈ surface (scaledRadius ha hL h) ↔
    periodicProjection L (a⁻¹ • x) ∈ surface h
  rw [mem_surface_scaledRadius_iff ha hL hc hp, contractPoint_projection]

theorem mem_closedTube_scaledRadius_iff {a L : ℝ} (ha : 0 < a) (hL : 0 < L)
    {h : AddCircle L → ℝ} (hc : Continuous h) (hp : ∀ z, 0 < h z)
    (x : PeriodicSpace (a * L)) :
    x ∈ closure (tube (scaledRadius ha hL h)) ↔ contractPoint ha hL x ∈ closure (tube h) := by
  simp only [closure_eq_self_union_frontier, Set.mem_union]
  exact or_congr (mem_tube_scaledRadius_iff ha hL h x)
    (mem_surface_scaledRadius_iff ha hL hc hp x)

theorem mem_liftedClosedTube_scaledRadius_iff {a L : ℝ} (ha : 0 < a) (hL : 0 < L)
    {h : AddCircle L → ℝ} (hc : Continuous h) (hp : ∀ z, 0 < h z) (x : Cartesian) :
    x ∈ liftedClosedTube (scaledRadius ha hL h) ↔ a⁻¹ • x ∈ liftedClosedTube h := by
  change periodicProjection (a * L) x ∈ closure (tube (scaledRadius ha hL h)) ↔
    periodicProjection L (a⁻¹ • x) ∈ closure (tube h)
  rw [mem_closedTube_scaledRadius_iff ha hL hc hp, contractPoint_projection]

private theorem smul_eq_of_mem_iff {a : ℝ} (ha : a ≠ 0) {s t : Set Cartesian}
    (ht : ∀ x, x ∈ s ↔ a⁻¹ • x ∈ t) : a⁻¹ • s = t := by
  ext x
  calc
    x ∈ a⁻¹ • s ↔ a • x ∈ s := by
      simpa only [smul_smul, inv_mul_cancel₀ ha, one_smul] using
        smul_mem_smul_set_iff₀ (inv_ne_zero ha) s (a • x)
    _ ↔ x ∈ t := by
      simpa only [smul_smul, inv_mul_cancel₀ ha, one_smul] using ht (a • x)

theorem smul_liftedTube_scaledRadius {a L : ℝ} (ha : 0 < a) (hL : 0 < L)
    (h : AddCircle L → ℝ) :
    a⁻¹ • liftedTube (scaledRadius ha hL h) = liftedTube h :=
  smul_eq_of_mem_iff ha.ne' (mem_liftedTube_scaledRadius_iff ha hL h)

theorem smul_liftedClosedTube_scaledRadius {a L : ℝ} (ha : 0 < a) (hL : 0 < L)
    {h : AddCircle L → ℝ} (hc : Continuous h) (hp : ∀ z, 0 < h z) :
    a⁻¹ • liftedClosedTube (scaledRadius ha hL h) = liftedClosedTube h :=
  smul_eq_of_mem_iff ha.ne' (mem_liftedClosedTube_scaledRadius_iff ha hL hc hp)

/-- The Cartesian derivative of a spatially rescaled field has the amplitude
factor and one inverse length factor. This also gives the within derivative
needed for the traction trace. -/
theorem fderivWithin_dilated {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : Cartesian → F) (a c : ℝ) {s : Set Cartesian} {x : Cartesian}
    (hs : UniqueDiffWithinAt ℝ s x) :
    fderivWithin ℝ (fun y ↦ c • f (a⁻¹ • y)) s x =
      (c * a⁻¹) • fderivWithin ℝ f (a⁻¹ • s) (a⁻¹ • x) := by
  change fderivWithin ℝ (c • fun y ↦ f (a⁻¹ • y)) s x = _
  rw [fderivWithin_const_smul_field c hs, fderivWithin_comp_smul a⁻¹ hs, smul_smul]

theorem divergenceOf_smul (c : ℝ) (A : Cartesian →L[ℝ] Cartesian) :
    divergenceOf (c • A) = c * divergenceOf A := by
  simp [divergenceOf, PiLp.smul_apply, smul_eq_mul, Finset.mul_sum]

theorem gradientWithin_dilated (f : Cartesian → ℝ) (a c : ℝ)
    {s : Set Cartesian} {x : Cartesian} (hs : UniqueDiffWithinAt ℝ s x) :
    gradientWithin (fun y ↦ c • f (a⁻¹ • y)) s x =
      (c * a⁻¹) • gradientWithin f (a⁻¹ • s) (a⁻¹ • x) := by
  apply ext_inner_right ℝ
  intro v
  rw [inner_gradientWithin_left, real_inner_smul_left, inner_gradientWithin_left,
    fderivWithin_dilated f a c hs, smul_apply]
  exact smul_eq_mul _ _

theorem laplacianWithin_dilated (f : Cartesian → Cartesian) {a : ℝ} (ha : a ≠ 0)
    (c : ℝ) {s : Set Cartesian} {x : Cartesian} (hx : x ∈ s)
    (hf : ContDiffOn ℝ 2 f (a⁻¹ • s)) (hs : UniqueDiffOn ℝ s)
    (ht : UniqueDiffOn ℝ (a⁻¹ • s)) :
    InnerProductSpace.laplacianWithin (fun y ↦ c • f (a⁻¹ • y)) s x =
      (c * (a⁻¹) ^ 2) • InnerProductSpace.laplacianWithin f (a⁻¹ • s) (a⁻¹ • x) := by
  let g : Cartesian →L[ℝ] Cartesian := a⁻¹ • ContinuousLinearMap.id ℝ Cartesian
  have hpre : g ⁻¹' (a⁻¹ • s) = s := by
    ext y
    exact smul_mem_smul_set_iff₀ (inv_ne_zero ha) s y
  have hcomp : ContDiffOn ℝ 2 (f ∘ g) s := hpre ▸ hf.comp_continuousLinearMap g
  have hy : a⁻¹ • x ∈ a⁻¹ • s := smul_mem_smul_set hx
  have hiter := g.iteratedFDerivWithin_comp_right hf ht (hpre.symm ▸ hs)
    (x := x) (i := 2) hy le_rfl
  rw [hpre] at hiter
  have hLap : InnerProductSpace.laplacianWithin (f ∘ g) s x =
      ((a⁻¹) ^ 2) • InnerProductSpace.laplacianWithin f (a⁻¹ • s) (a⁻¹ • x) := by
    rw [InnerProductSpace.laplacianWithin_eq_iteratedFDerivWithin_stdOrthonormalBasis _ hs hx,
      InnerProductSpace.laplacianWithin_eq_iteratedFDerivWithin_stdOrthonormalBasis _ ht hy,
      Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hiter, ContinuousMultilinearMap.compContinuousLinearMap_apply]
    let b := (stdOrthonormalBasis ℝ Cartesian) i
    change (iteratedFDerivWithin ℝ 2 f (a⁻¹ • s) (a⁻¹ • x))
        (fun j ↦ (fun _ : Fin 2 ↦ a⁻¹) j • ![b, b] j) =
      ((a⁻¹) ^ 2) • (iteratedFDerivWithin ℝ 2 f (a⁻¹ • s) (a⁻¹ • x)) ![b, b]
    rw [ContinuousMultilinearMap.map_smul_univ]
    simp
  change InnerProductSpace.laplacianWithin (c • (f ∘ g)) s x = _
  rw [InnerProductSpace.laplacianWithin_smul c (hcomp x hx) hs hx, hLap, smul_smul]

theorem strain_smul (c : ℝ) (A : Cartesian →L[ℝ] Cartesian) :
    strain (c • A) = c • strain A := by
  have hadj : (c • A).adjoint = c • A.adjoint := by
    apply ContinuousLinearMap.ext
    intro x
    apply ext_inner_right ℝ
    intro y
    simp [ContinuousLinearMap.adjoint_inner_left, real_inner_smul_left]
  unfold strain
  rw [hadj, ← smul_add c A A.adjoint]
  exact smul_comm (1 / 2 : ℝ) c _

/-- Both the pressure and viscosity contributions to the rescaled stress carry
the physical factor γ/a. -/
theorem stress_dilated {a η γ p : ℝ} (hη : η ≠ 0) (A : Cartesian →L[ℝ] Cartesian) :
    stress η ((γ / a) * p) (((γ / η) * a⁻¹) • A) = (γ / a) • stress 1 p A := by
  have hμ : (2 * η) * ((γ / η) * a⁻¹) = (γ / a) * (2 * 1) := by
    rw [div_eq_mul_inv γ η, div_eq_mul_inv γ a]
    calc
      _ = (2 * (η * η⁻¹)) * (γ * a⁻¹) := by ring
      _ = (γ * a⁻¹) * (2 * 1) := by simp [hη, mul_comm]
  simp only [stress, strain_smul, smul_smul, smul_add, hμ, mul_neg]

theorem incompressible_scaled {a L : ℝ} (ha : 0 < a) (hL : 0 < L) (ν : ℝ)
    {h : AddCircle L → ℝ} (hc : Continuous h) {u : Velocity L}
    (hdiv : ∀ y ∈ liftedTube h,
      divergenceOf (fderivWithin ℝ (liftField L u) (liftedTube h) y) = 0)
    (x : Cartesian) (hx : x ∈ liftedTube (scaledRadius ha hL h)) :
    divergenceOf (fderivWithin ℝ (liftField (a * L) (scaledVelocity ha hL ν u))
      (liftedTube (scaledRadius ha hL h)) x) = 0 := by
  have hu := funext (liftField_scaledVelocity ha hL ν u)
  have hd : UniqueDiffWithinAt ℝ (liftedTube (scaledRadius ha hL h)) x :=
    (isOpen_liftedTube (continuous_scaledRadius ha hL hc)).uniqueDiffWithinAt hx
  rw [hu, fderivWithin_dilated (liftField L u) a ν hd, smul_liftedTube_scaledRadius,
    divergenceOf_smul, hdiv _ ((mem_liftedTube_scaledRadius_iff ha hL h x).1 hx), mul_zero]

theorem momentum_scaled {a L η γ : ℝ} (ha : 0 < a) (hL : 0 < L) (hη : η ≠ 0)
    {h : AddCircle L → ℝ} (hc : Continuous h)
    {u : Velocity L} {p : Pressure L} (hs : ClassicalStokes 1 1 h u p)
    (x : Cartesian) (hx : x ∈ liftedTube (scaledRadius ha hL h)) :
    (-η) • InnerProductSpace.laplacianWithin
      (liftField (a * L) (scaledVelocity ha hL (γ / η) u))
      (liftedTube (scaledRadius ha hL h)) x +
      gradientWithin (liftField (a * L) (scaledPressure ha hL γ p))
        (liftedTube (scaledRadius ha hL h)) x = 0 := by
  have hopen : UniqueDiffOn ℝ (liftedTube (scaledRadius ha hL h)) :=
    (isOpen_liftedTube (continuous_scaledRadius ha hL hc)).uniqueDiffOn
  have hset := smul_liftedTube_scaledRadius ha hL h
  have hdiff : UniqueDiffOn ℝ (liftedTube h) := (isOpen_liftedTube hc).uniqueDiffOn
  have hu := funext (liftField_scaledVelocity ha hL (γ / η) u)
  have hp := funext (liftField_scaledPressure ha hL γ p)
  change liftField (a * L) (scaledPressure ha hL γ p) =
    (fun y ↦ (γ / a) • liftField L p (a⁻¹ • y)) at hp
  have hcoeff : (-η) * ((γ / η) * (a⁻¹) ^ 2) = ((γ / a) * a⁻¹) * (-1) := by
    field_simp [hη, ha.ne']
  rw [hu, hp, laplacianWithin_dilated (liftField L u) ha.ne' (γ / η) hx
    (hset.symm ▸ hs.velocityInterior) hopen (hset.symm ▸ hdiff),
    gradientWithin_dilated (liftField L p) a (γ / a) (hopen x hx), hset,
    smul_smul, hcoeff, ← smul_smul ((γ / a) * a⁻¹) (-1 : ℝ), ← smul_add ((γ / a) * a⁻¹)]
  rw [hs.momentum _ ((mem_liftedTube_scaledRadius_iff ha hL h x).1 hx), smul_zero]

theorem traction_scaled {a L η γ : ℝ} (ha : 0 < a) (hL : 0 < L) (hη : η ≠ 0)
    {h : AddCircle L → ℝ} (hc : Continuous h) (hp : ∀ z, 0 < h z)
    (hd : Differentiable ℝ (liftCircle L h))
    {u : Velocity L} {p : Pressure L} (hs : ClassicalStokes 1 1 h u p)
    (x : Cartesian) (hx : x ∈ liftedSurface (scaledRadius ha hL h)) :
    let n := outwardNormal (scaledRadius ha hL h) (periodicProjection (a * L) x).1 (x 2)
    stress η (liftField (a * L) (scaledPressure ha hL γ p) x)
      (fderivWithin ℝ (liftField (a * L) (scaledVelocity ha hL (γ / η) u))
        (liftedClosedTube (scaledRadius ha hL h)) x) n =
      (-γ * curvature (scaledRadius ha hL h) (x 2)) • n := by
  let y := a⁻¹ • x
  let n := outwardNormal h (periodicProjection L y).1 (y 2)
  have hwall : y ∈ liftedSurface h := (mem_liftedSurface_scaledRadius_iff ha hL hc hp x).1 hx
  have hy : y ∈ liftedClosedTube h := frontier_subset_closure hwall
  have hd' := uniqueDiffOn_liftedClosedTube hc hp hd y hy
  rw [← smul_liftedClosedTube_scaledRadius ha hL hc hp] at hd'
  have hdiff : UniqueDiffWithinAt ℝ (liftedClosedTube (scaledRadius ha hL h)) x := by
    simpa only [y, smul_smul, mul_inv_cancel₀ ha.ne', one_smul] using hd'.smul ha.ne'
  have hn : outwardNormal (scaledRadius ha hL h) (periodicProjection (a * L) x).1 (x 2) = n := by
    rw [outwardNormal_scaledRadius]
    rfl
  have ht := hs.traction y hwall
  change stress 1 (liftField L p y) (fderivWithin ℝ (liftField L u) (liftedClosedTube h) y) n =
    (-1 * curvature h (y 2)) • n at ht
  dsimp only
  rw [hn, liftField_scaledPressure, funext (liftField_scaledVelocity ha hL (γ / η) u),
    fderivWithin_dilated (liftField L u) a (γ / η) hdiff,
    smul_liftedClosedTube_scaledRadius ha hL hc hp,
    stress_dilated hη, smul_apply, curvature_scaledRadius ha hL]
  change (γ / a) • stress 1 (liftField L p y)
    (fderivWithin ℝ (liftField L u) (liftedClosedTube h) y) n =
    (-γ * (a⁻¹ * curvature h (y 2))) • n
  rw [ht, smul_smul]
  congr 1
  rw [div_eq_mul_inv]
  ring

private theorem contDiffOn_dilated {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {a c : ℝ} {n} {s t : Set Cartesian} {f : Cartesian → F}
    (ht : ∀ x, x ∈ t ↔ a⁻¹ • x ∈ s) (hf : ContDiffOn ℝ n f s) :
    ContDiffOn ℝ n (fun x ↦ c • f (a⁻¹ • x)) t := by
  let g : Cartesian →L[ℝ] Cartesian := a⁻¹ • ContinuousLinearMap.id ℝ Cartesian
  have hset : g ⁻¹' s = t := Set.ext fun x ↦ (ht x).symm
  have hg : ContDiffOn ℝ n (f ∘ g) t := hset ▸ hf.comp_continuousLinearMap g
  exact hg.const_smul c

theorem mem_fundamentalTube_scaledRadius_iff {a L : ℝ} (ha : 0 < a) (hL : 0 < L)
    (h : AddCircle L → ℝ) (x : Cartesian) :
    x ∈ fundamentalTube (scaledRadius ha hL h) ↔ a⁻¹ • x ∈ fundamentalTube h := by
  change x ∈ liftedTube (scaledRadius ha hL h) ∧ x 2 ∈ Ico 0 (a * L) ↔
    a⁻¹ • x ∈ liftedTube h ∧ (a⁻¹ • x) 2 ∈ Ico 0 L
  refine and_congr (mem_liftedTube_scaledRadius_iff ha hL h x) ?_
  simp only [mem_Ico, PiLp.smul_apply, smul_eq_mul, inv_mul_lt_iff₀ ha,
    mul_nonneg_iff_of_pos_left (inv_pos.mpr ha)]

theorem axialNormalization_scaled {a L : ℝ} (ha : 0 < a) (hL : 0 < L) (ν : ℝ)
    {h : AddCircle L → ℝ} (hc : Continuous h) {u : Velocity L}
    (hu : (∫ x in fundamentalTube h, liftField L u x 2) = 0) :
    (∫ x in fundamentalTube (scaledRadius ha hL h),
      liftField (a * L) (scaledVelocity ha hL ν u) x 2) = 0 := by
  let f : Cartesian → ℝ := fun x ↦ ν • (liftField L u x 2)
  let S := fundamentalTube (scaledRadius ha hL h)
  have hs : a⁻¹ • S = fundamentalTube h :=
    smul_eq_of_mem_iff ha.ne' (mem_fundamentalTube_scaledRadius_iff ha hL h)
  calc
    _ = ∫ x in S, f (a⁻¹ • x) := by
      refine setIntegral_congr_fun
        (measurableSet_fundamentalTube (continuous_scaledRadius ha hL hc)) fun x _ ↦ ?_
      rw [liftField_scaledVelocity]
      rfl
    _ = ((a⁻¹) ^ Module.finrank ℝ Cartesian)⁻¹ • ∫ x in a⁻¹ • S, f x :=
      Measure.setIntegral_comp_smul_of_pos volume f S (inv_pos.mpr ha)
    _ = 0 := by rw [hs]; simp only [f, integral_smul, hu, smul_zero]

/-- The full instantaneous classical Stokes traction problem transports from
unit viscosity and surface tension to the physical parameters. -/
theorem classicalStokes_scaled {a L η γ : ℝ} (ha : 0 < a) (hL : 0 < L) (hη : η ≠ 0)
    {h : AddCircle L → ℝ} (hc : Continuous h) (hp : ∀ z, 0 < h z)
    (hd : Differentiable ℝ (liftCircle L h))
    {u : Velocity L} {p : Pressure L} (hs : ClassicalStokes 1 1 h u p) :
    ClassicalStokes η γ (scaledRadius ha hL h) (scaledVelocity ha hL (γ / η) u)
      (scaledPressure ha hL γ p) := by
  let ν := γ / η
  have hv := funext (liftField_scaledVelocity ha hL ν u)
  have hq := funext (liftField_scaledPressure ha hL γ p)
  have hmem := mem_liftedTube_scaledRadius_iff ha hL h
  have hmemClosed := mem_liftedClosedTube_scaledRadius_iff ha hL hc hp
  refine
    { velocityInterior := ?_
      velocityClosure := ?_
      pressureInterior := ?_
      pressureClosure := ?_
      axisymmetric := ?_
      swirlFree := ?_
      momentum := momentum_scaled ha hL hη hc hs
      incompressible := incompressible_scaled ha hL ν hc hs.incompressible
      traction := traction_scaled ha hL hη hc hp hd hs
      axialNormalization := axialNormalization_scaled ha hL ν hc hs.axialNormalization }
  · rw [hv]
    exact contDiffOn_dilated hmem hs.velocityInterior
  · rw [hv]
    exact contDiffOn_dilated hmemClosed hs.velocityClosure
  · rw [hq]
    exact contDiffOn_dilated hmem hs.pressureInterior
  · rw [hq]
    have hscale : Continuous (fun x : Cartesian ↦ a⁻¹ • x) :=
      (a⁻¹ • ContinuousLinearMap.id ℝ Cartesian).continuous
    exact continuousOn_const.mul
      (hs.pressureClosure.comp hscale.continuousOn
        (fun x hx ↦ (hmemClosed x).1 hx))
  · intro x hx θ
    have hy := (mem_closedTube_scaledRadius_iff ha hL hc hp x).1 hx
    have hrot : contractPoint ha hL (rotateTransverse θ x.1, x.2) =
        (rotateTransverse θ (contractPoint ha hL x).1, (contractPoint ha hL x).2) := by
      apply Prod.ext
      · ext i
        fin_cases i <;> simp [contractPoint, rotateTransverse, PiLp.smul_apply, smul_eq_mul] <;> ring
      · rfl
    simp only [scaledVelocity, hrot, hs.axisymmetric _ hy θ]
    ext i
    fin_cases i <;> simp [rotateCartesian, PiLp.smul_apply, smul_eq_mul] <;> ring
  · intro x hx
    let w := u (contractPoint ha hL x)
    have hw := hs.swirlFree _ ((mem_closedTube_scaledRadius_iff ha hL hc hp x).1 hx)
    change -((a⁻¹ • x.1) 1) * w 0 + (a⁻¹ • x.1) 0 * w 1 = 0 at hw
    change -(x.1 1) * (ν • w) 0 + x.1 0 * (ν • w) 1 = 0
    simp only [PiLp.smul_apply, smul_eq_mul] at hw ⊢
    calc
      _ = (a * ν) * (-(a⁻¹ * x.1 1) * w 0 + (a⁻¹ * x.1 0) * w 1) := by
        field_simp [ha.ne']
      _ = 0 := by rw [hw, mul_zero]

theorem radialVelocity_scaled {a L : ℝ} (ha : 0 < a) (hL : 0 < L) (ν : ℝ)
    (u : Velocity L) (x : PeriodicSpace (a * L)) :
    radialVelocity (scaledVelocity ha hL ν u) x =
      ν * radialVelocity u (contractPoint ha hL x) := by
  let w := u (contractPoint ha hL x)
  change (x.1 0 * (ν • w) 0 + x.1 1 * (ν • w) 1) / ‖x.1‖ =
    ν * (((a⁻¹ • x.1) 0 * w 0 + (a⁻¹ • x.1) 1 * w 1) / ‖a⁻¹ • x.1‖)
  rw [norm_smul_of_nonneg (inv_nonneg.mpr ha.le)]
  simp only [PiLp.smul_apply, smul_eq_mul]
  by_cases hr : ‖x.1‖ = 0
  · simp [hr]
  field_simp [ha.ne', hr]

private def wallPoint {L : ℝ} (h : AddCircle L → ℝ) (z : ℝ) : PeriodicSpace L :=
  (WithLp.toLp 2 ![liftCircle L h z, 0], (z : AddCircle L))

private theorem contractPoint_wall {a L : ℝ} (ha : 0 < a) (hL : 0 < L)
    (h : AddCircle L → ℝ) (z : ℝ) :
    contractPoint ha hL (wallPoint (scaledRadius ha hL h) z) =
      wallPoint h (a⁻¹ * z) := by
  apply Prod.ext
  · ext i
    fin_cases i <;> simp [contractPoint, wallPoint, liftCircle_scaledRadius, ha.ne',
      smul_eq_mul]
  · exact contractCircle_coe ha hL z

theorem kinematicVelocity_scaled {a L : ℝ} (ha : 0 < a) (hL : 0 < L)
    (ν : ℝ) (h : AddCircle L → ℝ) (u : Velocity L) (z : ℝ) :
    kinematicVelocity (scaledRadius ha hL h) (scaledVelocity ha hL ν u) z =
      ν * kinematicVelocity h u (a⁻¹ * z) := by
  change radialVelocity (scaledVelocity ha hL ν u) (wallPoint (scaledRadius ha hL h) z) -
      deriv (liftCircle (a * L) (scaledRadius ha hL h)) z *
        axialVelocity (scaledVelocity ha hL ν u) (wallPoint (scaledRadius ha hL h) z) =
    ν * (radialVelocity u (wallPoint h (a⁻¹ * z)) -
      deriv (liftCircle L h) (a⁻¹ * z) * axialVelocity u (wallPoint h (a⁻¹ * z)))
  rw [radialVelocity_scaled, contractPoint_wall, deriv_scaledRadius]
  simp only [axialVelocity, scaledVelocity, contractPoint_wall, PiLp.smul_apply, smul_eq_mul]
  ring

/-- The kinematic equation transports on every time set, including the
one-sided derivative used at the initial time. -/
theorem kinematicOn_scaled {a L : ℝ} (ha : 0 < a) (hL : 0 < L) (ν : ℝ)
    {times : Set ℝ} {h : ℝ → AddCircle L → ℝ} {u : ℝ → Velocity L}
    (hk : KinematicOn times h u) :
    KinematicOn ((fun t : ℝ ↦ (ν * a⁻¹) * t) ⁻¹' times)
      (fun t ↦ scaledRadius ha hL (h ((ν * a⁻¹) * t)))
      (fun t ↦ scaledVelocity ha hL ν (u ((ν * a⁻¹) * t))) := by
  intro t ht z
  have htime : HasDerivAt (fun τ : ℝ ↦ (ν * a⁻¹) * τ) (ν * a⁻¹) t := by
    simpa using (hasDerivAt_id t).const_mul (ν * a⁻¹)
  have hderiv := hk _ ht (a⁻¹ * z)
  have hscaled := (hderiv.comp t htime.hasDerivWithinAt (mapsTo_preimage _ _)).const_mul a
  have hrate (x : ℝ) : a * (x * (ν * a⁻¹)) = ν * x := by
    field_simp [ha.ne']
  simpa only [Function.comp_apply, liftCircle_scaledRadius, kinematicVelocity_scaled, hrate]
    using hscaled

end

end DropFormation.Manuscript.S08.ParameterDilation
