import DropFormation.Definitions.Stokes
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.TangentCone.Real

/-!
# Geometry of the closed lifted tube

The coordinates used in the classical traction problem satisfy the elementary
boundary and differentiability properties of the positive periodic radius graph.
-/

namespace DropFormation

open Filter Set
open scoped Topology

/-- The wall normal has unit length at every point on the positive radius graph. -/
theorem norm_outwardNormal_eq_one {L : ℝ} {h : AddCircle L → ℝ}
    (x : Transverse) (z : ℝ) (hh : 0 < liftCircle L h z)
    (hx : ‖x‖ = liftCircle L h z) :
    ‖outwardNormal h x z‖ = 1 := by
  let r := liftCircle L h z
  let s := deriv (liftCircle L h) z
  let N := Real.sqrt (1 + s ^ 2)
  have hr : r ≠ 0 := hh.ne'
  have hNpos : 0 < N := Real.sqrt_pos.2 (by positivity)
  have hNsq : N ^ 2 = 1 + s ^ 2 := Real.sq_sqrt (by positivity)
  have hxsq : x 0 ^ 2 + x 1 ^ 2 = r ^ 2 := by
    calc
      _ = ‖x‖ ^ 2 := by rw [EuclideanSpace.real_norm_sq_eq]; simp [Fin.sum_univ_two]
      _ = r ^ 2 := congrArg (· ^ (2 : ℕ)) hx
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).1
  rw [EuclideanSpace.real_norm_sq_eq]
  simp only [Fin.sum_univ_three, outwardNormal, WithLp.ofLp_toLp,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
  change ((x 0 / r) / N) ^ 2 + ((x 1 / r) / N) ^ 2 + (-s / N) ^ 2 = 1 ^ 2
  field_simp [hr, hNpos.ne']
  linear_combination hxsq - r ^ 2 * hNsq

/-- The squared-radius defining function for the lifted wall. It is negative in the tube. -/
noncomputable def tubeDefiningFunction {L : ℝ} (h : AddCircle L → ℝ) (x : Cartesian) : ℝ :=
  x 0 ^ 2 + x 1 ^ 2 - liftCircle L h (x 2) ^ 2

/-- The differential of the squared-radius defining function. -/
noncomputable def tubeDifferential {L : ℝ}
    (h : AddCircle L → ℝ) (x : Cartesian) : Cartesian →L[ℝ] ℝ :=
  (2 * x 0) • EuclideanSpace.proj 0 + (2 * x 1) • EuclideanSpace.proj 1 -
    (2 * liftCircle L h (x 2) * deriv (liftCircle L h) (x 2)) • EuclideanSpace.proj 2

/-- The defining differential is the normal covector multiplied by the positive radial factor. -/
theorem tubeDifferential_eq_normal {L : ℝ} {h : AddCircle L → ℝ} (x v : Cartesian)
    (hh : 0 < liftCircle L h (x 2)) :
    tubeDifferential h x v =
      (2 * liftCircle L h (x 2) * Real.sqrt (1 + deriv (liftCircle L h) (x 2) ^ 2)) *
        ∑ i : Fin 3, outwardNormal h (periodicProjection L x).1 (x 2) i * v i := by
  let r := liftCircle L h (x 2)
  let s := deriv (liftCircle L h) (x 2)
  let N := Real.sqrt (1 + s ^ 2)
  have hr : r ≠ 0 := hh.ne'
  have hN : N ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
  simp only [tubeDifferential, add_apply, sub_apply, smul_apply, smul_eq_mul,
    EuclideanSpace.coe_proj, Fin.sum_univ_three,
    outwardNormal, periodicProjection, WithLp.ofLp_toLp,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
  change (2 * x 0) * v 0 + (2 * x 1) * v 1 - (2 * r * s) * v 2 =
    (2 * r * N) * (((x 0 / r) / N) * v 0 + ((x 1 / r) / N) * v 1 + (-s / N) * v 2)
  field_simp [hr, hN]
  ring

theorem hasFDerivAt_tubeDefiningFunction {L : ℝ} {h : AddCircle L → ℝ}
    {x : Cartesian} (hd : DifferentiableAt ℝ (liftCircle L h) (x 2)) :
    HasFDerivAt (tubeDefiningFunction h) (tubeDifferential h x) x := by
  let coord (i : Fin 3) : Cartesian →L[ℝ] ℝ := EuclideanSpace.proj i
  have ha := hd.hasDerivAt.comp_hasFDerivAt x (coord 2).hasFDerivAt
  have hx := (coord 0).hasFDerivAt (x := x) |>.pow 2
  have hy := (coord 1).hasFDerivAt (x := x) |>.pow 2
  have hderiv : HasFDerivAt (tubeDefiningFunction h) _ x :=
    (hx.add hy).sub (ha.pow 2)
  refine hderiv.congr_fderiv ?_
  ext v
  simp [coord, tubeDifferential]
  ring

theorem mem_liftedTube_iff_definingFunction_lt {L : ℝ} {h : AddCircle L → ℝ}
    {x : Cartesian} (hp : ∀ z, 0 < h z) :
    x ∈ liftedTube h ↔ tubeDefiningFunction h x < 0 := by
  change periodicProjection L x ∈ tube h ↔ tubeDefiningFunction h x < 0
  rw [mem_tube_iff (hp (periodicProjection L x).2)]
  change (x 0 ^ 2 + x 1 ^ 2 < liftCircle L h (x 2) ^ 2) ↔ _
  exact sub_neg.symm

theorem mem_liftedClosedTube_iff_definingFunction_le {L : ℝ} {h : AddCircle L → ℝ}
    {x : Cartesian} (hc : Continuous h) (hp : ∀ z, 0 < h z) :
    x ∈ liftedClosedTube h ↔ tubeDefiningFunction h x ≤ 0 := by
  change periodicProjection L x ∈ closure (tube h) ↔ _
  rw [closure_eq_self_union_frontier]
  rw [← surface, surface_eq_radiusGraph hc hp]
  change (‖(periodicProjection L x).1‖ < h (periodicProjection L x).2 ∨
    ‖(periodicProjection L x).1‖ = h (periodicProjection L x).2) ↔ _
  rw [← le_iff_lt_or_eq, ← sq_le_sq₀ (norm_nonneg _) (hp _).le]
  simp [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two,
    periodicProjection, tubeDefiningFunction, liftCircle]

/-- The normal in the traction condition is unit length at a lifted wall point. -/
theorem norm_outwardNormal_eq_one_on_liftedSurface {L : ℝ} {h : AddCircle L → ℝ}
    {x : Cartesian} (hc : Continuous h) (hp : ∀ z, 0 < h z)
    (hx : x ∈ liftedSurface h) :
    ‖outwardNormal h (periodicProjection L x).1 (x 2)‖ = 1 := by
  change periodicProjection L x ∈ surface h at hx
  rw [surface_eq_radiusGraph hc hp] at hx
  exact norm_outwardNormal_eq_one _ _ (hp _) hx

private theorem uniqueDiffWithinAt_sublevel {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {A : E →L[ℝ] ℝ} {x v : E}
    (hf : HasFDerivAt f A x) (hx : f x = 0) (hv : A v < 0) :
    UniqueDiffWithinAt ℝ {y | f y ≤ 0} x := by
  let inward : Set E := {d | A d < 0}
  let sublevel : Set E := {y | f y ≤ 0}
  have hinward : IsOpen inward := isOpen_lt A.continuous continuous_const
  have hcone : inward ⊆ tangentConeAt ℝ sublevel x := by
    intro d hd
    have hpath : HasDerivAt (fun t : ℝ ↦ x + t • d) d 0 := by
      simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const d).const_add x
    let g : ℝ → ℝ := fun t => f (x + t • d)
    have hg : HasDerivAt g (A d) 0 :=
      hf.comp_hasDerivAt_of_eq 0 hpath (by simp)
    have hneg : ∀ᶠ t in 𝓝[>] (0 : ℝ), t⁻¹ * (g t - g 0) < 0 := by
      simpa only [zero_add, smul_eq_mul] using hg.tendsto_slope_zero_right.eventually_lt_const hd
    refine mem_tangentConeAt_of_add_smul_mem (tendsto_id'.mpr (nhdsGT_le_nhdsNE (0 : ℝ))) ?_
    filter_upwards [hneg, eventually_mem_nhdsWithin (s := Ioi (0 : ℝ))] with t ht htpos
    have hpos : 0 < t⁻¹ := inv_pos.mpr htpos
    have hminus : g t - g 0 < 0 := (mul_lt_mul_iff_of_pos_left hpos).1 (by simpa using ht)
    have hg0 : g 0 = 0 := by simpa [g] using hx
    exact le_of_lt (sub_neg.mp hminus |>.trans_eq hg0)
  refine ⟨?_, subset_closure (show x ∈ sublevel from hx.le)⟩
  have hspan : Submodule.span ℝ (tangentConeAt ℝ sublevel x) = ⊤ := by
    apply Submodule.eq_top_of_nonempty_interior'
    refine ⟨v, interior_mono (hcone.trans Submodule.subset_span) ?_⟩
    rwa [hinward.interior_eq]
  rw [hspan, Submodule.top_coe]
  exact dense_univ

/-- Positive differentiable radius graphs have unique derivatives within the closed tube. -/
theorem uniqueDiffOn_liftedClosedTube {L : ℝ} {h : AddCircle L → ℝ}
    (hc : Continuous h) (hp : ∀ z, 0 < h z) (hd : Differentiable ℝ (liftCircle L h)) :
    UniqueDiffOn ℝ (liftedClosedTube h) := by
  intro x hx
  rcases lt_or_eq_of_le ((mem_liftedClosedTube_iff_definingFunction_le hc hp).1 hx) with hlt | heq
  · have hinside : x ∈ liftedTube h := (mem_liftedTube_iff_definingFunction_lt hp).2 hlt
    exact ((isOpen_liftedTube hc).uniqueDiffWithinAt hinside).mono fun _ hy => subset_closure hy
  · let v : Cartesian := WithLp.toLp 2 ![-x 0, -x 1, 0]
    have hr : 0 < liftCircle L h (x 2) := hp _
    have hneg : tubeDifferential h x v < 0 := by
      simp [v, tubeDifferential]
      unfold tubeDefiningFunction at heq
      nlinarith [sq_pos_of_pos hr]
    exact (uniqueDiffWithinAt_sublevel (hasFDerivAt_tubeDefiningFunction (hd (x 2))) heq hneg).mono
      fun _ hy => (mem_liftedClosedTube_iff_definingFunction_le hc hp).2 hy

end DropFormation
