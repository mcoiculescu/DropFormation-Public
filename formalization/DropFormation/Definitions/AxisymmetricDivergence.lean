import DropFormation.Definitions.Stokes
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Cylindrical divergence at the meridian

The derivative in the azimuthal direction follows by differentiating rotation
equivariance. The meridian radial derivative then gives the divergence formula
used in the volume balance of Proposition 2.1.
-/

namespace DropFormation

open Set

/-- The Cartesian point with transverse coordinates (r, 0) and axial coordinate z. -/
def meridianPoint (r z : ℝ) : Cartesian :=
  WithLp.toLp 2 ![r, 0, z]

private noncomputable def axisVector (i : Fin 3) : Cartesian :=
  EuclideanSpace.single i 1

private lemma meridianPoint_eq (r z : ℝ) :
    meridianPoint r z = r • axisVector 0 + z • axisVector 2 := by
  ext i
  fin_cases i <;> simp [meridianPoint, axisVector]

private lemma hasDerivAt_meridianPoint_radial (r z : ℝ) :
    HasDerivAt (fun ρ ↦ meridianPoint ρ z) (axisVector 0) r := by
  simpa only [meridianPoint_eq, id_eq, one_smul] using
    ((hasDerivAt_id r).smul_const (axisVector 0)).add_const (z • axisVector 2)

private lemma hasDerivAt_meridianPoint_axial (r z : ℝ) :
    HasDerivAt (meridianPoint r) (axisVector 2) z := by
  change HasDerivAt (fun ζ ↦ meridianPoint r ζ) (axisVector 2) z
  simpa only [meridianPoint_eq, id_eq, one_smul] using
    ((hasDerivAt_id z).smul_const (axisVector 2)).const_add (r • axisVector 0)

private noncomputable def meridianOrbit (r z θ : ℝ) : Cartesian :=
  (r * Real.cos θ) • axisVector 0 + (r * Real.sin θ) • axisVector 1 +
    z • axisVector 2

private lemma meridianOrbit_eq (r z θ : ℝ) :
    meridianOrbit r z θ = WithLp.toLp 2 ![r * Real.cos θ, r * Real.sin θ, z] := by
  ext i
  fin_cases i <;> simp [meridianOrbit, axisVector]

private lemma meridianOrbit_zero (r z : ℝ) : meridianOrbit r z 0 = meridianPoint r z := by
  simp [meridianOrbit_eq, meridianPoint]

private lemma hasDerivAt_meridianOrbit (r z : ℝ) :
    HasDerivAt (meridianOrbit r z) (r • axisVector 1) 0 := by
  have hc := ((Real.hasDerivAt_cos 0).const_mul r).smul_const (axisVector 0)
  have hs := ((Real.hasDerivAt_sin 0).const_mul r).smul_const (axisVector 1)
  simpa only [Real.sin_zero, Real.cos_zero, neg_zero, mul_zero, mul_one, zero_smul, zero_add] using!
    (hc.add hs).add_const (z • axisVector 2)

private lemma meridianOrbit_eq_rotate (r z θ : ℝ) :
    meridianOrbit r z θ = rotateCartesian θ (meridianPoint r z) := by
  rw [meridianOrbit_eq]
  simp [meridianPoint, rotateCartesian, mul_comm]

/-- Rotation equivariance for a field on the Cartesian covering space. -/
def CartesianAxisymmetricOn (s : Set Cartesian) (v : Cartesian → Cartesian) : Prop :=
  ∀ x ∈ s, ∀ θ : ℝ, v (rotateCartesian θ x) = rotateCartesian θ (v x)

private lemma periodicProjection_rotateCartesian (L θ : ℝ) (x : Cartesian) :
    periodicProjection L (rotateCartesian θ x) =
      (rotateTransverse θ (periodicProjection L x).1, (periodicProjection L x).2) := rfl

theorem liftField_cartesianAxisymmetricOn {L : ℝ} {u : Velocity L}
    {s : Set (PeriodicSpace L)} (haxis : AxisymmetricOn s u) :
    CartesianAxisymmetricOn (periodicProjection L ⁻¹' s) (liftField L u) := by
  intro x hx θ
  simpa only [liftField, Function.comp_apply, periodicProjection_rotateCartesian] using
    haxis (periodicProjection L x) hx θ

/-- The transverse norm in meridian coordinates. -/
theorem norm_transverse_meridian (L r z : ℝ) :
    ‖(periodicProjection L (meridianPoint r z)).1‖ = |r| := by
  apply (sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _)).1
  simp [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, periodicProjection, meridianPoint, sq_abs]

/-- Any transverse point is a rotation of the meridian at the same radius. -/
theorem exists_rotateTransverse_meridian (x : Transverse) :
    ∃ θ : ℝ, rotateTransverse θ (WithLp.toLp 2 ![‖x‖, 0]) = x := by
  let w := Complex.orthonormalBasisOneI.repr.symm x
  have hw : ‖w‖ = ‖x‖ := Complex.orthonormalBasisOneI.repr.symm.norm_map x
  have hre : w.re = x 0 := by
    simp [w, Complex.orthonormalBasisOneI_repr_symm_apply]
  have him : w.im = x 1 := by
    simp [w, Complex.orthonormalBasisOneI_repr_symm_apply]
  refine ⟨Complex.arg w, ?_⟩
  ext i
  fin_cases i
  · simpa [rotateTransverse, mul_comm, hw, hre] using Complex.norm_mul_cos_arg w
  · simpa [rotateTransverse, mul_comm, hw, him] using Complex.norm_mul_sin_arg w

/-- Any Cartesian point is a rotation of the meridian at its radius and axial coordinate. -/
theorem exists_rotateCartesian_meridian (x : Transverse) (z : ℝ) :
    ∃ θ : ℝ, rotateCartesian θ (meridianPoint ‖x‖ z) = WithLp.toLp 2 ![x 0, x 1, z] := by
  obtain ⟨θ, hθ⟩ := exists_rotateTransverse_meridian x
  refine ⟨θ, ?_⟩
  ext i
  fin_cases i
  · simpa [rotateCartesian, rotateTransverse, meridianPoint] using
      congrArg (fun q : Transverse ↦ q 0) hθ
  · simpa [rotateCartesian, rotateTransverse, meridianPoint] using
      congrArg (fun q : Transverse ↦ q 1) hθ
  · rfl

/-- An axisymmetric Cartesian field has the same axial component around a circle. -/
theorem cartesianAxisymmetric_axial_eq_meridian {s : Set Cartesian}
    {v : Cartesian → Cartesian} (haxis : CartesianAxisymmetricOn s v)
    {x : Transverse} {z : ℝ} (hx : meridianPoint ‖x‖ z ∈ s) :
    v (WithLp.toLp 2 ![x 0, x 1, z]) 2 = v (meridianPoint ‖x‖ z) 2 := by
  obtain ⟨θ, hθ⟩ := exists_rotateCartesian_meridian x z
  rw [← hθ]
  have heq := congrArg (fun q : Cartesian ↦ q 2) (haxis _ hx θ)
  simpa [rotateCartesian] using heq

/-- The radial velocity at a positive meridian is its first Cartesian component. -/
theorem radialVelocity_meridian {L : ℝ} (u : Velocity L) {r : ℝ} (hr : 0 < r) (z : ℝ) :
    radialVelocity u (periodicProjection L (meridianPoint r z)) =
      liftField L u (meridianPoint r z) 0 := by
  rw [radialVelocity, norm_transverse_meridian, abs_of_pos hr, liftField, Function.comp_apply]
  change (r * _ + 0 * _) / r = _
  rw [zero_mul, add_zero, mul_comm, mul_div_cancel_right₀ _ hr.ne']

/-- The azimuthal derivative at a meridian follows from rotation equivariance. -/
theorem mul_azimuthalDerivative_eq_meridianRadialCartesian {v : Cartesian → Cartesian}
    {s : Set Cartesian} {r z : ℝ} {A : Cartesian →L[ℝ] Cartesian}
    (haxis : CartesianAxisymmetricOn s v) (hx : meridianPoint r z ∈ s)
    (hv : HasFDerivAt v A (meridianPoint r z)) :
    r * A (EuclideanSpace.single 1 1) 1 = v (meridianPoint r z) 0 := by
  let p := meridianPoint r z
  have hvel := hv.comp_hasDerivAt_of_eq 0 (hasDerivAt_meridianOrbit r z)
    (meridianOrbit_zero r z).symm
  have hleft : HasDerivAt (fun θ ↦ v (meridianOrbit r z θ) 1)
      (r * A (EuclideanSpace.single 1 1) 1) 0 := by
    simpa [Function.comp_def, axisVector, smul_eq_mul] using
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 1).hasFDerivAt.comp_hasDerivAt 0 hvel
  have hrotate (θ : ℝ) : v (meridianOrbit r z θ) 1 =
      Real.sin θ * v p 0 + Real.cos θ * v p 1 := by
    rw [meridianOrbit_eq_rotate]
    simpa [p, rotateCartesian] using congrArg (fun w : Cartesian ↦ w 1) (haxis _ hx θ)
  have hright : HasDerivAt (fun θ ↦
      Real.sin θ * v p 0 + Real.cos θ * v p 1) (v p 0) 0 := by
    simpa using! ((Real.hasDerivAt_sin 0).mul_const (v p 0)).add
      ((Real.hasDerivAt_cos 0).mul_const (v p 1))
  rw [funext hrotate] at hleft
  exact hleft.unique hright

/-- The axial derivative in meridian coordinates is the third diagonal entry. -/
theorem hasDerivAt_meridianAxialCartesian {v : Cartesian → Cartesian} {r z : ℝ}
    {A : Cartesian →L[ℝ] Cartesian} (hv : HasFDerivAt v A (meridianPoint r z)) :
    HasDerivAt (fun ζ ↦ v (meridianPoint r ζ) 2)
      (A (EuclideanSpace.single 2 1) 2) z := by
  simpa [Function.comp_def, axisVector] using!
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 2).hasFDerivAt.comp_hasDerivAt z
      (hv.comp_hasDerivAt z (hasDerivAt_meridianPoint_axial r z))

/-- The cylindrical divergence identity at a meridian for a Cartesian field. -/
theorem hasDerivAt_mul_meridianRadialCartesian {v : Cartesian → Cartesian}
    {s : Set Cartesian} {r z : ℝ} {A : Cartesian →L[ℝ] Cartesian}
    (haxis : CartesianAxisymmetricOn s v) (hx : meridianPoint r z ∈ s)
    (hv : HasFDerivAt v A (meridianPoint r z)) :
    HasDerivAt (fun ρ ↦ ρ * v (meridianPoint ρ z) 0)
      (r * divergenceOf A - r * A (EuclideanSpace.single 2 1) 2) r := by
  have hradial : HasDerivAt (fun ρ ↦ v (meridianPoint ρ z) 0)
      (A (EuclideanSpace.single 0 1) 0) r := by
    simpa [Function.comp_def, axisVector] using!
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 0).hasFDerivAt.comp_hasDerivAt r
        (hv.comp_hasDerivAt r (hasDerivAt_meridianPoint_radial r z))
  refine ((hasDerivAt_id r).mul hradial).congr_deriv ?_
  rw [divergenceOf, Fin.sum_univ_three]
  have haz := mul_azimuthalDerivative_eq_meridianRadialCartesian haxis hx hv
  simp only [id_eq, one_mul]
  linarith only [haz]

/-- The azimuthal derivative identity for a periodic lifted velocity. -/
theorem mul_azimuthalDerivative_eq_meridianRadial {L : ℝ} {u : Velocity L}
    {s : Set (PeriodicSpace L)} {r z : ℝ} {A : Cartesian →L[ℝ] Cartesian}
    (haxis : AxisymmetricOn s u) (hx : periodicProjection L (meridianPoint r z) ∈ s)
    (hu : HasFDerivAt (liftField L u) A (meridianPoint r z)) :
    r * A (EuclideanSpace.single 1 1) 1 = liftField L u (meridianPoint r z) 0 :=
  mul_azimuthalDerivative_eq_meridianRadialCartesian (liftField_cartesianAxisymmetricOn haxis) hx hu

/-- The meridian axial derivative for a periodic lifted velocity. -/
theorem hasDerivAt_meridianAxial {L : ℝ} {u : Velocity L} {r z : ℝ}
    {A : Cartesian →L[ℝ] Cartesian} (hu : HasFDerivAt (liftField L u) A (meridianPoint r z)) :
    HasDerivAt (fun ζ ↦ liftField L u (meridianPoint r ζ) 2)
      (A (EuclideanSpace.single 2 1) 2) z :=
  hasDerivAt_meridianAxialCartesian hu

/-- The cylindrical divergence identity for a periodic lifted velocity. -/
theorem hasDerivAt_mul_meridianRadial {L : ℝ} {u : Velocity L}
    {s : Set (PeriodicSpace L)} {r z : ℝ} {A : Cartesian →L[ℝ] Cartesian}
    (haxis : AxisymmetricOn s u) (hx : periodicProjection L (meridianPoint r z) ∈ s)
    (hu : HasFDerivAt (liftField L u) A (meridianPoint r z)) :
    HasDerivAt (fun ρ ↦ ρ * liftField L u (meridianPoint ρ z) 0)
      (r * divergenceOf A - r * A (EuclideanSpace.single 2 1) 2) r :=
  hasDerivAt_mul_meridianRadialCartesian (liftField_cartesianAxisymmetricOn haxis) hx hu

/-- In the liquid, incompressibility equates the radial flux derivative to the
negative axial derivative weighted by radius. -/
theorem ClassicalStokes.hasDerivAt_mul_meridianRadial {L η γ : ℝ}
    {h : AddCircle L → ℝ} {u : Velocity L} {p : Pressure L} {r z : ℝ}
    (hs : ClassicalStokes η γ h u p) (hc : Continuous h)
    (hr : 0 ≤ r) (hinside : r < liftCircle L h z) :
    HasDerivAt (fun ρ ↦ ρ * liftField L u (meridianPoint ρ z) 0)
      (-(r * deriv (fun ζ ↦ liftField L u (meridianPoint r ζ) 2) z)) r := by
  let x := meridianPoint r z
  have hx : x ∈ liftedTube h := by
    change ‖(periodicProjection L (meridianPoint r z)).1‖ < liftCircle L h z
    simpa only [norm_transverse_meridian, abs_of_nonneg hr] using hinside
  have hopen := isOpen_liftedTube hc
  have hdiff : DifferentiableAt ℝ (liftField L u) x :=
    ((hs.velocityInterior.differentiableOn (by norm_num)) x hx).differentiableAt
      (hopen.mem_nhds hx)
  have hA := hdiff.hasFDerivAt
  have hdiv := hs.incompressible x hx
  rw [fderivWithin_of_isOpen hopen hx] at hdiv
  have hax := hasDerivAt_meridianAxial hA
  have hrad := DropFormation.hasDerivAt_mul_meridianRadial hs.axisymmetric (subset_closure hx) hA
  simpa only [hax.deriv, hdiv, mul_zero, zero_sub] using hrad

end DropFormation
