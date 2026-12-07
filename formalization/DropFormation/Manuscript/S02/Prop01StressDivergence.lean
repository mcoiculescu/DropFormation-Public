import DropFormation.Definitions.TubeGeometryLemmas
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Stress divergence in the proof of Proposition 2.1

On the interior of the liquid, the divergence of the axial column of
the stress follows from the classical momentum equation. The transpose
term is the axial derivative of the velocity divergence, by symmetry of
the second spatial derivative.
-/

set_option autoImplicit false

open Set
open scoped InnerProduct Pointwise

namespace DropFormation.Manuscript.S02.Prop01StressDivergence

private noncomputable def basisVector (j : Fin 3) : Cartesian :=
  EuclideanSpace.single j 1

private noncomputable def adjointMap :
    (Cartesian →L[ℝ] Cartesian) →L[ℝ] (Cartesian →L[ℝ] Cartesian) :=
  (ContinuousLinearMap.adjoint (𝕜 := ℝ) (E := Cartesian)
    (F := Cartesian)).toContinuousLinearEquiv.toContinuousLinearMap

private noncomputable def columnMap (j : Fin 3) :
    (Cartesian →L[ℝ] Cartesian) →L[ℝ] Cartesian :=
  ContinuousLinearMap.apply ℝ Cartesian (basisVector j) +
    (ContinuousLinearMap.apply ℝ Cartesian (basisVector j)).comp adjointMap

private noncomputable def traceMap : (Cartesian →L[ℝ] Cartesian) →L[ℝ] ℝ :=
  ∑ i : Fin 3, (PiLp.proj 2 (fun _ : Fin 3 => ℝ) i).comp
    (ContinuousLinearMap.apply ℝ Cartesian (basisVector i))

private theorem traceMap_apply (A : Cartesian →L[ℝ] Cartesian) :
    traceMap A = divergenceOf A := by
  simp [traceMap, divergenceOf, basisVector]

private theorem adjoint_coordinate (A : Cartesian →L[ℝ] Cartesian) (i j : Fin 3) :
    ((A†) (basisVector j)) i = (A (basisVector i)) j := by
  simpa [basisVector, EuclideanSpace.inner_single_right, EuclideanSpace.inner_single_left] using
    A.adjoint_inner_left (basisVector i) (basisVector j)

private theorem columnMap_apply (j : Fin 3) (A : Cartesian →L[ℝ] Cartesian) :
    columnMap j A = A (basisVector j) + (A†) (basisVector j) := by
  simp [columnMap, adjointMap]

private theorem stress_column (η p : ℝ) (A : Cartesian →L[ℝ] Cartesian) (j : Fin 3) :
    stress η p A (basisVector j) =
      (-p) • basisVector j + η • columnMap j A := by
  rw [columnMap_apply]
  have hη : 2 * η * 2⁻¹ = η := by ring
  simp [stress, strain, smul_smul, hη]

private theorem gradientWithin_coordinate (p : Cartesian → ℝ) (s : Set Cartesian)
    (x : Cartesian) (j : Fin 3) :
    gradientWithin p s x j = fderivWithin ℝ p s x (basisVector j) := by
  have hinner : inner ℝ (gradientWithin p s x) (basisVector j) =
      fderivWithin ℝ p s x (basisVector j) := inner_gradientWithin_left
  rw [basisVector, EuclideanSpace.inner_single_right] at hinner
  simpa [basisVector] using hinner

private theorem laplacianWithin_eq_cartesianSum (u : Cartesian → Cartesian) {s : Set Cartesian}
    {x : Cartesian} (hs : IsOpen s) (hx : x ∈ s) :
    InnerProductSpace.laplacianWithin u s x =
      ∑ i : Fin 3, fderivWithin ℝ (fderivWithin ℝ u s) s x (basisVector i) (basisVector i) := by
  rw [InnerProductSpace.laplacianWithin_eq_iteratedFDerivWithin_orthonormalBasis u
    hs.uniqueDiffOn hx (EuclideanSpace.basisFun (Fin 3) ℝ)]
  apply Finset.sum_congr rfl
  intro i _
  rw [iteratedFDerivWithin_two_apply u hs.uniqueDiffOn hx]
  simp [basisVector, EuclideanSpace.basisFun_apply]

private theorem differentiated_divergence {A : Cartesian → Cartesian →L[ℝ] Cartesian}
    {B : Cartesian →L[ℝ] (Cartesian →L[ℝ] Cartesian)} {s : Set Cartesian} {x : Cartesian}
    (hs : IsOpen s) (hx : x ∈ s) (hA : HasFDerivWithinAt A B s x)
    (hdiv : ∀ y ∈ s, divergenceOf (A y) = 0) (w : Cartesian) :
    divergenceOf (B w) = 0 := by
  have ht : HasFDerivWithinAt (fun y => divergenceOf (A y)) (traceMap.comp B) s x := by
    simpa only [Function.comp_def, traceMap_apply] using
      traceMap.hasFDerivAt.comp_hasFDerivWithinAt x hA
  have hz : HasFDerivWithinAt (fun y => divergenceOf (A y)) 0 s x :=
    (hasFDerivWithinAt_const (𝕜 := ℝ) (0 : ℝ) x s).congr
      (fun y hy => hdiv y hy) (hdiv x hx)
  have heq := (ht.fderivWithin (hs.uniqueDiffOn x hx)).symm.trans
    (hz.fderivWithin (hs.uniqueDiffOn x hx))
  simpa only [ContinuousLinearMap.comp_apply, zero_apply, traceMap_apply] using
    DFunLike.congr_fun heq w

private theorem fderivWithin_stressColumn {p : Cartesian → ℝ}
    {A : Cartesian → Cartesian →L[ℝ] Cartesian}
    {B : Cartesian →L[ℝ] (Cartesian →L[ℝ] Cartesian)} {s : Set Cartesian} {x : Cartesian}
    (hs : IsOpen s) (hx : x ∈ s) (hp : DifferentiableWithinAt ℝ p s x)
    (hA : HasFDerivWithinAt A B s x) (η : ℝ) (j : Fin 3) (w : Cartesian) :
    fderivWithin ℝ (fun y => stress η (p y) (A y) (basisVector j)) s x w =
      (-(fderivWithin ℝ p s x w)) • basisVector j +
        η • (B w (basisVector j) + ((B w)†) (basisVector j)) := by
  have hp' := hp.hasFDerivWithinAt.neg.smul_const (basisVector j)
  have hv' := ((columnMap j).hasFDerivAt.comp_hasFDerivWithinAt x hA).const_smul η
  have hTotal := hp'.add hv'
  simp_rw [stress_column]
  change (fderivWithin ℝ
    ((fun y => (-p) y • basisVector j) + η • ⇑(columnMap j) ∘ A) s x) w = _
  rw [hTotal.fderivWithin (hs.uniqueDiffOn x hx)]
  simp [columnMap_apply]

/-- For an incompressible velocity, the divergence of any Cartesian stress column
is the corresponding component of η Δu − ∇p. -/
theorem stressColumn_divergence_eq {u : Cartesian → Cartesian} {p : Cartesian → ℝ}
    {s : Set Cartesian} {x : Cartesian} (hs : IsOpen s) (hx : x ∈ s)
    (hu : ContDiffOn ℝ 2 u s) (hp : ContDiffOn ℝ 1 p s)
    (hdiv : ∀ y ∈ s, divergenceOf (fderivWithin ℝ u s y) = 0) (η : ℝ) (j : Fin 3) :
    divergenceOf (fderivWithin ℝ (fun y =>
      stress η (p y) (fderivWithin ℝ u s y) (EuclideanSpace.single j 1)) s x) =
      η * (InnerProductSpace.laplacianWithin u s x) j - gradientWithin p s x j := by
  let A := fderivWithin ℝ u s
  let B := fderivWithin ℝ A s x
  have hA₁ : ContDiffOn ℝ 1 A s := hu.fderivWithin hs.uniqueDiffOn (by norm_num)
  have hA : HasFDerivWithinAt A B s x :=
    (hA₁.differentiableOn (by norm_num) x hx).hasFDerivWithinAt
  have hps := hp.differentiableOn (by norm_num) x hx
  have hsymm : IsSymmSndFDerivWithinAt ℝ u s x :=
    (hu x hx).isSymmSndFDerivWithinAt (by simp) hs.uniqueDiffOn
      (by rw [hs.interior_eq]; exact subset_closure hx) hx
  have htrace := differentiated_divergence hs hx hA hdiv (basisVector j)
  have hPressSum : (∑ i : Fin 3, -(fderivWithin ℝ p s x (basisVector i)) *
      (basisVector j) i) = -(fderivWithin ℝ p s x (basisVector j)) := by
    simp [basisVector, PiLp.single_apply, mul_ite]
  have hVelSum : (∑ i : Fin 3, ((B (basisVector i) (basisVector j)) i +
      (B (basisVector i) (basisVector i)) j)) =
        (InnerProductSpace.laplacianWithin u s x) j := by
    have hswap (i : Fin 3) : B (basisVector i) (basisVector j) =
        B (basisVector j) (basisVector i) := hsymm.eq (basisVector i) (basisVector j)
    simp_rw [hswap, Finset.sum_add_distrib]
    have htr : (∑ i : Fin 3, B (basisVector j) (basisVector i) i) = 0 := htrace
    rw [htr, zero_add, laplacianWithin_eq_cartesianSum u hs hx]
    simp [B, A]
  change (∑ i : Fin 3, fderivWithin ℝ (fun y => stress η (p y) (A y) (basisVector j)) s x
      (basisVector i) i) = _
  have hcoordinate (i : Fin 3) :
      fderivWithin ℝ (fun y => stress η (p y) (A y) (basisVector j)) s x (basisVector i) i =
        -(fderivWithin ℝ p s x (basisVector i)) * (basisVector j) i +
          η * ((B (basisVector i) (basisVector j)) i + (B (basisVector i) (basisVector i)) j) := by
    rw [fderivWithin_stressColumn hs hx hps hA]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    rw [adjoint_coordinate]
  simp_rw [hcoordinate]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, hPressSum, hVelSum,
    gradientWithin_coordinate]
  ring

/-- The axial stress vector in Proposition 2.1 is divergence free in the open tube. -/
theorem classicalStokes_axialStress_divergence {L η γ : ℝ} {h : AddCircle L → ℝ}
    {u : Velocity L} {p : Pressure L} (hh : Continuous h)
    (hStokes : ClassicalStokes η γ h u p)
    {x : Cartesian} (hx : x ∈ liftedTube h) :
    divergenceOf (fderivWithin ℝ (fun y =>
      stress η (liftField L p y) (fderivWithin ℝ (liftField L u) (liftedTube h) y)
        (EuclideanSpace.single 2 1)) (liftedTube h) x) = 0 := by
  rw [stressColumn_divergence_eq (isOpen_liftedTube hh) hx hStokes.velocityInterior
    hStokes.pressureInterior hStokes.incompressible]
  have hm := congrArg (fun v : Cartesian => v 2) (hStokes.momentum x hx)
  simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul] at hm
  linarith

/-- The stress computed with the closed-tube gradient, as in the traction
condition, has the same interior divergence. -/
theorem classicalStokes_axialStress_closedGradient_divergence
    {L η γ : ℝ} {h : AddCircle L → ℝ} {u : Velocity L} {p : Pressure L}
    (hh : Continuous h) (hStokes : ClassicalStokes η γ h u p)
    {x : Cartesian} (hx : x ∈ liftedTube h) :
    divergenceOf (fderivWithin ℝ (fun y =>
      stress η (liftField L p y) (fderivWithin ℝ (liftField L u) (liftedClosedTube h) y)
        (EuclideanSpace.single 2 1)) (liftedTube h) x) = 0 := by
  have hEq : EqOn (fun y =>
      stress η (liftField L p y) (fderivWithin ℝ (liftField L u) (liftedClosedTube h) y)
        (EuclideanSpace.single 2 1))
    (fun y =>
      stress η (liftField L p y) (fderivWithin ℝ (liftField L u) (liftedTube h) y)
        (EuclideanSpace.single 2 1)) (liftedTube h) := by
    intro y hy
    have hsubset : liftedTube h ⊆ liftedClosedTube h :=
      fun _ hw => subset_closure hw
    have hmem := Filter.mem_of_superset ((isOpen_liftedTube hh).mem_nhds hy) hsubset
    change stress _ _ (fderivWithin ℝ (liftField L u) (liftedClosedTube h) y) _ =
      stress _ _ (fderivWithin ℝ (liftField L u) (liftedTube h) y) _
    rw [fderivWithin_of_mem_nhds hmem, fderivWithin_of_isOpen (isOpen_liftedTube hh) hy]
  rw [fderivWithin_congr' hEq hx]
  exact classicalStokes_axialStress_divergence hh hStokes hx

/-- The axial stress column in the traction condition is continuous up to the wall. -/
theorem classicalStokes_axialStress_closedGradient_continuousOn
    {L η γ : ℝ} {h : AddCircle L → ℝ} {u : Velocity L} {p : Pressure L}
    (hh : Continuous h) (hpos : ∀ z, 0 < h z)
    (hd : Differentiable ℝ (liftCircle L h))
    (hStokes : ClassicalStokes η γ h u p) :
    ContinuousOn (fun y =>
      stress η (liftField L p y) (fderivWithin ℝ (liftField L u) (liftedClosedTube h) y)
        (EuclideanSpace.single 2 1)) (liftedClosedTube h) := by
  have hGrad := hStokes.velocityClosure.continuousOn_fderivWithin
    (uniqueDiffOn_liftedClosedTube hh hpos hd) (by simp)
  have hPressure : ContinuousOn (fun y => (-liftField L p y) • basisVector 2)
      (liftedClosedTube h) :=
    hStokes.pressureClosure.neg.smul continuousOn_const
  have hVelocity : ContinuousOn (fun y => columnMap 2
      (fderivWithin ℝ (liftField L u) (liftedClosedTube h) y)) (liftedClosedTube h) :=
    (columnMap 2).continuous.comp_continuousOn hGrad
  change ContinuousOn (fun y =>
    stress η (liftField L p y) (fderivWithin ℝ (liftField L u) (liftedClosedTube h) y)
      (basisVector 2)) (liftedClosedTube h)
  simp_rw [stress_column]
  exact hPressure.add (hVelocity.const_smul η)

/-- On interior points, the closed-gradient stress is C¹ by the classical
velocity and pressure regularity. -/
theorem classicalStokes_axialStress_closedGradient_contDiffOn
    {L η γ : ℝ} {h : AddCircle L → ℝ} {u : Velocity L} {p : Pressure L}
    (hh : Continuous h) (hStokes : ClassicalStokes η γ h u p) :
    ContDiffOn ℝ 1 (fun y =>
      stress η (liftField L p y) (fderivWithin ℝ (liftField L u) (liftedClosedTube h) y)
        (EuclideanSpace.single 2 1)) (liftedTube h) := by
  have hs := isOpen_liftedTube hh
  have hGrad : ContDiffOn ℝ 1 (fderivWithin ℝ (liftField L u) (liftedTube h)) (liftedTube h) :=
    hStokes.velocityInterior.fderivWithin hs.uniqueDiffOn (by norm_num)
  have hP : ContDiffOn ℝ 1 (fun y => (-liftField L p y) • basisVector 2) (liftedTube h) :=
    hStokes.pressureInterior.neg.smul contDiffOn_const
  have hVel : ContDiffOn ℝ 1 (fun y => columnMap 2
      (fderivWithin ℝ (liftField L u) (liftedTube h) y)) (liftedTube h) :=
    (columnMap 2).contDiff.comp_contDiffOn hGrad
  refine (hP.add (hVel.const_smul η)).congr ?_
  intro y hy
  have hmem := Filter.mem_of_superset (hs.mem_nhds hy)
    (show liftedTube h ⊆ liftedClosedTube h from fun _ hw => subset_closure hw)
  change stress η (liftField L p y) (fderivWithin ℝ (liftField L u) (liftedClosedTube h) y)
      (basisVector 2) = _
  rw [stress_column, fderivWithin_of_mem_nhds hmem, fderivWithin_of_isOpen hs hy]

private noncomputable def rotationLinear (θ : ℝ) : Cartesian →ₗ[ℝ] Cartesian where
  toFun := rotateCartesian θ
  map_add' x y := by
    ext i
    fin_cases i <;> simp [rotateCartesian] <;> ring
  map_smul' a x := by
    ext i
    fin_cases i <;> simp [rotateCartesian] <;> ring

private theorem rotateCartesian_neg_cancel (θ : ℝ) (x : Cartesian) :
    rotateCartesian (-θ) (rotateCartesian θ x) = x := by
  ext i
  fin_cases i
  · change rotateCartesian (-θ) (rotateCartesian θ x) 0 = x 0
    simp only [rotateCartesian, Real.cos_neg, Real.sin_neg, WithLp.ofLp_toLp,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    have ht := congrArg (fun a : ℝ => a * x 0) (Real.sin_sq_add_cos_sq θ)
    nlinarith only [ht]
  · change rotateCartesian (-θ) (rotateCartesian θ x) 1 = x 1
    simp only [rotateCartesian, Real.cos_neg, Real.sin_neg, WithLp.ofLp_toLp,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    have ht := congrArg (fun a : ℝ => a * x 1) (Real.sin_sq_add_cos_sq θ)
    nlinarith only [ht]
  · simp [rotateCartesian]

private theorem rotateCartesian_horizontal_square (θ : ℝ) (x : Cartesian) :
    rotateCartesian θ x 0 ^ 2 + rotateCartesian θ x 1 ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
  have ht := congrArg (fun a : ℝ => a * (x 0 ^ 2 + x 1 ^ 2)) (Real.sin_sq_add_cos_sq θ)
  simp only [rotateCartesian, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one]
  nlinarith only [ht]

private noncomputable def rotation (θ : ℝ) : Cartesian ≃ₗᵢ[ℝ] Cartesian where
  toLinearEquiv :=
    { rotationLinear θ with
      invFun := rotateCartesian (-θ)
      left_inv := rotateCartesian_neg_cancel θ
      right_inv := by
        intro x
        simpa [rotationLinear] using rotateCartesian_neg_cancel (-θ) x }
  norm_map' x := by
    change ‖rotateCartesian θ x‖ = ‖x‖
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
    simp only [Fin.sum_univ_three]
    rw [rotateCartesian_horizontal_square]
    rfl

private theorem rotation_apply (θ : ℝ) (x : Cartesian) :
    rotation θ x = rotateCartesian θ x := rfl

private theorem rotation_axisVector (θ : ℝ) : rotation θ (basisVector 2) = basisVector 2 := by
  rw [rotation_apply]
  ext i
  fin_cases i <;> simp [rotateCartesian, basisVector]

private theorem rotation_tubeDefiningFunction {L : ℝ} (h : AddCircle L → ℝ)
    (θ : ℝ) (x : Cartesian) :
    tubeDefiningFunction h (rotation θ x) = tubeDefiningFunction h x := by
  rw [rotation_apply]
  unfold tubeDefiningFunction
  rw [rotateCartesian_horizontal_square]
  rfl

private theorem rotation_preimage_openTube {L : ℝ} {h : AddCircle L → ℝ}
    (hp : ∀ z, 0 < h z) (θ : ℝ) : (rotation θ) ⁻¹' (liftedTube h) = liftedTube h := by
  ext x
  change (rotation θ x ∈ liftedTube h) ↔ x ∈ liftedTube h
  rw [mem_liftedTube_iff_definingFunction_lt hp, mem_liftedTube_iff_definingFunction_lt hp,
    rotation_tubeDefiningFunction]

private theorem rotation_preimage_closedTube {L : ℝ} {h : AddCircle L → ℝ}
    (hh : Continuous h) (hp : ∀ z, 0 < h z) (θ : ℝ) :
    (rotation θ) ⁻¹' (liftedClosedTube h) = liftedClosedTube h := by
  ext x
  change (rotation θ x ∈ liftedClosedTube h) ↔ x ∈ liftedClosedTube h
  rw [mem_liftedClosedTube_iff_definingFunction_le hh hp,
    mem_liftedClosedTube_iff_definingFunction_le hh hp, rotation_tubeDefiningFunction]

private theorem rotation_quotient {L : ℝ} (θ : ℝ) (x : Cartesian) :
    periodicProjection L (rotation θ x) =
      (rotateTransverse θ (periodicProjection L x).1, (periodicProjection L x).2) := by
  rw [rotation_apply]
  simp [periodicProjection, rotateCartesian, rotateTransverse]

private theorem liftField_rotation {L : ℝ} {h : AddCircle L → ℝ}
    {u : Velocity L} (haxis : AxisymmetricOn (closure (tube h)) u) (θ : ℝ) :
    EqOn (liftField L u ∘ rotation θ) (rotation θ ∘ liftField L u) (liftedClosedTube h) := by
  intro x hx
  simp only [Function.comp_apply, liftField, rotation_quotient]
  rw [rotation_apply]
  exact haxis _ hx θ

private theorem derivative_rotation_covariant {s : Set Cartesian} {u : Cartesian → Cartesian}
    (R : Cartesian ≃ₗᵢ[ℝ] Cartesian) (hs : UniqueDiffOn ℝ s) (hR : MapsTo R s s)
    (hu : DifferentiableOn ℝ u s) (hcov : EqOn (u ∘ R) (R ∘ u) s)
    {x : Cartesian} (hx : x ∈ s) (w : Cartesian) :
    fderivWithin ℝ u s (R x) (R w) = R (fderivWithin ℝ u s x w) := by
  let T := R.toContinuousLinearEquiv.toContinuousLinearMap
  have h₁ := (hu (R x) (hR hx)).hasFDerivWithinAt.comp x
    (T.hasFDerivAt.hasFDerivWithinAt (s := s)) hR
  have h₂ := T.hasFDerivAt.comp_hasFDerivWithinAt x (hu x hx).hasFDerivWithinAt
  have he := ((h₁.congr' hcov.symm hx).fderivWithin (hs x hx)).symm.trans
    (h₂.fderivWithin (hs x hx))
  exact DFunLike.congr_fun he w

private theorem laplacianWithin_rotation_comp {s : Set Cartesian} {u : Cartesian → Cartesian}
    (R : Cartesian ≃ₗᵢ[ℝ] Cartesian) (hs : UniqueDiffOn ℝ s) (hset : R ⁻¹' s = s)
    {x : Cartesian} (hx : x ∈ s) :
    InnerProductSpace.laplacianWithin (u ∘ R) s x =
      InnerProductSpace.laplacianWithin u s (R x) := by
  have hRx : R x ∈ s := by
    change x ∈ R ⁻¹' s
    rwa [hset]
  let e := EuclideanSpace.basisFun (Fin 3) ℝ
  rw [InnerProductSpace.laplacianWithin_eq_iteratedFDerivWithin_orthonormalBasis _
    hs hx e, InnerProductSpace.laplacianWithin_eq_iteratedFDerivWithin_orthonormalBasis _
    hs hRx (e.map R)]
  have hc := R.toContinuousLinearEquiv.iteratedFDerivWithin_comp_right u hs hRx 2
  change iteratedFDerivWithin ℝ 2 (u ∘ R) (R ⁻¹' s) x = _ at hc
  rw [hset] at hc
  rw [hc]
  apply Finset.sum_congr rfl
  intro i _
  simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply, OrthonormalBasis.map_apply]
  congr 1
  funext j
  fin_cases j <;> rfl

private theorem laplacianWithin_rotation_covariant {s : Set Cartesian} {u : Cartesian → Cartesian}
    (R : Cartesian ≃ₗᵢ[ℝ] Cartesian) (hs : UniqueDiffOn ℝ s) (hset : R ⁻¹' s = s)
    (hu : ContDiffOn ℝ 2 u s) (hcov : EqOn (u ∘ R) (R ∘ u) s)
    {x : Cartesian} (hx : x ∈ s) :
    InnerProductSpace.laplacianWithin u s (R x) =
      R (InnerProductSpace.laplacianWithin u s x) := by
  have hcov' := (InnerProductSpace.laplacianWithin_congr_nhdsWithin
    (x := x) hcov.eventuallyEq_nhdsWithin hs).eq_of_nhdsWithin hx
  rw [← laplacianWithin_rotation_comp R hs hset hx, hcov']
  exact (hu x hx).laplacianWithin_CLM_comp_left (l := R.toContinuousLinearEquiv.toContinuousLinearMap)
    hs hx

private theorem hasFDerivAt_pressureRotationDifference
    {L η γ : ℝ} {h : AddCircle L → ℝ} {u : Velocity L} {p : Pressure L}
    (hh : Continuous h) (hp : ∀ z, 0 < h z) (hStokes : ClassicalStokes η γ h u p)
    (θ : ℝ) {x : Cartesian} (hx : x ∈ liftedTube h) :
    HasFDerivAt (𝕜 := ℝ) (fun y => liftField L p (rotation θ y) - liftField L p y) 0 x := by
  let s := liftedTube h
  let R := rotation θ
  let T := R.toContinuousLinearEquiv.toContinuousLinearMap
  let P := liftField L p
  let U := liftField L u
  have hs : IsOpen s := isOpen_liftedTube hh
  have hset : R ⁻¹' s = s := rotation_preimage_openTube hp θ
  have hRx : R x ∈ s := by
    change x ∈ R ⁻¹' s
    rwa [hset]
  have hcov : EqOn (U ∘ R) (R ∘ U) s :=
    (liftField_rotation hStokes.axisymmetric θ).mono
      (show s ⊆ liftedClosedTube h from fun _ hy => subset_closure hy)
  have hLap := laplacianWithin_rotation_covariant R hs.uniqueDiffOn hset
    hStokes.velocityInterior hcov hx
  have hMomentum (y : Cartesian) (hy : y ∈ s) :
      gradientWithin P s y = η • InnerProductSpace.laplacianWithin U s y := by
    calc
      gradientWithin P s y =
          ((-η) • InnerProductSpace.laplacianWithin U s y + gradientWithin P s y) -
            (-η) • InnerProductSpace.laplacianWithin U s y := by abel
      _ = η • InnerProductSpace.laplacianWithin U s y := by
        rw [hStokes.momentum y hy, zero_sub, neg_smul, neg_neg]
  have hGrad : gradientWithin P s (R x) = R (gradientWithin P s x) := by
    rw [hMomentum (R x) hRx, hMomentum x hx, hLap, R.map_smul]
  have hp' := hStokes.pressureInterior.differentiableOn (by norm_num)
  have hDeriv (y : Cartesian) (hy : y ∈ s) :
      HasFDerivAt P (fderivWithin ℝ P s y) y :=
    ((hp' y hy).hasFDerivWithinAt).hasFDerivAt (hs.mem_nhds hy)
  have heq : (fderivWithin ℝ P s (R x)).comp T - fderivWithin ℝ P s x = 0 := by
    ext w
    change fderivWithin ℝ P s (R x) (R w) - fderivWithin ℝ P s x w = 0
    rw [← inner_gradientWithin_left, ← inner_gradientWithin_left, hGrad, R.inner_map_map,
      sub_self]
  have h := ((hDeriv (R x) hRx).comp x T.hasFDerivAt).sub (hDeriv x hx)
  rw [heq] at h
  exact h

private theorem pressure_rotation_invariant_closed
    {L η γ : ℝ} {h : AddCircle L → ℝ} {u : Velocity L} {p : Pressure L}
    (hh : Continuous h) (hp : ∀ z, 0 < h z) (hStokes : ClassicalStokes η γ h u p)
    (θ : ℝ) {x : Cartesian} (hx : x ∈ liftedClosedTube h) :
    liftField L p (rotation θ x) = liftField L p x := by
  let R := rotation θ
  let S := liftedClosedTube h
  let P := liftField L p
  let F := fun y : Cartesian => P (R y) - P y
  let axis := (x 2) • basisVector 2
  let ray := fun t : ℝ => axis + t • (x - axis)
  have hR : MapsTo R S S := by
    intro y hy
    change y ∈ R ⁻¹' S
    rwa [rotation_preimage_closedTube hh hp θ]
  have hF : ContinuousOn F S :=
    (hStokes.pressureClosure.comp R.continuous.continuousOn hR).sub
      hStokes.pressureClosure
  have hq₀ (t : ℝ) : ray t 0 = t * x 0 := by simp [ray, axis, basisVector]
  have hq₁ (t : ℝ) : ray t 1 = t * x 1 := by simp [ray, axis, basisVector]
  have hq₂ (t : ℝ) : ray t 2 = x 2 := by simp [ray, axis, basisVector]
  have hsq : x 0 ^ 2 + x 1 ^ 2 ≤ liftCircle L h (x 2) ^ 2 :=
    sub_nonpos.mp ((mem_liftedClosedTube_iff_definingFunction_le hh hp).mp hx)
  have hqSq (t : ℝ) : (ray t 0) ^ 2 + (ray t 1) ^ 2 =
      t ^ 2 * (x 0 ^ 2 + x 1 ^ 2) := by rw [hq₀, hq₁]; ring
  have hqClosed : MapsTo ray (Icc (0 : ℝ) 1) S := by
    intro t ht
    apply (mem_liftedClosedTube_iff_definingFunction_le hh hp).2
    unfold tubeDefiningFunction
    rw [hqSq, hq₂, sub_nonpos]
    exact (mul_le_mul_of_nonneg_left hsq (sq_nonneg t)).trans
      (mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ ht.1 ht.2))
  have hqOpen (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) : ray t ∈ liftedTube h := by
    apply (mem_liftedTube_iff_definingFunction_lt hp).2
    unfold tubeDefiningFunction
    rw [hqSq, hq₂, sub_neg]
    exact (mul_le_mul_of_nonneg_left hsq (sq_nonneg t)).trans_lt
      (mul_lt_of_lt_one_left (sq_pos_of_pos (hp _)) (pow_lt_one₀ ht.1.le ht.2 two_ne_zero))
  have hRayDeriv (t : ℝ) : HasDerivAt ray (x - axis) t := by
    simpa [ray] using ((hasDerivAt_id t).smul_const (x - axis)).const_add axis
  have hFRay : ContinuousOn (F ∘ ray) (Icc (0 : ℝ) 1) :=
    hF.comp (fun t _ => (hRayDeriv t).continuousAt.continuousWithinAt) hqClosed
  have hd (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) : HasDerivAt (F ∘ ray) 0 t := by
    simpa using (hasFDerivAt_pressureRotationDifference hh hp hStokes θ
      (hqOpen t ht)).comp_hasDerivAt t (hRayDeriv t)
  obtain ⟨_, _, heq⟩ := exists_hasDerivAt_eq_slope (F ∘ ray) (fun _ => 0) zero_lt_one hFRay hd
  have hAxis : R axis = axis := by simp [axis, R.map_smul, R, rotation_axisVector]
  have hzero : F (ray 0) = 0 := by simp [F, ray, hAxis]
  have hone : ray 1 = x := by simp [ray]
  simp only [Function.comp_apply, hzero, hone, sub_zero, div_one] at heq
  exact sub_eq_zero.mp heq.symm

private theorem rotated_adjoint_axis {A A' : Cartesian →L[ℝ] Cartesian}
    (R : Cartesian ≃ₗᵢ[ℝ] Cartesian) (hR : R (basisVector 2) = basisVector 2)
    (hA : ∀ w, A' (R w) = R (A w)) :
    (A'†) (basisVector 2) = R ((A†) (basisVector 2)) := by
  apply ext_inner_right ℝ
  intro w
  obtain ⟨v, rfl⟩ := R.surjective w
  calc
    inner ℝ ((A'†) (basisVector 2)) (R v) = inner ℝ (basisVector 2) (A' (R v)) :=
      A'.adjoint_inner_left (R v) (basisVector 2)
    _ = inner ℝ (R (basisVector 2)) (R (A v)) := by rw [hA, hR]
    _ = inner ℝ (basisVector 2) (A v) := R.inner_map_map _ _
    _ = inner ℝ ((A†) (basisVector 2)) v := (A.adjoint_inner_left v (basisVector 2)).symm
    _ = inner ℝ (R ((A†) (basisVector 2))) (R v) := (R.inner_map_map _ _).symm

/-- The axial stress column transforms as a vector under horizontal rotations
on the closed tube. Pressure invariance follows from the momentum equation. -/
theorem classicalStokes_axialStress_closedGradient_rotation
    {L η γ : ℝ} {h : AddCircle L → ℝ} {u : Velocity L} {p : Pressure L}
    (hh : Continuous h) (hp : ∀ z, 0 < h z)
    (hd : Differentiable ℝ (liftCircle L h)) (hStokes : ClassicalStokes η γ h u p)
    {x : Cartesian} (hx : x ∈ liftedClosedTube h) (θ : ℝ) :
    let σz := fun y =>
      stress η (liftField L p y) (fderivWithin ℝ (liftField L u) (liftedClosedTube h) y)
        (EuclideanSpace.single 2 1)
    σz (rotateCartesian θ x) = rotateCartesian θ (σz x) := by
  let S := liftedClosedTube h
  let A := fderivWithin ℝ (liftField L u) S
  let R := rotation θ
  let P := liftField L p
  have hs := uniqueDiffOn_liftedClosedTube hh hp hd
  have hset : R ⁻¹' S = S := rotation_preimage_closedTube hh hp θ
  have hmap : MapsTo R S S := by
    intro y hy
    change y ∈ R ⁻¹' S
    rwa [hset]
  have he := rotation_axisVector θ
  have hD (w : Cartesian) : A (R x) (R w) = R (A x w) :=
    derivative_rotation_covariant R hs hmap
      (hStokes.velocityClosure.differentiableOn (by norm_num))
      (liftField_rotation hStokes.axisymmetric θ) hx w
  have hDax := hD (basisVector 2)
  rw [he] at hDax
  have hAdj := rotated_adjoint_axis R he hD
  change stress η (P (R x)) (A (R x)) (basisVector 2) =
    R (stress η (P x) (A x) (basisVector 2))
  rw [show P (R x) = P x from pressure_rotation_invariant_closed hh hp hStokes θ hx]
  simp only [stress_column, columnMap_apply, R.map_add, R.map_smul]
  rw [he, hDax, hAdj]

/-- The closed-gradient stress column has the axial period of the lifted
radius and Stokes fields. -/
theorem axialStress_closedGradient_periodicZ
    {L : ℝ} (η : ℝ) (h : AddCircle L → ℝ) (u : Velocity L) (p : Pressure L)
    (x : Cartesian) :
    let σz := fun y =>
      stress η (liftField L p y) (fderivWithin ℝ (liftField L u) (liftedClosedTube h) y)
        (EuclideanSpace.single 2 1)
    σz (x + L • EuclideanSpace.single 2 1) = σz x := by
  let k := L • basisVector 2
  let S := liftedClosedTube h
  have hproj (y : Cartesian) : periodicProjection L (y + k) = periodicProjection L y := by
    simp [periodicProjection, k, basisVector]
  have hSet : k +ᵥ S = S := by
    ext y
    change (∃ w ∈ S, k + w = y) ↔ y ∈ S
    constructor
    · rintro ⟨w, hw, rfl⟩
      change periodicProjection L (k + w) ∈ closure (tube h)
      rw [add_comm, hproj]
      exact hw
    · intro hy
      refine ⟨y - k, ?_, by abel⟩
      have hProjSub := hproj (y - k)
      rw [sub_add_cancel] at hProjSub
      change periodicProjection L (y - k) ∈ closure (tube h)
      rwa [← hProjSub]
  have hLift : (fun y => liftField L u (y + k)) = liftField L u := by
    funext y
    simp only [liftField, Function.comp_apply, hproj]
  have hDeriv := fderivWithin_comp_add_right (𝕜 := ℝ) (s := S) (x := x)
    (f := liftField L u) k
  rw [hLift, hSet] at hDeriv
  change stress η (liftField L p (x + k)) (fderivWithin ℝ (liftField L u) S (x + k))
      (basisVector 2) = _
  rw [← hDeriv]
  simp only [liftField, Function.comp_apply, hproj, basisVector, S]

end DropFormation.Manuscript.S02.Prop01StressDivergence
