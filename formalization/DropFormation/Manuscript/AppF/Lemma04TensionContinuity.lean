import DropFormation.Definitions.Evolution
import DropFormation.Definitions.LittleHolderComplete
import DropFormation.Manuscript.AppA.Lemma01JetIdentity
import DropFormation.Manuscript.AppA.Lemma03PhysicalH1
import DropFormation.Manuscript.AppC.Lemma02Stress
import DropFormation.Manuscript.AppC.Prop01GraphStress
import DropFormation.Manuscript.AppF.Lemma04TensionTime
import DropFormation.Manuscript.S07.Lemma02ActualPeriodicWeakInverse
import DropFormation.Manuscript.S07.Lemma02ClassicalWeak
import DropFormation.Manuscript.S07.Lemma02HolderBridge

/-!
# Time continuity of the axial tension in Lemma F.4

Every classical Stokes velocity-pressure pair on a `C²` positive periodic tube
embeds into the `O(2)`-equivariant periodic Sobolev weak traction space of §7.2.
Pulling a time family `(h t, u t, π t)` in `HasGraphTimeRegularity` back to
the fiber `h t₀` via the relative radial graph diffeomorphism yields uniform
`H¹ × L²` perturbation convergence on the fixed weak inverse and hence
`ContinuousOn (tension 1 1 h u π) D`.
-/

namespace DropFormation.Manuscript.AppF.Lemma04TensionContinuity

open ContinuousLinearMap Filter Function MeasureTheory Set
open scoped BigOperators Classical ContDiff ENNReal InnerProductSpace Topology

open DropFormation.Manuscript.AppA.Lemma01JetIdentity
open DropFormation.Manuscript.AppA.Lemma01PeriodicAxialMode
open DropFormation.Manuscript.AppA.Lemma01PeriodicFullInverse
open DropFormation.Manuscript.AppA.Lemma01PeriodicGraph
open DropFormation.Manuscript.AppA.Lemma01PeriodicH1Graph
open DropFormation.Manuscript.AppA.Lemma01PeriodicInverse
open DropFormation.Manuscript.AppA.Lemma01PeriodicMeanField
open DropFormation.Manuscript.AppA.Lemma01Periodization
open DropFormation.Manuscript.AppA.Lemma01ZeroTraceGraph
open DropFormation.Manuscript.AppA.Lemma03LocalMollify
open DropFormation.Manuscript.AppA.Lemma03PhysicalGradient
open DropFormation.Manuscript.AppA.Lemma03PhysicalH1
open DropFormation.Manuscript.AppA.Lemma05Statement
open DropFormation.Manuscript.AppB.Lemma01OrthogonalAction
open DropFormation.Manuscript.AppC.Lemma02Stress
open DropFormation.Manuscript.AppC.Prop01GraphBoundary
open DropFormation.Manuscript.AppC.Prop01GraphChange
open DropFormation.Manuscript.AppC.Prop01GraphStress
open DropFormation.Manuscript.AppC.Prop01GraphSurfaceMeasure
open DropFormation.Manuscript.AppF.Lemma04TensionTime
open DropFormation.Manuscript.S02.Prop01
open DropFormation.Manuscript.S02.Prop01Balance
open DropFormation.Manuscript.S07.Lemma02ClassicalWeak
open DropFormation.Manuscript.S07.Lemma02HolderBridge
open DropFormation.Manuscript.S07.Lemma02PeriodicAveraging
open DropFormation.Manuscript.S07.Lemma02PeriodicEquivariantKorn
open DropFormation.Manuscript.S07.Lemma02PeriodicOrthogonalAveraging
open DropFormation.Manuscript.S07.Lemma02PeriodicOrthogonalFields
open DropFormation.Manuscript.S07.Lemma02PeriodicOrthogonalWeakTraction
open DropFormation.Manuscript.S07.Lemma02PeriodicPhysicalWeakTraction
open DropFormation.Manuscript.S07.Lemma02PeriodicStrain
open DropFormation.Manuscript.S07.Lemma02PeriodicTractionLoad
open DropFormation.Manuscript.S07.Lemma02PeriodicWallRadialTrace
open DropFormation.Manuscript.S07.Lemma02PeriodicWeakTraction
open DropFormation.Manuscript.S07.Lemma02Statement

noncomputable section

section O2PressureInvariance

private theorem bilinear_sum_rotation (θ : Real.Angle)
    (B : Cartesian →L[ℝ] Cartesian →L[ℝ] Cartesian) :
    (∑ i : Fin 3,
      B (rotation θ (EuclideanSpace.single i 1)) (rotation θ (EuclideanSpace.single i 1))) =
      ∑ i : Fin 3, B (EuclideanSpace.single i 1) (EuclideanSpace.single i 1) := by
  let e (i : Fin 3) : Cartesian := EuclideanSpace.single i (1 : ℝ)
  have he0 : rotation θ (e 0) = θ.cos • e 0 + θ.sin • e 1 := by
    ext j; fin_cases j <;> simp [rotation_apply, e]
  have he1 : rotation θ (e 1) = (-θ.sin) • e 0 + θ.cos • e 1 := by
    ext j; fin_cases j <;> simp [rotation_apply, e]
  have he2 : rotation θ (e 2) = e 2 := by
    ext j; fin_cases j <;> simp [rotation_apply, e]
  simp only [Fin.sum_univ_three]
  change B (rotation θ (e 0)) (rotation θ (e 0)) +
      B (rotation θ (e 1)) (rotation θ (e 1)) +
      B (rotation θ (e 2)) (rotation θ (e 2)) =
    B (e 0) (e 0) + B (e 1) (e 1) + B (e 2) (e 2)
  rw [he0, he1, he2]
  have hCS := Real.Angle.cos_sq_add_sin_sq θ
  ext k
  simp only [PiLp.add_apply, map_add, map_smul, add_apply, smul_apply, PiLp.smul_apply,
    smul_eq_mul]
  ring_nf
  rw [show θ.cos ^ 2 = 1 - θ.sin ^ 2 by linarith]
  ring

private theorem bilinear_sum_reflection
    (B : Cartesian →L[ℝ] Cartesian →L[ℝ] Cartesian) :
    (∑ i : Fin 3,
      B (reflection (EuclideanSpace.single i 1)) (reflection (EuclideanSpace.single i 1))) =
      ∑ i : Fin 3, B (EuclideanSpace.single i 1) (EuclideanSpace.single i 1) := by
  let e (i : Fin 3) : Cartesian := EuclideanSpace.single i (1 : ℝ)
  have he0 : reflection (e 0) = e 0 := by ext j; fin_cases j <;> simp [reflection_apply, e]
  have he1 : reflection (e 1) = -e 1 := by ext j; fin_cases j <;> simp [reflection_apply, e]
  have he2 : reflection (e 2) = e 2 := by ext j; fin_cases j <;> simp [reflection_apply, e]
  simp only [Fin.sum_univ_three]
  change B (reflection (e 0)) (reflection (e 0)) +
      B (reflection (e 1)) (reflection (e 1)) +
      B (reflection (e 2)) (reflection (e 2)) =
    B (e 0) (e 0) + B (e 1) (e 1) + B (e 2) (e 2)
  simp only [he0, he1, he2, map_neg, neg_apply, neg_neg]

private theorem orthogonal_mem_liftedTube_iff {L : ℝ} {h : AddCircle L → ℝ}
    (g : PeriodicSpace L → PeriodicSpace L)
    (hgNorm : ∀ q : PeriodicSpace L, ‖(g q).1‖ = ‖q.1‖)
    (hgAx : ∀ q : PeriodicSpace L, (g q).2 = q.2)
    (A : Cartesian ≃ₗᵢ[ℝ] Cartesian)
    (hProj : ∀ x, g (periodicProjection L x) = periodicProjection L (A x))
    (x : Cartesian) : A x ∈ liftedTube h ↔ x ∈ liftedTube h := by
  have h1 : ‖(periodicProjection L (A x)).1‖ = ‖(periodicProjection L x).1‖ := by
    rw [← hProj x]; exact hgNorm _
  have h2 : (periodicProjection L (A x)).2 = (periodicProjection L x).2 := by
    rw [← hProj x]; exact hgAx _
  change ‖(periodicProjection L (A x)).1‖ < h (periodicProjection L (A x)).2 ↔
    ‖(periodicProjection L x).1‖ < h (periodicProjection L x).2
  rw [h1, h2]

private theorem orthogonal_mem_liftedClosedTube_iff {L : ℝ} {h : AddCircle L → ℝ}
    (hc : Continuous h) (hp : ∀ z, 0 < h z)
    (g : PeriodicSpace L → PeriodicSpace L)
    (hgNorm : ∀ q : PeriodicSpace L, ‖(g q).1‖ = ‖q.1‖)
    (A : Cartesian ≃ₗᵢ[ℝ] Cartesian) (hAx : ∀ x, A x 2 = x 2)
    (hProj : ∀ x, g (periodicProjection L x) = periodicProjection L (A x))
    (x : Cartesian) : A x ∈ liftedClosedTube h ↔ x ∈ liftedClosedTube h := by
  rw [mem_liftedClosedTube_iff_definingFunction_le hc hp,
    mem_liftedClosedTube_iff_definingFunction_le hc hp]
  have hNorm : ‖(periodicProjection L (A x)).1‖ ^ 2 = ‖(periodicProjection L x).1‖ ^ 2 := by
    rw [← hProj x, hgNorm]
  have hLhs : ‖(periodicProjection L (A x)).1‖ ^ 2 = (A x 0) ^ 2 + (A x 1) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; rfl
  have hRhs : ‖(periodicProjection L x).1‖ ^ 2 = (x 0) ^ 2 + (x 1) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; rfl
  have h01 : (A x 0) ^ 2 + (A x 1) ^ 2 = (x 0) ^ 2 + (x 1) ^ 2 := by
    rw [← hLhs, ← hRhs, hNorm]
  change A x 0 ^ 2 + A x 1 ^ 2 - liftCircle L h (A x 2) ^ 2 ≤ 0 ↔
    x 0 ^ 2 + x 1 ^ 2 - liftCircle L h (x 2) ^ 2 ≤ 0
  rw [h01, hAx x]

private theorem orthogonal_mem_liftedSurface_iff {L : ℝ} {h : AddCircle L → ℝ}
    (hc : Continuous h) (hp : ∀ z, 0 < h z)
    (g : PeriodicSpace L → PeriodicSpace L)
    (hgNorm : ∀ q : PeriodicSpace L, ‖(g q).1‖ = ‖q.1‖)
    (hgAx : ∀ q : PeriodicSpace L, (g q).2 = q.2)
    (A : Cartesian ≃ₗᵢ[ℝ] Cartesian)
    (hProj : ∀ x, g (periodicProjection L x) = periodicProjection L (A x))
    (x : Cartesian) : A x ∈ liftedSurface h ↔ x ∈ liftedSurface h := by
  change periodicProjection L (A x) ∈ surface h ↔ periodicProjection L x ∈ surface h
  rw [surface_eq_radiusGraph hc hp]
  have h1 : ‖(periodicProjection L (A x)).1‖ = ‖(periodicProjection L x).1‖ := by
    rw [← hProj x]; exact hgNorm _
  have h2 : (periodicProjection L (A x)).2 = (periodicProjection L x).2 := by
    rw [← hProj x]; exact hgAx _
  change ‖(periodicProjection L (A x)).1‖ = h (periodicProjection L (A x)).2 ↔
    ‖(periodicProjection L x).1‖ = h (periodicProjection L x).2
  rw [h1, h2]

private theorem outwardNormal_orthogonal {L : ℝ} (h : AddCircle L → ℝ)
    (A : Cartesian ≃ₗᵢ[ℝ] Cartesian) (hAx : ∀ x, A x 2 = x 2)
    (hA01 : ∀ x : Cartesian, A (WithLp.toLp 2 ![x 0, x 1, 0]) =
      WithLp.toLp 2 ![(A x) 0, (A x) 1, 0])
    (x : Cartesian) :
    outwardNormal h (periodicProjection L (A x)).1 (A x 2) =
      A (outwardNormal h (periodicProjection L x).1 (x 2)) := by
  let s := deriv (liftCircle L h) (x 2)
  let nf := Real.sqrt (1 + s ^ 2)
  let r := liftCircle L h (x 2)
  have hP0 : (periodicProjection L (A x)).1 0 = (A x) 0 := rfl
  have hP1 : (periodicProjection L (A x)).1 1 = (A x) 1 := rfl
  have hLhs : outwardNormal h (periodicProjection L (A x)).1 (A x 2) =
      WithLp.toLp 2 ![((A x) 0 / r) / nf, ((A x) 1 / r) / nf, -s / nf] := by
    simp [outwardNormal, hAx x, r, s, nf, hP0, hP1]
  have hSplit : outwardNormal h (periodicProjection L x).1 (x 2) =
      (1 / (r * nf)) • WithLp.toLp 2 ![x 0, x 1, 0] + (-s / nf) • EuclideanSpace.single 2 (1 : ℝ) := by
    ext i; fin_cases i
    · simp [outwardNormal, r, s, nf, periodicProjection]; ring
    · simp [outwardNormal, r, s, nf, periodicProjection]; ring
    · simp [outwardNormal, s, nf]
  have hAe2 : A (EuclideanSpace.single 2 (1 : ℝ)) = EuclideanSpace.single 2 (1 : ℝ) := by
    have hAx0 : A (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) 0 = 0 := by
      have hN := A.norm_map (EuclideanSpace.single (2 : Fin 3) (1 : ℝ))
      rw [PiLp.norm_single, norm_one] at hN
      have hSq := congrArg (· ^ 2) hN
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three,
        hAx (EuclideanSpace.single 2 1)] at hSq
      simp only [PiLp.single_apply, Fin.isValue, ↓reduceIte, one_pow] at hSq
      nlinarith [sq_nonneg (A (EuclideanSpace.single 2 (1 : ℝ)) 0),
        sq_nonneg (A (EuclideanSpace.single 2 (1 : ℝ)) 1)]
    have hAx1 : A (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) 1 = 0 := by
      have hN := A.norm_map (EuclideanSpace.single (2 : Fin 3) (1 : ℝ))
      rw [PiLp.norm_single, norm_one] at hN
      have hSq := congrArg (· ^ 2) hN
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three,
        hAx (EuclideanSpace.single 2 1)] at hSq
      simp only [PiLp.single_apply, Fin.isValue, ↓reduceIte, one_pow] at hSq
      nlinarith [sq_nonneg (A (EuclideanSpace.single 2 (1 : ℝ)) 0),
        sq_nonneg (A (EuclideanSpace.single 2 (1 : ℝ)) 1)]
    ext i; fin_cases i
    · exact hAx0
    · exact hAx1
    · simpa using hAx (EuclideanSpace.single 2 (1 : ℝ))
  rw [hLhs, hSplit, map_add, map_smul, map_smul, hA01 x, hAe2]
  ext i; fin_cases i
  · simp; ring
  · simp; ring
  · simp

private theorem linearIsometry_laplacianWithin_conj {L : ℝ} {h : AddCircle L → ℝ}
    (hc : Continuous h) (A : Cartesian ≃ₗᵢ[ℝ] Cartesian)
    (hInv : ∀ x, A x ∈ liftedTube h ↔ x ∈ liftedTube h)
    (hSum : ∀ B : Cartesian →L[ℝ] Cartesian →L[ℝ] Cartesian,
      (∑ i : Fin 3, B (A (EuclideanSpace.single i 1)) (A (EuclideanSpace.single i 1))) =
        ∑ i : Fin 3, B (EuclideanSpace.single i 1) (EuclideanSpace.single i 1))
    {v : Cartesian → Cartesian} (hv : ContDiffOn ℝ 2 v (liftedTube h))
    (hvConj : ∀ y ∈ liftedTube h, v (A y) = A (v y))
    {x : Cartesian} (hx : x ∈ liftedTube h) :
    InnerProductSpace.laplacianWithin v (liftedTube h) (A x) =
      A (InnerProductSpace.laplacianWithin v (liftedTube h) x) := by
  have hOpen := isOpen_liftedTube hc
  have hAx : A x ∈ liftedTube h := (hInv x).2 hx
  have hvAxAt : ContDiffAt ℝ 2 v (A x) := hv.contDiffAt (hOpen.mem_nhds hAx)
  have hLapFormula (y : Cartesian) (hy : y ∈ liftedTube h) :
      InnerProductSpace.laplacianWithin v (liftedTube h) y =
        ∑ i : Fin 3, fderiv ℝ (fderiv ℝ v) y (EuclideanSpace.single i 1)
          (EuclideanSpace.single i 1) := by
    rw [InnerProductSpace.laplacianWithin_eq_iteratedFDerivWithin_orthonormalBasis v
      hOpen.uniqueDiffOn hy (EuclideanSpace.basisFun (Fin 3) ℝ)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [iteratedFDerivWithin_of_isOpen 2 hOpen hy, EuclideanSpace.basisFun_apply]
    simp [iteratedFDeriv_two_apply]
  have hFD1 : fderiv ℝ v =ᶠ[𝓝 x]
      fun y ↦ (A.symm.toContinuousLinearMap).comp ((fderiv ℝ v (A y)).comp A.toContinuousLinearMap) := by
    have hVev : v =ᶠ[𝓝 x] fun y ↦ A.symm (v (A y)) := by
      filter_upwards [hOpen.mem_nhds hx] with y hy
      rw [hvConj y hy, A.symm_apply_apply]
    filter_upwards [hOpen.mem_nhds hx, hVev.eventually_nhds] with y hy hEqY
    have hyA : A y ∈ liftedTube h := (hInv y).2 hy
    have hDiffV : DifferentiableAt ℝ v (A y) :=
      (hv.contDiffAt (hOpen.mem_nhds hyA)).differentiableAt (by simp)
    have hComp : HasFDerivAt (fun z ↦ A.symm (v (A z)))
        ((A.symm.toContinuousLinearMap).comp ((fderiv ℝ v (A y)).comp A.toContinuousLinearMap)) y :=
      A.symm.hasFDerivAt.comp y (hDiffV.hasFDerivAt.comp y A.hasFDerivAt)
    rw [Filter.EventuallyEq.fderiv_eq hEqY, hComp.fderiv]
  have hDiffFD : DifferentiableAt ℝ (fderiv ℝ v) (A x) :=
    (hvAxAt.fderiv_right (m := 1) (by decide)).differentiableAt one_ne_zero
  let prePost : (Cartesian →L[ℝ] Cartesian) →L[ℝ] (Cartesian →L[ℝ] Cartesian) :=
    (ContinuousLinearMap.compL ℝ Cartesian Cartesian Cartesian A.symm.toContinuousLinearMap).comp
      ((ContinuousLinearMap.compL ℝ Cartesian Cartesian Cartesian).flip A.toContinuousLinearMap)
  have hFD2 : fderiv ℝ (fderiv ℝ v) x =
      prePost.comp ((fderiv ℝ (fderiv ℝ v) (A x)).comp A.toContinuousLinearMap) := by
    have hEq' : fderiv ℝ v =ᶠ[𝓝 x] fun y ↦ prePost (fderiv ℝ v (A y)) := hFD1
    rw [hEq'.fderiv_eq]
    exact (prePost.hasFDerivAt.comp x (hDiffFD.hasFDerivAt.comp x A.hasFDerivAt)).fderiv
  rw [hLapFormula x hx, hLapFormula (A x) hAx, hFD2]
  have hTerm (w z : Cartesian) :
      (prePost.comp ((fderiv ℝ (fderiv ℝ v) (A x)).comp A.toContinuousLinearMap)) w z =
        A.symm (fderiv ℝ (fderiv ℝ v) (A x) (A w) (A z)) := rfl
  simp_rw [hTerm, ← map_sum]
  rw [hSum (fderiv ℝ (fderiv ℝ v) (A x)), A.apply_symm_apply]

private theorem linearIsometry_gradientWithin_comp {L : ℝ} {h : AddCircle L → ℝ}
    (hc : Continuous h) (A : Cartesian ≃ₗᵢ[ℝ] Cartesian)
    (hInv : ∀ x, A x ∈ liftedTube h ↔ x ∈ liftedTube h)
    {p : Cartesian → ℝ} {x : Cartesian} (hp : DifferentiableAt ℝ p (A x))
    (hx : x ∈ liftedTube h) :
    gradientWithin (p ∘ A) (liftedTube h) x = A.symm (gradientWithin p (liftedTube h) (A x)) := by
  have hOpen := isOpen_liftedTube hc
  have hAx : A x ∈ liftedTube h := (hInv x).2 hx
  unfold gradientWithin
  rw [fderivWithin_of_isOpen hOpen hx, fderivWithin_of_isOpen hOpen hAx,
    (hp.hasFDerivAt.comp x A.hasFDerivAt).fderiv]
  apply ext_inner_right ℝ
  intro v
  rw [InnerProductSpace.toDual_symm_apply, ContinuousLinearMap.comp_apply]
  change (fderiv ℝ p (A x)) (A v) =
    ⟪A.symm ((InnerProductSpace.toDual ℝ Cartesian).symm (fderiv ℝ p (A x))), v⟫_ℝ
  rw [← A.inner_map_map (A.symm ((InnerProductSpace.toDual ℝ Cartesian).symm (fderiv ℝ p (A x)))) v,
    A.apply_symm_apply, InnerProductSpace.toDual_symm_apply]

private theorem strain_conj (A : Cartesian ≃ₗᵢ[ℝ] Cartesian) (M : Cartesian →L[ℝ] Cartesian) :
    strain (A.symm.toContinuousLinearMap.comp (M.comp A.toContinuousLinearMap)) =
      A.symm.toContinuousLinearMap.comp ((strain M).comp A.toContinuousLinearMap) := by
  have hAdj : (A.symm.toContinuousLinearMap.comp (M.comp A.toContinuousLinearMap)).adjoint =
      A.symm.toContinuousLinearMap.comp (M.adjoint.comp A.toContinuousLinearMap) := by
    apply ContinuousLinearMap.ext
    intro v
    apply ext_inner_left ℝ
    intro u
    rw [ContinuousLinearMap.adjoint_inner_right, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.comp_apply]
    change ⟪A.symm (M (A u)), v⟫_ℝ = ⟪u, A.symm (M.adjoint (A v))⟫_ℝ
    rw [← A.inner_map_map (A.symm (M (A u))) v, A.apply_symm_apply,
      ← A.inner_map_map u (A.symm (M.adjoint (A v))), A.apply_symm_apply,
      ContinuousLinearMap.adjoint_inner_right]
  apply ContinuousLinearMap.ext
  intro v
  simp only [strain, smul_apply, add_apply, ContinuousLinearMap.comp_apply, hAdj, map_add, map_smul]

private theorem classicalStokes_compose_orthogonal {L η γ : ℝ} [Fact (0 < L)]
    {h : AddCircle L → ℝ} (hh : ContDiff ℝ 2 (liftCircle L h)) (hp : ∀ z, 0 < h z)
    {u : Velocity L} {p : Pressure L} (hs : ClassicalStokes η γ h u p)
    (g : PeriodicSpace L → PeriodicSpace L)
    (hgNorm : ∀ q : PeriodicSpace L, ‖(g q).1‖ = ‖q.1‖)
    (hgAx : ∀ q : PeriodicSpace L, (g q).2 = q.2)
    (A : Cartesian ≃ₗᵢ[ℝ] Cartesian) (hAx : ∀ x, A x 2 = x 2)
    (hA01 : ∀ x : Cartesian, A (WithLp.toLp 2 ![x 0, x 1, 0]) =
      WithLp.toLp 2 ![(A x) 0, (A x) 1, 0])
    (hProj : ∀ x, g (periodicProjection L x) = periodicProjection L (A x))
    (hSum : ∀ B : Cartesian →L[ℝ] Cartesian →L[ℝ] Cartesian,
      (∑ i : Fin 3, B (A (EuclideanSpace.single i 1)) (A (EuclideanSpace.single i 1))) =
        ∑ i : Fin 3, B (EuclideanSpace.single i 1) (EuclideanSpace.single i 1))
    (huEq : ∀ x ∈ liftedClosedTube h, liftField L u (A x) = A (liftField L u x)) :
    ClassicalStokes η γ h u (fun q ↦ p (g q)) := by
  have hcL : Continuous (liftCircle L h) := hh.continuous
  have hc : Continuous h := continuous_coinduced_dom.mpr hcL
  have hOpen := isOpen_liftedTube hc
  have hUniqueCl := uniqueDiffOn_liftedClosedTube hc hp (hh.of_le (by norm_num)).differentiable_one
  have hInvTube : ∀ x, A x ∈ liftedTube h ↔ x ∈ liftedTube h :=
    orthogonal_mem_liftedTube_iff g hgNorm hgAx A hProj
  have hInvCl : ∀ x, A x ∈ liftedClosedTube h ↔ x ∈ liftedClosedTube h :=
    orthogonal_mem_liftedClosedTube_iff hc hp g hgNorm A hAx hProj
  have hInvSurf : ∀ x, A x ∈ liftedSurface h ↔ x ∈ liftedSurface h :=
    orthogonal_mem_liftedSurface_iff hc hp g hgNorm hgAx A hProj
  let p' : Pressure L := fun q ↦ p (g q)
  have hpLift : liftField L p' = liftField L p ∘ A := by
    funext x
    change p (g (periodicProjection L x)) = p (periodicProjection L (A x))
    rw [hProj x]
  have hp1 : ContDiffOn ℝ 1 (liftField L p') (liftedTube h) := by
    rw [hpLift]
    exact hs.pressureInterior.comp A.toContinuousLinearMap.contDiff.contDiffOn
      fun x hx ↦ (hInvTube x).2 hx
  have hp0 : ContinuousOn (liftField L p') (liftedClosedTube h) := by
    rw [hpLift]
    exact hs.pressureClosure.comp A.continuous.continuousOn fun x hx ↦ (hInvCl x).2 hx
  have hMom : ∀ x ∈ liftedTube h,
      (-η) • InnerProductSpace.laplacianWithin (liftField L u) (liftedTube h) x +
        gradientWithin (liftField L p') (liftedTube h) x = 0 := by
    intro x hx
    have hAxMem : A x ∈ liftedTube h := (hInvTube x).2 hx
    have hDiffP : DifferentiableAt ℝ (liftField L p) (A x) :=
      (hs.pressureInterior.contDiffAt (hOpen.mem_nhds hAxMem)).differentiableAt one_ne_zero
    have hLap := linearIsometry_laplacianWithin_conj hc A hInvTube hSum hs.velocityInterior
      (fun y hy ↦ huEq y (subset_closure hy)) hx
    have hGrad : gradientWithin (liftField L p') (liftedTube h) x =
        A.symm (gradientWithin (liftField L p) (liftedTube h) (A x)) := by
      rw [hpLift]
      exact linearIsometry_gradientWithin_comp hc A hInvTube hDiffP hx
    have hMomAx := hs.momentum (A x) hAxMem
    have hApplied := congrArg A.symm hMomAx
    rw [map_add, map_smul, map_zero] at hApplied
    rw [hLap, A.symm_apply_apply] at hApplied
    rw [hGrad, hApplied]
  have hTraction : ∀ x ∈ liftedSurface h,
      let n := outwardNormal h (periodicProjection L x).1 (x 2)
      stress η (liftField L p' x) (fderivWithin ℝ (liftField L u) (liftedClosedTube h) x) n =
        (-γ * curvature h (x 2)) • n := by
    intro x hx n
    have hxCl : x ∈ liftedClosedTube h := by
      rw [mem_liftedClosedTube_iff_definingFunction_le hc hp]
      have hxS := hx
      change periodicProjection L x ∈ surface h at hxS
      rw [surface_eq_radiusGraph hc hp] at hxS
      change ‖(periodicProjection L x).1‖ = liftCircle L h (x 2) at hxS
      have hSq : x 0 ^ 2 + x 1 ^ 2 = liftCircle L h (x 2) ^ 2 := by
        have hS2 := congrArg (· ^ 2) hxS
        rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two] at hS2
        exact hS2
      change x 0 ^ 2 + x 1 ^ 2 - liftCircle L h (x 2) ^ 2 ≤ 0
      linarith
    have hAxSurf : A x ∈ liftedSurface h := (hInvSurf x).2 hx
    have hDuConj : fderivWithin ℝ (liftField L u) (liftedClosedTube h) x =
        A.symm.toContinuousLinearMap.comp
          ((fderivWithin ℝ (liftField L u) (liftedClosedTube h) (A x)).comp
            A.toContinuousLinearMap) := by
      have hUAx : HasFDerivWithinAt (liftField L u)
          (fderivWithin ℝ (liftField L u) (liftedClosedTube h) (A x)) (liftedClosedTube h) (A x) :=
        ((hs.velocityClosure.differentiableOn one_ne_zero) (A x)
          ((hInvCl x).2 hxCl)).hasFDerivWithinAt
      have hUx : HasFDerivWithinAt (liftField L u)
          (fderivWithin ℝ (liftField L u) (liftedClosedTube h) x) (liftedClosedTube h) x :=
        ((hs.velocityClosure.differentiableOn one_ne_zero) x hxCl).hasFDerivWithinAt
      have hLHS : HasFDerivWithinAt (fun y ↦ liftField L u (A y))
          ((fderivWithin ℝ (liftField L u) (liftedClosedTube h) (A x)).comp
            A.toContinuousLinearMap) (liftedClosedTube h) x :=
        hUAx.comp x A.hasFDerivWithinAt (fun y hy ↦ (hInvCl y).2 hy)
      have hRHS : HasFDerivWithinAt (fun y ↦ A (liftField L u y))
          (A.toContinuousLinearMap.comp (fderivWithin ℝ (liftField L u) (liftedClosedTube h) x))
          (liftedClosedTube h) x :=
        A.hasFDerivAt.comp_hasFDerivWithinAt x hUx
      have hSame := hLHS.congr (fun y hy ↦ (huEq y hy).symm) (huEq x hxCl).symm
      have hEqFD := (hSame.fderivWithin (hUniqueCl x hxCl)).symm.trans
        (hRHS.fderivWithin (hUniqueCl x hxCl))
      ext w : 1
      have hW := congrArg (fun M : Cartesian →L[ℝ] Cartesian ↦ A.symm (M w)) hEqFD
      change A.symm (fderivWithin ℝ (liftField L u) (liftedClosedTube h) (A x) (A w)) =
          A.symm (A (fderivWithin ℝ (liftField L u) (liftedClosedTube h) x w)) at hW
      rw [A.symm_apply_apply] at hW
      change fderivWithin ℝ (liftField L u) (liftedClosedTube h) x w =
          A.symm (fderivWithin ℝ (liftField L u) (liftedClosedTube h) (A x) (A w))
      exact hW.symm
    have hStressConj :
        stress η (liftField L p' x) (fderivWithin ℝ (liftField L u) (liftedClosedTube h) x) n =
          A.symm (stress η (liftField L p (A x))
            (fderivWithin ℝ (liftField L u) (liftedClosedTube h) (A x)) (A n)) := by
      rw [hpLift, Function.comp_apply, hDuConj, stress, stress]
      have hStr := strain_conj A (fderivWithin ℝ (liftField L u) (liftedClosedTube h) (A x))
      rw [hStr, add_apply, add_apply, smul_apply, smul_apply, smul_apply, smul_apply,
        ContinuousLinearMap.id_apply, ContinuousLinearMap.id_apply]
      change (-liftField L p (A x)) • n +
          (2 * η) • A.symm (strain (fderivWithin ℝ (liftField L u) (liftedClosedTube h) (A x)) (A n)) =
        A.symm ((-liftField L p (A x)) • A n +
          (2 * η) • strain (fderivWithin ℝ (liftField L u) (liftedClosedTube h) (A x)) (A n))
      rw [map_add, map_smul, map_smul, A.symm_apply_apply]
    have hnA : outwardNormal h (periodicProjection L (A x)).1 (A x 2) = A n :=
      outwardNormal_orthogonal h A hAx hA01 x
    have hTrAx := hs.traction (A x) hAxSurf
    dsimp only at hTrAx
    rw [hnA, hAx x] at hTrAx
    rw [hStressConj, hTrAx, map_smul, A.symm_apply_apply]
  exact ⟨hs.velocityInterior, hs.velocityClosure, hp1, hp0, hs.axisymmetric, hs.swirlFree,
    hMom, hs.incompressible, hTraction, hs.axialNormalization⟩

/-- Every classical Stokes pressure field is automatically `O(2)`-invariant on the
closed tube by uniqueness of `ClassicalStokes`. -/
theorem scalarO2InvariantOn_of_classicalStokes {L η γ : ℝ} [Fact (0 < L)]
    (hη : 0 < η) {h : AddCircle L → ℝ} (hh : ContDiff ℝ 2 (liftCircle L h))
    (hp : ∀ z, 0 < h z) {u : Velocity L} {p : Pressure L} (hs : ClassicalStokes η γ h u p) :
    ScalarO2InvariantOn (closure (tube h)) p := by
  have huEq := velocityO2EquivariantOn_of_axisymmetric_swirlFree_closure_tube
    hs.axisymmetric hs.swirlFree
  intro q hq
  constructor
  · intro θ
    let A := rotation (θ : Real.Angle)
    let g : PeriodicSpace L → PeriodicSpace L := fun z ↦ (rotateTransverse θ z.1, z.2)
    have hgNorm (z : PeriodicSpace L) : ‖(g z).1‖ = ‖z.1‖ := by
      change ‖rotateTransverse θ z.1‖ = ‖z.1‖
      apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
        Fin.sum_univ_two, Fin.sum_univ_two]
      change (Real.cos θ * z.1 0 - Real.sin θ * z.1 1) ^ 2 +
          (Real.sin θ * z.1 0 + Real.cos θ * z.1 1) ^ 2 = z.1 0 ^ 2 + z.1 1 ^ 2
      have hCS := Real.cos_sq_add_sin_sq θ
      calc _ = (Real.cos θ ^ 2 + Real.sin θ ^ 2) * (z.1 0 ^ 2 + z.1 1 ^ 2) := by ring
        _ = _ := by rw [hCS, one_mul]
    have hProj (x : Cartesian) : g (periodicProjection L x) = periodicProjection L (A x) := by
      rw [← periodicRotation_projection, periodicRotation_real]
    have huA : ∀ x ∈ liftedClosedTube h, liftField L u (A x) = A (liftField L u x) := by
      intro x hx
      have hEquiv := (huEq (periodicProjection L x) hx).1 θ
      change u (g (periodicProjection L x)) = A (u (periodicProjection L x)) at hEquiv
      change u (periodicProjection L (A x)) = A (u (periodicProjection L x))
      rwa [← hProj x]
    have hs' := classicalStokes_compose_orthogonal hh hp hs g hgNorm (fun _ ↦ rfl)
      A (rotation_axial _) (fun x ↦ by ext i; fin_cases i <;> simp [A, rotation_apply])
      hProj (bilinear_sum_rotation _) huA
    exact (sameStokesFields_of_classicalStokes_eq hh hp hη hs' hs).2 hq
  · let A := reflection
    let g : PeriodicSpace L → PeriodicSpace L :=
      fun z ↦ (WithLp.toLp 2 ![z.1 0, -z.1 1], z.2)
    have hgNorm (z : PeriodicSpace L) : ‖(g z).1‖ = ‖z.1‖ := by
      apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      simp [g, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    have hProj (x : Cartesian) : g (periodicProjection L x) = periodicProjection L (A x) := by
      rw [← periodicReflection_projection]
      apply Prod.ext
      · ext i; fin_cases i <;> rfl
      · rfl
    have huA : ∀ x ∈ liftedClosedTube h, liftField L u (A x) = A (liftField L u x) := by
      intro x hx
      have hEquiv := (huEq (periodicProjection L x) hx).2
      change u (g (periodicProjection L x)) = A (u (periodicProjection L x)) at hEquiv
      change u (periodicProjection L (A x)) = A (u (periodicProjection L x))
      rwa [← hProj x]
    have hs' := classicalStokes_compose_orthogonal hh hp hs g hgNorm (fun _ ↦ rfl)
      A reflection_axial (fun x ↦ by ext i; fin_cases i <;> simp [A, reflection_apply])
      hProj bilinear_sum_reflection huA
    exact (sameStokesFields_of_classicalStokes_eq hh hp hη hs' hs).2 hq

end O2PressureInvariance

section WeakEmbedding

private def cellRep (L : ℝ) [Fact (0 < L)] (q : PeriodicSpace L) : Cartesian :=
  WithLp.toLp 2 ![q.1 0, q.1 1, (AddCircle.equivIco L 0 q.2 : ℝ)]

private theorem periodicProjection_cellRep {L : ℝ} [Fact (0 < L)] (q : PeriodicSpace L) :
    periodicProjection L (cellRep L q) = q := by
  apply Prod.ext
  · ext i; fin_cases i <;> simp [cellRep, periodicProjection]
  · exact AddCircle.coe_equivIco

private theorem cellRep_two_mem {L : ℝ} [Fact (0 < L)] (q : PeriodicSpace L) :
    cellRep L q 2 ∈ Ico 0 L := by
  simpa [cellRep, zero_add] using (AddCircle.equivIco L 0 q.2).2

private theorem liftField_periodic_zsmul {α : Type*} {L : ℝ} (F : PeriodicSpace L → α)
    (n : ℤ) (x : Cartesian) :
    liftField L F (x + WithLp.toLp 2 ![0, 0, n • L]) = liftField L F x := by
  have hPrj : periodicProjection L (x + WithLp.toLp 2 ![0, 0, n • L]) =
      periodicProjection L x := by
    apply Prod.ext
    · ext i; fin_cases i <;> simp [periodicProjection]
    · exact QuotientAddGroup.eq.mpr
        (AddSubgroup.mem_zmultiples_iff.mpr ⟨-n, by simp [zsmul_eq_mul]⟩)
  change F (periodicProjection L _) = F (periodicProjection L x)
  rw [hPrj]

private theorem fundamentalTube_subset_closedBall {L : ℝ} [Fact (0 < L)]
    {h : AddCircle L → ℝ} (hc : Continuous h) :
    ∃ R : ℝ, 0 < R ∧ fundamentalTube h ⊆ Metric.closedBall (0 : Cartesian) R := by
  have hL : (0 : ℝ) < L := Fact.out
  obtain ⟨zmax, _, hzmax⟩ := isCompact_univ.exists_isMaxOn univ_nonempty hc.continuousOn
  let hmax : ℝ := max (h zmax) 0
  refine ⟨hmax + L + 1, by positivity, fun x hx ↦ ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  have hxRad : ‖WithLp.toLp 2 ![x 0, x 1]‖ < h (x 2 : AddCircle L) := hx.1
  have hSq : ‖x‖ ≤ ‖WithLp.toLp 2 ![x 0, x 1]‖ + |x 2| := by
    have hNormEq : ‖WithLp.toLp 2 ![x 0, x 1]‖ = Real.sqrt (x 0 ^ 2 + x 1 ^ 2) := by
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
    rw [EuclideanSpace.norm_eq, hNormEq]
    have hS0 : 0 ≤ Real.sqrt (x 0 ^ 2 + x 1 ^ 2) := Real.sqrt_nonneg _
    have hSsq : Real.sqrt (x 0 ^ 2 + x 1 ^ 2) ^ 2 = x 0 ^ 2 + x 1 ^ 2 :=
      Real.sq_sqrt (by positivity)
    have hLe : x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 ≤ (Real.sqrt (x 0 ^ 2 + x 1 ^ 2) + |x 2|) ^ 2 := by
      nlinarith [sq_abs (x 2), abs_nonneg (x 2)]
    calc Real.sqrt (∑ i : Fin 3, ‖x i‖ ^ 2)
        = Real.sqrt (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) := by
            simp [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs, add_assoc]
      _ ≤ Real.sqrt ((Real.sqrt (x 0 ^ 2 + x 1 ^ 2) + |x 2|) ^ 2) := Real.sqrt_le_sqrt hLe
      _ = Real.sqrt (x 0 ^ 2 + x 1 ^ 2) + |x 2| :=
            Real.sqrt_sq (add_nonneg hS0 (abs_nonneg _))
  have hxZ : |x 2| ≤ L := abs_le.mpr ⟨by linarith [hx.2.1], by linarith [hx.2.2]⟩
  have hxH : h (x 2 : AddCircle L) ≤ hmax := (hzmax (mem_univ _)).trans (le_max_left _ _)
  linarith [hxRad]

private theorem isCompact_liftedClosedTube_inter_closedBall {L : ℝ} [Fact (0 < L)]
    (h : AddCircle L → ℝ) (R : ℝ) :
    IsCompact (liftedClosedTube h ∩ Metric.closedBall (0 : Cartesian) R) :=
  (isCompact_closedBall (0 : Cartesian) R).of_isClosed_subset
    ((isClosed_closure.preimage (continuous_periodicProjection L)).inter Metric.isClosed_closedBall)
    inter_subset_right

private theorem periodicH1Graph_of_contDiffOn {L : ℝ} [Fact (0 < L)]
    {h : AddCircle L → ℝ} (hh1 : ContDiff ℝ 1 (liftCircle L h)) (hp : ∀ z, 0 < h z)
    {u : Velocity L} (hu1 : ContDiffOn ℝ 1 (liftField L u) (liftedClosedTube h)) :
    ∃ w : periodicH1Graph (continuous_coinduced_dom.mpr hh1.continuous),
      (⇑(w : PeriodicSobolevJet h).fst =ᵐ[volume.restrict (tube h)] u) ∧
      (∀ᵐ x ∂volume.restrict (fundamentalTube h),
        gradientOperator (liftField L (w : PeriodicSobolevJet h).snd x) =
          fderivWithin ℝ (liftField L u) (liftedClosedTube h) x) := by
  have hcL : Continuous (liftCircle L h) := hh1.continuous
  have hc : Continuous h := continuous_coinduced_dom.mpr hcL
  have hOpenU : IsOpen (liftedTube h) := isOpen_liftedTube hc
  have hUniqueCl := uniqueDiffOn_liftedClosedTube hc hp (hh1.differentiable one_ne_zero)
  let Du := fderivWithin ℝ (liftField L u) (liftedClosedTube h)
  have hDuCont : ContinuousOn Du (liftedClosedTube h) := hu1.continuousOn_fderivWithin hUniqueCl le_rfl
  have hDuPer (n : ℤ) {x : Cartesian} (hx : x ∈ liftedClosedTube h) :
      Du (x + WithLp.toLp 2 ![0, 0, n • L]) = Du x := by
    let T : Cartesian → Cartesian := fun y ↦ y + WithLp.toLp 2 ![0, 0, n • L]
    have hInv (y : Cartesian) : T y ∈ liftedClosedTube h ↔ y ∈ liftedClosedTube h := by
      change periodicProjection L (T y) ∈ closure (tube h) ↔
        periodicProjection L y ∈ closure (tube h)
      have hP : periodicProjection L (T y) = periodicProjection L y := by
        apply Prod.ext
        · ext i; fin_cases i <;> simp [T, periodicProjection]
        · exact QuotientAddGroup.eq.mpr
            (AddSubgroup.mem_zmultiples_iff.mpr ⟨-n, by simp [T, zsmul_eq_mul]⟩)
      rw [hP]
    have hUx : HasFDerivWithinAt (liftField L u) (Du x) (liftedClosedTube h) x :=
      (hu1.differentiableOn one_ne_zero x hx).hasFDerivWithinAt
    have hUT : HasFDerivWithinAt (liftField L u) (Du (T x)) (liftedClosedTube h) (T x) :=
      (hu1.differentiableOn one_ne_zero (T x) ((hInv x).2 hx)).hasFDerivWithinAt
    have hComp : HasFDerivWithinAt (liftField L u ∘ T) (Du (T x)) (liftedClosedTube h) x := by
      simpa only [ContinuousLinearMap.comp_id] using
        hUT.comp x ((hasFDerivAt_id x).add_const _).hasFDerivWithinAt
          (fun y hy ↦ (hInv y).2 hy)
    have hSame := hComp.congr (fun y _ ↦ (liftField_periodic_zsmul u n y).symm)
      (liftField_periodic_zsmul u n x).symm
    exact (hSame.fderivWithin (hUniqueCl x hx)).symm.trans
      (hUx.fderivWithin (hUniqueCl x hx))
  obtain ⟨R, _, hFTSub⟩ := fundamentalTube_subset_closedBall hc
  let K : Set Cartesian := liftedClosedTube h ∩ Metric.closedBall (0 : Cartesian) R
  have hK_cpt : IsCompact K := isCompact_liftedClosedTube_inter_closedBall h R
  have hFTSubK : fundamentalTube h ⊆ K := fun x hx ↦ ⟨subset_closure hx.1, hFTSub hx⟩
  obtain ⟨Mu, hMu⟩ := hK_cpt.exists_bound_of_continuousOn (hu1.continuousOn.mono inter_subset_left)
  have hDuGradCont : ContinuousOn (fun x ↦ cartesianFrobenius (Du x)) (liftedClosedTube h) :=
    cartesianFrobenius.continuous.comp_continuousOn hDuCont
  obtain ⟨MD, hMD⟩ := hK_cpt.exists_bound_of_continuousOn (hDuGradCont.mono inter_subset_left)
  let u_cut : Cartesian → Cartesian := fun x ↦ if x ∈ fundamentalTube h then liftField L u x else 0
  let D_cut : Cartesian → FrobeniusGradient :=
    fun x ↦ if x ∈ fundamentalTube h then cartesianFrobenius (Du x) else 0
  have hMeasFT := measurableSet_fundamentalTube hc
  have hClosedCl : IsClosed (liftedClosedTube h) :=
    isClosed_closure.preimage (continuous_periodicProjection L)
  have hMeasU : Measurable u_cut := by
    have hExt := ContinuousOn.measurable_piecewise hu1.continuousOn (continuousOn_const (c := (0 : Cartesian)))
      hClosedCl.measurableSet
    have hEqCut : u_cut = fun x ↦ if x ∈ fundamentalTube h then
        (liftedClosedTube h).piecewise (liftField L u) (fun _ ↦ 0) x else 0 := by
      funext x
      dsimp only [u_cut, Set.piecewise]
      split_ifs with h1 h2
      · rfl
      · exact absurd (show x ∈ liftedClosedTube h from subset_closure h1.1) h2
      · rfl
    rw [hEqCut]
    exact hExt.ite hMeasFT measurable_const
  have hMeasD : Measurable D_cut := by
    have hExt := ContinuousOn.measurable_piecewise hDuGradCont
      (continuousOn_const (c := (0 : FrobeniusGradient))) hClosedCl.measurableSet
    have hEqCut : D_cut = fun x ↦ if x ∈ fundamentalTube h then
        (liftedClosedTube h).piecewise (fun y ↦ cartesianFrobenius (Du y)) (fun _ ↦ 0) x else 0 := by
      funext x
      dsimp only [D_cut, Set.piecewise]
      split_ifs with h1 h2
      · rfl
      · exact absurd (show x ∈ liftedClosedTube h from subset_closure h1.1) h2
      · rfl
    rw [hEqCut]
    exact hExt.ite hMeasFT measurable_const
  have hPres := measurePreserving_periodicProjection_tube hc
  have : IsFiniteMeasure (volume.restrict (fundamentalTube h)) := ⟨by
    have hFin := (isFiniteMeasure_restrict_periodicTube hc).measure_univ_lt_top
    rwa [← hPres.map_eq, Measure.map_apply hPres.measurable MeasurableSet.univ,
      Set.preimage_univ] at hFin⟩
  have hMemU : MemLp u_cut 2 (volume.restrict (fundamentalTube h)) :=
    MemLp.of_bound hMeasU.aestronglyMeasurable Mu
      (ae_restrict_of_forall_mem hMeasFT fun x hx ↦ by
        change ‖if x ∈ fundamentalTube h then liftField L u x else 0‖ ≤ Mu
        split_ifs; exact hMu x (hFTSubK hx))
  have hMemD : MemLp D_cut 2 (volume.restrict (fundamentalTube h)) :=
    MemLp.of_bound hMeasD.aestronglyMeasurable MD
      (ae_restrict_of_forall_mem hMeasFT fun x hx ↦ by
        change ‖if x ∈ fundamentalTube h then cartesianFrobenius (Du x) else 0‖ ≤ MD
        split_ifs; exact hMD x (hFTSubK hx))
  obtain ⟨hMemPerU, _⟩ := memLp_periodize_tube hc hMeasU hMemU
  obtain ⟨hMemPerD, _⟩ := memLp_periodize_tube hc hMeasD hMemD
  have hPerUEq : periodize (L := L) u_cut =ᵐ[volume.restrict (tube h)] u := by
    filter_upwards [ae_restrict_mem (isOpen_tube hc).measurableSet] with q _
    let x := cellRep L q
    have hPrj : periodicProjection L x = q := periodicProjection_cellRep q
    have hxFT : x ∈ fundamentalTube h := by
      refine ⟨by change periodicProjection L x ∈ tube h; rwa [hPrj], cellRep_two_mem q⟩
    have hPerU : periodize (L := L) u_cut q = u_cut x := by
      have hLift : liftField L (periodize u_cut) x = periodize u_cut q := congrArg (periodize u_cut) hPrj
      rw [← hLift]
      exact liftField_periodize_of_mem u_cut (cellRep_two_mem q)
    rw [hPerU]
    dsimp only [u_cut]
    simp only [hxFT, ↓reduceIte]
    exact congrArg u hPrj
  let u_lp := hMemPerU.toLp (periodize u_cut)
  let D_lp := hMemPerD.toLp (periodize D_cut)
  let w_jet : PeriodicSobolevJet h := WithLp.toLp 2 (u_lp, D_lp)
  have hu_ae : ⇑u_lp =ᵐ[volume.restrict (tube h)] u := hMemPerU.coeFn_toLp.trans hPerUEq
  have hD_ae_fund : ∀ᵐ x ∂volume.restrict (fundamentalTube h),
      gradientOperator (liftField L D_lp x) = Du x := by
    have hLiftD := hPres.quasiMeasurePreserving.tendsto_ae.eventually hMemPerD.coeFn_toLp
    filter_upwards [hLiftD, ae_restrict_mem hMeasFT] with x hx hFT
    have hxPrj : liftField L D_lp x = liftField L (periodize (L := L) D_cut) x := hx
    rw [hxPrj, liftField_periodize_of_mem D_cut hFT.2]
    dsimp only [D_cut]
    rw [ite_eq_left_iff.mpr fun hNot ↦ absurd hFT hNot]
    have hEnt : gradientEntries (Du x) 0 = cartesianFrobenius (Du x) :=
      (cartesianFrobenius_fderiv (Du x) 0).symm.trans (by rw [(Du x).fderiv])
    rw [← hEnt, gradientOperator_gradientEntries, (Du x).fderiv]
  have hD_ae_tube : (fun x ↦ gradientOperator (liftField L D_lp x)) =ᵐ[volume.restrict (liftedTube h)]
      Du := by
    have hFundCell : ∀ᵐ q ∂volume.restrict (tube h),
        gradientOperator (D_lp q) = Du (cellRep L q) := by
      have hAE := hMemPerD.coeFn_toLp
      filter_upwards [hAE, ae_restrict_mem (isOpen_tube hc).measurableSet] with q hq _
      let x := cellRep L q
      have hPrj : periodicProjection L x = q := periodicProjection_cellRep q
      have hxFT : x ∈ fundamentalTube h := by
        refine ⟨by change periodicProjection L x ∈ tube h; rwa [hPrj], cellRep_two_mem q⟩
      have hEq : D_lp q = liftField L (periodize D_cut) x := by
        have hLift : liftField L (periodize D_cut) x = periodize D_cut q :=
          congrArg (periodize D_cut) hPrj
        rw [hLift]; exact hq
      rw [hEq, liftField_periodize_of_mem D_cut hxFT.2]
      dsimp only [D_cut]
      rw [ite_eq_left_iff.mpr fun hNot ↦ absurd hxFT hNot]
      have hEnt : gradientEntries (Du x) 0 = cartesianFrobenius (Du x) :=
        (cartesianFrobenius_fderiv (Du x) 0).symm.trans (by rw [(Du x).fderiv])
      rw [← hEnt, gradientOperator_gradientEntries, (Du x).fderiv]
    filter_upwards [ae_restrict_liftedTube_of_ae_tube hc hFundCell,
      ae_restrict_mem hOpenU.measurableSet] with x hx hxt
    have hPrj : periodicProjection L x = periodicProjection L (cellRep L (periodicProjection L x)) :=
      (periodicProjection_cellRep (periodicProjection L x)).symm
    obtain ⟨n, hn⟩ := QuotientAddGroup.eq.mp (congrArg Prod.snd hPrj)
    have hxEq : x = cellRep L (periodicProjection L x) + WithLp.toLp 2 ![0, 0, (-n : ℤ) • L] := by
      have hSub : -x 2 + (cellRep L (periodicProjection L x)) 2 = (n : ℝ) * L := by
        simpa only [zsmul_eq_mul] using hn.symm
      ext i; fin_cases i
      · simp [cellRep, periodicProjection]
      · simp [cellRep, periodicProjection]
      · simp [zsmul_eq_mul]; linarith
    have hxClCell : cellRep L (periodicProjection L x) ∈ liftedClosedTube h := by
      apply subset_closure
      rw [periodicProjection_cellRep]
      exact hxt
    change gradientOperator (liftField L D_lp x) = Du x
    rw [show liftField L D_lp x = D_lp (periodicProjection L x) from rfl, hx]
    nth_rw 2 [hxEq]
    exact (hDuPer (-n) hxClCell).symm
  have hBaseWeak : WeakDerivative volume (liftedTube h) (liftField L u) Du := by
    refine weakDerivative_of_contDiffOn hh1 hp (fun x hx ↦ ?_) (hDuCont.mono fun _ hy ↦ subset_closure hy)
    have hFDw := ((hu1.differentiableOn one_ne_zero) x (subset_closure hx)).hasFDerivWithinAt
    exact (hFDw.mono fun _ hy ↦ subset_closure hy).hasFDerivAt (hOpenU.mem_nhds hx)
  have hu_ae_lift : liftField L u_lp =ᵐ[volume.restrict (liftedTube h)] liftField L u :=
    ae_restrict_liftedTube_of_ae_tube hc hu_ae
  have hWeakW : WeakDerivative volume (liftedTube h) (liftField L w_jet.fst)
      (fun x ↦ gradientOperator (liftField L w_jet.snd x)) :=
    weakDerivative_congr hBaseWeak (Filter.EventuallyEq.symm hu_ae_lift)
      (Filter.EventuallyEq.symm hD_ae_tube)
  exact ⟨⟨w_jet, hWeakW⟩, hu_ae, hD_ae_fund⟩

private theorem periodicSourceLp_of_continuousOn {L : ℝ} [Fact (0 < L)]
    {h : AddCircle L → ℝ} (hc : Continuous h) {p : Pressure L}
    (hp0 : ContinuousOn (liftField L p) (liftedClosedTube h)) :
    ∃ p_lp : PeriodicSourceLp h, ⇑p_lp =ᵐ[volume.restrict (tube h)] p := by
  obtain ⟨R, _, hFTSub⟩ := fundamentalTube_subset_closedBall hc
  let K : Set Cartesian := liftedClosedTube h ∩ Metric.closedBall (0 : Cartesian) R
  have hK_cpt : IsCompact K := isCompact_liftedClosedTube_inter_closedBall h R
  obtain ⟨Mp, hMp⟩ := hK_cpt.exists_bound_of_continuousOn (hp0.mono inter_subset_left)
  have hMeasFT := measurableSet_fundamentalTube hc
  have hClosedCl : IsClosed (liftedClosedTube h) :=
    isClosed_closure.preimage (continuous_periodicProjection L)
  let p_cut : Cartesian → ℝ := fun x ↦ if x ∈ fundamentalTube h then liftField L p x else 0
  have hMeasP : Measurable p_cut := by
    have hExt := ContinuousOn.measurable_piecewise hp0 (continuousOn_const (c := (0 : ℝ)))
      hClosedCl.measurableSet
    have hEqCut : p_cut = fun x ↦ if x ∈ fundamentalTube h then
        (liftedClosedTube h).piecewise (liftField L p) (fun _ ↦ 0) x else 0 := by
      funext x
      dsimp only [p_cut, Set.piecewise]
      split_ifs with h1 h2
      · rfl
      · exact absurd (show x ∈ liftedClosedTube h from subset_closure h1.1) h2
      · rfl
    rw [hEqCut]
    exact hExt.ite hMeasFT measurable_const
  have hPres := measurePreserving_periodicProjection_tube hc
  have : IsFiniteMeasure (volume.restrict (fundamentalTube h)) := ⟨by
    have hFin := (isFiniteMeasure_restrict_periodicTube hc).measure_univ_lt_top
    rwa [← hPres.map_eq, Measure.map_apply hPres.measurable MeasurableSet.univ,
      Set.preimage_univ] at hFin⟩
  have hMemCut : MemLp p_cut 2 (volume.restrict (fundamentalTube h)) :=
    MemLp.of_bound hMeasP.aestronglyMeasurable Mp
      (ae_restrict_of_forall_mem hMeasFT fun x hx ↦ by
        change ‖if x ∈ fundamentalTube h then liftField L p x else 0‖ ≤ Mp
        split_ifs; exact hMp x ⟨subset_closure hx.1, hFTSub hx⟩)
  obtain ⟨hMemPer, _⟩ := memLp_periodize_tube hc hMeasP hMemCut
  refine ⟨hMemPer.toLp (periodize p_cut), hMemPer.coeFn_toLp.trans ?_⟩
  filter_upwards [ae_restrict_mem (isOpen_tube hc).measurableSet] with q _
  let x := cellRep L q
  have hPrj : periodicProjection L x = q := periodicProjection_cellRep q
  have hxFT : x ∈ fundamentalTube h := by
    refine ⟨by change periodicProjection L x ∈ tube h; rwa [hPrj], cellRep_two_mem q⟩
  have hPerP : periodize (L := L) p_cut q = p_cut x := by
    have hLift : liftField L (periodize p_cut) x = periodize p_cut q := congrArg (periodize p_cut) hPrj
    rw [← hLift]
    exact liftField_periodize_of_mem p_cut (cellRep_two_mem q)
  rw [hPerP]
  dsimp only [p_cut]
  simp only [hxFT, ↓reduceIte]
  exact congrArg p hPrj

private def capillaryLoad {L : ℝ} (γ : ℝ) (h : AddCircle L → ℝ) (q : PeriodicSpace L) :
    Cartesian :=
  (-γ * curvature h (Quotient.out q.2)) • outwardNormal h q.1 (Quotient.out q.2)

private theorem liftField_capillaryLoad {L : ℝ} (γ : ℝ) (h : AddCircle L → ℝ) (x : Cartesian) :
    liftField L (capillaryLoad γ h) x =
      (-γ * curvature h (x 2)) • outwardNormal h (periodicProjection L x).1 (x 2) := by
  let q := periodicProjection L x
  have hOut : ((Quotient.out q.2 : ℝ) : AddCircle L) = (x 2 : AddCircle L) := Quotient.out_eq q.2
  obtain ⟨n, hn⟩ := QuotientAddGroup.eq.mp hOut
  have hEq : (Quotient.out q.2 : ℝ) = x 2 + (-n : ℤ) • L := by
    have hNeg : -(Quotient.out q.2 : ℝ) + x 2 = (n : ℝ) * L := by
      simpa only [zsmul_eq_mul] using hn.symm
    rw [zsmul_eq_mul]
    push_cast
    linarith
  change (-γ * curvature h (Quotient.out q.2)) •
      outwardNormal h q.1 (Quotient.out q.2) = _
  rw [hEq, (curvature_periodic h).zsmul (-n) (x 2),
    (outwardNormal_periodic h q.1).zsmul (-n) (x 2)]

private theorem continuousOn_wallPullback_capillary {L : ℝ} (γ : ℝ) {h : AddCircle L → ℝ}
    (hh2 : ContDiff ℝ 2 (liftCircle L h)) (hp : ∀ z, 0 < h z) :
    ContinuousOn (wallPullback L h (capillaryLoad γ h)) univ := by
  have hcL : Continuous (liftCircle L h) := hh2.continuous
  have hd1 : Continuous (deriv (liftCircle L h)) := (hh2.of_le (by norm_num)).continuous_deriv_one
  have hd2 : Continuous (deriv (deriv (liftCircle L h))) :=
    (contDiff_succ_iff_deriv (n := 1)).mp hh2 |>.2.2.continuous_deriv_one
  have hNF : Continuous (normalFactor (liftCircle L h)) :=
    (continuous_const.add (hd1.pow 2)).sqrt
  have hNFne : ∀ z, normalFactor (liftCircle L h) z ≠ 0 :=
    fun z ↦ (normalFactor_pos (liftCircle L h) z).ne'
  have hCurvCont : Continuous (curvature h) := by
    unfold curvature
    have hDen1 : ∀ z, liftCircle L h z * Real.sqrt (1 + deriv (liftCircle L h) z ^ 2) ≠ 0 :=
      fun z ↦ mul_ne_zero (hp _).ne' (hNFne z)
    have hDen2 : ∀ z, Real.sqrt (1 + deriv (liftCircle L h) z ^ 2) ^ 3 ≠ 0 :=
      fun z ↦ pow_ne_zero 3 (hNFne z)
    exact (continuous_const.div (hcL.mul hNF) hDen1).sub (hd2.div (hNF.pow 3) hDen2)
  have hEq : wallPullback L h (capillaryLoad γ h) = fun w : ℝ × ℝ ↦
      (-γ * curvature h w.2) • wallNormal (liftCircle L h) w.1 w.2 := by
    funext w
    change liftField L (capillaryLoad γ h) (wallParam (liftCircle L h) w.1 w.2) = _
    rw [liftField_capillaryLoad]
    have hZ : wallParam (liftCircle L h) w.1 w.2 2 = w.2 := rfl
    have hWP : (periodicProjection L (wallParam (liftCircle L h) w.1 w.2)).1 =
        WithLp.toLp 2 ![liftCircle L h w.2 * Real.cos w.1,
          liftCircle L h w.2 * Real.sin w.1] := by
      ext i; fin_cases i <;> rfl
    rw [hZ, hWP, ← wallNormal_liftCircle h (hp (w.2 : AddCircle L)) w.1]
  rw [hEq]
  have hWNCont : Continuous (fun w : ℝ × ℝ ↦ wallNormal (liftCircle L h) w.1 w.2) := by
    refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 ↦ ℝ)).comp (continuous_pi fun i ↦ ?_)
    fin_cases i
    · exact (Real.continuous_cos.comp continuous_fst).div
        (hNF.comp continuous_snd) (fun w ↦ hNFne w.2)
    · exact (Real.continuous_sin.comp continuous_fst).div
        (hNF.comp continuous_snd) (fun w ↦ hNFne w.2)
    · exact (hd1.comp continuous_snd).neg.div (hNF.comp continuous_snd) (fun w ↦ hNFne w.2)
  exact ((continuous_const.mul (hCurvCont.comp continuous_snd)).smul hWNCont).continuousOn

end WeakEmbedding

section PullbackContinuity

private theorem frobeniusInner_eq_pairing (A B : Cartesian →L[ℝ] Cartesian) :
    ⟪cartesianFrobenius A, cartesianFrobenius B⟫_ℝ = frobeniusPairing A B := by
  simp only [PiLp.inner_apply, Fintype.sum_prod_type, cartesianFrobenius_apply, frobeniusPairing]
  exact Finset.sum_comm

private theorem frobeniusPairing_const_smul_left (c : ℝ) (S B : Cartesian →L[ℝ] Cartesian) :
    frobeniusPairing (c • S) B = c * frobeniusPairing S B := by
  simp only [frobeniusPairing, smul_apply, real_inner_smul_left, Finset.mul_sum]

private theorem frobeniusPairing_sub_left (S T B : Cartesian →L[ℝ] Cartesian) :
    frobeniusPairing (S - T) B = frobeniusPairing S B - frobeniusPairing T B := by
  simp only [frobeniusPairing, sub_apply, inner_sub_left, Finset.sum_sub_distrib]

private theorem frobeniusPairing_add_left (S T B : Cartesian →L[ℝ] Cartesian) :
    frobeniusPairing (S + T) B = frobeniusPairing S B + frobeniusPairing T B := by
  simp only [frobeniusPairing, add_apply, inner_add_left, Finset.sum_add_distrib]

private theorem norm_cartesianFrobenius_sq (A : Cartesian →L[ℝ] Cartesian) :
    ‖cartesianFrobenius A‖ ^ 2 = ∑ j : Fin 3, ‖A (EuclideanSpace.single j 1)‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [EuclideanSpace.real_norm_sq_eq]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [cartesianFrobenius_apply]

private theorem norm_cartesianFrobenius_le (A : Cartesian →L[ℝ] Cartesian) :
    ‖cartesianFrobenius A‖ ≤ 2 * ‖A‖ := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [norm_cartesianFrobenius_sq, mul_pow]
  have hEach (j : Fin 3) : ‖A (EuclideanSpace.single j (1 : ℝ))‖ ^ 2 ≤ ‖A‖ ^ 2 := by
    have h1 := A.le_opNorm (EuclideanSpace.single j (1 : ℝ))
    have hN : ‖(EuclideanSpace.single j (1 : ℝ) : Cartesian)‖ = 1 := by simp [PiLp.norm_single]
    rw [hN, mul_one] at h1
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).2 h1
  have hSum : (∑ j : Fin 3, ‖A (EuclideanSpace.single j 1)‖ ^ 2) ≤ ∑ _j : Fin 3, ‖A‖ ^ 2 :=
    Finset.sum_le_sum fun j _ ↦ hEach j
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat] at hSum
  nlinarith [sq_nonneg ‖A‖]

private theorem opNorm_le_norm_cartesianFrobenius (A : Cartesian →L[ℝ] Cartesian) :
    ‖A‖ ≤ ‖cartesianFrobenius A‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro v
  apply le_of_sq_le_sq _ (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  have hv : v = ∑ j : Fin 3, v j • EuclideanSpace.single j (1 : ℝ) := by
    simpa [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply] using
      ((EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr v).symm
  have hAv : A v = ∑ j : Fin 3, v j • A (EuclideanSpace.single j (1 : ℝ)) := by
    conv_lhs => rw [hv]
    simp only [map_sum, map_smul]
  have hTri : ‖A v‖ ≤ ∑ j : Fin 3, |v j| * ‖A (EuclideanSpace.single j (1 : ℝ))‖ := by
    rw [hAv]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
    rw [norm_smul, Real.norm_eq_abs]
  have hCS := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin 3))
    (fun j ↦ |v j|) (fun j ↦ ‖A (EuclideanSpace.single j (1 : ℝ))‖)
  have hVsq : (∑ j : Fin 3, |v j| ^ 2) = ‖v‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [sq_abs]
  rw [hVsq, ← norm_cartesianFrobenius_sq] at hCS
  have hTriSq := (sq_le_sq₀ (norm_nonneg _) (Finset.sum_nonneg fun j _ ↦
    mul_nonneg (abs_nonneg _) (norm_nonneg _))).2 hTri
  rw [mul_pow]
  rw [mul_comm (‖v‖ ^ 2)] at hCS
  exact hTriSq.trans hCS

private theorem norm_cartesianFrobenius_strain_le (A : Cartesian →L[ℝ] Cartesian) :
    ‖cartesianFrobenius (strain A)‖ ≤ ‖cartesianFrobenius A‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
    Fintype.sum_prod_type, Fintype.sum_prod_type]
  have hSwap : (∑ x : Fin 3, ∑ y : Fin 3, cartesianFrobenius A (x, y) ^ 2) =
      ∑ x : Fin 3, ∑ y : Fin 3, cartesianFrobenius A (y, x) ^ 2 := Finset.sum_comm
  have hEntry (i j : Fin 3) :
      strain A (EuclideanSpace.single j 1) i =
        (A (EuclideanSpace.single j 1) i + A (EuclideanSpace.single i 1) j) / 2 :=
    AppA.Lemma02Korn.strain_entry A i j
  have hSumLe : (∑ i : Fin 3, ∑ j : Fin 3, cartesianFrobenius (strain A) (i, j) ^ 2) ≤
      ∑ i : Fin 3, ∑ j : Fin 3,
        (cartesianFrobenius A (i, j) ^ 2 + cartesianFrobenius A (j, i) ^ 2) / 2 := by
    refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
    simp only [cartesianFrobenius_apply, hEntry]
    nlinarith [sq_nonneg (A (EuclideanSpace.single j 1) i - A (EuclideanSpace.single i 1) j)]
  refine hSumLe.trans_eq ?_
  simp_rw [div_eq_mul_inv, ← Finset.sum_mul, Finset.sum_add_distrib, ← hSwap]
  ring

private theorem norm_cartesianFrobenius_adjoint (A : Cartesian →L[ℝ] Cartesian) :
    ‖cartesianFrobenius A.adjoint‖ = ‖cartesianFrobenius A‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
    Fintype.sum_prod_type, Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [cartesianFrobenius_apply]
  have hAd : A.adjoint (EuclideanSpace.single i (1 : ℝ)) j =
      A (EuclideanSpace.single j (1 : ℝ)) i := by
    have hIn := A.adjoint_inner_right (EuclideanSpace.single j (1 : ℝ))
      (EuclideanSpace.single i (1 : ℝ))
    simpa [EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_right] using hIn
  rw [hAd]

private theorem opNorm_adjoint_le (A : Cartesian →L[ℝ] Cartesian) : ‖A.adjoint‖ ≤ ‖A‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg A) fun v ↦ ?_
  by_cases hv : A.adjoint v = 0
  · rw [hv, norm_zero]; positivity
  have hSq : ‖A.adjoint v‖ ^ 2 ≤ (‖A‖ * ‖v‖) * ‖A.adjoint v‖ := calc
    ‖A.adjoint v‖ ^ 2 = ⟪A.adjoint v, A.adjoint v⟫_ℝ := (real_inner_self_eq_norm_sq _).symm
    _ = ⟪A (A.adjoint v), v⟫_ℝ := A.adjoint_inner_right _ _
    _ = ⟪v, A (A.adjoint v)⟫_ℝ := real_inner_comm _ _
    _ ≤ ‖v‖ * ‖A (A.adjoint v)‖ := real_inner_le_norm _ _
    _ ≤ ‖v‖ * (‖A‖ * ‖A.adjoint v‖) := by gcongr; exact A.le_opNorm _
    _ = (‖A‖ * ‖v‖) * ‖A.adjoint v‖ := by ring
  exact le_of_mul_le_mul_right (by simpa [sq] using hSq) (norm_pos_iff.mpr hv)

private theorem continuous_strain : Continuous (strain : Tensor → Tensor) := by
  change Continuous fun A : Tensor ↦ (1 / 2 : ℝ) • (A + A.adjoint)
  exact (continuous_id.add ContinuousLinearMap.adjoint.continuous).const_smul (1 / 2 : ℝ)

private theorem aestronglyMeasurable_stress {μ : Measure Cartesian} {p : Cartesian → ℝ}
    {M : Cartesian → Tensor} (hp : AEStronglyMeasurable p μ) (hM : AEStronglyMeasurable M μ) :
    AEStronglyMeasurable (fun x ↦ stress 1 (p x) (M x)) μ := by
  have hEq : (fun x ↦ stress 1 (p x) (M x)) =
      fun x ↦ (-p x) • ContinuousLinearMap.id ℝ Cartesian + (2 : ℝ) • strain (M x) := by
    funext x; simp [stress]
  rw [hEq]
  exact (hp.neg.smul aestronglyMeasurable_const).add
    ((continuous_strain.comp_aestronglyMeasurable hM).const_smul (2 : ℝ))

private def radialRatio {L : ℝ} (h₁ h₀ : AddCircle L → ℝ) (z : ℝ) : ℝ :=
  liftCircle L h₁ z / liftCircle L h₀ z

private theorem radialRatio_pos {L : ℝ} {h₁ h₀ : AddCircle L → ℝ}
    (hp₁ : ∀ z, 0 < h₁ z) (hp₀ : ∀ z, 0 < h₀ z) (z : ℝ) : 0 < radialRatio h₁ h₀ z :=
  div_pos (hp₁ _) (hp₀ _)

private theorem radialRatio_periodic {L : ℝ} (h₁ h₀ : AddCircle L → ℝ) :
    Function.Periodic (radialRatio h₁ h₀) L := by
  intro z
  simp only [radialRatio]
  rw [liftCircle_periodic, liftCircle_periodic]

private theorem radialRatio_contDiff {L : ℝ} {h₁ h₀ : AddCircle L → ℝ} {n : ℕ}
    (hh₁ : ContDiff ℝ n (liftCircle L h₁)) (hh₀ : ContDiff ℝ n (liftCircle L h₀))
    (hp₀ : ∀ z, 0 < h₀ z) : ContDiff ℝ n (radialRatio h₁ h₀) :=
  hh₁.div hh₀ fun z ↦ (hp₀ (z : AddCircle L)).ne'

private def relPeriodic {L : ℝ} (h₁ h₀ : AddCircle L → ℝ) (q : PeriodicSpace L) :
    PeriodicSpace L :=
  ((h₁ q.2 / h₀ q.2) • q.1, q.2)

private theorem relPeriodic_self {L : ℝ} {h₀ : AddCircle L → ℝ} (hp₀ : ∀ z, 0 < h₀ z) :
    relPeriodic h₀ h₀ = id := by
  funext q
  simp [relPeriodic, div_self (hp₀ q.2).ne']

private theorem relPeriodic_projection {L : ℝ} {h₁ h₀ : AddCircle L → ℝ}
    (haC : Continuous (radialRatio h₁ h₀)) (haPos : ∀ z, 0 < radialRatio h₁ h₀ z)
    (x : Cartesian) :
    relPeriodic h₁ h₀ (periodicProjection L x) =
      periodicProjection L (graphChart one_pos haC haPos x) := by
  apply Prod.ext
  · ext i; fin_cases i <;> simp [relPeriodic, periodicProjection, graphChart, radialMap,
      radialRatio, liftCircle, div_one]
  · rfl

private theorem relPeriodic_symm_projection {L : ℝ} {h₁ h₀ : AddCircle L → ℝ}
    (haC : Continuous (radialRatio h₁ h₀)) (haPos : ∀ z, 0 < radialRatio h₁ h₀ z)
    (y : Cartesian) :
    relPeriodic h₀ h₁ (periodicProjection L y) =
      periodicProjection L ((graphChart one_pos haC haPos).symm y) := by
  let Θ := graphChart one_pos haC haPos
  have hEq : Θ (WithLp.toLp 2 ![(radialRatio h₁ h₀ (y 2))⁻¹ * y 0,
      (radialRatio h₁ h₀ (y 2))⁻¹ * y 1, y 2]) = y := by
    ext i; fin_cases i
    · change radialRatio h₁ h₀ (y 2) / 1 * ((radialRatio h₁ h₀ (y 2))⁻¹ * y 0) = y 0
      rw [div_one, ← mul_assoc, mul_inv_cancel₀ (haPos _).ne', one_mul]
    · change radialRatio h₁ h₀ (y 2) / 1 * ((radialRatio h₁ h₀ (y 2))⁻¹ * y 1) = y 1
      rw [div_one, ← mul_assoc, mul_inv_cancel₀ (haPos _).ne', one_mul]
    · rfl
  have hSymm : Θ.symm y = WithLp.toLp 2 ![(radialRatio h₁ h₀ (y 2))⁻¹ * y 0,
      (radialRatio h₁ h₀ (y 2))⁻¹ * y 1, y 2] := (Θ.symm_apply_eq).2 hEq.symm
  rw [hSymm]
  apply Prod.ext
  · ext i; fin_cases i
    · change (h₀ (y 2 : AddCircle L) / h₁ (y 2 : AddCircle L)) * y 0 = _
      simp [periodicProjection, radialRatio, liftCircle, inv_div]
    · change (h₀ (y 2 : AddCircle L) / h₁ (y 2 : AddCircle L)) * y 1 = _
      simp [periodicProjection, radialRatio, liftCircle, inv_div]
  · rfl

private theorem graphChart_mem_liftedTube_iff {L : ℝ} {h₁ h₀ : AddCircle L → ℝ}
    (haC : Continuous (radialRatio h₁ h₀)) (hp₁ : ∀ z, 0 < h₁ z) (hp₀ : ∀ z, 0 < h₀ z)
    (x : Cartesian) :
    graphChart one_pos haC (radialRatio_pos hp₁ hp₀) x ∈ liftedTube h₁ ↔ x ∈ liftedTube h₀ := by
  change ‖(periodicProjection L (graphChart one_pos haC _ x)).1‖ < h₁ _ ↔ ‖(periodicProjection L x).1‖ < h₀ _
  rw [← relPeriodic_projection haC (radialRatio_pos hp₁ hp₀) x]
  change ‖(h₁ (x 2 : AddCircle L) / h₀ (x 2 : AddCircle L)) • (periodicProjection L x).1‖ <
      h₁ (x 2 : AddCircle L) ↔ ‖(periodicProjection L x).1‖ < h₀ (x 2 : AddCircle L)
  have hr : 0 < h₁ (x 2 : AddCircle L) / h₀ (x 2 : AddCircle L) := div_pos (hp₁ _) (hp₀ _)
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr, div_mul_eq_mul_div, div_lt_iff₀ (hp₀ _),
    mul_lt_mul_iff_right₀ (hp₁ _)]

private theorem graphChart_mem_liftedClosedTube_iff {L : ℝ} {h₁ h₀ : AddCircle L → ℝ}
    (hc₁ : Continuous h₁) (hc₀ : Continuous h₀)
    (haC : Continuous (radialRatio h₁ h₀)) (hp₁ : ∀ z, 0 < h₁ z) (hp₀ : ∀ z, 0 < h₀ z)
    (x : Cartesian) :
    graphChart one_pos haC (radialRatio_pos hp₁ hp₀) x ∈ liftedClosedTube h₁ ↔
      x ∈ liftedClosedTube h₀ := by
  rw [mem_liftedClosedTube_iff_definingFunction_le hc₁ hp₁,
    mem_liftedClosedTube_iff_definingFunction_le hc₀ hp₀]
  let a := radialRatio h₁ h₀ (x 2)
  have ha : 0 < a := radialRatio_pos hp₁ hp₀ (x 2)
  have hC0 : graphChart one_pos haC (radialRatio_pos hp₁ hp₀) x 0 = a * x 0 := by
    simp [graphChart, radialMap, div_one, a]
  have hC1 : graphChart one_pos haC (radialRatio_pos hp₁ hp₀) x 1 = a * x 1 := by
    simp [graphChart, radialMap, div_one, a]
  have hC2 : graphChart one_pos haC (radialRatio_pos hp₁ hp₀) x 2 = x 2 := rfl
  have hH1 : liftCircle L h₁ (x 2) = a * liftCircle L h₀ (x 2) := by
    dsimp only [a, radialRatio, liftCircle]
    exact (div_mul_cancel₀ _ (hp₀ (x 2 : AddCircle L)).ne').symm
  change (graphChart one_pos haC _ x 0) ^ 2 + (graphChart one_pos haC _ x 1) ^ 2 -
      liftCircle L h₁ (graphChart one_pos haC _ x 2) ^ 2 ≤ 0 ↔
    x 0 ^ 2 + x 1 ^ 2 - liftCircle L h₀ (x 2) ^ 2 ≤ 0
  rw [hC0, hC1, hC2, hH1]
  have hEq : (a * x 0) ^ 2 + (a * x 1) ^ 2 - (a * liftCircle L h₀ (x 2)) ^ 2 =
      a ^ 2 * (x 0 ^ 2 + x 1 ^ 2 - liftCircle L h₀ (x 2) ^ 2) := by ring
  rw [hEq]
  exact ⟨fun h ↦ nonpos_of_mul_nonpos_right h (sq_pos_of_pos ha),
    fun h ↦ mul_nonpos_of_nonneg_of_nonpos (sq_nonneg a) h⟩

private theorem graphChart_image_fundamentalTube {L : ℝ} {h₁ h₀ : AddCircle L → ℝ}
    (haC : Continuous (radialRatio h₁ h₀)) (hp₁ : ∀ z, 0 < h₁ z) (hp₀ : ∀ z, 0 < h₀ z) :
    graphChart one_pos haC (radialRatio_pos hp₁ hp₀) '' fundamentalTube h₀ = fundamentalTube h₁ := by
  let Θ := graphChart one_pos haC (radialRatio_pos hp₁ hp₀)
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨(graphChart_mem_liftedTube_iff haC hp₁ hp₀ x).2 hx.1, hx.2⟩
  · intro hy
    refine ⟨Θ.symm y, ⟨?_, ?_⟩, Θ.apply_symm_apply y⟩
    · rw [← graphChart_mem_liftedTube_iff haC hp₁ hp₀ (Θ.symm y), Θ.apply_symm_apply]
      exact hy.1
    · have hAx2 : (Θ (Θ.symm y)) 2 = (Θ.symm y) 2 := rfl
      rw [Θ.apply_symm_apply] at hAx2
      change (Θ.symm y).ofLp 2 ∈ Ico 0 L
      rw [← hAx2]; exact hy.2

private theorem relPeriodic_o2_comm_rot {L : ℝ} (h₁ h₀ : AddCircle L → ℝ)
    (θ : ℝ) (q : PeriodicSpace L) :
    relPeriodic h₁ h₀ (rotateTransverse θ q.1, q.2) =
      (rotateTransverse θ (relPeriodic h₁ h₀ q).1, (relPeriodic h₁ h₀ q).2) := by
  apply Prod.ext
  · ext i; fin_cases i <;> simp [relPeriodic, rotateTransverse] <;> ring
  · rfl

private theorem relPeriodic_o2_comm_ref {L : ℝ} (h₁ h₀ : AddCircle L → ℝ)
    (q : PeriodicSpace L) :
    relPeriodic h₁ h₀ (WithLp.toLp 2 ![q.1 0, -q.1 1], q.2) =
      (WithLp.toLp 2 ![(relPeriodic h₁ h₀ q).1 0, -(relPeriodic h₁ h₀ q).1 1],
        (relPeriodic h₁ h₀ q).2) := by
  apply Prod.ext
  · ext i; fin_cases i <;> simp [relPeriodic]
  · rfl

private theorem periodic_range_eq_Icc {L : ℝ} (hL : 0 < L) {f : ℝ → ℝ}
    (hf : Function.Periodic f L) (z : ℝ) :
    ∃ y ∈ Icc 0 L, f z = f y := by
  let k : ℤ := ⌊z / L⌋
  refine ⟨z - (k : ℝ) * L, ⟨?_, ?_⟩, ?_⟩
  · have h1 : (k : ℝ) * L ≤ z := (le_div_iff₀ hL).mp (Int.floor_le (z / L))
    linarith
  · have h2 : z < ((k : ℝ) + 1) * L := (div_lt_iff₀ hL).mp (Int.lt_floor_add_one (z / L))
    linarith
  · have hPer := hf.zsmul (-k) z
    rw [zsmul_eq_mul, Int.cast_neg, neg_mul] at hPer
    simpa only [sub_eq_add_neg] using hPer.symm

private theorem cartesianFrobenius_gradientOperator (A : FrobeniusGradient) :
    cartesianFrobenius (gradientOperator A) = A := by
  let M : Tensor := cartesianFrobenius.symm A
  have hEnt : gradientEntries M 0 = A :=
    (cartesianFrobenius_fderiv M 0).symm.trans
      (by rw [M.fderiv]; exact cartesianFrobenius.apply_symm_apply A)
  calc
    cartesianFrobenius (gradientOperator A)
        = cartesianFrobenius (gradientOperator (gradientEntries M 0)) := by rw [hEnt]
    _ = cartesianFrobenius (fderiv ℝ M 0) := by rw [gradientOperator_gradientEntries]
    _ = cartesianFrobenius M := by rw [M.fderiv]
    _ = A := cartesianFrobenius.apply_symm_apply A

private theorem mem_liftedTube_of_fundamentalTube {L : ℝ} {h : AddCircle L → ℝ}
    {x : Cartesian} (hx : x ∈ fundamentalTube h) : x ∈ liftedTube h := hx.1

private theorem norm_cartesianFrobenius_id_le :
    ‖cartesianFrobenius (ContinuousLinearMap.id ℝ Cartesian)‖ ≤ 2 := by
  have h1 := norm_cartesianFrobenius_le (ContinuousLinearMap.id ℝ Cartesian)
  exact h1.trans (by nlinarith [ContinuousLinearMap.norm_id_le (𝕜 := ℝ) (E := Cartesian)])

private theorem norm_strain_op_le (M : Tensor) : ‖strain M‖ ≤ ‖M‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg M)
  intro w
  have hSplit : strain M w = (1 / 2 : ℝ) • (M w + M.adjoint w) := rfl
  rw [hSplit, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have h1 := M.le_opNorm w
  have h2 := M.adjoint.le_opNorm w
  have hAdj := opNorm_adjoint_le M
  nlinarith [norm_add_le (M w) (M.adjoint w), norm_nonneg w]

private theorem norm_cartesianFrobenius_stress_le (p : ℝ) (M : Tensor) :
    ‖cartesianFrobenius (stress 1 p M)‖ ≤ 2 * |p| + 2 * ‖cartesianFrobenius M‖ := by
  rw [stress, map_add]
  refine (norm_add_le _ _).trans ?_
  have hP : ‖cartesianFrobenius ((-p) • ContinuousLinearMap.id ℝ Cartesian)‖ ≤ 2 * |p| := by
    rw [map_smul, norm_smul, Real.norm_eq_abs, abs_neg]
    calc |p| * ‖cartesianFrobenius (ContinuousLinearMap.id ℝ Cartesian)‖
        ≤ |p| * 2 := mul_le_mul_of_nonneg_left norm_cartesianFrobenius_id_le (abs_nonneg _)
      _ = 2 * |p| := by ring
  have hS : ‖cartesianFrobenius ((2 * (1 : ℝ)) • strain M)‖ ≤ 2 * ‖cartesianFrobenius M‖ := by
    rw [mul_one, map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos two_pos]
    exact mul_le_mul_of_nonneg_left (norm_cartesianFrobenius_strain_le M) two_pos.le
  linarith

private theorem continuous_curvature {L : ℝ} {h : AddCircle L → ℝ}
    (hh2 : ContDiff ℝ 2 (liftCircle L h)) (hp : ∀ z, 0 < h z) :
    Continuous (curvature h) := by
  have hcL : Continuous (liftCircle L h) := hh2.continuous
  have hd1 : Continuous (deriv (liftCircle L h)) := (hh2.of_le (by norm_num)).continuous_deriv_one
  have hd2 : Continuous (deriv (deriv (liftCircle L h))) :=
    (contDiff_succ_iff_deriv (n := 1)).mp hh2 |>.2.2.continuous_deriv_one
  have hNF : Continuous (normalFactor (liftCircle L h)) :=
    (continuous_const.add (hd1.pow 2)).sqrt
  have hNFne : ∀ z, normalFactor (liftCircle L h) z ≠ 0 :=
    fun z ↦ (normalFactor_pos (liftCircle L h) z).ne'
  unfold curvature
  exact (continuous_const.div (hcL.mul hNF) fun z ↦ mul_ne_zero (hp _).ne' (hNFne z)).sub
    (hd2.div (hNF.pow 3) fun z ↦ pow_ne_zero 3 (hNFne z))

private theorem periodic_deriv {L : ℝ} {f : ℝ → ℝ} (hf : Function.Periodic f L) :
    Function.Periodic (deriv f) L := fun z ↦ by
  have hEq : (fun y ↦ f (y + L)) = f := funext hf
  calc deriv f (z + L) = deriv (fun y ↦ f (y + L)) z := (deriv_comp_add_const f L z).symm
    _ = deriv f z := by rw [hEq]

private theorem wallDensity_ratio_identity {L : ℝ} [Fact (0 < L)]
    {h₀ h₁ : AddCircle L → ℝ} (hh₀ : ContDiff ℝ 1 (liftCircle L h₀))
    (hh₁ : ContDiff ℝ 1 (liftCircle L h₁)) (hp₀ : ∀ z, 0 < h₀ z) (hp₁ : ∀ z, 0 < h₁ z)
    {F : ℝ × ℝ → ℝ} (_hF : ContinuousOn F (Icc 0 (2 * Real.pi) ×ˢ Icc 0 L)) :
    (∫ p, F p ∂periodicWallMeasure h₁) =
      ∫ p, ((liftCircle L h₁ p.2 * normalFactor (liftCircle L h₁) p.2) /
          (liftCircle L h₀ p.2 * normalFactor (liftCircle L h₀) p.2)) * F p
        ∂periodicWallMeasure h₀ := by
  let S : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.2 ∈ Ico 0 L}
  have hS : MeasurableSet S := measurableSet_Ico.preimage measurable_snd
  let μ₀ : Measure (ℝ × ℝ) := wallParameters.restrict S
  let wD (h : AddCircle L → ℝ) (p : ℝ × ℝ) : ℝ :=
    liftCircle L h p.2 * normalFactor (liftCircle L h) p.2
  have hwDCont (h : AddCircle L → ℝ) (hh : ContDiff ℝ 1 (liftCircle L h)) :
      Continuous (wD h) :=
    (hh.continuous.comp continuous_snd).mul
      ((continuous_const.add ((hh.continuous_deriv_one.comp continuous_snd).pow 2)).sqrt)
  have hwDPos (h : AddCircle L → ℝ) (hp : ∀ z, 0 < h z) (p : ℝ × ℝ) : 0 < wD h p :=
    mul_pos (hp _) (normalFactor_pos _ _)
  have hWallEq (h : AddCircle L → ℝ) (hp : ∀ z, 0 < h z) :
      periodicWallMeasure h = μ₀.withDensity (fun p ↦ ENNReal.ofReal (wD h p)) := by
    change (wallParameters.withDensity fun p ↦ ENNReal.ofReal (wallDensity (liftCircle L h) p.1 p.2)).restrict S = _
    rw [restrict_withDensity hS]
    congr 1
    funext p
    rw [wallDensity_eq (hp _).le p.1]
  have hMeasD (h : AddCircle L → ℝ) (hh : ContDiff ℝ 1 (liftCircle L h)) :
      AEMeasurable (fun p ↦ ENNReal.ofReal (wD h p)) μ₀ :=
    (hwDCont h hh).measurable.ennreal_ofReal.aemeasurable
  rw [hWallEq h₁ hp₁, hWallEq h₀ hp₀]
  rw [integral_withDensity_eq_integral_toReal_smul₀ (hMeasD h₁ hh₁)
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top),
    integral_withDensity_eq_integral_toReal_smul₀ (hMeasD h₀ hh₀)
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  have hLhsEq : (fun p ↦ (ENNReal.ofReal (wD h₁ p)).toReal • F p) = fun p ↦ wD h₁ p • F p := by
    funext p; rw [ENNReal.toReal_ofReal (hwDPos h₁ hp₁ p).le]
  have hRhsEq : (fun p ↦ (ENNReal.ofReal (wD h₀ p)).toReal •
        ((wD h₁ p / wD h₀ p) * F p)) =
      fun p ↦ wD h₁ p • F p := by
    funext p
    rw [ENNReal.toReal_ofReal (hwDPos h₀ hp₀ p).le, smul_eq_mul, smul_eq_mul, ← mul_assoc,
      mul_div_cancel₀ _ (hwDPos h₀ hp₀ p).ne']
  rw [hLhsEq, hRhsEq]

private theorem norm_eq_one_of_sq_eq_one {α : Type*} [NormedAddCommGroup α] (x : α)
    (h : ‖x‖ ^ 2 = 1) : ‖x‖ = 1 := by
  have hx : (‖x‖ - 1) * (‖x‖ + 1) = 0 := by linear_combination h
  exact sub_eq_zero.mp ((mul_eq_zero.mp hx).resolve_right (by linarith [norm_nonneg x]))

private theorem pulled_weak_identity_wallMemLp {L : ℝ} [Fact (0 < L)]
    {h₀ h₁ : AddCircle L → ℝ} (hh₀1 : ContDiff ℝ 1 (liftCircle L h₀))
    (hh₁ : ContDiff ℝ 2 (liftCircle L h₁)) (hp₀ : ∀ z, 0 < h₀ z) (hp₁ : ∀ z, 0 < h₁ z) :
    MemLp (fun p : ℝ × ℝ ↦
      ((liftCircle L h₁ p.2 * normalFactor (liftCircle L h₁) p.2) /
        (liftCircle L h₀ p.2 * normalFactor (liftCircle L h₀) p.2)) •
        capillaryLoad 1 h₁ (periodicWallPoint h₁ p)) 2 (periodicWallMeasure h₀) := by
  have hL : (0 : ℝ) < L := Fact.out
  have hh₁1 : ContDiff ℝ 1 (liftCircle L h₁) := hh₁.of_le (by norm_num)
  have hNF0Cont : Continuous (fun z : ℝ ↦
      liftCircle L h₀ z * normalFactor (liftCircle L h₀) z) :=
    hh₀1.continuous.mul ((continuous_const.add (hh₀1.continuous_deriv_one.pow 2)).sqrt)
  have hNF1Cont : Continuous (fun z : ℝ ↦
      liftCircle L h₁ z * normalFactor (liftCircle L h₁) z) :=
    hh₁1.continuous.mul ((continuous_const.add (hh₁1.continuous_deriv_one.pow 2)).sqrt)
  have hRatCont : Continuous (fun z : ℝ ↦
      (liftCircle L h₁ z * normalFactor (liftCircle L h₁) z) /
        (liftCircle L h₀ z * normalFactor (liftCircle L h₀) z)) :=
    hNF1Cont.div hNF0Cont fun z ↦ (mul_pos (hp₀ _) (normalFactor_pos _ _)).ne'
  have : IsFiniteMeasure (periodicWallMeasure h₀) := isFiniteMeasure_periodicWallMeasure hh₀1 hp₀
  have hBC' : Continuous (fun p : ℝ × ℝ ↦
      ((liftCircle L h₁ p.2 * normalFactor (liftCircle L h₁) p.2) /
        (liftCircle L h₀ p.2 * normalFactor (liftCircle L h₀) p.2)) •
        capillaryLoad 1 h₁ (periodicWallPoint h₁ p)) :=
    (hRatCont.comp continuous_snd).smul
      (continuousOn_univ.mp (continuousOn_wallPullback_capillary 1 hh₁ hp₁))
  have hPerRat : Function.Periodic (fun z ↦
      (liftCircle L h₁ z * normalFactor (liftCircle L h₁) z) /
        (liftCircle L h₀ z * normalFactor (liftCircle L h₀) z)) L := by
    intro z
    simp only [normalFactor]
    rw [liftCircle_periodic h₁ z, liftCircle_periodic h₀ z,
      periodic_deriv (liftCircle_periodic h₁) z, periodic_deriv (liftCircle_periodic h₀) z]
  obtain ⟨zR, _, hzR⟩ := isCompact_Icc.exists_isMaxOn ⟨0, le_rfl, hL.le⟩ hRatCont.continuousOn
  obtain ⟨zK, _, hzK⟩ := isCompact_Icc.exists_isMaxOn ⟨0, le_rfl, hL.le⟩
    (continuous_curvature hh₁ hp₁).abs.continuousOn
  let MR : ℝ := max ((liftCircle L h₁ zR * normalFactor (liftCircle L h₁) zR) /
      (liftCircle L h₀ zR * normalFactor (liftCircle L h₀) zR)) 0
  let MK : ℝ := max |curvature h₁ zK| 0
  refine MemLp.of_bound hBC'.aestronglyMeasurable (MR * MK) (ae_of_all _ fun p ↦ ?_)
  have hB1 : |(liftCircle L h₁ p.2 * normalFactor (liftCircle L h₁) p.2) /
      (liftCircle L h₀ p.2 * normalFactor (liftCircle L h₀) p.2)| ≤ MR := by
    obtain ⟨y, hy, hEq⟩ := periodic_range_eq_Icc hL hPerRat p.2
    have hRatPos : 0 < (liftCircle L h₁ y * normalFactor (liftCircle L h₁) y) /
        (liftCircle L h₀ y * normalFactor (liftCircle L h₀) y) :=
      div_pos (mul_pos (hp₁ _) (normalFactor_pos _ _)) (mul_pos (hp₀ _) (normalFactor_pos _ _))
    rw [hEq, abs_of_pos hRatPos]
    exact (hzR hy).trans (le_max_left _ _)
  have hB2 : ‖capillaryLoad 1 h₁ (periodicWallPoint h₁ p)‖ ≤ MK := by
    have hCapEq : capillaryLoad 1 h₁ (periodicWallPoint h₁ p) =
        (-1 * curvature h₁ p.2) • wallNormal (liftCircle L h₁) p.1 p.2 := by
      change liftField L (capillaryLoad 1 h₁) (wallParam (liftCircle L h₁) p.1 p.2) = _
      rw [liftField_capillaryLoad]
      have hZ : wallParam (liftCircle L h₁) p.1 p.2 2 = p.2 := rfl
      have hWP : (periodicProjection L (wallParam (liftCircle L h₁) p.1 p.2)).1 =
          WithLp.toLp 2 ![liftCircle L h₁ p.2 * Real.cos p.1,
            liftCircle L h₁ p.2 * Real.sin p.1] := by
        ext i; fin_cases i <;> rfl
      rw [hZ, hWP, ← wallNormal_liftCircle h₁ (hp₁ _) p.1]
    have hWNorm1 : ‖wallNormal (liftCircle L h₁) p.1 p.2‖ = 1 :=
      norm_eq_one_of_sq_eq_one _ (wallNormal_norm_sq (liftCircle L h₁) p.1 p.2)
    rw [hCapEq, norm_smul, Real.norm_eq_abs, neg_mul, abs_neg, one_mul, hWNorm1, mul_one]
    obtain ⟨y, hy, hEq⟩ := periodic_range_eq_Icc hL (curvature_periodic h₁) p.2
    rw [hEq]
    exact (hzK hy).trans (le_max_left _ _)
  rw [norm_smul, Real.norm_eq_abs]
  exact mul_le_mul hB1 hB2 (norm_nonneg _) (le_max_right _ _)

private theorem pulled_weak_identity_smooth {L : ℝ} [Fact (0 < L)]
    {h₀ h₁ : AddCircle L → ℝ} (hh₀ : ContDiff ℝ 2 (liftCircle L h₀))
    (hh₁ : ContDiff ℝ 2 (liftCircle L h₁)) (hp₀ : ∀ z, 0 < h₀ z) (hp₁ : ∀ z, 0 < h₁ z)
    {u₁ : Velocity L} {p₁ : Pressure L} (hs₁ : ClassicalStokes 1 1 h₁ u₁ p₁)
    (U : fixedVelocity (actualOrthogonalAveraging (continuous_coinduced_dom.mpr hh₀.continuous)).toPeriodicAveraging)
    (P : fixedPressure (actualOrthogonalAveraging (continuous_coinduced_dom.mpr hh₀.continuous)).toPeriodicAveraging)
    (hGU_ae :
      (fun x : Cartesian ↦ gradientOperator (liftField L ((U : periodicH1Graph (continuous_coinduced_dom.mpr hh₀.continuous)) :
        PeriodicSobolevJet h₀).snd x)) =ᵐ[volume.restrict (fundamentalTube h₀)]
      fderiv ℝ (liftField L (u₁ ∘ relPeriodic h₁ h₀)))
    (hP_fund : liftField L (P : PeriodicSourceLp h₀) =ᵐ[volume.restrict (fundamentalTube h₀)]
      liftField L (p₁ ∘ relPeriodic h₁ h₀)) :
    let a := radialRatio h₁ h₀
    let J := inverseDifferential 1 a
    let B_wall : ℝ × ℝ → Cartesian := fun p ↦
      ((liftCircle L h₁ p.2 * normalFactor (liftCircle L h₁) p.2) /
        (liftCircle L h₀ p.2 * normalFactor (liftCircle L h₀) p.2)) •
        capillaryLoad 1 h₁ (periodicWallPoint h₁ p)
    ∀ (ψ : PeriodicSpace L → Cartesian), ContDiff ℝ (⊤ : ℕ∞) (liftField L ψ) →
      (∫ x in fundamentalTube h₀,
          frobeniusPairing
            ((a (x 2) ^ 2) • (stress 1 (liftField L (P : PeriodicSourceLp h₀) x)
              ((gradientOperator (liftField L ((U : periodicH1Graph (continuous_coinduced_dom.mpr hh₀.continuous)) :
                PeriodicSobolevJet h₀).snd x)).comp (J x))).comp (J x).adjoint)
            (fderiv ℝ (liftField L ψ) x)) =
        ∫ p, ⟪B_wall p, ψ (periodicWallPoint h₀ p)⟫_ℝ ∂periodicWallMeasure h₀ := by
  intro a J B_wall ψ hψ
  have hc₀ : Continuous h₀ := continuous_coinduced_dom.mpr hh₀.continuous
  have hh₀1 : ContDiff ℝ 1 (liftCircle L h₀) := hh₀.of_le (by norm_num)
  have hc₁ : Continuous h₁ := continuous_coinduced_dom.mpr hh₁.continuous
  have hh₁1 : ContDiff ℝ 1 (liftCircle L h₁) := hh₁.of_le (by norm_num)
  have ha2 : ContDiff ℝ 2 a := radialRatio_contDiff hh₁ hh₀ hp₀
  have ha1 : ContDiff ℝ 1 a := ha2.of_le (by norm_num)
  have haPos : ∀ z, 0 < a z := radialRatio_pos hp₁ hp₀
  let Θ := graphChart one_pos ha1.continuous haPos
  let uTil : Velocity L := u₁ ∘ relPeriodic h₁ h₀
  let pTil : Pressure L := p₁ ∘ relPeriodic h₁ h₀
  have hLiftU : liftField L uTil = liftField L u₁ ∘ Θ := by
    funext x
    change u₁ (relPeriodic h₁ h₀ (periodicProjection L x)) = u₁ (periodicProjection L (Θ x))
    rw [relPeriodic_projection ha1.continuous haPos x]
  have hLiftP : liftField L pTil = liftField L p₁ ∘ Θ := by
    funext x
    change p₁ (relPeriodic h₁ h₀ (periodicProjection L x)) = p₁ (periodicProjection L (Θ x))
    rw [relPeriodic_projection ha1.continuous haPos x]
  have hΘInv1 : ContDiff ℝ 1 Θ.symm := graphChart_symm_contDiff one_pos ha1 haPos
  have hMapTube : MapsTo Θ (liftedTube h₀) (liftedTube h₁) :=
    fun x hx ↦ (graphChart_mem_liftedTube_iff ha1.continuous hp₁ hp₀ x).2 hx
  have hOpen1 : IsOpen (liftedTube h₁) := isOpen_liftedTube hc₁
  let ψ₁ : PeriodicSpace L → Cartesian := ψ ∘ relPeriodic h₀ h₁
  have hLiftΨ₁ : liftField L ψ₁ = liftField L ψ ∘ Θ.symm := by
    funext y
    change ψ (relPeriodic h₀ h₁ (periodicProjection L y)) = ψ (periodicProjection L (Θ.symm y))
    rw [relPeriodic_symm_projection ha1.continuous haPos y]
  have hψ₁1 : ContDiffOn ℝ 1 (liftField L ψ₁) (liftedClosedTube h₁) := by
    rw [hLiftΨ₁]
    exact ((hψ.of_le (by norm_num)).comp hΘInv1).contDiffOn
  have hIBP := stress_ibp_on_fundamentalTube hh₁ hp₁ 1 hs₁.velocityInterior
    hs₁.velocityClosure hs₁.pressureInterior hs₁.pressureClosure
    (d := (0 : Pressure L)) (contDiffOn_const (c := (0 : ℝ)))
    (continuousOn_const (c := (0 : Cartesian)))
    (fun x _ ↦ by
      change gradientWithin (fun _ ↦ (0 : ℝ)) (liftedTube h₁) x = 0
      unfold gradientWithin; simp)
    (f_tot := (0 : Velocity L)) (continuousOn_const (c := (0 : Cartesian)))
    (fun x hx ↦ by
      change (-1 : ℝ) • InnerProductSpace.laplacianWithin (liftField L u₁) (liftedTube h₁) x +
        gradientWithin (liftField L p₁) (liftedTube h₁) x = 0
      exact hs₁.momentum x hx)
    (fun x hx ↦ by change divergenceOf (fderivWithin ℝ (liftField L u₁) (liftedTube h₁) x) = 0
                   exact hs₁.incompressible x hx)
    (continuousOn_wallPullback_capillary 1 hh₁ hp₁)
    (fun x hx ↦ by
      dsimp only
      rw [liftField_capillaryLoad]
      exact hs₁.traction x hx)
    hψ₁1
  have hV0 : liftField L (0 : Velocity L) = 0 := rfl
  simp only [hV0, Pi.zero_apply, smul_zero, sub_zero, inner_zero_left, integral_zero,
    zero_add] at hIBP
  have hImgFT : Θ '' fundamentalTube h₀ = fundamentalTube h₁ :=
    graphChart_image_fundamentalTube ha1.continuous hp₁ hp₀
  have hLHS_ch :
      (∫ y in fundamentalTube h₁,
          frobeniusPairing (stress 1 (liftField L p₁ y) (fderivWithin ℝ (liftField L u₁) (liftedTube h₁) y))
            (fderivWithin ℝ (liftField L ψ₁) (liftedTube h₁) y)) =
        ∫ x in fundamentalTube h₀,
          frobeniusPairing
            ((a (x 2) ^ 2) • (stress 1 (liftField L (P : PeriodicSourceLp h₀) x)
              ((gradientOperator (liftField L ((U : periodicH1Graph (continuous_coinduced_dom.mpr hh₀.continuous)) :
                PeriodicSobolevJet h₀).snd x)).comp (J x))).comp (J x).adjoint)
            (fderiv ℝ (liftField L ψ) x) := by
    rw [← hImgFT, integral_graphChart one_pos ha1 haPos (measurableSet_fundamentalTube hc₀)]
    refine setIntegral_congr_ae (measurableSet_fundamentalTube hc₀) ?_
    rw [← ae_restrict_iff' (measurableSet_fundamentalTube hc₀)]
    filter_upwards [hP_fund, hGU_ae, ae_restrict_mem (measurableSet_fundamentalTube hc₀)]
      with x hxP hxG hxFT
    have hxT0 : x ∈ liftedTube h₀ := hxFT.1
    have hΘxT1 : Θ x ∈ liftedTube h₁ := hMapTube hxT0
    have hDiffU1 : DifferentiableAt ℝ (liftField L u₁) (Θ x) :=
      (hs₁.velocityInterior.contDiffAt (hOpen1.mem_nhds hΘxT1)).differentiableAt (by simp)
    have hDiffΨ₁ : DifferentiableAt ℝ (liftField L ψ₁) (Θ x) := by
      rw [hLiftΨ₁]
      exact ((hψ.of_le (by norm_num)).comp hΘInv1).differentiable one_ne_zero (Θ x)
    have hDu₁ : fderivWithin ℝ (liftField L u₁) (liftedTube h₁) (Θ x) =
        (fderiv ℝ (liftField L uTil) x).comp (J x) := by
      rw [fderivWithin_of_isOpen hOpen1 hΘxT1, ← fderiv_pullback_comp_inverse one_pos ha1 haPos hDiffU1,
        hLiftU]
    have hDψ₁ : fderivWithin ℝ (liftField L ψ₁) (liftedTube h₁) (Θ x) =
        (fderiv ℝ (liftField L ψ) x).comp (J x) := by
      rw [fderivWithin_of_isOpen hOpen1 hΘxT1, ← fderiv_pullback_comp_inverse one_pos ha1 haPos hDiffΨ₁]
      congr 2
      funext z
      change liftField L ψ₁ (Θ z) = liftField L ψ z
      rw [hLiftΨ₁, Function.comp_apply, Θ.symm_apply_apply]
    have hpEq : liftField L p₁ (Θ x) = liftField L (P : PeriodicSourceLp h₀) x := by
      rw [hxP, hLiftP]; rfl
    have hG_eq : fderiv ℝ (liftField L uTil) x =
        gradientOperator (liftField L ((U : periodicH1Graph (continuous_coinduced_dom.mpr hh₀.continuous)) :
          PeriodicSobolevJet h₀).snd x) := hxG.symm
    rw [div_one, hDu₁, hDψ₁, hpEq, hG_eq, ← frobenius_comp_adjoint, ← frobenius_smul]
  have hRHS_ch :
      tubeWallPairing L h₁ (liftField L (capillaryLoad 1 h₁)) (liftField L ψ₁) =
        ∫ p, ⟪B_wall p, ψ (periodicWallPoint h₀ p)⟫_ℝ ∂periodicWallMeasure h₀ := by
    have hψ₁Wall : ContinuousOn (fun p : ℝ × ℝ ↦
        liftField L ψ₁ (wallParam (liftCircle L h₁) p.1 p.2))
        (Icc 0 (2 * Real.pi) ×ˢ Icc 0 L) := by
      have hContW : Continuous (fun p : ℝ × ℝ ↦ wallParam (liftCircle L h₁) p.1 p.2) := by
        refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 ↦ ℝ)).comp (continuous_pi fun i ↦ ?_)
        fin_cases i
        · exact (hh₁1.continuous.comp continuous_snd).mul (Real.continuous_cos.comp continuous_fst)
        · exact (hh₁1.continuous.comp continuous_snd).mul (Real.continuous_sin.comp continuous_fst)
        · exact continuous_snd
      exact (hψ₁1.continuousOn.comp hContW.continuousOn fun p _ ↦ by
        rw [mem_liftedClosedTube_iff_definingFunction_le hc₁ hp₁]
        change (liftCircle L h₁ p.2 * Real.cos p.1) ^ 2 +
            (liftCircle L h₁ p.2 * Real.sin p.1) ^ 2 - liftCircle L h₁ p.2 ^ 2 ≤ 0
        nlinarith [Real.cos_sq_add_sin_sq p.1])
    rw [tubeWallPairing_eq_integral_periodicWallMeasure (fun z ↦ (hp₁ z).le)
      ((continuousOn_wallPullback_capillary 1 hh₁ hp₁).mono (subset_univ _))
      hψ₁Wall hh₁1.continuous hh₁1.continuous_deriv_one]
    have hΨ₁Point (p : ℝ × ℝ) :
        ψ₁ (periodicWallPoint h₁ p) = ψ (periodicWallPoint h₀ p) := by
      change ψ (relPeriodic h₀ h₁ (periodicProjection L (wallParam (liftCircle L h₁) p.1 p.2))) =
        ψ (periodicProjection L (wallParam (liftCircle L h₀) p.1 p.2))
      congr 1
      apply Prod.ext
      · have hH1ne : liftCircle L h₁ p.2 ≠ 0 := (hp₁ (p.2 : AddCircle L)).ne'
        ext i; fin_cases i
        · change (liftCircle L h₀ p.2 / liftCircle L h₁ p.2) *
              (liftCircle L h₁ p.2 * Real.cos p.1) = liftCircle L h₀ p.2 * Real.cos p.1
          rw [show (liftCircle L h₀ p.2 / liftCircle L h₁ p.2) * (liftCircle L h₁ p.2 * Real.cos p.1) =
            liftCircle L h₀ p.2 * Real.cos p.1 * (liftCircle L h₁ p.2 / liftCircle L h₁ p.2) by ring,
            div_self hH1ne, mul_one]
        · change (liftCircle L h₀ p.2 / liftCircle L h₁ p.2) *
              (liftCircle L h₁ p.2 * Real.sin p.1) = liftCircle L h₀ p.2 * Real.sin p.1
          rw [show (liftCircle L h₀ p.2 / liftCircle L h₁ p.2) * (liftCircle L h₁ p.2 * Real.sin p.1) =
            liftCircle L h₀ p.2 * Real.sin p.1 * (liftCircle L h₁ p.2 / liftCircle L h₁ p.2) by ring,
            div_self hH1ne, mul_one]
      · rfl
    simp_rw [hΨ₁Point]
    have hContF : ContinuousOn (fun p : ℝ × ℝ ↦
        ⟪capillaryLoad 1 h₁ (periodicWallPoint h₁ p), ψ (periodicWallPoint h₀ p)⟫_ℝ)
        (Icc 0 (2 * Real.pi) ×ˢ Icc 0 L) := by
      have hC1 : Continuous (fun p : ℝ × ℝ ↦ capillaryLoad 1 h₁ (periodicWallPoint h₁ p)) :=
        continuousOn_univ.mp (continuousOn_wallPullback_capillary 1 hh₁ hp₁)
      have hC2 : Continuous (fun p : ℝ × ℝ ↦ ψ (periodicWallPoint h₀ p)) := by
        change Continuous (fun p : ℝ × ℝ ↦ liftField L ψ (wallParam (liftCircle L h₀) p.1 p.2))
        refine hψ.continuous.comp ((PiLp.continuous_toLp 2 (fun _ : Fin 3 ↦ ℝ)).comp
          (continuous_pi fun i ↦ ?_))
        fin_cases i
        · exact (hh₀1.continuous.comp continuous_snd).mul (Real.continuous_cos.comp continuous_fst)
        · exact (hh₀1.continuous.comp continuous_snd).mul (Real.continuous_sin.comp continuous_fst)
        · exact continuous_snd
      exact (hC1.inner hC2).continuousOn
    rw [wallDensity_ratio_identity hh₀1 hh₁1 hp₀ hp₁ hContF]
    refine integral_congr_ae (ae_of_all _ fun p ↦ ?_)
    simp only [B_wall, real_inner_smul_left]
  exact hLHS_ch.symm.trans (hIBP.trans hRHS_ch)

private theorem pulled_weak_identity_dense_bulk {L : ℝ} [Fact (0 < L)] {h₀ : AddCircle L → ℝ}
    (hc₀ : Continuous h₀)
    (hPres0 : MeasurePreserving (periodicProjection L)
      (volume.restrict (fundamentalTube h₀)) (volume.restrict (tube h₀)))
    (S_tens : Cartesian → Tensor)
    (hS_memLp : MemLp (fun x ↦ cartesianFrobenius (S_tens x)) 2 (volume.restrict (fundamentalTube h₀)))
    (v vψ0 : periodicH1Graph hc₀) (ψ : PeriodicSpace L → Cartesian) {ε : ℝ}
    (hvψ0_norm : ‖vψ0 - v‖ < ε)
    (hvψ_snd0 : ∀ᵐ x ∂volume.restrict (fundamentalTube h₀),
      gradientOperator (liftField L (vψ0 : PeriodicSobolevJet h₀).snd x) = fderiv ℝ (liftField L ψ) x) :
    |(∫ x in fundamentalTube h₀, frobeniusPairing (S_tens x) (fderiv ℝ (liftField L ψ) x)) -
      (∫ x in fundamentalTube h₀,
        frobeniusPairing (S_tens x) (gradientOperator (liftField L (v : PeriodicSobolevJet h₀).snd x)))| ≤
        ‖hS_memLp.toLp (fun x ↦ cartesianFrobenius (S_tens x))‖ * ε := by
  let S_lp := hS_memLp.toLp (fun x ↦ cartesianFrobenius (S_tens x))
  let G_v : Cartesian → Tensor := fun x ↦
    gradientOperator (liftField L (v : PeriodicSobolevJet h₀).snd x)
  let G_v_lp := Lp.compMeasurePreserving (periodicProjection L) hPres0
    ((v : PeriodicSobolevJet h₀).snd)
  let d_jet : PeriodicSobolevJet h₀ := ((vψ0 - v : periodicH1Graph hc₀) : PeriodicSobolevJet h₀)
  have hBulkDiff :
      (∫ x in fundamentalTube h₀, frobeniusPairing (S_tens x) (fderiv ℝ (liftField L ψ) x)) -
        (∫ x in fundamentalTube h₀, frobeniusPairing (S_tens x) (G_v x)) =
      ∫ x in fundamentalTube h₀, ⟪S_lp x, liftField L d_jet.snd x⟫_ℝ := by
    let Gψ_lp := Lp.compMeasurePreserving (periodicProjection L) hPres0
      ((vψ0 : PeriodicSobolevJet h₀).snd)
    have hInt1 : IntegrableOn (fun x ↦ ⟪S_lp x, Gψ_lp x⟫_ℝ) (fundamentalTube h₀) volume :=
      MeasureTheory.L2.integrable_inner (𝕜 := ℝ) S_lp Gψ_lp
    have hInt2 : IntegrableOn (fun x ↦ ⟪S_lp x, G_v_lp x⟫_ℝ) (fundamentalTube h₀) volume :=
      MeasureTheory.L2.integrable_inner (𝕜 := ℝ) S_lp G_v_lp
    have hEq1 : (∫ x in fundamentalTube h₀, frobeniusPairing (S_tens x) (fderiv ℝ (liftField L ψ) x)) =
        ∫ x in fundamentalTube h₀, ⟪S_lp x, Gψ_lp x⟫_ℝ := by
      refine setIntegral_congr_ae (measurableSet_fundamentalTube hc₀) ?_
      rw [← ae_restrict_iff' (measurableSet_fundamentalTube hc₀)]
      filter_upwards [hS_memLp.coeFn_toLp, hvψ_snd0,
        Lp.coeFn_compMeasurePreserving (vψ0 : PeriodicSobolevJet h₀).snd hPres0] with x hxS hxG hxLp
      dsimp only [Gψ_lp]
      have hLpEq : Gψ_lp x =
          cartesianFrobenius (gradientOperator (liftField L (vψ0 : PeriodicSobolevJet h₀).snd x)) :=
        hxLp.trans (cartesianFrobenius_gradientOperator _).symm
      rw [hxS, hLpEq, hxG, frobeniusInner_eq_pairing]
    have hEq2 : (∫ x in fundamentalTube h₀, frobeniusPairing (S_tens x) (G_v x)) =
        ∫ x in fundamentalTube h₀, ⟪S_lp x, G_v_lp x⟫_ℝ := by
      refine setIntegral_congr_ae (measurableSet_fundamentalTube hc₀) ?_
      rw [← ae_restrict_iff' (measurableSet_fundamentalTube hc₀)]
      filter_upwards [hS_memLp.coeFn_toLp,
        Lp.coeFn_compMeasurePreserving (v : PeriodicSobolevJet h₀).snd hPres0] with x hxS hxLp
      dsimp only [G_v_lp]
      rw [hxS, hxLp, ← frobeniusInner_eq_pairing]
      dsimp only [G_v]
      rw [cartesianFrobenius_gradientOperator]
      rfl
    have hSubInt :
        (∫ x in fundamentalTube h₀, frobeniusPairing (S_tens x) (fderiv ℝ (liftField L ψ) x)) -
          (∫ x in fundamentalTube h₀, frobeniusPairing (S_tens x) (G_v x)) =
        ∫ x in fundamentalTube h₀, ⟪S_lp x, Gψ_lp x⟫_ℝ - ⟪S_lp x, G_v_lp x⟫_ℝ :=
      (congrArg₂ (· - ·) hEq1 hEq2).trans (integral_sub hInt1 hInt2).symm
    rw [hSubInt]
    refine setIntegral_congr_ae (measurableSet_fundamentalTube hc₀) ?_
    rw [← ae_restrict_iff' (measurableSet_fundamentalTube hc₀)]
    filter_upwards [Lp.coeFn_compMeasurePreserving (vψ0 : PeriodicSobolevJet h₀).snd hPres0,
      Lp.coeFn_compMeasurePreserving (v : PeriodicSobolevJet h₀).snd hPres0,
      hPres0.quasiMeasurePreserving.tendsto_ae.eventually
        (Lp.coeFn_sub (vψ0 : PeriodicSobolevJet h₀).snd (v : PeriodicSobolevJet h₀).snd)]
      with x hx1 hx2 hxSub
    dsimp only [Gψ_lp, G_v_lp]
    have hSubPt : liftField L (vψ0 : PeriodicSobolevJet h₀).snd x -
        liftField L (v : PeriodicSobolevJet h₀).snd x =
        liftField L d_jet.snd x :=
      hxSub.symm
    have hSubIn : ⟪S_lp x, liftField L (vψ0 : PeriodicSobolevJet h₀).snd x -
          liftField L (v : PeriodicSobolevJet h₀).snd x⟫_ℝ =
        ⟪S_lp x, liftField L (vψ0 : PeriodicSobolevJet h₀).snd x⟫_ℝ -
          ⟪S_lp x, liftField L (v : PeriodicSobolevJet h₀).snd x⟫_ℝ :=
      inner_sub_right _ _ _
    rw [hx1, hx2]
    exact hSubIn.symm.trans (congrArg (fun z : FrobeniusGradient ↦ ⟪S_lp x, z⟫_ℝ) hSubPt)
  let Gdiff_lp := Lp.compMeasurePreserving (periodicProjection L) hPres0 d_jet.snd
  have hEqIn : (∫ x in fundamentalTube h₀, ⟪S_lp x, liftField L d_jet.snd x⟫_ℝ) =
      ⟪S_lp, Gdiff_lp⟫_ℝ := by
    rw [L2.inner_def]
    refine setIntegral_congr_ae (measurableSet_fundamentalTube hc₀) ?_
    rw [← ae_restrict_iff' (measurableSet_fundamentalTube hc₀)]
    filter_upwards [Lp.coeFn_compMeasurePreserving d_jet.snd hPres0] with x hx
    exact congrArg (fun z : FrobeniusGradient ↦ ⟪S_lp x, z⟫_ℝ) (by dsimp only [Gdiff_lp]; exact hx.symm)
  rw [hBulkDiff, hEqIn]
  have hCS := abs_real_inner_le_norm S_lp Gdiff_lp
  have hGnorm : ‖Gdiff_lp‖ ≤ ‖vψ0 - v‖ := by
    have hNormEq : ‖Gdiff_lp‖ = ‖d_jet.snd‖ := Lp.norm_compMeasurePreserving d_jet.snd hPres0
    have hSq := WithLp.prod_norm_sq_eq_of_L2 d_jet
    have hSndLe : ‖d_jet.snd‖ ^ 2 ≤ ‖d_jet‖ ^ 2 := by
      linarith [sq_nonneg ‖d_jet.fst‖, hSq]
    exact hNormEq.le.trans ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hSndLe)
  exact hCS.trans (mul_le_mul_of_nonneg_left (hGnorm.trans hvψ0_norm.le) (norm_nonneg _))

private theorem pulled_weak_identity_dense_wall {L : ℝ} [Fact (0 < L)] {h₀ : AddCircle L → ℝ}
    {hc₀ : Continuous h₀} (T₀ : PeriodicWallTrace hc₀)
    (B_wall : ℝ × ℝ → Cartesian) (hb_wall_mem : MemLp B_wall 2 (periodicWallMeasure h₀))
    (ψ : PeriodicSpace L → Cartesian) (hψ1 : ContDiff ℝ 1 (liftField L ψ))
    (v vψ0 : periodicH1Graph hc₀)
    (hvψ_fst : (vψ0 : PeriodicSobolevJet h₀).fst =ᵐ[volume.restrict (tube h₀)] ψ)
    {ε : ℝ} (hvψ0_norm : ‖vψ0 - v‖ < ε) :
    |(∫ p, ⟪B_wall p, ψ (periodicWallPoint h₀ p)⟫_ℝ ∂periodicWallMeasure h₀) -
      ∫ p, ⟪B_wall p, T₀.trace v p⟫_ℝ ∂periodicWallMeasure h₀| ≤
        ‖hb_wall_mem.toLp B_wall‖ * ‖T₀.trace‖ * ε := by
  let B_lp := hb_wall_mem.toLp B_wall
  have hTrace := T₀.trace_eq_of_contDiff vψ0 ψ hψ1 hvψ_fst
  have hWallDiff :
      (∫ p, ⟪B_wall p, ψ (periodicWallPoint h₀ p)⟫_ℝ ∂periodicWallMeasure h₀) -
        ∫ p, ⟪B_wall p, T₀.trace v p⟫_ℝ ∂periodicWallMeasure h₀ =
      ∫ p, ⟪B_lp p, (T₀.trace (vψ0 - v)) p⟫_ℝ ∂periodicWallMeasure h₀ := by
    have hB_int1 : Integrable (fun p ↦ ⟪B_lp p, T₀.trace vψ0 p⟫_ℝ) (periodicWallMeasure h₀) :=
      MeasureTheory.L2.integrable_inner (𝕜 := ℝ) B_lp (T₀.trace vψ0)
    have hB_int2 : Integrable (fun p ↦ ⟪B_lp p, T₀.trace v p⟫_ℝ) (periodicWallMeasure h₀) :=
      MeasureTheory.L2.integrable_inner (𝕜 := ℝ) B_lp (T₀.trace v)
    have hEq1 : (∫ p, ⟪B_wall p, ψ (periodicWallPoint h₀ p)⟫_ℝ ∂periodicWallMeasure h₀) =
        ∫ p, ⟪B_lp p, T₀.trace vψ0 p⟫_ℝ ∂periodicWallMeasure h₀ := by
      refine integral_congr_ae ?_
      filter_upwards [hb_wall_mem.coeFn_toLp, hTrace] with p hp1 hp2
      rw [hp1, hp2]; rfl
    have hEq2 : (∫ p, ⟪B_wall p, T₀.trace v p⟫_ℝ ∂periodicWallMeasure h₀) =
        ∫ p, ⟪B_lp p, T₀.trace v p⟫_ℝ ∂periodicWallMeasure h₀ := by
      refine integral_congr_ae ?_
      filter_upwards [hb_wall_mem.coeFn_toLp] with p hp1
      rw [hp1]
    have hMapSub : T₀.trace (vψ0 - v) = T₀.trace vψ0 - T₀.trace v := T₀.trace.map_sub vψ0 v
    rw [hEq1, hEq2, hMapSub, ← integral_sub hB_int1 hB_int2]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub (T₀.trace vψ0) (T₀.trace v)] with p hp
    have hEqIn : ⟪B_lp p, (T₀.trace vψ0 - T₀.trace v) p⟫_ℝ =
        ⟪B_lp p, T₀.trace vψ0 p - T₀.trace v p⟫_ℝ :=
      congrArg (fun z : Cartesian ↦ ⟪B_lp p, z⟫_ℝ) hp
    have hIS : ⟪B_lp p, T₀.trace vψ0 p - T₀.trace v p⟫_ℝ =
        ⟪B_lp p, T₀.trace vψ0 p⟫_ℝ - ⟪B_lp p, T₀.trace v p⟫_ℝ := inner_sub_right _ _ _
    exact (hEqIn.trans hIS).symm
  rw [hWallDiff, ← L2.inner_def]
  have hCS := abs_real_inner_le_norm B_lp (T₀.trace (vψ0 - v))
  calc |⟪B_lp, T₀.trace (vψ0 - v)⟫_ℝ|
      ≤ ‖B_lp‖ * ‖T₀.trace (vψ0 - v)‖ := hCS
    _ ≤ ‖B_lp‖ * (‖T₀.trace‖ * ‖vψ0 - v‖) := mul_le_mul_of_nonneg_left
        (T₀.trace.le_opNorm (vψ0 - v)) (norm_nonneg _)
    _ ≤ ‖B_lp‖ * (‖T₀.trace‖ * ε) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hvψ0_norm.le (ContinuousLinearMap.opNorm_nonneg _)) (norm_nonneg _)
    _ = ‖B_lp‖ * ‖T₀.trace‖ * ε := by ring

private theorem pulled_weak_identity_dense_step {L : ℝ} [Fact (0 < L)] {h₀ : AddCircle L → ℝ}
    {hc₀ : Continuous h₀} (hh₀1 : ContDiff ℝ 1 (liftCircle L h₀)) (hp₀ : ∀ z, 0 < h₀ z)
    (T₀ : PeriodicWallTrace hc₀)
    (S_tens : Cartesian → Tensor) (B_wall : ℝ × ℝ → Cartesian)
    (hS_memLp : MemLp (fun x ↦ cartesianFrobenius (S_tens x)) 2 (volume.restrict (fundamentalTube h₀)))
    (hb_wall_mem : MemLp B_wall 2 (periodicWallMeasure h₀))
    (hSmooth : ∀ (ψ : PeriodicSpace L → Cartesian), ContDiff ℝ (⊤ : ℕ∞) (liftField L ψ) →
      (∫ x in fundamentalTube h₀, frobeniusPairing (S_tens x) (fderiv ℝ (liftField L ψ) x)) =
        ∫ p, ⟪B_wall p, ψ (periodicWallPoint h₀ p)⟫_ℝ ∂periodicWallMeasure h₀)
    (v : periodicH1Graph hc₀)
    (ε : ℝ) (hε : 0 < ε) :
    |(∫ x in fundamentalTube h₀,
        frobeniusPairing (S_tens x)
          (gradientOperator (liftField L (v : PeriodicSobolevJet h₀).snd x))) -
      ∫ p, ⟪B_wall p, T₀.trace v p⟫_ℝ ∂periodicWallMeasure h₀| ≤
        (‖hS_memLp.toLp (fun x ↦ cartesianFrobenius (S_tens x))‖ +
          ‖hb_wall_mem.toLp B_wall‖ * ‖T₀.trace‖) * ε := by
  have hPres0 := measurePreserving_periodicProjection_tube hc₀
  let S_lp := hS_memLp.toLp (fun x ↦ cartesianFrobenius (S_tens x))
  let B_lp := hb_wall_mem.toLp B_wall
  let G_v : Cartesian → Tensor := fun x ↦
    gradientOperator (liftField L (v : PeriodicSobolevJet h₀).snd x)
  have hSubHc : hc₀ = continuous_coinduced_dom.mpr hh₀1.continuous := Subsingleton.elim _ _
  let v' : periodicH1Graph (continuous_coinduced_dom.mpr hh₀1.continuous) :=
    ⟨v.1, hSubHc ▸ v.2⟩
  obtain ⟨ψ, hψ, vψ, hvψ_fst, hvψ_snd, hvψ_norm⟩ :=
    exists_smoothPeriodic_tendsto_periodicH1Graph hh₀1 hp₀ v' hε
  let vψ0 : periodicH1Graph hc₀ := ⟨vψ.1, hSubHc.symm ▸ vψ.2⟩
  have hvψ0_norm : ‖vψ0 - v‖ < ε := by
    change ‖vψ.1 - v.1‖ < ε
    exact hvψ_norm
  have hvψ_snd0 : ∀ᵐ x ∂volume.restrict (fundamentalTube h₀),
      gradientOperator (liftField L (vψ0 : PeriodicSobolevJet h₀).snd x) =
        fderiv ℝ (liftField L ψ) x :=
    hvψ_snd
  have hId := hSmooth ψ hψ
  have hBulkBound :
      |(∫ x in fundamentalTube h₀, frobeniusPairing (S_tens x) (fderiv ℝ (liftField L ψ) x)) -
        (∫ x in fundamentalTube h₀, frobeniusPairing (S_tens x) (G_v x))| ≤ ‖S_lp‖ * ε :=
    pulled_weak_identity_dense_bulk hc₀ hPres0 S_tens hS_memLp v vψ0 ψ hvψ0_norm hvψ_snd0
  have hWallBound :
      |(∫ p, ⟪B_wall p, ψ (periodicWallPoint h₀ p)⟫_ℝ ∂periodicWallMeasure h₀) -
        ∫ p, ⟪B_wall p, T₀.trace v p⟫_ℝ ∂periodicWallMeasure h₀| ≤ ‖B_lp‖ * ‖T₀.trace‖ * ε :=
    pulled_weak_identity_dense_wall T₀ B_wall hb_wall_mem ψ (hψ.of_le (by norm_num))
      v vψ0 hvψ_fst hvψ0_norm
  have hTri :
      |(∫ x in fundamentalTube h₀, frobeniusPairing (S_tens x) (G_v x)) -
        ∫ p, ⟪B_wall p, T₀.trace v p⟫_ℝ ∂periodicWallMeasure h₀| ≤
        |(∫ x in fundamentalTube h₀, frobeniusPairing (S_tens x) (fderiv ℝ (liftField L ψ) x)) -
          (∫ x in fundamentalTube h₀, frobeniusPairing (S_tens x) (G_v x))| +
        |(∫ p, ⟪B_wall p, ψ (periodicWallPoint h₀ p)⟫_ℝ ∂periodicWallMeasure h₀) -
          ∫ p, ⟪B_wall p, T₀.trace v p⟫_ℝ ∂periodicWallMeasure h₀| := by
    have hEqSub :
        (∫ x in fundamentalTube h₀, frobeniusPairing (S_tens x) (G_v x)) -
          ∫ p, ⟪B_wall p, T₀.trace v p⟫_ℝ ∂periodicWallMeasure h₀ =
        -((∫ x in fundamentalTube h₀, frobeniusPairing (S_tens x) (fderiv ℝ (liftField L ψ) x)) -
            (∫ x in fundamentalTube h₀, frobeniusPairing (S_tens x) (G_v x))) +
          ((∫ p, ⟪B_wall p, ψ (periodicWallPoint h₀ p)⟫_ℝ ∂periodicWallMeasure h₀) -
            ∫ p, ⟪B_wall p, T₀.trace v p⟫_ℝ ∂periodicWallMeasure h₀) := by
      linarith [hId]
    have hNegAbs := abs_neg ((∫ x in fundamentalTube h₀, frobeniusPairing (S_tens x) (fderiv ℝ (liftField L ψ) x)) -
        (∫ x in fundamentalTube h₀, frobeniusPairing (S_tens x) (G_v x)))
    calc |(∫ x in fundamentalTube h₀, frobeniusPairing (S_tens x) (G_v x)) -
            ∫ p, ⟪B_wall p, T₀.trace v p⟫_ℝ ∂periodicWallMeasure h₀|
        = |-((∫ x in fundamentalTube h₀, frobeniusPairing (S_tens x) (fderiv ℝ (liftField L ψ) x)) -
              (∫ x in fundamentalTube h₀, frobeniusPairing (S_tens x) (G_v x))) +
            ((∫ p, ⟪B_wall p, ψ (periodicWallPoint h₀ p)⟫_ℝ ∂periodicWallMeasure h₀) -
              ∫ p, ⟪B_wall p, T₀.trace v p⟫_ℝ ∂periodicWallMeasure h₀)| :=
          congrArg abs hEqSub
      _ ≤ |-((∫ x in fundamentalTube h₀, frobeniusPairing (S_tens x) (fderiv ℝ (liftField L ψ) x)) -
              (∫ x in fundamentalTube h₀, frobeniusPairing (S_tens x) (G_v x)))| +
            |(∫ p, ⟪B_wall p, ψ (periodicWallPoint h₀ p)⟫_ℝ ∂periodicWallMeasure h₀) -
              ∫ p, ⟪B_wall p, T₀.trace v p⟫_ℝ ∂periodicWallMeasure h₀| := abs_add_le _ _
      _ = |(∫ x in fundamentalTube h₀, frobeniusPairing (S_tens x) (fderiv ℝ (liftField L ψ) x)) -
              (∫ x in fundamentalTube h₀, frobeniusPairing (S_tens x) (G_v x))| +
            |(∫ p, ⟪B_wall p, ψ (periodicWallPoint h₀ p)⟫_ℝ ∂periodicWallMeasure h₀) -
              ∫ p, ⟪B_wall p, T₀.trace v p⟫_ℝ ∂periodicWallMeasure h₀| :=
          congrArg (· + |(∫ p, ⟪B_wall p, ψ (periodicWallPoint h₀ p)⟫_ℝ ∂periodicWallMeasure h₀) -
              ∫ p, ⟪B_wall p, T₀.trace v p⟫_ℝ ∂periodicWallMeasure h₀|) hNegAbs
  calc |(∫ x in fundamentalTube h₀, frobeniusPairing (S_tens x) (G_v x)) -
          ∫ p, ⟪B_wall p, T₀.trace v p⟫_ℝ ∂periodicWallMeasure h₀|
      ≤ ‖S_lp‖ * ε + ‖B_lp‖ * ‖T₀.trace‖ * ε := hTri.trans (add_le_add hBulkBound hWallBound)
    _ = (‖S_lp‖ + ‖B_lp‖ * ‖T₀.trace‖) * ε := by ring

private theorem pulled_weak_identity_dense {L : ℝ} [Fact (0 < L)] {h₀ : AddCircle L → ℝ}
    {hc₀ : Continuous h₀} (hh₀1 : ContDiff ℝ 1 (liftCircle L h₀)) (hp₀ : ∀ z, 0 < h₀ z)
    (T₀ : PeriodicWallTrace hc₀)
    (S_tens : Cartesian → Tensor) (B_wall : ℝ × ℝ → Cartesian)
    (hS_memLp : MemLp (fun x ↦ cartesianFrobenius (S_tens x)) 2 (volume.restrict (fundamentalTube h₀)))
    (hb_wall_mem : MemLp B_wall 2 (periodicWallMeasure h₀))
    (hSmooth : ∀ (ψ : PeriodicSpace L → Cartesian), ContDiff ℝ (⊤ : ℕ∞) (liftField L ψ) →
      (∫ x in fundamentalTube h₀, frobeniusPairing (S_tens x) (fderiv ℝ (liftField L ψ) x)) =
        ∫ p, ⟪B_wall p, ψ (periodicWallPoint h₀ p)⟫_ℝ ∂periodicWallMeasure h₀)
    (v : periodicH1Graph hc₀) :
    (∫ x in fundamentalTube h₀,
        frobeniusPairing (S_tens x)
          (gradientOperator (liftField L (v : PeriodicSobolevJet h₀).snd x))) =
      ∫ p, ⟪B_wall p, T₀.trace v p⟫_ℝ ∂periodicWallMeasure h₀ := by
  let S_lp := hS_memLp.toLp (fun x ↦ cartesianFrobenius (S_tens x))
  let B_lp := hb_wall_mem.toLp B_wall
  have hZero :
      (∫ x in fundamentalTube h₀,
          frobeniusPairing (S_tens x)
            (gradientOperator (liftField L (v : PeriodicSobolevJet h₀).snd x))) -
        ∫ p, ⟪B_wall p, T₀.trace v p⟫_ℝ ∂periodicWallMeasure h₀ = 0 := by
    by_contra hNe
    have hPos : 0 < |(∫ x in fundamentalTube h₀,
          frobeniusPairing (S_tens x)
            (gradientOperator (liftField L (v : PeriodicSobolevJet h₀).snd x))) -
        ∫ p, ⟪B_wall p, T₀.trace v p⟫_ℝ ∂periodicWallMeasure h₀| := abs_pos.mpr hNe
    let M := ‖S_lp‖ + ‖B_lp‖ * ‖T₀.trace‖ + 1
    have hM : 0 < M := by
      dsimp only [M]
      linarith [norm_nonneg S_lp, mul_nonneg (norm_nonneg B_lp) (ContinuousLinearMap.opNorm_nonneg T₀.trace)]
    have hBound := pulled_weak_identity_dense_step hh₀1 hp₀ T₀ S_tens B_wall hS_memLp hb_wall_mem hSmooth v
      (|_| / (2 * M)) (div_pos hPos (mul_pos two_pos hM))
    have hCoef : (‖S_lp‖ + ‖B_lp‖ * ‖T₀.trace‖) / (2 * M) < 1 := by
      rw [div_lt_one (mul_pos two_pos hM)]; dsimp only [M]
      linarith [norm_nonneg S_lp, mul_nonneg (norm_nonneg B_lp) (ContinuousLinearMap.opNorm_nonneg T₀.trace)]
    have hProdLt :
        ((‖S_lp‖ + ‖B_lp‖ * ‖T₀.trace‖) / (2 * M)) *
          |(∫ x in fundamentalTube h₀,
              frobeniusPairing (S_tens x)
                (gradientOperator (liftField L (v : PeriodicSobolevJet h₀).snd x))) -
            ∫ p, ⟪B_wall p, T₀.trace v p⟫_ℝ ∂periodicWallMeasure h₀| <
          |(∫ x in fundamentalTube h₀,
              frobeniusPairing (S_tens x)
                (gradientOperator (liftField L (v : PeriodicSobolevJet h₀).snd x))) -
            ∫ p, ⟪B_wall p, T₀.trace v p⟫_ℝ ∂periodicWallMeasure h₀| := by
      simpa [one_mul] using mul_lt_mul_of_pos_right hCoef hPos
    linarith [show (‖S_lp‖ + ‖B_lp‖ * ‖T₀.trace‖) *
        (|(∫ x in fundamentalTube h₀,
            frobeniusPairing (S_tens x)
              (gradientOperator (liftField L (v : PeriodicSobolevJet h₀).snd x))) -
          ∫ p, ⟪B_wall p, T₀.trace v p⟫_ℝ ∂periodicWallMeasure h₀| / (2 * M)) =
        ((‖S_lp‖ + ‖B_lp‖ * ‖T₀.trace‖) / (2 * M)) *
          |(∫ x in fundamentalTube h₀,
              frobeniusPairing (S_tens x)
                (gradientOperator (liftField L (v : PeriodicSobolevJet h₀).snd x))) -
            ∫ p, ⟪B_wall p, T₀.trace v p⟫_ℝ ∂periodicWallMeasure h₀| from by ring]
  exact sub_eq_zero.mp hZero

private theorem pulled_weak_identity {L : ℝ} [Fact (0 < L)]
    {h₀ h₁ : AddCircle L → ℝ} (hh₀ : ContDiff ℝ 2 (liftCircle L h₀))
    (hh₁ : ContDiff ℝ 2 (liftCircle L h₁)) (hp₀ : ∀ z, 0 < h₀ z) (hp₁ : ∀ z, 0 < h₁ z)
    {u₁ : Velocity L} {p₁ : Pressure L} (hs₁ : ClassicalStokes 1 1 h₁ u₁ p₁)
    (U : fixedVelocity (actualOrthogonalAveraging (continuous_coinduced_dom.mpr hh₀.continuous)).toPeriodicAveraging)
    (P : fixedPressure (actualOrthogonalAveraging (continuous_coinduced_dom.mpr hh₀.continuous)).toPeriodicAveraging)
    (hU_snd : ∀ᵐ x ∂volume.restrict (fundamentalTube h₀),
      gradientOperator (liftField L ((U : periodicH1Graph (continuous_coinduced_dom.mpr hh₀.continuous)) :
        PeriodicSobolevJet h₀).snd x) =
      fderivWithin ℝ (liftField L (u₁ ∘ relPeriodic h₁ h₀)) (liftedClosedTube h₀) x)
    (hP_ae : ⇑(P : PeriodicSourceLp h₀) =ᵐ[volume.restrict (tube h₀)] (p₁ ∘ relPeriodic h₁ h₀)) :
    let hc₀ := continuous_coinduced_dom.mpr hh₀.continuous
    let hh₀1 : ContDiff ℝ 1 (liftCircle L h₀) := hh₀.of_le (by norm_num)
    let a := radialRatio h₁ h₀
    let J := inverseDifferential 1 a
    let T₀ := periodicWallTrace hc₀ hh₀1 hp₀
    ∀ v : periodicH1Graph hc₀,
      (∫ x in fundamentalTube h₀,
          frobeniusPairing
            ((a (x 2) ^ 2) • (stress 1 (liftField L (P : PeriodicSourceLp h₀) x)
              ((gradientOperator (liftField L ((U : periodicH1Graph hc₀) :
                PeriodicSobolevJet h₀).snd x)).comp (J x))).comp (J x).adjoint)
            (gradientOperator (liftField L (v : PeriodicSobolevJet h₀).snd x))) =
        ∫ p, ⟪((liftCircle L h₁ p.2 * normalFactor (liftCircle L h₁) p.2) /
            (liftCircle L h₀ p.2 * normalFactor (liftCircle L h₀) p.2)) •
              capillaryLoad 1 h₁ (periodicWallPoint h₁ p),
            T₀.trace v p⟫_ℝ ∂periodicWallMeasure h₀ := by
  intro hc₀ hh₀1 a J T₀ v
  have hL : (0 : ℝ) < L := Fact.out
  have hc₁ : Continuous h₁ := continuous_coinduced_dom.mpr hh₁.continuous
  have hh₁1 : ContDiff ℝ 1 (liftCircle L h₁) := hh₁.of_le (by norm_num)
  have ha2 : ContDiff ℝ 2 a := radialRatio_contDiff hh₁ hh₀ hp₀
  have ha1 : ContDiff ℝ 1 a := ha2.of_le (by norm_num)
  have haPos : ∀ z, 0 < a z := radialRatio_pos hp₁ hp₀
  let Θ := graphChart one_pos ha1.continuous haPos
  let uTil : Velocity L := u₁ ∘ relPeriodic h₁ h₀
  let pTil : Pressure L := p₁ ∘ relPeriodic h₁ h₀
  have hLiftU : liftField L uTil = liftField L u₁ ∘ Θ := by
    funext x
    change u₁ (relPeriodic h₁ h₀ (periodicProjection L x)) = u₁ (periodicProjection L (Θ x))
    rw [relPeriodic_projection ha1.continuous haPos x]
  have hLiftP : liftField L pTil = liftField L p₁ ∘ Θ := by
    funext x
    change p₁ (relPeriodic h₁ h₀ (periodicProjection L x)) = p₁ (periodicProjection L (Θ x))
    rw [relPeriodic_projection ha1.continuous haPos x]
  have hΘInv1 : ContDiff ℝ 1 Θ.symm := graphChart_symm_contDiff one_pos ha1 haPos
  have hMapTube : MapsTo Θ (liftedTube h₀) (liftedTube h₁) :=
    fun x hx ↦ (graphChart_mem_liftedTube_iff ha1.continuous hp₁ hp₀ x).2 hx
  have huTilCont2 : ContDiffOn ℝ 2 (liftField L uTil) (liftedTube h₀) := by
    rw [hLiftU]
    exact hs₁.velocityInterior.comp (contDiff_radialMap (ha2.div_const 1)).contDiffOn hMapTube
  have hOpen0 : IsOpen (liftedTube h₀) := isOpen_liftedTube hc₀
  have hOpen1 : IsOpen (liftedTube h₁) := isOpen_liftedTube hc₁
  have hPres0 := measurePreserving_periodicProjection_tube hc₀
  have hP_fund : liftField L (P : PeriodicSourceLp h₀) =ᵐ[volume.restrict (fundamentalTube h₀)]
      liftField L pTil := hPres0.quasiMeasurePreserving.tendsto_ae.eventually hP_ae
  let G_U : Cartesian → Tensor := fun x ↦
    gradientOperator (liftField L ((U : periodicH1Graph hc₀) : PeriodicSobolevJet h₀).snd x)
  have hGU_ae : G_U =ᵐ[volume.restrict (fundamentalTube h₀)] fderiv ℝ (liftField L uTil) := by
    filter_upwards [hU_snd, ae_restrict_mem (measurableSet_fundamentalTube hc₀)] with x hx hFT
    dsimp only [G_U]
    rw [hx]
    have hDiffAt : ContDiffAt ℝ 2 (liftField L uTil) x := huTilCont2.contDiffAt (hOpen0.mem_nhds hFT.1)
    have hUnique := uniqueDiffOn_liftedClosedTube hc₀ hp₀ (hh₀1.differentiable one_ne_zero)
    exact ((hDiffAt.differentiableAt (by simp)).hasFDerivAt.hasFDerivWithinAt).fderivWithin
      (hUnique x (subset_closure hFT.1))
  let B_wall : ℝ × ℝ → Cartesian := fun p ↦
    ((liftCircle L h₁ p.2 * normalFactor (liftCircle L h₁) p.2) /
      (liftCircle L h₀ p.2 * normalFactor (liftCircle L h₀) p.2)) •
      capillaryLoad 1 h₁ (periodicWallPoint h₁ p)
  have hNF0Cont : Continuous (fun z : ℝ ↦
      liftCircle L h₀ z * normalFactor (liftCircle L h₀) z) :=
    hh₀1.continuous.mul ((continuous_const.add (hh₀1.continuous_deriv_one.pow 2)).sqrt)
  have hNF1Cont : Continuous (fun z : ℝ ↦
      liftCircle L h₁ z * normalFactor (liftCircle L h₁) z) :=
    hh₁1.continuous.mul ((continuous_const.add (hh₁1.continuous_deriv_one.pow 2)).sqrt)
  have hRatCont : Continuous (fun z : ℝ ↦
      (liftCircle L h₁ z * normalFactor (liftCircle L h₁) z) /
        (liftCircle L h₀ z * normalFactor (liftCircle L h₀) z)) :=
    hNF1Cont.div hNF0Cont fun z ↦ (mul_pos (hp₀ _) (normalFactor_pos _ _)).ne'
  have hSmooth : ∀ (ψ : PeriodicSpace L → Cartesian), ContDiff ℝ (⊤ : ℕ∞) (liftField L ψ) →
      (∫ x in fundamentalTube h₀,
          frobeniusPairing
            ((a (x 2) ^ 2) • (stress 1 (liftField L (P : PeriodicSourceLp h₀) x)
              ((G_U x).comp (J x))).comp (J x).adjoint)
            (fderiv ℝ (liftField L ψ) x)) =
        ∫ p, ⟪B_wall p, ψ (periodicWallPoint h₀ p)⟫_ℝ ∂periodicWallMeasure h₀ :=
    pulled_weak_identity_smooth hh₀ hh₁ hp₀ hp₁ hs₁ U P hGU_ae hP_fund
  have : IsFiniteMeasure (volume.restrict (fundamentalTube h₀)) := ⟨by
    have hFin := (isFiniteMeasure_restrict_periodicTube hc₀).measure_univ_lt_top
    rwa [← hPres0.map_eq, Measure.map_apply hPres0.measurable MeasurableSet.univ,
      Set.preimage_univ] at hFin⟩
  let S_tens : Cartesian → Tensor := fun x ↦
    (a (x 2) ^ 2) • (stress 1 (liftField L (P : PeriodicSourceLp h₀) x)
      ((G_U x).comp (J x))).comp (J x).adjoint
  obtain ⟨z1, _, hz1⟩ := isCompact_univ.exists_isMaxOn univ_nonempty
    ((continuous_coinduced_dom.mpr hh₁1.continuous).div (continuous_coinduced_dom.mpr hh₀1.continuous)
      fun z ↦ (hp₀ z).ne').continuousOn
  let Ma : ℝ := max (h₁ z1 / h₀ z1) 0
  have hMa0 : 0 ≤ Ma := le_max_right _ _
  have hMa : ∀ x : Cartesian, |a (x 2)| ≤ Ma := fun x ↦ by
    rw [abs_of_pos (haPos (x 2))]
    exact (hz1 (mem_univ (x 2 : AddCircle L))).trans (le_max_left _ _)
  obtain ⟨R₀, _, hFTSub⟩ := fundamentalTube_subset_closedBall hc₀
  have hJCont : Continuous (fun x ↦ J x) := by
    have hJEq : (fun x ↦ J x) = fun x ↦ fderiv ℝ Θ.symm (Θ x) := by
      funext x
      exact (fderiv_graphChart_symm_image one_pos ha1 haPos x).symm
    rw [hJEq]
    exact (hΘInv1.continuous_fderiv one_ne_zero).comp Θ.continuous
  obtain ⟨Mj0, hMj0⟩ := (isCompact_closedBall (0 : Cartesian) R₀).exists_bound_of_continuousOn
    hJCont.continuousOn
  let Mj : ℝ := max Mj0 0
  have hMj0' : 0 ≤ Mj := le_max_right _ _
  have hMj : ∀ x ∈ fundamentalTube h₀, ‖J x‖ ≤ Mj := fun x hx ↦
    (hMj0 x (hFTSub hx)).trans (le_max_left _ _)
  have hMemP : MemLp (liftField L (P : PeriodicSourceLp h₀)) 2 (volume.restrict (fundamentalTube h₀)) :=
    (Lp.memLp (P : PeriodicSourceLp h₀)).comp_measurePreserving hPres0
  have hMemU_snd : MemLp (liftField L ((U : periodicH1Graph hc₀) : PeriodicSobolevJet h₀).snd)
      2 (volume.restrict (fundamentalTube h₀)) :=
    (Lp.memLp ((U : periodicH1Graph hc₀) : PeriodicSobolevJet h₀).snd).comp_measurePreserving hPres0
  have hMemGU : MemLp (fun x ↦ cartesianFrobenius (G_U x)) 2 (volume.restrict (fundamentalTube h₀)) :=
    hMemU_snd.ae_eq (Filter.Eventually.of_forall fun x ↦ (cartesianFrobenius_gradientOperator _).symm)
  have hSMes : AEStronglyMeasurable (fun x ↦ cartesianFrobenius (S_tens x))
      (volume.restrict (fundamentalTube h₀)) := by
    have hA_m : Measurable (fun x : Cartesian ↦ a (x 2) ^ 2) :=
      ((ha1.continuous.comp (EuclideanSpace.proj (2 : Fin 3)).continuous).pow 2).measurable
    have hJ_m : Measurable J := hJCont.measurable
    have hP_m := hMemP.aestronglyMeasurable
    have hGU_m : AEStronglyMeasurable G_U (volume.restrict (fundamentalTube h₀)) :=
      gradientOperator.continuous.comp_aestronglyMeasurable hMemU_snd.aestronglyMeasurable
    have hStress_m : AEStronglyMeasurable S_tens (volume.restrict (fundamentalTube h₀)) := by
      have hGcomp : AEStronglyMeasurable (fun x ↦ (G_U x).comp (J x))
          (volume.restrict (fundamentalTube h₀)) :=
        ((ContinuousLinearMap.compL ℝ Cartesian Cartesian Cartesian).continuous₂.comp_aestronglyMeasurable₂
          hGU_m hJ_m.aestronglyMeasurable)
      have hStrTot := aestronglyMeasurable_stress hP_m hGcomp
      have hJAdj_m : Measurable (fun x ↦ (J x).adjoint) :=
        ContinuousLinearMap.adjoint.continuous.measurable.comp hJ_m
      exact hA_m.aestronglyMeasurable.smul
        ((ContinuousLinearMap.compL ℝ Cartesian Cartesian Cartesian).continuous₂.comp_aestronglyMeasurable₂
          hStrTot hJAdj_m.aestronglyMeasurable)
    exact cartesianFrobenius.continuous.comp_aestronglyMeasurable hStress_m
  have hSBound : ∀ᵐ x ∂volume.restrict (fundamentalTube h₀),
      ‖cartesianFrobenius (S_tens x)‖ ≤
        2 * Ma ^ 2 * Mj * (2 * |liftField L (P : PeriodicSourceLp h₀) x| +
          4 * Mj * ‖cartesianFrobenius (G_U x)‖) := by
    filter_upwards [ae_restrict_mem (measurableSet_fundamentalTube hc₀)] with x hxFT
    have h1 : ‖cartesianFrobenius (S_tens x)‖ ≤
        |a (x 2) ^ 2| * 2 * ‖(stress 1 (liftField L (P : PeriodicSourceLp h₀) x)
          ((G_U x).comp (J x))).comp (J x).adjoint‖ := by
      dsimp only [S_tens]
      rw [map_smul, norm_smul, Real.norm_eq_abs, mul_assoc]
      exact mul_le_mul_of_nonneg_left (norm_cartesianFrobenius_le _) (abs_nonneg _)
    have h2 : ‖(stress 1 (liftField L (P : PeriodicSourceLp h₀) x)
          ((G_U x).comp (J x))).comp (J x).adjoint‖ ≤
        Mj * ‖stress 1 (liftField L (P : PeriodicSourceLp h₀) x) ((G_U x).comp (J x))‖ := by
      refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right ((opNorm_adjoint_le (J x)).trans (hMj x hxFT)) (norm_nonneg _)
    have h3 : ‖stress 1 (liftField L (P : PeriodicSourceLp h₀) x) ((G_U x).comp (J x))‖ ≤
        |liftField L (P : PeriodicSourceLp h₀) x| + 2 * Mj * ‖cartesianFrobenius (G_U x)‖ := by
      rw [stress]
      refine (norm_add_le _ _).trans ?_
      have hIdN : ‖ContinuousLinearMap.id ℝ Cartesian‖ ≤ 1 := ContinuousLinearMap.norm_id_le
      have hP : ‖(-liftField L (P : PeriodicSourceLp h₀) x) • ContinuousLinearMap.id ℝ Cartesian‖ ≤
          |liftField L (P : PeriodicSourceLp h₀) x| := by
        rw [norm_smul, Real.norm_eq_abs, abs_neg]
        exact mul_le_of_le_one_right (abs_nonneg _) hIdN
      have hStr : ‖(2 * (1 : ℝ)) • strain ((G_U x).comp (J x))‖ ≤
          2 * Mj * ‖cartesianFrobenius (G_U x)‖ := by
        rw [mul_one, norm_smul, Real.norm_eq_abs, abs_of_pos two_pos]
        have hS4 : ‖(G_U x).comp (J x)‖ ≤ Mj * ‖cartesianFrobenius (G_U x)‖ :=
          calc ‖(G_U x).comp (J x)‖
              ≤ ‖G_U x‖ * ‖J x‖ := ContinuousLinearMap.opNorm_comp_le _ _
            _ ≤ ‖cartesianFrobenius (G_U x)‖ * Mj :=
                mul_le_mul (opNorm_le_norm_cartesianFrobenius _) (hMj x hxFT)
                  (norm_nonneg _) (norm_nonneg _)
            _ = Mj * ‖cartesianFrobenius (G_U x)‖ := mul_comm _ _
        calc 2 * ‖strain ((G_U x).comp (J x))‖
            ≤ 2 * ‖(G_U x).comp (J x)‖ := mul_le_mul_of_nonneg_left (norm_strain_op_le _) two_pos.le
          _ ≤ 2 * (Mj * ‖cartesianFrobenius (G_U x)‖) := mul_le_mul_of_nonneg_left hS4 two_pos.le
          _ = 2 * Mj * ‖cartesianFrobenius (G_U x)‖ := by ring
      linarith
    have hAsq : |a (x 2) ^ 2| ≤ Ma ^ 2 := by
      rw [abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) (hMa x) 2
    calc ‖cartesianFrobenius (S_tens x)‖
        ≤ |a (x 2) ^ 2| * 2 * ‖(stress 1 (liftField L (P : PeriodicSourceLp h₀) x)
            ((G_U x).comp (J x))).comp (J x).adjoint‖ := h1
      _ ≤ Ma ^ 2 * 2 * (Mj * (|liftField L (P : PeriodicSourceLp h₀) x| +
            2 * Mj * ‖cartesianFrobenius (G_U x)‖)) := by
          gcongr
          exact h2.trans (mul_le_mul_of_nonneg_left h3 hMj0')
      _ = 2 * Ma ^ 2 * Mj * (|liftField L (P : PeriodicSourceLp h₀) x| +
            2 * Mj * ‖cartesianFrobenius (G_U x)‖) := by ring
      _ ≤ 2 * Ma ^ 2 * Mj * (2 * |liftField L (P : PeriodicSourceLp h₀) x| +
            4 * Mj * ‖cartesianFrobenius (G_U x)‖) := by
          have hNonneg : 0 ≤ 2 * Ma ^ 2 * Mj := mul_nonneg (mul_nonneg zero_le_two (sq_nonneg _)) hMj0'
          have hIn : |liftField L (P : PeriodicSourceLp h₀) x| +
                2 * Mj * ‖cartesianFrobenius (G_U x)‖ ≤
              2 * |liftField L (P : PeriodicSourceLp h₀) x| +
                4 * Mj * ‖cartesianFrobenius (G_U x)‖ :=
            add_le_add (le_mul_of_one_le_left (abs_nonneg _) one_le_two)
              ((le_mul_of_one_le_left (mul_nonneg (mul_nonneg zero_le_two hMj0') (norm_nonneg _))
                one_le_two).trans_eq (by ring))
          exact mul_le_mul_of_nonneg_left hIn hNonneg
  have hS_memLp : MemLp (fun x ↦ cartesianFrobenius (S_tens x)) 2 (volume.restrict (fundamentalTube h₀)) := by
    have hBnd_mem : MemLp (fun x ↦ 2 * Ma ^ 2 * Mj * (2 * |liftField L (P : PeriodicSourceLp h₀) x| +
        4 * Mj * ‖cartesianFrobenius (G_U x)‖)) 2 (volume.restrict (fundamentalTube h₀)) :=
      ((hMemP.norm.const_mul 2).add (hMemGU.norm.const_mul (4 * Mj))).const_mul (2 * Ma ^ 2 * Mj)
    exact hBnd_mem.mono' hSMes hSBound
  have hb_wall_mem : MemLp B_wall 2 (periodicWallMeasure h₀) :=
    pulled_weak_identity_wallMemLp hh₀1 hh₁ hp₀ hp₁
  exact pulled_weak_identity_dense hh₀1 hp₀ T₀ S_tens B_wall hS_memLp hb_wall_mem hSmooth v

private theorem differential_sub_id_opNorm_le {a : ℝ → ℝ} {x : Cartesian} {R₀ δ₀ : ℝ}
    (hxNorm : ‖x‖ ≤ R₀) (ha0 : |a (x 2) - 1| ≤ δ₀) (ha1 : |deriv a (x 2)| ≤ δ₀)
    (hR0 : 0 ≤ R₀) (hδ0 : 0 ≤ δ₀) :
    ‖ContinuousLinearMap.id ℝ Cartesian - differential 1 a x‖ ≤ 2 * (1 + R₀) * δ₀ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  have hDiffEq : (ContinuousLinearMap.id ℝ Cartesian - differential 1 a x) v =
      WithLp.toLp 2 ![(1 - a (x 2)) * v 0 - deriv a (x 2) * x 0 * v 2,
        (1 - a (x 2)) * v 1 - deriv a (x 2) * x 1 * v 2, 0] := by
    ext i; fin_cases i
    · change v 0 - (a (x 2) / 1 * v 0 + deriv a (x 2) / 1 * x 0 * v 2) =
          (1 - a (x 2)) * v 0 - deriv a (x 2) * x 0 * v 2
      rw [div_one, div_one]; ring
    · change v 1 - (a (x 2) / 1 * v 1 + deriv a (x 2) / 1 * x 1 * v 2) =
          (1 - a (x 2)) * v 1 - deriv a (x 2) * x 1 * v 2
      rw [div_one, div_one]; ring
    · change v 2 - v 2 = 0; ring
  have hv0 : |v 0| ≤ ‖v‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v 0
  have hv1 : |v 1| ≤ ‖v‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v 1
  have hv2 : |v 2| ≤ ‖v‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v 2
  have hx0 : |x 0| ≤ R₀ :=
    (show |x 0| ≤ ‖x‖ by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x 0).trans hxNorm
  have hx1 : |x 1| ≤ R₀ :=
    (show |x 1| ≤ ‖x‖ by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x 1).trans hxNorm
  have hC0 : |(1 - a (x 2)) * v 0 - deriv a (x 2) * x 0 * v 2| ≤ (1 + R₀) * δ₀ * ‖v‖ := by
    calc |(1 - a (x 2)) * v 0 - deriv a (x 2) * x 0 * v 2|
        ≤ |1 - a (x 2)| * |v 0| + |deriv a (x 2)| * |x 0| * |v 2| := by
            refine (abs_sub _ _).trans ?_; simp only [abs_mul]; rfl
      _ ≤ δ₀ * ‖v‖ + δ₀ * R₀ * ‖v‖ := by
            have h1a : |1 - a (x 2)| ≤ δ₀ := by rwa [abs_sub_comm]
            gcongr
      _ = (1 + R₀) * δ₀ * ‖v‖ := by ring
  have hC1 : |(1 - a (x 2)) * v 1 - deriv a (x 2) * x 1 * v 2| ≤ (1 + R₀) * δ₀ * ‖v‖ := by
    calc |(1 - a (x 2)) * v 1 - deriv a (x 2) * x 1 * v 2|
        ≤ |1 - a (x 2)| * |v 1| + |deriv a (x 2)| * |x 1| * |v 2| := by
            refine (abs_sub _ _).trans ?_; simp only [abs_mul]; rfl
      _ ≤ δ₀ * ‖v‖ + δ₀ * R₀ * ‖v‖ := by
            have h1a : |1 - a (x 2)| ≤ δ₀ := by rwa [abs_sub_comm]
            gcongr
      _ = (1 + R₀) * δ₀ * ‖v‖ := by ring
  apply le_of_sq_le_sq _ (by positivity)
  rw [hDiffEq, EuclideanSpace.real_norm_sq_eq]
  have hSum : (∑ i : Fin 3, (WithLp.toLp 2 ![(1 - a (x 2)) * v 0 - deriv a (x 2) * x 0 * v 2,
        (1 - a (x 2)) * v 1 - deriv a (x 2) * x 1 * v 2, 0] i) ^ 2) =
      ((1 - a (x 2)) * v 0 - deriv a (x 2) * x 0 * v 2) ^ 2 +
        ((1 - a (x 2)) * v 1 - deriv a (x 2) * x 1 * v 2) ^ 2 := by
    simp [Fin.sum_univ_three]
  rw [hSum]
  have hSq0 := (sq_le_sq₀ (abs_nonneg _) (by positivity)).2 hC0
  have hSq1 := (sq_le_sq₀ (abs_nonneg _) (by positivity)).2 hC1
  rw [sq_abs] at hSq0 hSq1
  nlinarith [sq_nonneg ((1 + R₀) * δ₀ * ‖v‖)]

private theorem inverseDifferential_opNorm_bounds {a : ℝ → ℝ} {x : Cartesian} {R₀ δ₀ : ℝ}
    (haPos : a (x 2) ≠ 0) (hxNorm : ‖x‖ ≤ R₀) (ha0 : |a (x 2) - 1| ≤ δ₀)
    (ha1 : |deriv a (x 2)| ≤ δ₀) (hR0 : 0 ≤ R₀) (hδ0 : 0 ≤ δ₀)
    (hSmall : 2 * (1 + R₀) * δ₀ ≤ 1 / 2) :
    ‖inverseDifferential 1 a x‖ ≤ 2 ∧
      ‖inverseDifferential 1 a x - ContinuousLinearMap.id ℝ Cartesian‖ ≤ 4 * (1 + R₀) * δ₀ := by
  let D := differential 1 a x
  let J := inverseDifferential 1 a x
  have hIdSubD := differential_sub_id_opNorm_le hxNorm ha0 ha1 hR0 hδ0
  have hDJ : D.comp J = ContinuousLinearMap.id ℝ Cartesian :=
    differential_comp_inverse one_ne_zero haPos
  have hJSub : J - ContinuousLinearMap.id ℝ Cartesian =
      (ContinuousLinearMap.id ℝ Cartesian - D).comp J := by
    ext w
    have hComp := congrArg (fun M : Tensor ↦ M w) hDJ
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, sub_apply] at hComp ⊢
    rw [hComp]
  have hJLe : ‖J‖ ≤ 1 + (1 / 2 : ℝ) * ‖J‖ := by
    calc ‖J‖ = ‖ContinuousLinearMap.id ℝ Cartesian + (J - ContinuousLinearMap.id ℝ Cartesian)‖ := by
            simp
      _ ≤ ‖ContinuousLinearMap.id ℝ Cartesian‖ + ‖J - ContinuousLinearMap.id ℝ Cartesian‖ :=
            norm_add_le _ _
      _ ≤ 1 + ‖(ContinuousLinearMap.id ℝ Cartesian - D).comp J‖ := by
            rw [← hJSub]; gcongr; exact ContinuousLinearMap.norm_id_le
      _ ≤ 1 + ‖ContinuousLinearMap.id ℝ Cartesian - D‖ * ‖J‖ := by
            gcongr; exact ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ 1 + (1 / 2 : ℝ) * ‖J‖ := by
            gcongr; exact hIdSubD.trans hSmall
  have hJ2 : ‖J‖ ≤ 2 := by linarith
  refine ⟨hJ2, ?_⟩
  rw [hJSub]
  calc ‖(ContinuousLinearMap.id ℝ Cartesian - D).comp J‖
      ≤ ‖ContinuousLinearMap.id ℝ Cartesian - D‖ * ‖J‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ (2 * (1 + R₀) * δ₀) * 2 := mul_le_mul hIdSubD hJ2 (norm_nonneg _) (by positivity)
    _ = 4 * (1 + R₀) * δ₀ := by ring

private def projInvariantLoad {L : ℝ} [Fact (0 < L)] {h : AddCircle L → ℝ}
    {hc : Continuous h} (A : PeriodicAveraging hc) :
    (↥(periodicH1Graph hc) →L[ℝ] ℝ) →L[ℝ] ↥(invariantLoad A) :=
  { toFun := fun l ↦ ⟨l.comp A.velocity, by
      change ((l.comp A.velocity).comp A.velocity) - l.comp A.velocity = 0
      ext v; simp [A.velocity_idempotent]⟩
    map_add' := fun a b ↦ by ext v; simp
    map_smul' := fun c a ↦ by ext v; simp
    cont := Continuous.subtype_mk (ContinuousLinearMap.precomp ℝ A.velocity).continuous _ }

private theorem projInvariantLoad_toDual_symm {L : ℝ} [Fact (0 < L)] {h : AddCircle L → ℝ}
    {hc : Continuous h} (A : PeriodicAveraging hc) (l : ↥(invariantLoad A)) :
    projInvariantLoad A
      ((InnerProductSpace.toDual ℝ ↥(periodicH1Graph hc)).toContinuousLinearEquiv.toContinuousLinearMap
        ((InnerProductSpace.toDual ℝ ↥(periodicH1Graph hc)).symm (l : ↥(periodicH1Graph hc) →L[ℝ] ℝ))) = l := by
  apply Subtype.ext
  ext v
  have h1 : (projInvariantLoad A
      ((InnerProductSpace.toDual ℝ ↥(periodicH1Graph hc)).toContinuousLinearEquiv.toContinuousLinearMap
        ((InnerProductSpace.toDual ℝ ↥(periodicH1Graph hc)).symm (l : ↥(periodicH1Graph hc) →L[ℝ] ℝ))) :
      ↥(periodicH1Graph hc) →L[ℝ] ℝ) v =
      inner ℝ ((InnerProductSpace.toDual ℝ ↥(periodicH1Graph hc)).symm (l : ↥(periodicH1Graph hc) →L[ℝ] ℝ))
        (A.velocity v) := rfl
  have h2 : inner ℝ ((InnerProductSpace.toDual ℝ ↥(periodicH1Graph hc)).symm
      (l : ↥(periodicH1Graph hc) →L[ℝ] ℝ)) (A.velocity v) =
      (l : ↥(periodicH1Graph hc) →L[ℝ] ℝ) (A.velocity v) :=
    InnerProductSpace.toDual_symm_apply
  have h3 : (l : ↥(periodicH1Graph hc) →L[ℝ] ℝ) (A.velocity v) = (l : ↥(periodicH1Graph hc) →L[ℝ] ℝ) v :=
    congrArg (fun M : ↥(periodicH1Graph hc) →L[ℝ] ℝ ↦ M v) (sub_eq_zero.mp l.2)
  exact h1.trans (h2.trans h3)

private def dualMapH1 {L : ℝ} [Fact (0 < L)] {h : AddCircle L → ℝ}
    (hc : Continuous h) : ↥(periodicH1Graph hc) →L[ℝ] (↥(periodicH1Graph hc) →L[ℝ] ℝ) :=
  (InnerProductSpace.toDual ℝ ↥(periodicH1Graph hc)).toContinuousLinearEquiv.toContinuousLinearMap

private def subFixedVelJet {L : ℝ} [Fact (0 < L)] {h : AddCircle L → ℝ}
    {hc : Continuous h} (A : PeriodicAveraging hc) :
    ↥(fixedVelocity A) →L[ℝ] PeriodicSobolevJet h :=
  { toFun := fun v ↦ ((v : ↥(periodicH1Graph hc)) : PeriodicSobolevJet h)
    map_add' := fun _ _ ↦ rfl
    map_smul' := fun _ _ ↦ rfl
    cont := continuous_subtype_val.comp continuous_subtype_val }

private def invJetMap1 {L : ℝ} [Fact (0 < L)] {h : AddCircle L → ℝ}
    {hc : Continuous h} (A : PeriodicAveraging hc)
    (S : (↥(invariantLoad A) × FixedDatum A) →L[ℝ] (↥(fixedVelocity A) × FixedDatum A)) :
    (↥(invariantLoad A) × FixedDatum A) →L[ℝ] PeriodicSobolevJet h :=
  (subFixedVelJet A).comp ((ContinuousLinearMap.fst ℝ ↥(fixedVelocity A) (FixedDatum A)).comp S)

private def invJet11 {L : ℝ} [Fact (0 < L)] {h : AddCircle L → ℝ}
    {hc : Continuous h} (A : PeriodicAveraging hc)
    (S : (↥(invariantLoad A) × FixedDatum A) →L[ℝ] (↥(fixedVelocity A) × FixedDatum A)) :
    ↥(periodicH1Graph hc) →L[ℝ] PeriodicSobolevJet h :=
  (((invJetMap1 A S).comp (ContinuousLinearMap.inl ℝ ↥(invariantLoad A) (FixedDatum A))).comp
    (projInvariantLoad A)).comp (dualMapH1 hc)

private def invJet21 {L : ℝ} [Fact (0 < L)] {h : AddCircle L → ℝ}
    {hc : Continuous h} (A : PeriodicAveraging hc)
    (S : (↥(invariantLoad A) × FixedDatum A) →L[ℝ] (↥(fixedVelocity A) × FixedDatum A)) :
    FixedDatum A →L[ℝ] PeriodicSobolevJet h :=
  (invJetMap1 A S).comp (ContinuousLinearMap.inr ℝ ↥(invariantLoad A) (FixedDatum A))

private def invDatMap2 {L : ℝ} [Fact (0 < L)] {h : AddCircle L → ℝ}
    {hc : Continuous h} (A : PeriodicAveraging hc)
    (S : (↥(invariantLoad A) × FixedDatum A) →L[ℝ] (↥(fixedVelocity A) × FixedDatum A)) :
    (↥(invariantLoad A) × FixedDatum A) →L[ℝ] FixedDatum A :=
  (ContinuousLinearMap.snd ℝ ↥(fixedVelocity A) (FixedDatum A)).comp S

private def invDat12 {L : ℝ} [Fact (0 < L)] {h : AddCircle L → ℝ}
    {hc : Continuous h} (A : PeriodicAveraging hc)
    (S : (↥(invariantLoad A) × FixedDatum A) →L[ℝ] (↥(fixedVelocity A) × FixedDatum A)) :
    ↥(periodicH1Graph hc) →L[ℝ] FixedDatum A :=
  (((invDatMap2 A S).comp (ContinuousLinearMap.inl ℝ ↥(invariantLoad A) (FixedDatum A))).comp
    (projInvariantLoad A)).comp (dualMapH1 hc)

private def invDat22 {L : ℝ} [Fact (0 < L)] {h : AddCircle L → ℝ}
    {hc : Continuous h} (A : PeriodicAveraging hc)
    (S : (↥(invariantLoad A) × FixedDatum A) →L[ℝ] (↥(fixedVelocity A) × FixedDatum A)) :
    FixedDatum A →L[ℝ] FixedDatum A :=
  (invDatMap2 A S).comp (ContinuousLinearMap.inr ℝ ↥(invariantLoad A) (FixedDatum A))

private theorem invJetMap1_split {L : ℝ} [Fact (0 < L)] {h : AddCircle L → ℝ}
    {hc : Continuous h} (A : PeriodicAveraging hc)
    (S : (↥(invariantLoad A) × FixedDatum A) →L[ℝ] (↥(fixedVelocity A) × FixedDatum A))
    (l : ↥(invariantLoad A)) (d : FixedDatum A) :
    invJetMap1 A S (l, d) =
      invJet11 A S ((InnerProductSpace.toDual ℝ ↥(periodicH1Graph hc)).symm (l : ↥(periodicH1Graph hc) →L[ℝ] ℝ)) +
        invJet21 A S d := by
  let u := (InnerProductSpace.toDual ℝ ↥(periodicH1Graph hc)).symm (l : ↥(periodicH1Graph hc) →L[ℝ] ℝ)
  have hu_eq : projInvariantLoad A (dualMapH1 hc u) = l := projInvariantLoad_toDual_symm A l
  have hf1_split : invJetMap1 A S (l, d) =
      invJetMap1 A S (l, (0 : FixedDatum A)) + invJetMap1 A S ((0 : ↥(invariantLoad A)), d) :=
    (congrArg (invJetMap1 A S) (Prod.ext (Subtype.ext (add_zero (l : ↥(periodicH1Graph hc) →L[ℝ] ℝ)).symm)
      (zero_add d).symm)).trans ((invJetMap1 A S).map_add _ _)
  have h11 : invJetMap1 A S (l, (0 : FixedDatum A)) = invJet11 A S u := by
    have hD : invJet11 A S u = invJetMap1 A S (projInvariantLoad A (dualMapH1 hc u), (0 : FixedDatum A)) := by
      dsimp only [invJet11]; simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply]
    exact (congrArg (fun z ↦ invJetMap1 A S (z, (0 : FixedDatum A))) hu_eq.symm).trans hD.symm
  have h21 : invJetMap1 A S ((0 : ↥(invariantLoad A)), d) = invJet21 A S d := by
    dsimp only [invJet21]; simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply]
  exact hf1_split.trans (congrArg₂ (· + ·) h11 h21)

private theorem invDatMap2_split {L : ℝ} [Fact (0 < L)] {h : AddCircle L → ℝ}
    {hc : Continuous h} (A : PeriodicAveraging hc)
    (S : (↥(invariantLoad A) × FixedDatum A) →L[ℝ] (↥(fixedVelocity A) × FixedDatum A))
    (l : ↥(invariantLoad A)) (d : FixedDatum A) :
    invDatMap2 A S (l, d) =
      invDat12 A S ((InnerProductSpace.toDual ℝ ↥(periodicH1Graph hc)).symm (l : ↥(periodicH1Graph hc) →L[ℝ] ℝ)) +
        invDat22 A S d := by
  let u := (InnerProductSpace.toDual ℝ ↥(periodicH1Graph hc)).symm (l : ↥(periodicH1Graph hc) →L[ℝ] ℝ)
  have hu_eq : projInvariantLoad A (dualMapH1 hc u) = l := projInvariantLoad_toDual_symm A l
  have hf2_split : invDatMap2 A S (l, d) =
      invDatMap2 A S (l, (0 : FixedDatum A)) + invDatMap2 A S ((0 : ↥(invariantLoad A)), d) :=
    (congrArg (invDatMap2 A S) (Prod.ext (Subtype.ext (add_zero (l : ↥(periodicH1Graph hc) →L[ℝ] ℝ)).symm)
      (zero_add d).symm)).trans ((invDatMap2 A S).map_add _ _)
  have h12 : invDatMap2 A S (l, (0 : FixedDatum A)) = invDat12 A S u := by
    have hD : invDat12 A S u = invDatMap2 A S (projInvariantLoad A (dualMapH1 hc u), (0 : FixedDatum A)) := by
      dsimp only [invDat12]; simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply]
    exact (congrArg (fun z ↦ invDatMap2 A S (z, (0 : FixedDatum A))) hu_eq.symm).trans hD.symm
  have h22 : invDatMap2 A S ((0 : ↥(invariantLoad A)), d) = invDat22 A S d := by
    dsimp only [invDat22]; simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply]
  exact hf2_split.trans (congrArg₂ (· + ·) h12 h22)

private def invOpBound {L : ℝ} [Fact (0 < L)] {h : AddCircle L → ℝ}
    {hc : Continuous h} (A : PeriodicAveraging hc)
    (S : (↥(invariantLoad A) × FixedDatum A) →L[ℝ] (↥(fixedVelocity A) × FixedDatum A)) : ℝ :=
  max (‖invJet11 A S‖ + ‖invJet21 A S‖ + 1) (‖invDat12 A S‖ + ‖invDat22 A S‖ + 1)

private theorem invOpBound_pos {L : ℝ} [Fact (0 < L)] {h : AddCircle L → ℝ}
    {hc : Continuous h} (A : PeriodicAveraging hc)
    (S : (↥(invariantLoad A) × FixedDatum A) →L[ℝ] (↥(fixedVelocity A) × FixedDatum A)) :
    0 < invOpBound A S := by
  dsimp only [invOpBound]
  exact lt_max_of_lt_left (by positivity)

private theorem periodicInverse_fst_bound {L : ℝ} [Fact (0 < L)] {h : AddCircle L → ℝ}
    {hc : Continuous h} (A : PeriodicAveraging hc)
    (S : (↥(invariantLoad A) × FixedDatum A) →L[ℝ] (↥(fixedVelocity A) × FixedDatum A))
    (l : ↥(invariantLoad A)) (d : FixedDatum A) :
    ‖(S (l, d)).1‖ ≤ (‖invJet11 A S‖ + ‖invJet21 A S‖ + 1) * ‖(l, d)‖ := by
  let u := (InnerProductSpace.toDual ℝ ↥(periodicH1Graph hc)).symm (l : ↥(periodicH1Graph hc) →L[ℝ] ℝ)
  have hu_norm : ‖u‖ = ‖l‖ := (InnerProductSpace.toDual ℝ ↥(periodicH1Graph hc)).symm.norm_map _
  have hN1 : ‖(S (l, d)).1‖ = ‖invJetMap1 A S (l, d)‖ := rfl
  have hN2 : ‖invJetMap1 A S (l, d)‖ = ‖invJet11 A S u + invJet21 A S d‖ :=
    congrArg norm (invJetMap1_split A S l d)
  have hTri : ‖invJet11 A S u + invJet21 A S d‖ ≤ ‖invJet11 A S u‖ + ‖invJet21 A S d‖ := norm_add_le _ _
  have ha : ‖invJet11 A S u‖ ≤ ‖invJet11 A S‖ * ‖l‖ :=
    ((invJet11 A S).le_opNorm u).trans_eq (congrArg (‖invJet11 A S‖ * ·) hu_norm)
  have hb : ‖invJet21 A S d‖ ≤ ‖invJet21 A S‖ * ‖d‖ := (invJet21 A S).le_opNorm d
  have hL : ‖invJet11 A S‖ * ‖l‖ ≤ ‖invJet11 A S‖ * ‖(l, d)‖ :=
    mul_le_mul_of_nonneg_left (le_max_left _ _) (ContinuousLinearMap.opNorm_nonneg _)
  have hR : ‖invJet21 A S‖ * ‖d‖ ≤ ‖invJet21 A S‖ * ‖(l, d)‖ :=
    mul_le_mul_of_nonneg_left (le_max_right _ _) (ContinuousLinearMap.opNorm_nonneg _)
  have hx0 : 0 ≤ ‖(l, d)‖ := le_trans (norm_nonneg d) (le_max_right _ _)
  have hM : (‖invJet11 A S‖ + ‖invJet21 A S‖) * ‖(l, d)‖ ≤ (‖invJet11 A S‖ + ‖invJet21 A S‖ + 1) * ‖(l, d)‖ :=
    mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hx0
  exact hN1.trans_le (hN2.trans_le (hTri.trans ((add_le_add ha hb).trans
    (((add_le_add hL hR).trans_eq (add_mul _ _ _).symm).trans hM))))

private theorem periodicInverse_snd_bound {L : ℝ} [Fact (0 < L)] {h : AddCircle L → ℝ}
    {hc : Continuous h} (A : PeriodicAveraging hc)
    (S : (↥(invariantLoad A) × FixedDatum A) →L[ℝ] (↥(fixedVelocity A) × FixedDatum A))
    (l : ↥(invariantLoad A)) (d : FixedDatum A) :
    ‖(S (l, d)).2‖ ≤ (‖invDat12 A S‖ + ‖invDat22 A S‖ + 1) * ‖(l, d)‖ := by
  let u := (InnerProductSpace.toDual ℝ ↥(periodicH1Graph hc)).symm (l : ↥(periodicH1Graph hc) →L[ℝ] ℝ)
  have hu_norm : ‖u‖ = ‖l‖ := (InnerProductSpace.toDual ℝ ↥(periodicH1Graph hc)).symm.norm_map _
  have hN1 : ‖(S (l, d)).2‖ = ‖invDatMap2 A S (l, d)‖ := rfl
  have hN2 : ‖invDatMap2 A S (l, d)‖ = ‖invDat12 A S u + invDat22 A S d‖ :=
    congrArg norm (invDatMap2_split A S l d)
  have hTri : ‖invDat12 A S u + invDat22 A S d‖ ≤ ‖invDat12 A S u‖ + ‖invDat22 A S d‖ := norm_add_le _ _
  have ha : ‖invDat12 A S u‖ ≤ ‖invDat12 A S‖ * ‖l‖ :=
    ((invDat12 A S).le_opNorm u).trans_eq (congrArg (‖invDat12 A S‖ * ·) hu_norm)
  have hb : ‖invDat22 A S d‖ ≤ ‖invDat22 A S‖ * ‖d‖ := (invDat22 A S).le_opNorm d
  have hL : ‖invDat12 A S‖ * ‖l‖ ≤ ‖invDat12 A S‖ * ‖(l, d)‖ :=
    mul_le_mul_of_nonneg_left (le_max_left _ _) (ContinuousLinearMap.opNorm_nonneg _)
  have hR : ‖invDat22 A S‖ * ‖d‖ ≤ ‖invDat22 A S‖ * ‖(l, d)‖ :=
    mul_le_mul_of_nonneg_left (le_max_right _ _) (ContinuousLinearMap.opNorm_nonneg _)
  have hx0 : 0 ≤ ‖(l, d)‖ := le_trans (norm_nonneg d) (le_max_right _ _)
  have hM : (‖invDat12 A S‖ + ‖invDat22 A S‖) * ‖(l, d)‖ ≤ (‖invDat12 A S‖ + ‖invDat22 A S‖ + 1) * ‖(l, d)‖ :=
    mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hx0
  exact hN1.trans_le (hN2.trans_le (hTri.trans ((add_le_add ha hb).trans
    (((add_le_add hL hR).trans_eq (add_mul _ _ _).symm).trans hM))))

private theorem periodicInverse_le {L : ℝ} [Fact (0 < L)] {h : AddCircle L → ℝ}
    {hc : Continuous h} (A : PeriodicAveraging hc)
    (S : (↥(invariantLoad A) × FixedDatum A) →L[ℝ] (↥(fixedVelocity A) × FixedDatum A))
    (x : ↥(invariantLoad A) × FixedDatum A) :
    ‖S x‖ ≤ invOpBound A S * ‖x‖ := by
  rcases x with ⟨l, d⟩
  have hx0 : 0 ≤ ‖(l, d)‖ := le_trans (norm_nonneg d) (le_max_right _ _)
  change max ‖(S (l, d)).1‖ ‖(S (l, d)).2‖ ≤ invOpBound A S * ‖(l, d)‖
  dsimp only [invOpBound]
  exact max_le
    ((periodicInverse_fst_bound A S l d).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hx0))
    ((periodicInverse_snd_bound A S l d).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hx0))

private theorem exists_periodicInverse_bound {L : ℝ} [Fact (0 < L)] {h : AddCircle L → ℝ}
    {hc : Continuous h} (A : PeriodicAveraging hc)
    (S : (↥(invariantLoad A) × FixedDatum A) →L[ℝ] (↥(fixedVelocity A) × FixedDatum A)) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ↥(invariantLoad A) × FixedDatum A, ‖S x‖ ≤ C * ‖x‖ :=
  ⟨invOpBound A S, invOpBound_pos A S, periodicInverse_le A S⟩

private theorem capillary_wall_perturbation_bound {L : ℝ} [Fact (0 < L)]
    {h₀ : AddCircle L → ℝ} (hp₀ : ∀ z, 0 < h₀ z)
    {m₀ M₀ M₁ M₂ : ℝ} (hm₀ : 0 < m₀) (hM0_nn : 0 ≤ M₀) (hM1_nn : 0 ≤ M₁) (hM2_nn : 0 ≤ M₂)
    (hMin₀ : ∀ z : ℝ, m₀ ≤ liftCircle L h₀ z)
    (hBd0 : ∀ z : ℝ, |liftCircle L h₀ z| ≤ M₀)
    (hBd1 : ∀ z : ℝ, |deriv (liftCircle L h₀) z| ≤ M₁)
    (hBd2 : ∀ z : ℝ, |deriv (deriv (liftCircle L h₀)) z| ≤ M₂) :
    ∃ Cw : ℝ, 0 ≤ Cw ∧
      ∀ {h₁ : AddCircle L → ℝ}, ContDiff ℝ 2 (liftCircle L h₁) → (∀ z, 0 < h₁ z) →
        ∀ {δ : ℝ}, 0 ≤ δ → δ ≤ min (m₀ / 2) 1 →
        (∀ z, |liftCircle L h₁ z - liftCircle L h₀ z| ≤ δ) →
        (∀ z, |deriv (liftCircle L h₁) z - deriv (liftCircle L h₀) z| ≤ δ) →
        (∀ z, |deriv (deriv (liftCircle L h₁)) z - deriv (deriv (liftCircle L h₀)) z| ≤ δ) →
        ∀ p : ℝ × ℝ,
          ‖((liftCircle L h₁ p.2 * normalFactor (liftCircle L h₁) p.2) /
              (liftCircle L h₀ p.2 * normalFactor (liftCircle L h₀) p.2)) •
                capillaryLoad 1 h₁ (periodicWallPoint h₁ p) -
            ((liftCircle L h₀ p.2 * normalFactor (liftCircle L h₀) p.2) /
              (liftCircle L h₀ p.2 * normalFactor (liftCircle L h₀) p.2)) •
                capillaryLoad 1 h₀ (periodicWallPoint h₀ p)‖ ≤ Cw * δ := by
  let K_nf : ℝ := 2 * M₁ + 1
  let K_curv : ℝ := (M₀ + M₂ + 1) + (M₀ + 1) * (M₂ + 1) * K_nf
  let K_wn : ℝ := 2 * (1 + (M₁ + 1) * K_nf)
  let Cw : ℝ := m₀⁻¹ * (K_curv + (1 + (M₀ + 1) * (M₂ + 1)) * K_wn)
  refine ⟨Cw, by positivity, ?_⟩
  · intro h₁ _ hp₁ δ hδ0 hδm hD0 hD1 hD2 p
    let z := p.2
    let θ := p.1
    have hLe1 : δ ≤ 1 := hδm.trans (min_le_right _ _)
    have hH1_ub : |liftCircle L h₁ z| ≤ M₀ + 1 := by
      have := abs_sub_abs_le_abs_sub (liftCircle L h₁ z) (liftCircle L h₀ z)
      linarith [hBd0 z, hD0 z]
    have hd1_ub : |deriv (liftCircle L h₁) z| ≤ M₁ + 1 := by
      have := abs_sub_abs_le_abs_sub (deriv (liftCircle L h₁) z) (deriv (liftCircle L h₀) z)
      linarith [hBd1 z, hD1 z]
    have hd2_ub : |deriv (deriv (liftCircle L h₁)) z| ≤ M₂ + 1 := by
      have := abs_sub_abs_le_abs_sub (deriv (deriv (liftCircle L h₁)) z)
        (deriv (deriv (liftCircle L h₀)) z)
      linarith [hBd2 z, hD2 z]
    let nf₀ := normalFactor (liftCircle L h₀) z
    let nf₁ := normalFactor (liftCircle L h₁) z
    have hnf₀ : 1 ≤ nf₀ := by
      dsimp only [nf₀, normalFactor]
      calc (1 : ℝ) = √1 := Real.sqrt_one.symm
        _ ≤ √(1 + deriv (liftCircle L h₀) z ^ 2) := Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))
    have hnf₁ : 1 ≤ nf₁ := by
      dsimp only [nf₁, normalFactor]
      calc (1 : ℝ) = √1 := Real.sqrt_one.symm
        _ ≤ √(1 + deriv (liftCircle L h₁) z ^ 2) := Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))
    have hnfDiff : |nf₁ - nf₀| ≤ K_nf * δ := by
      have hSq : nf₁ ^ 2 - nf₀ ^ 2 = (deriv (liftCircle L h₁) z - deriv (liftCircle L h₀) z) *
          (deriv (liftCircle L h₁) z + deriv (liftCircle L h₀) z) := by
        dsimp only [nf₁, nf₀, normalFactor]
        rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]; ring
      have hMul : (nf₁ + nf₀) * |nf₁ - nf₀| = |nf₁ ^ 2 - nf₀ ^ 2| := by
        rw [← abs_of_pos (by linarith : 0 < nf₁ + nf₀), ← abs_mul]
        congr 1; ring
      have hProd : |nf₁ ^ 2 - nf₀ ^ 2| ≤ K_nf * δ := by
        rw [hSq, abs_mul]
        have hSum : |deriv (liftCircle L h₁) z + deriv (liftCircle L h₀) z| ≤ K_nf := by
          have := (abs_add_le (deriv (liftCircle L h₁) z) (deriv (liftCircle L h₀) z)).trans
            (add_le_add hd1_ub (hBd1 z))
          dsimp only [K_nf]; linarith
        exact (mul_le_mul (hD1 z) hSum (abs_nonneg _) (by positivity)).trans_eq (mul_comm _ _)
      have hStep : |nf₁ - nf₀| ≤ K_nf * δ / 2 := by
        have h2 : 2 * |nf₁ - nf₀| ≤ (nf₁ + nf₀) * |nf₁ - nf₀| :=
          mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
        linarith [hMul, hProd]
      exact hStep.trans (div_le_self (by positivity) (by norm_num))
    have hScalarSimp (h : AddCircle L → ℝ) (hp : ∀ w, 0 < h w) :
        (liftCircle L h z * normalFactor (liftCircle L h) z) •
            capillaryLoad 1 h (periodicWallPoint h p) =
          (-(1 - liftCircle L h z * deriv (deriv (liftCircle L h)) z /
              normalFactor (liftCircle L h) z ^ 2)) •
            wallNormal (liftCircle L h) θ z := by
      have hCapEq : capillaryLoad 1 h (periodicWallPoint h p) =
          (-1 * curvature h z) • wallNormal (liftCircle L h) θ z := by
        change liftField L (capillaryLoad 1 h) (wallParam (liftCircle L h) θ z) = _
        rw [liftField_capillaryLoad]
        have hZ : wallParam (liftCircle L h) θ z 2 = z := rfl
        have hWP : (periodicProjection L (wallParam (liftCircle L h) θ z)).1 =
            WithLp.toLp 2 ![liftCircle L h z * Real.cos θ,
              liftCircle L h z * Real.sin θ] := by
          ext i; fin_cases i <;> rfl
        rw [hZ, hWP, ← wallNormal_liftCircle h (hp _) θ]
      rw [hCapEq, smul_smul]
      congr 1
      have hHne : liftCircle L h z ≠ 0 := (hp _).ne'
      have hNFne : normalFactor (liftCircle L h) z ≠ 0 := (normalFactor_pos _ _).ne'
      unfold curvature normalFactor at *
      field_simp [hHne, hNFne]
    have hLhsEq :
        ((liftCircle L h₁ z * nf₁) / (liftCircle L h₀ z * nf₀)) •
            capillaryLoad 1 h₁ (periodicWallPoint h₁ p) =
          ((liftCircle L h₀ z * nf₀)⁻¹) •
            ((-(1 - liftCircle L h₁ z * deriv (deriv (liftCircle L h₁)) z / nf₁ ^ 2)) •
              wallNormal (liftCircle L h₁) θ z) := by
      rw [div_eq_inv_mul, mul_smul, hScalarSimp h₁ hp₁]
    have hRhsEq :
        ((liftCircle L h₀ z * nf₀) / (liftCircle L h₀ z * nf₀)) •
            capillaryLoad 1 h₀ (periodicWallPoint h₀ p) =
          ((liftCircle L h₀ z * nf₀)⁻¹) •
            ((-(1 - liftCircle L h₀ z * deriv (deriv (liftCircle L h₀)) z / nf₀ ^ 2)) •
              wallNormal (liftCircle L h₀) θ z) := by
      rw [div_eq_inv_mul, mul_smul, hScalarSimp h₀ hp₀]
    have hDenPos : 0 < liftCircle L h₀ z * nf₀ := mul_pos (hp₀ _) (normalFactor_pos _ _)
    rw [show p.2 = z from rfl, hLhsEq, hRhsEq, ← smul_sub, norm_smul, Real.norm_eq_abs,
      abs_inv, abs_of_pos hDenPos]
    let s₁ := -(1 - liftCircle L h₁ z * deriv (deriv (liftCircle L h₁)) z / nf₁ ^ 2)
    let s₀ := -(1 - liftCircle L h₀ z * deriv (deriv (liftCircle L h₀)) z / nf₀ ^ 2)
    let w₁ := wallNormal (liftCircle L h₁) θ z
    let w₀ := wallNormal (liftCircle L h₀) θ z
    have hS_diff : |s₁ - s₀| ≤ K_curv * δ := by
      have hEq : s₁ - s₀ =
          (liftCircle L h₁ z * deriv (deriv (liftCircle L h₁)) z -
            liftCircle L h₀ z * deriv (deriv (liftCircle L h₀)) z) / nf₁ ^ 2 +
          liftCircle L h₀ z * deriv (deriv (liftCircle L h₀)) z * (nf₀ ^ 2 - nf₁ ^ 2) /
            (nf₁ ^ 2 * nf₀ ^ 2) := by
        dsimp only [s₁, s₀]
        have h1 : nf₁ ≠ 0 := (by linarith : 0 < nf₁).ne'
        have h0 : nf₀ ≠ 0 := (by linarith : 0 < nf₀).ne'
        field_simp [h1, h0]; ring
      have hNum1 : |liftCircle L h₁ z * deriv (deriv (liftCircle L h₁)) z -
            liftCircle L h₀ z * deriv (deriv (liftCircle L h₀)) z| ≤ (M₀ + M₂ + 1) * δ := by
        have hSplit : liftCircle L h₁ z * deriv (deriv (liftCircle L h₁)) z -
            liftCircle L h₀ z * deriv (deriv (liftCircle L h₀)) z =
            (liftCircle L h₁ z - liftCircle L h₀ z) * deriv (deriv (liftCircle L h₁)) z +
              liftCircle L h₀ z * (deriv (deriv (liftCircle L h₁)) z -
                deriv (deriv (liftCircle L h₀)) z) := by ring
        rw [hSplit]
        refine (abs_add_le _ _).trans ?_
        simp only [abs_mul]
        calc |liftCircle L h₁ z - liftCircle L h₀ z| * |deriv (deriv (liftCircle L h₁)) z| +
              |liftCircle L h₀ z| * |deriv (deriv (liftCircle L h₁)) z -
                deriv (deriv (liftCircle L h₀)) z|
            ≤ δ * (M₂ + 1) + M₀ * δ :=
                add_le_add (mul_le_mul (hD0 z) hd2_ub (abs_nonneg _) hδ0)
                  (mul_le_mul (hBd0 z) (hD2 z) (abs_nonneg _) hM0_nn)
          _ = (M₀ + M₂ + 1) * δ := by ring
      have hNF1Sq : 1 ≤ nf₁ ^ 2 := by nlinarith
      have hTerm1 : |(liftCircle L h₁ z * deriv (deriv (liftCircle L h₁)) z -
            liftCircle L h₀ z * deriv (deriv (liftCircle L h₀)) z) / nf₁ ^ 2| ≤
          (M₀ + M₂ + 1) * δ := by
        rw [abs_div, abs_of_pos (sq_pos_of_pos (by linarith : 0 < nf₁))]
        exact (div_le_self (abs_nonneg _) hNF1Sq).trans hNum1
      have hTerm2 : |liftCircle L h₀ z * deriv (deriv (liftCircle L h₀)) z * (nf₀ ^ 2 - nf₁ ^ 2) /
            (nf₁ ^ 2 * nf₀ ^ 2)| ≤ (M₀ + 1) * (M₂ + 1) * K_nf * δ := by
        rw [abs_div, abs_of_pos (mul_pos (sq_pos_of_pos (by linarith : 0 < nf₁))
          (sq_pos_of_pos (by linarith : 0 < nf₀))), abs_mul, abs_mul]
        have hSqDiff : |nf₀ ^ 2 - nf₁ ^ 2| ≤ K_nf * δ := by
          rw [abs_sub_comm]
          have hSq : nf₁ ^ 2 - nf₀ ^ 2 = (deriv (liftCircle L h₁) z - deriv (liftCircle L h₀) z) *
              (deriv (liftCircle L h₁) z + deriv (liftCircle L h₀) z) := by
            dsimp only [nf₁, nf₀, normalFactor]
            rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]; ring
          rw [hSq, abs_mul]
          have hSum : |deriv (liftCircle L h₁) z + deriv (liftCircle L h₀) z| ≤ K_nf := by
            have := (abs_add_le (deriv (liftCircle L h₁) z) (deriv (liftCircle L h₀) z)).trans
              (add_le_add hd1_ub (hBd1 z))
            dsimp only [K_nf]; linarith
          exact (mul_le_mul (hD1 z) hSum (abs_nonneg _) (by positivity)).trans_eq (mul_comm _ _)
        have hProd1 : |liftCircle L h₀ z| * |deriv (deriv (liftCircle L h₀)) z| ≤
            (M₀ + 1) * (M₂ + 1) :=
          mul_le_mul ((hBd0 z).trans (by linarith)) ((hBd2 z).trans (by linarith))
            (abs_nonneg _) (by positivity)
        calc |liftCircle L h₀ z| * |deriv (deriv (liftCircle L h₀)) z| * |nf₀ ^ 2 - nf₁ ^ 2| /
              (nf₁ ^ 2 * nf₀ ^ 2)
            ≤ |liftCircle L h₀ z| * |deriv (deriv (liftCircle L h₀)) z| * |nf₀ ^ 2 - nf₁ ^ 2| :=
                div_le_self (by positivity) (by nlinarith)
          _ ≤ (M₀ + 1) * (M₂ + 1) * (K_nf * δ) :=
                mul_le_mul hProd1 hSqDiff (abs_nonneg _) (by positivity)
          _ = (M₀ + 1) * (M₂ + 1) * K_nf * δ := by ring
      rw [hEq]
      exact (abs_add_le _ _).trans (add_le_add hTerm1 hTerm2 |>.trans_eq (by dsimp [K_curv]; ring))
    have hS_bd : |s₀| ≤ 1 + (M₀ + 1) * (M₂ + 1) := by
      dsimp only [s₀]
      rw [abs_neg]
      refine (abs_sub _ _).trans ?_
      rw [abs_one, abs_div, abs_of_pos (sq_pos_of_pos (by linarith : 0 < nf₀)), abs_mul]
      have hNum : |liftCircle L h₀ z| * |deriv (deriv (liftCircle L h₀)) z| ≤ (M₀ + 1) * (M₂ + 1) :=
        mul_le_mul ((hBd0 z).trans (by linarith)) ((hBd2 z).trans (by linarith))
          (abs_nonneg _) (by positivity)
      have hDiv : |liftCircle L h₀ z| * |deriv (deriv (liftCircle L h₀)) z| / nf₀ ^ 2 ≤
          (M₀ + 1) * (M₂ + 1) :=
        (div_le_self (by positivity) (by nlinarith : 1 ≤ nf₀ ^ 2)).trans hNum
      linarith
    have hw₁_norm : ‖w₁‖ = 1 :=
      norm_eq_one_of_sq_eq_one w₁ (wallNormal_norm_sq (liftCircle L h₁) θ z)
    have hw_diff : ‖w₁ - w₀‖ ≤ K_wn * δ := by
      have hInvNF : |nf₁⁻¹ - nf₀⁻¹| ≤ K_nf * δ := by
        rw [inv_sub_inv' (by linarith : nf₁ ≠ 0) (by linarith : nf₀ ≠ 0), abs_mul, abs_mul,
          abs_inv, abs_inv, abs_of_pos (by linarith : 0 < nf₁), abs_of_pos (by linarith : 0 < nf₀),
          abs_sub_comm]
        rw [show nf₁⁻¹ * |nf₁ - nf₀| * nf₀⁻¹ = |nf₁ - nf₀| / (nf₁ * nf₀) by ring]
        exact (div_le_self (abs_nonneg _) (by nlinarith)).trans hnfDiff
      let kC : ℝ := 1 + (M₁ + 1) * K_nf
      have hK_nf0 : 0 ≤ K_nf := by dsimp [K_nf]; linarith [hM1_nn]
      have hkC : 0 ≤ kC := by
        dsimp [kC]; exact add_nonneg zero_le_one (mul_nonneg (by linarith [hM1_nn]) hK_nf0)
      have hK_le : K_nf ≤ kC := by
        dsimp [kC]
        have h1 : K_nf ≤ (M₁ + 1) * K_nf := le_mul_of_one_le_left hK_nf0 (by linarith [hM1_nn])
        linarith
      have h0 : |w₁ 0 - w₀ 0| ≤ kC * δ := by
        change |Real.cos θ / nf₁ - Real.cos θ / nf₀| ≤ _
        rw [div_eq_mul_inv, div_eq_mul_inv, ← mul_sub, abs_mul]
        calc |Real.cos θ| * |nf₁⁻¹ - nf₀⁻¹|
            ≤ 1 * (K_nf * δ) := mul_le_mul (Real.abs_cos_le_one θ) hInvNF (abs_nonneg _) zero_le_one
          _ = K_nf * δ := one_mul _
          _ ≤ kC * δ := mul_le_mul_of_nonneg_right hK_le hδ0
      have h1 : |w₁ 1 - w₀ 1| ≤ kC * δ := by
        change |Real.sin θ / nf₁ - Real.sin θ / nf₀| ≤ _
        rw [div_eq_mul_inv, div_eq_mul_inv, ← mul_sub, abs_mul]
        calc |Real.sin θ| * |nf₁⁻¹ - nf₀⁻¹|
            ≤ 1 * (K_nf * δ) := mul_le_mul (Real.abs_sin_le_one θ) hInvNF (abs_nonneg _) zero_le_one
          _ = K_nf * δ := one_mul _
          _ ≤ kC * δ := mul_le_mul_of_nonneg_right hK_le hδ0
      have h2 : |w₁ 2 - w₀ 2| ≤ kC * δ := by
        change |-(deriv (liftCircle L h₁) z) / nf₁ - -(deriv (liftCircle L h₀) z) / nf₀| ≤ _
        have hEq2 : -(deriv (liftCircle L h₁) z) / nf₁ - -(deriv (liftCircle L h₀) z) / nf₀ =
            (deriv (liftCircle L h₀) z - deriv (liftCircle L h₁) z) / nf₀ +
              deriv (liftCircle L h₁) z * (nf₀⁻¹ - nf₁⁻¹) := by
          have hn1 : nf₁ ≠ 0 := (by linarith : 0 < nf₁).ne'
          have hn0 : nf₀ ≠ 0 := (by linarith : 0 < nf₀).ne'
          field_simp [hn1, hn0]; ring
        rw [hEq2]
        refine (abs_add_le _ _).trans ?_
        rw [abs_div, abs_of_pos (by linarith : 0 < nf₀), abs_mul, abs_sub_comm (nf₀⁻¹),
          abs_sub_comm (deriv (liftCircle L h₀) z)]
        have hA : |deriv (liftCircle L h₁) z - deriv (liftCircle L h₀) z| / nf₀ ≤ δ :=
          (div_le_self (abs_nonneg _) hnf₀).trans (hD1 z)
        have hB : |deriv (liftCircle L h₁) z| * |nf₁⁻¹ - nf₀⁻¹| ≤
            (M₁ + 1) * K_nf * δ := by
          calc |deriv (liftCircle L h₁) z| * |nf₁⁻¹ - nf₀⁻¹|
              ≤ (M₁ + 1) * (K_nf * δ) :=
                  mul_le_mul hd1_ub hInvNF (abs_nonneg _) (by linarith [hM1_nn])
            _ = (M₁ + 1) * K_nf * δ := by ring
        calc |deriv (liftCircle L h₁) z - deriv (liftCircle L h₀) z| / nf₀ +
              |deriv (liftCircle L h₁) z| * |nf₁⁻¹ - nf₀⁻¹|
            ≤ δ + (M₁ + 1) * K_nf * δ := add_le_add hA hB
          _ = kC * δ := by dsimp [kC]; ring
      have hKwn : K_wn = 2 * kC := rfl
      apply le_of_sq_le_sq _ (mul_nonneg (hKwn ▸ mul_nonneg zero_le_two hkC) hδ0)
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
      have hkCδ : 0 ≤ kC * δ := mul_nonneg hkC hδ0
      have hS0 := (sq_le_sq₀ (abs_nonneg _) hkCδ).2 h0
      have hS1 := (sq_le_sq₀ (abs_nonneg _) hkCδ).2 h1
      have hS2 := (sq_le_sq₀ (abs_nonneg _) hkCδ).2 h2
      simp only [PiLp.sub_apply, sq_abs] at hS0 hS1 hS2 ⊢
      have hSum : (w₁ 0 - w₀ 0) ^ 2 + (w₁ 1 - w₀ 1) ^ 2 + (w₁ 2 - w₀ 2) ^ 2 ≤ 4 * (kC * δ) ^ 2 := by
        linarith [hS0, hS1, hS2, sq_nonneg (kC * δ)]
      have hEqSq : 4 * (kC * δ) ^ 2 = (K_wn * δ) ^ 2 := by rw [hKwn]; ring
      exact hSum.trans_eq hEqSq
    have hVec : ‖s₁ • w₁ - s₀ • w₀‖ ≤ (K_curv + (1 + (M₀ + 1) * (M₂ + 1)) * K_wn) * δ := by
      have hSplit : s₁ • w₁ - s₀ • w₀ = (s₁ - s₀) • w₁ + s₀ • (w₁ - w₀) := by
        rw [sub_smul, smul_sub]; abel
      rw [hSplit]
      have hT1 : ‖(s₁ - s₀) • w₁‖ ≤ K_curv * δ := by
        rw [norm_smul, Real.norm_eq_abs, hw₁_norm, mul_one]; exact hS_diff
      have hT2 : ‖s₀ • (w₁ - w₀)‖ ≤ (1 + (M₀ + 1) * (M₂ + 1)) * K_wn * δ := by
        rw [norm_smul, Real.norm_eq_abs]
        exact (mul_le_mul hS_bd hw_diff (norm_nonneg _)
          (add_nonneg zero_le_one (mul_nonneg (by linarith [hM0_nn]) (by linarith [hM2_nn])))).trans_eq
          (by ring)
      exact (norm_add_le ((s₁ - s₀) • w₁) (s₀ • (w₁ - w₀))).trans
        ((add_le_add hT1 hT2).trans_eq (add_mul K_curv ((1 + (M₀ + 1) * (M₂ + 1)) * K_wn) δ).symm)
    have hDen : (liftCircle L h₀ z * nf₀)⁻¹ ≤ m₀⁻¹ :=
      inv_anti₀ hm₀
        (calc m₀ ≤ liftCircle L h₀ z := hMin₀ z
          _ = liftCircle L h₀ z * 1 := (mul_one _).symm
          _ ≤ liftCircle L h₀ z * nf₀ := mul_le_mul_of_nonneg_left hnf₀ (hp₀ (z : AddCircle L)).le)
    calc (liftCircle L h₀ z * nf₀)⁻¹ * ‖s₁ • w₁ - s₀ • w₀‖
        ≤ m₀⁻¹ * ((K_curv + (1 + (M₀ + 1) * (M₂ + 1)) * K_wn) * δ) :=
            mul_le_mul hDen hVec (norm_nonneg _) (inv_nonneg.mpr hm₀.le)
      _ = Cw * δ := (mul_assoc _ _ _).symm

private noncomputable def invLoadOf {L : ℝ} [Fact (0 < L)] {h₀ : AddCircle L → ℝ}
    {hc₀ : Continuous h₀} (A₀ : PeriodicAveraging hc₀)
    (U : fixedVelocity A₀) (P : fixedPressure A₀) : invariantLoad A₀ :=
  ⟨((periodicViscousForm hc₀ 1 (U : periodicH1Graph hc₀) -
      ((InnerProductSpace.toDual ℝ (PeriodicSourceLp h₀)) (P : PeriodicSourceLp h₀)).comp
        ((periodicDivergence h₀).comp (periodicH1Graph hc₀).subtypeL))).comp A₀.velocity,
    by
      change (((_ : periodicH1Graph hc₀ →L[ℝ] ℝ).comp A₀.velocity).comp A₀.velocity) -
          ((_ : periodicH1Graph hc₀ →L[ℝ] ℝ).comp A₀.velocity) = 0
      ext v
      simp only [sub_apply, ContinuousLinearMap.comp_apply, zero_apply, A₀.velocity_idempotent]
      ring⟩

private theorem invLoadOf_apply {L : ℝ} [Fact (0 < L)] {h₀ : AddCircle L → ℝ}
    {hc₀ : Continuous h₀} (A₀ : PeriodicAveraging hc₀)
    (U : fixedVelocity A₀) (P : fixedPressure A₀) (v : periodicH1Graph hc₀) :
    ((invLoadOf A₀ U P : invariantLoad A₀) : periodicH1Graph hc₀ →L[ℝ] ℝ) v =
      periodicViscousForm hc₀ 1 (U : periodicH1Graph hc₀) (A₀.velocity v) -
        ⟪(P : PeriodicSourceLp h₀), periodicDivergence h₀ (A₀.velocity v)⟫_ℝ := by
  have h2 :
      ((InnerProductSpace.toDual ℝ (PeriodicSourceLp h₀)) (P : PeriodicSourceLp h₀)).comp
        ((periodicDivergence h₀).comp (periodicH1Graph hc₀).subtypeL) (A₀.velocity v) =
        ⟪(P : PeriodicSourceLp h₀), periodicDivergence h₀ (A₀.velocity v)⟫_ℝ := by
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
    exact InnerProductSpace.toDual_apply_apply
  exact congrArg (fun t ↦ periodicViscousForm hc₀ 1 (U : periodicH1Graph hc₀) (A₀.velocity v) - t) h2

private theorem weakTraction_invLoadOf {L : ℝ} [Fact (0 < L)] {h₀ : AddCircle L → ℝ}
    {hc₀ : Continuous h₀} (A₀ : PeriodicAveraging hc₀)
    (hVisc : ∀ u v : periodicH1Graph hc₀,
      periodicViscousForm hc₀ 1 (A₀.velocity u) v = periodicViscousForm hc₀ 1 u (A₀.velocity v))
    (U : fixedVelocity A₀) (P : fixedPressure A₀) :
    IsPeriodicWeakTraction A₀ 1 (invLoadOf A₀ U P) (fixedConstraint A₀ U)
      (U, WithLp.toLp 2 (P, (0 : ℝ))) := by
  refine ⟨rfl, fun v ↦ ?_⟩
  have hV : periodicViscousForm hc₀ 1 (U : periodicH1Graph hc₀) (A₀.velocity v) =
      periodicViscousForm hc₀ 1 (U : periodicH1Graph hc₀) v :=
    (hVisc (U : periodicH1Graph hc₀) v).symm.trans
      (congrArg (fun u ↦ periodicViscousForm hc₀ 1 u v) (velocity_fixed A₀ U))
  have hD : ⟪(P : PeriodicSourceLp h₀), periodicDivergence h₀ (A₀.velocity v)⟫_ℝ =
      ⟪(P : PeriodicSourceLp h₀), periodicDivergence h₀ v⟫_ℝ :=
    calc ⟪(P : PeriodicSourceLp h₀), periodicDivergence h₀ (A₀.velocity v)⟫_ℝ
        = ⟪(P : PeriodicSourceLp h₀), A₀.pressure (periodicDivergence h₀ v)⟫_ℝ := by
            rw [A₀.divergence_avg v]
      _ = ⟪A₀.pressure (P : PeriodicSourceLp h₀), periodicDivergence h₀ v⟫_ℝ :=
            (A₀.pressure_adjoint (P : PeriodicSourceLp h₀) (periodicDivergence h₀ v)).symm
      _ = ⟪(P : PeriodicSourceLp h₀), periodicDivergence h₀ v⟫_ℝ := by
            rw [pressure_fixed A₀ P]
  have hZ :
      periodicViscousForm hc₀ 1 (U : periodicH1Graph hc₀) v -
          ⟪(P : PeriodicSourceLp h₀), periodicDivergence h₀ v⟫_ℝ -
          (0 : ℝ) * periodicAxialIntegral hc₀ v =
        periodicViscousForm hc₀ 1 (U : periodicH1Graph hc₀) v -
          ⟪(P : PeriodicSourceLp h₀), periodicDivergence h₀ v⟫_ℝ :=
    (congrArg (fun t ↦ periodicViscousForm hc₀ 1 (U : periodicH1Graph hc₀) v -
        ⟪(P : PeriodicSourceLp h₀), periodicDivergence h₀ v⟫_ℝ - t)
      (zero_mul (periodicAxialIntegral hc₀ v))).trans (sub_zero _)
  exact (hZ.trans (congrArg₂ (· - ·) hV.symm hD.symm)).trans (invLoadOf_apply A₀ U P v).symm

private theorem integral_periodicProjection_tube {L : ℝ} [Fact (0 < L)]
    {h : AddCircle L → ℝ} (hc : Continuous h) {g : PeriodicSpace L → ℝ}
    (hg : Integrable g (volume.restrict (tube h))) :
    (∫ q in tube h, g q) = ∫ x in fundamentalTube h, g (periodicProjection L x) := by
  have hPres := measurePreserving_periodicProjection_tube hc
  rw [← hPres.map_eq, integral_map hPres.measurable.aemeasurable
    (by rw [hPres.map_eq]; exact hg.aestronglyMeasurable)]

private theorem fixedConstraint_base_zero {L : ℝ} [Fact (0 < L)] {h₀ : AddCircle L → ℝ}
    {hc₀ : Continuous h₀} (hh₀1 : ContDiff ℝ 1 (liftCircle L h₀)) (hp₀ : ∀ z, 0 < h₀ z)
    (A₀ : PeriodicAveraging hc₀) {u₀ : Velocity L}
    (hs₀_velInt : ContDiffOn ℝ 2 (liftField L u₀) (liftedTube h₀))
    (hs₀_incomp : ∀ x ∈ liftedTube h₀,
      divergenceOf (fderivWithin ℝ (liftField L u₀) (liftedTube h₀) x) = 0)
    (hs₀_ax : (∫ x in fundamentalTube h₀, liftField L u₀ x 2) = 0)
    (U₀_jet : periodicH1Graph hc₀)
    (hU₀_fst : ⇑(U₀_jet : PeriodicSobolevJet h₀).fst =ᵐ[volume.restrict (tube h₀)] u₀)
    (hU₀_snd : ∀ᵐ x ∂volume.restrict (fundamentalTube h₀),
      gradientOperator (liftField L (U₀_jet : PeriodicSobolevJet h₀).snd x) =
        fderivWithin ℝ (liftField L u₀) (liftedClosedTube h₀) x)
    (hU₀_fix_mem : U₀_jet ∈ fixedVelocity A₀) :
    fixedConstraint A₀ ⟨U₀_jet, hU₀_fix_mem⟩ = 0 := by
  have hPres₀ := measurePreserving_periodicProjection_tube hc₀
  apply WithLp.ofLp_injective 2
  apply Prod.ext
  · apply Subtype.ext
    change periodicDivergence h₀ U₀_jet = 0
    apply Lp.ext
    have hMapLp : ∀ᵐ x ∂volume.restrict (fundamentalTube h₀),
        ((ContinuousLinearMap.compLpL 2 (volume.restrict (tube h₀)) gradientTrace)
          (U₀_jet : PeriodicSobolevJet h₀).snd) (periodicProjection L x) = 0 := by
      have hCoe := hPres₀.quasiMeasurePreserving.tendsto_ae.eventually
        (ContinuousLinearMap.coeFn_compLpL gradientTrace (p := 2) (U₀_jet : PeriodicSobolevJet h₀).snd)
      filter_upwards [hCoe, hU₀_snd, ae_restrict_mem (measurableSet_fundamentalTube hc₀)]
        with x hx1 hxU hFT
      refine hx1.trans ?_
      change gradientTrace (liftField L (U₀_jet : PeriodicSobolevJet h₀).snd x) = 0
      rw [gradientTrace_apply, ← divergenceOf_gradientOperator, hxU]
      have hEqD : fderivWithin ℝ (liftField L u₀) (liftedClosedTube h₀) x =
          fderivWithin ℝ (liftField L u₀) (liftedTube h₀) x := by
        have hOpen₀ := isOpen_liftedTube hc₀
        rw [fderivWithin_of_isOpen hOpen₀ hFT.1]
        exact ((hs₀_velInt.contDiffAt (hOpen₀.mem_nhds hFT.1)).differentiableAt
          (by simp)).hasFDerivAt.hasFDerivWithinAt.fderivWithin
          (uniqueDiffOn_liftedClosedTube hc₀ hp₀ (hh₀1.differentiable one_ne_zero) x
            (subset_closure hFT.1))
      rw [hEqD]
      exact hs₀_incomp x hFT.1
    have hZeroTube : ↑↑((ContinuousLinearMap.compLpL 2 (volume.restrict (tube h₀)) gradientTrace)
        (U₀_jet : PeriodicSobolevJet h₀).snd) =ᵐ[
          Measure.map (periodicProjection L) (volume.restrict (fundamentalTube h₀))]
        (fun _ : PeriodicSpace L ↦ (0 : ℝ)) :=
      (ae_map_iff hPres₀.measurable.aemeasurable
        (measurableSet_eq_fun (Lp.stronglyMeasurable _).measurable measurable_const)).2 hMapLp
    rw [hPres₀.map_eq] at hZeroTube
    exact hZeroTube.trans (Lp.coeFn_zero ℝ 2 (volume.restrict (tube h₀))).symm
  · have : IsFiniteMeasure (volume.restrict (tube h₀)) := isFiniteMeasure_restrict_periodicTube hc₀
    change periodicAxialIntegral hc₀ U₀_jet = 0
    rw [periodicAxialIntegral_apply]
    have hMap : (∫ q in tube h₀, (U₀_jet : PeriodicSobolevJet h₀).fst q 2) =
        ∫ x in fundamentalTube h₀, liftField L u₀ x 2 := by
      change (∫ q in tube h₀, (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) (2 : Fin 3) ∘
          ⇑(U₀_jet : PeriodicSobolevJet h₀).fst) q) = _
      rw [integral_periodicProjection_tube hc₀
        (((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) (2 : Fin 3)).comp_memLp'
          (Lp.memLp (U₀_jet : PeriodicSobolevJet h₀).fst)).integrable one_le_two)]
      refine integral_congr_ae ?_
      filter_upwards [hPres₀.quasiMeasurePreserving.tendsto_ae.eventually hU₀_fst] with x hx
      exact congrArg (fun v : Cartesian ↦ v 2) hx
    rw [hMap, hs₀_ax]

private theorem div_bound_of_pullback {L : ℝ} [Fact (0 < L)]
    {h₀ h₁ : AddCircle L → ℝ} {hc₀ : Continuous h₀}
    (hh₀1 : ContDiff ℝ 1 (liftCircle L h₀)) (hh₁1 : ContDiff ℝ 1 (liftCircle L h₁))
    (hp₀ : ∀ z, 0 < h₀ z) (hp₁ : ∀ z, 0 < h₁ z)
    (A₀ : PeriodicAveraging hc₀) {u₁ : Velocity L}
    (hs₁_velInt : ContDiffOn ℝ 2 (liftField L u₁) (liftedTube h₁))
    (hs₁_incomp : ∀ x ∈ liftedTube h₁,
      divergenceOf (fderivWithin ℝ (liftField L u₁) (liftedTube h₁) x) = 0)
    {δ kJ M₁norm : ℝ} (hδ0 : 0 ≤ δ) (hkJ0 : 0 ≤ kJ)
    (haPos : ∀ z, 0 < radialRatio h₁ h₀ z)
    (ha2 : ContDiff ℝ 2 (radialRatio h₁ h₀))
    (ha1 : ContDiff ℝ 1 (radialRatio h₁ h₀))
    (hJ_bd : ∀ x ∈ fundamentalTube h₀,
      ‖inverseDifferential 1 (radialRatio h₁ h₀) x‖ ≤ 2 ∧
        ‖inverseDifferential 1 (radialRatio h₁ h₀) x - ContinuousLinearMap.id ℝ Cartesian‖ ≤ kJ * δ)
    (U₁_jet : periodicH1Graph hc₀)
    (hU₁_snd : ∀ᵐ x ∂volume.restrict (fundamentalTube h₀),
      gradientOperator (liftField L (U₁_jet : PeriodicSobolevJet h₀).snd x) =
        fderivWithin ℝ (liftField L (u₁ ∘ relPeriodic h₁ h₀)) (liftedClosedTube h₀) x)
    (hU₁_fix : U₁_jet ∈ fixedVelocity A₀)
    (hU₁_snd_le : ‖(U₁_jet : PeriodicSobolevJet h₀).snd‖ ≤ M₁norm) :
    ‖((fixedConstraint A₀ ⟨U₁_jet, hU₁_fix⟩).fst : PeriodicSourceLp h₀)‖ ≤ 3 * kJ * δ * M₁norm := by
  have hc₁ : Continuous h₁ := continuous_coinduced_dom.mpr hh₁1.continuous
  let a := radialRatio h₁ h₀
  let Θ := graphChart one_pos ha1.continuous haPos
  let J := inverseDifferential 1 a
  let uTil : Velocity L := u₁ ∘ relPeriodic h₁ h₀
  have hLiftU : liftField L uTil = liftField L u₁ ∘ Θ := by
    funext x
    change u₁ (relPeriodic h₁ h₀ (periodicProjection L x)) = u₁ (periodicProjection L (Θ x))
    rw [relPeriodic_projection ha1.continuous haPos x]
  have hPres₀ := measurePreserving_periodicProjection_tube hc₀
  have hFinTube₀ : IsFiniteMeasure (volume.restrict (tube h₀)) :=
    isFiniteMeasure_restrict_periodicTube hc₀
  have hFinFT₀ : IsFiniteMeasure (volume.restrict (fundamentalTube h₀)) := ⟨by
    have hFin := hFinTube₀.measure_univ_lt_top
    rwa [← hPres₀.map_eq, Measure.map_apply hPres₀.measurable MeasurableSet.univ,
      Set.preimage_univ] at hFin⟩
  let U₁ : fixedVelocity A₀ := ⟨U₁_jet, hU₁_fix⟩
  let div_lp := (fixedConstraint A₀ U₁).fst
  have hDivAE : ∀ᵐ x ∂volume.restrict (fundamentalTube h₀),
      |liftField L (div_lp : PeriodicSourceLp h₀) x| ≤
        (3 * kJ * δ) * ‖liftField L (U₁_jet : PeriodicSobolevJet h₀).snd x‖ := by
    have hTrAE := hPres₀.quasiMeasurePreserving.tendsto_ae.eventually
      (ContinuousLinearMap.coeFn_compLpL gradientTrace (p := 2)
        (U₁_jet : PeriodicSobolevJet h₀).snd)
    filter_upwards [hTrAE, hU₁_snd, ae_restrict_mem (measurableSet_fundamentalTube hc₀)]
      with x hxTr hxU hFT
    change liftField L (div_lp : PeriodicSourceLp h₀) x =
        gradientTrace (liftField L (U₁_jet : PeriodicSobolevJet h₀).snd x) at hxTr
    rw [hxTr, gradientTrace_apply, ← divergenceOf_gradientOperator]
    have hOpen₀ := isOpen_liftedTube hc₀
    have hOpen₁ := isOpen_liftedTube hc₁
    have hThetaT₁ : Θ x ∈ liftedTube h₁ :=
      (graphChart_mem_liftedTube_iff ha1.continuous hp₁ hp₀ x).2 hFT.1
    have hDiffU₁ : DifferentiableAt ℝ (liftField L u₁) (Θ x) :=
      (hs₁_velInt.contDiffAt (hOpen₁.mem_nhds hThetaT₁)).differentiableAt (by simp)
    have hUnique₀ := uniqueDiffOn_liftedClosedTube hc₀ hp₀ (hh₀1.differentiable one_ne_zero)
    have hDiffUTil : DifferentiableAt ℝ (liftField L uTil) x :=
      (hs₁_velInt.comp (contDiff_radialMap (ha2.div_const 1)).contDiffOn
        (fun y hy ↦ (graphChart_mem_liftedTube_iff ha1.continuous hp₁ hp₀ y).2 hy)
        |>.congr (fun y _ ↦ hLiftU ▸ rfl)).contDiffAt (hOpen₀.mem_nhds hFT.1) |>.differentiableAt (by simp)
    have hGuEq : gradientOperator (liftField L (U₁_jet : PeriodicSobolevJet h₀).snd x) =
        fderiv ℝ (liftField L uTil) x := by
      rw [hxU]
      exact hDiffUTil.hasFDerivAt.hasFDerivWithinAt.fderivWithin (hUnique₀ x (subset_closure hFT.1))
    have hThetaEq : graphChart one_pos ha1.continuous haPos x = Θ x := rfl
    have hDiv0 : divergenceOf ((fderiv ℝ (liftField L uTil) x).comp (J x)) = 0 := by
      have hLiftAt : fderiv ℝ (liftField L uTil) x =
          fderiv ℝ (liftField L u₁ ∘ graphChart one_pos ha1.continuous haPos) x :=
        congrArg (fun f ↦ fderiv ℝ f x) hLiftU
      rw [hLiftAt]
      dsimp only [J]
      rw [fderiv_pullback_comp_inverse one_pos ha1 haPos hDiffU₁, hThetaEq,
        ← fderivWithin_of_isOpen hOpen₁ hThetaT₁]
      exact hs₁_incomp (Θ x) hThetaT₁
    have hEqSub : divergenceOf (gradientOperator (liftField L (U₁_jet : PeriodicSobolevJet h₀).snd x)) =
        divergenceOf ((fderiv ℝ (liftField L uTil) x).comp (ContinuousLinearMap.id ℝ Cartesian - J x)) := by
      rw [hGuEq]
      have hSplit : fderiv ℝ (liftField L uTil) x =
          (fderiv ℝ (liftField L uTil) x).comp (J x) +
            (fderiv ℝ (liftField L uTil) x).comp (ContinuousLinearMap.id ℝ Cartesian - J x) := by
        ext w; simp
      conv_lhs => rw [hSplit]
      unfold divergenceOf
      have hDiv0' := hDiv0
      unfold divergenceOf at hDiv0'
      simp only [add_apply, PiLp.add_apply, Finset.sum_add_distrib]
      rw [hDiv0', zero_add]
    rw [hEqSub, ← hGuEq]
    let M := (gradientOperator (liftField L (U₁_jet : PeriodicSobolevJet h₀).snd x)).comp
      (ContinuousLinearMap.id ℝ Cartesian - J x)
    have hM : |divergenceOf M| ≤ 3 * ‖M‖ := by
      unfold divergenceOf
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have hTerm (i : Fin 3) : |M (EuclideanSpace.single i (1 : ℝ)) i| ≤ ‖M‖ := by
        have h1 : |M (EuclideanSpace.single i (1 : ℝ)) i| ≤ ‖M (EuclideanSpace.single i (1 : ℝ))‖ :=
          by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (M (EuclideanSpace.single i 1)) i
        have h2 := M.le_opNorm (EuclideanSpace.single i (1 : ℝ))
        have hN : ‖(EuclideanSpace.single i (1 : ℝ) : Cartesian)‖ = 1 := by simp [PiLp.norm_single]
        rw [hN, mul_one] at h2
        exact h1.trans h2
      calc ∑ i : Fin 3, |M (EuclideanSpace.single i 1) i|
          ≤ ∑ _i : Fin 3, ‖M‖ := Finset.sum_le_sum fun i _ ↦ hTerm i
        _ = 3 * ‖M‖ := by simp
    have hMop : ‖M‖ ≤ ‖liftField L (U₁_jet : PeriodicSobolevJet h₀).snd x‖ * (kJ * δ) := by
      refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
      have h1 := opNorm_le_norm_cartesianFrobenius
        (gradientOperator (liftField L (U₁_jet : PeriodicSobolevJet h₀).snd x))
      rw [cartesianFrobenius_gradientOperator] at h1
      have h2 : ‖ContinuousLinearMap.id ℝ Cartesian - J x‖ ≤ kJ * δ := by
        rw [norm_sub_rev]; exact (hJ_bd x hFT).2
      exact mul_le_mul h1 h2 (norm_nonneg _) (norm_nonneg _)
    calc |divergenceOf M| ≤ 3 * ‖M‖ := hM
      _ ≤ 3 * (‖liftField L (U₁_jet : PeriodicSobolevJet h₀).snd x‖ * (kJ * δ)) :=
          mul_le_mul_of_nonneg_left hMop (by norm_num)
      _ = (3 * kJ * δ) * ‖liftField L (U₁_jet : PeriodicSobolevJet h₀).snd x‖ := by ring
  have hN1 : ‖(div_lp : PeriodicSourceLp h₀)‖ =
      (eLpNorm (liftField L (div_lp : PeriodicSourceLp h₀)) 2 (volume.restrict (fundamentalTube h₀))).toReal := by
    rw [← Lp.norm_compMeasurePreserving (div_lp : PeriodicSourceLp h₀) hPres₀, Lp.norm_def]
    exact congrArg ENNReal.toReal (eLpNorm_congr_ae (Lp.coeFn_compMeasurePreserving _ hPres₀))
  have hN2 : ‖(U₁_jet : PeriodicSobolevJet h₀).snd‖ =
      (eLpNorm (liftField L (U₁_jet : PeriodicSobolevJet h₀).snd) 2
        (volume.restrict (fundamentalTube h₀))).toReal := by
    rw [← Lp.norm_compMeasurePreserving (U₁_jet : PeriodicSobolevJet h₀).snd hPres₀, Lp.norm_def]
    exact congrArg ENNReal.toReal (eLpNorm_congr_ae (Lp.coeFn_compMeasurePreserving _ hPres₀))
  have hElp : eLpNorm (liftField L (div_lp : PeriodicSourceLp h₀)) 2 (volume.restrict (fundamentalTube h₀)) ≤
      ENNReal.ofReal (3 * kJ * δ) *
        eLpNorm (liftField L (U₁_jet : PeriodicSobolevJet h₀).snd) 2 (volume.restrict (fundamentalTube h₀)) := by
    have hC := eLpNorm_const_smul (3 * kJ * δ)
      (fun x ↦ ‖liftField L (U₁_jet : PeriodicSobolevJet h₀).snd x‖) 2 (volume.restrict (fundamentalTube h₀))
    have hM : eLpNorm (liftField L (div_lp : PeriodicSourceLp h₀)) 2 (volume.restrict (fundamentalTube h₀)) ≤
        eLpNorm (fun x ↦ (3 * kJ * δ) * ‖liftField L (U₁_jet : PeriodicSobolevJet h₀).snd x‖) 2
          (volume.restrict (fundamentalTube h₀)) :=
      eLpNorm_mono_ae (hDivAE.mono fun x hx ↦ by
        rw [Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hkJ0) hδ0) (norm_nonneg _))]
        exact hx)
    refine hM.trans ?_
    have hEqFun : (fun x ↦ (3 * kJ * δ) * ‖liftField L (U₁_jet : PeriodicSobolevJet h₀).snd x‖) =
        (3 * kJ * δ) • fun x ↦ ‖liftField L (U₁_jet : PeriodicSobolevJet h₀).snd x‖ := rfl
    rw [hEqFun, hC, eLpNorm_norm, Real.enorm_eq_ofReal_abs,
      abs_of_nonneg (mul_nonneg (mul_nonneg (by norm_num) hkJ0) hδ0)]
  have hFinE : eLpNorm (liftField L (U₁_jet : PeriodicSobolevJet h₀).snd) 2
      (volume.restrict (fundamentalTube h₀)) ≠ ⊤ :=
    ((Lp.memLp _).comp_measurePreserving hPres₀).eLpNorm_lt_top.ne
  rw [hN1]
  calc (eLpNorm (liftField L (div_lp : PeriodicSourceLp h₀)) 2 (volume.restrict (fundamentalTube h₀))).toReal
      ≤ (ENNReal.ofReal (3 * kJ * δ) *
          eLpNorm (liftField L (U₁_jet : PeriodicSobolevJet h₀).snd) 2
            (volume.restrict (fundamentalTube h₀))).toReal :=
          ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hFinE) hElp
    _ = (3 * kJ * δ) * ‖(U₁_jet : PeriodicSobolevJet h₀).snd‖ := by
        rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (mul_nonneg (mul_nonneg (by norm_num) hkJ0) hδ0), ← hN2]
    _ ≤ (3 * kJ * δ) * M₁norm := mul_le_mul_of_nonneg_left hU₁_snd_le (mul_nonneg (mul_nonneg (by norm_num) hkJ0) hδ0)

private theorem axial_bound_of_pullback {L : ℝ} [Fact (0 < L)]
    {h₀ h₁ : AddCircle L → ℝ} {hc₀ : Continuous h₀}
    (hh₁1 : ContDiff ℝ 1 (liftCircle L h₁))
    (hp₀ : ∀ z, 0 < h₀ z) (hp₁ : ∀ z, 0 < h₁ z)
    {u₁ : Velocity L}
    (hs₁_ax : (∫ x in fundamentalTube h₁, liftField L u₁ x 2) = 0)
    {δ kAsq M₁norm : ℝ} (hδ0 : 0 ≤ δ) (hkAsq0 : 0 ≤ kAsq)
    (haPos : ∀ z, 0 < radialRatio h₁ h₀ z)
    (ha1 : ContDiff ℝ 1 (radialRatio h₁ h₀))
    (haSq_bd : ∀ z, |radialRatio h₁ h₀ z ^ 2 - 1| ≤ kAsq * δ)
    (haSq_ub : ∀ z, radialRatio h₁ h₀ z ^ 2 ≤ 4)
    (U₁_jet : periodicH1Graph hc₀)
    (hU₁_fst : ⇑(U₁_jet : PeriodicSobolevJet h₀).fst =ᵐ[volume.restrict (tube h₀)]
      (u₁ ∘ relPeriodic h₁ h₀))
    (hU₁_fst_le : ‖(U₁_jet : PeriodicSobolevJet h₀).fst‖ ≤ M₁norm) :
    |periodicAxialIntegral hc₀ U₁_jet| ≤
      kAsq * δ * (((volume.restrict (fundamentalTube h₀)).real univ) ^ (1 / 2 : ℝ)) * M₁norm := by
  have hc₁ : Continuous h₁ := continuous_coinduced_dom.mpr hh₁1.continuous
  let a := radialRatio h₁ h₀
  let Θ := graphChart one_pos ha1.continuous haPos
  let uTil : Velocity L := u₁ ∘ relPeriodic h₁ h₀
  have hLiftU : liftField L uTil = liftField L u₁ ∘ Θ := by
    funext x
    change u₁ (relPeriodic h₁ h₀ (periodicProjection L x)) = u₁ (periodicProjection L (Θ x))
    rw [relPeriodic_projection ha1.continuous haPos x]
  have hPres₀ := measurePreserving_periodicProjection_tube hc₀
  have hFinTube₀ : IsFiniteMeasure (volume.restrict (tube h₀)) :=
    isFiniteMeasure_restrict_periodicTube hc₀
  have hFinFT₀ : IsFiniteMeasure (volume.restrict (fundamentalTube h₀)) := ⟨by
    have hFin := hFinTube₀.measure_univ_lt_top
    rwa [← hPres₀.map_eq, Measure.map_apply hPres₀.measurable MeasurableSet.univ,
      Set.preimage_univ] at hFin⟩
  let V_FT : ℝ := ((volume.restrict (fundamentalTube h₀)).real univ) ^ (1 / 2 : ℝ)
  have hVFT0 : 0 ≤ V_FT := Real.rpow_nonneg MeasureTheory.measureReal_nonneg _
  rw [periodicAxialIntegral_apply]
  have hMap0 : (∫ q in tube h₀, (U₁_jet : PeriodicSobolevJet h₀).fst q 2) =
      ∫ x in fundamentalTube h₀, liftField L uTil x 2 := by
    change (∫ q in tube h₀, (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) (2 : Fin 3) ∘
        ⇑(U₁_jet : PeriodicSobolevJet h₀).fst) q) = _
    rw [integral_periodicProjection_tube hc₀
      (((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) (2 : Fin 3)).comp_memLp'
        (Lp.memLp (U₁_jet : PeriodicSobolevJet h₀).fst)).integrable one_le_two)]
    refine integral_congr_ae ?_
    filter_upwards [hPres₀.quasiMeasurePreserving.tendsto_ae.eventually hU₁_fst] with x hx
    exact congrArg (fun v : Cartesian ↦ v 2) hx
  have hZero1 : (∫ x in fundamentalTube h₀, a (x 2) ^ 2 * liftField L uTil x 2) = 0 := by
    have hImgFT : Θ '' fundamentalTube h₀ = fundamentalTube h₁ :=
      graphChart_image_fundamentalTube ha1.continuous hp₁ hp₀
    have hCh : (∫ y in fundamentalTube h₁, liftField L u₁ y 2) =
        ∫ x in fundamentalTube h₀, a (x 2) ^ 2 * liftField L uTil x 2 := by
      rw [← hImgFT, integral_graphChart one_pos ha1 haPos (measurableSet_fundamentalTube hc₀)]
      refine setIntegral_congr_fun (measurableSet_fundamentalTube hc₀) fun x _ ↦ ?_
      dsimp only [a]
      rw [div_one]
      change radialRatio h₁ h₀ (x 2) ^ 2 * (liftField L u₁ ∘ Θ) x 2 = _
      rw [← hLiftU]
    rw [← hCh]
    exact hs₁_ax
  have hInt1 : IntegrableOn (fun x ↦ liftField L uTil x 2) (fundamentalTube h₀) volume := by
    have hMemUTil : MemLp (liftField L uTil) 2 (volume.restrict (fundamentalTube h₀)) :=
      ((Lp.memLp _).comp_measurePreserving hPres₀).ae_eq
        (hPres₀.quasiMeasurePreserving.tendsto_ae.eventually hU₁_fst)
    exact ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) (2 : Fin 3)).comp_memLp' hMemUTil).integrable
      one_le_two
  have hInt2 : IntegrableOn (fun x ↦ a (x 2) ^ 2 * liftField L uTil x 2)
      (fundamentalTube h₀) volume := by
    have hMemA : MemLp (fun x : Cartesian ↦ a (x 2) ^ 2) 2 (volume.restrict (fundamentalTube h₀)) :=
      MemLp.of_bound ((ha1.continuous.comp
        (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 2).continuous).pow 2).aestronglyMeasurable
        4 (ae_of_all _ fun x ↦ by rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact haSq_ub (x 2))
    have hMemUTil2 : MemLp (fun x ↦ liftField L uTil x 2) 2 (volume.restrict (fundamentalTube h₀)) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) (2 : Fin 3)).comp_memLp'
        (((Lp.memLp _).comp_measurePreserving hPres₀).ae_eq
          (hPres₀.quasiMeasurePreserving.tendsto_ae.eventually hU₁_fst))
    exact hMemA.integrable_mul hMemUTil2
  rw [hMap0, ← sub_zero (∫ x in fundamentalTube h₀, liftField L uTil x 2), ← hZero1,
    ← integral_sub hInt1 hInt2]
  have hSubEq : (fun x ↦ liftField L uTil x 2 - a (x 2) ^ 2 * liftField L uTil x 2) =
      fun x ↦ (1 - a (x 2) ^ 2) * liftField L uTil x 2 := by
    funext x; ring
  rw [hSubEq]
  have hf_mem : MemLp (fun x : Cartesian ↦ 1 - a (x 2) ^ 2) 2
      (volume.restrict (fundamentalTube h₀)) :=
    MemLp.of_bound
      ((continuous_const.sub ((ha1.continuous.comp
        (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 2).continuous).pow 2)).aestronglyMeasurable)
      (kAsq * δ) (ae_of_all _ fun x ↦ by
        rw [Real.norm_eq_abs, abs_sub_comm]; exact haSq_bd (x 2))
  let f_lp : Lp ℝ 2 (volume.restrict (fundamentalTube h₀)) :=
    hf_mem.toLp (fun x ↦ 1 - a (x 2) ^ 2)
  have hg_mem : MemLp (fun x : Cartesian ↦ liftField L (U₁_jet : PeriodicSobolevJet h₀).fst x 2) 2
      (volume.restrict (fundamentalTube h₀)) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) (2 : Fin 3)).comp_memLp'
      ((Lp.memLp (U₁_jet : PeriodicSobolevJet h₀).fst).comp_measurePreserving hPres₀)
  let g_lp : Lp ℝ 2 (volume.restrict (fundamentalTube h₀)) :=
    hg_mem.toLp (fun x ↦ liftField L (U₁_jet : PeriodicSobolevJet h₀).fst x 2)
  have hInEq : (∫ x in fundamentalTube h₀, (1 - a (x 2) ^ 2) * liftField L uTil x 2) =
      ⟪f_lp, g_lp⟫_ℝ := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hf_mem.coeFn_toLp, hg_mem.coeFn_toLp,
      hPres₀.quasiMeasurePreserving.tendsto_ae.eventually hU₁_fst] with x hx1 hx2 hx3
    have hEq3 : liftField L (U₁_jet : PeriodicSobolevJet h₀).fst x 2 = liftField L uTil x 2 :=
      congrArg (fun v : Cartesian ↦ v 2) hx3
    rw [hx1, hx2, Real.inner_apply, hEq3, mul_comm]
  rw [hInEq]
  have hCS := abs_real_inner_le_norm f_lp g_lp
  have hf_bd : ‖f_lp‖ ≤ kAsq * δ * V_FT := by
    rw [Lp.norm_toLp]
    have hLe := eLpNorm_le_of_ae_bound (p := (2 : ℝ≥0∞)) (μ := volume.restrict (fundamentalTube h₀))
      (f := fun x ↦ 1 - a (x 2) ^ 2) (C := kAsq * δ)
      (ae_of_all _ fun x ↦ by rw [Real.norm_eq_abs, abs_sub_comm]; exact haSq_bd (x 2))
    have hLe' : (eLpNorm (fun x ↦ 1 - a (x 2) ^ 2) 2 (volume.restrict (fundamentalTube h₀))).toReal ≤
        ((volume.restrict (fundamentalTube h₀)) univ ^ (1 / (2 : ℝ≥0∞).toReal) *
          ENNReal.ofReal (kAsq * δ)).toReal :=
      ENNReal.toReal_mono (ENNReal.mul_ne_top
        (ENNReal.rpow_ne_top_of_nonneg (by norm_num) (measure_ne_top _ _))
        ENNReal.ofReal_ne_top) (by simpa [one_div] using hLe)
    refine hLe'.trans_eq ?_
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (mul_nonneg hkAsq0 hδ0), ← ENNReal.toReal_rpow,
      (by norm_num : (2 : ℝ≥0∞).toReal = 2)]
    simp only [Measure.real_def, V_FT, one_div]
    ring
  have hg_bd : ‖g_lp‖ ≤ M₁norm := by
    rw [Lp.norm_toLp]
    have hMono : eLpNorm (fun x ↦ liftField L (U₁_jet : PeriodicSobolevJet h₀).fst x 2) 2
        (volume.restrict (fundamentalTube h₀)) ≤
        eLpNorm (liftField L (U₁_jet : PeriodicSobolevJet h₀).fst) 2
          (volume.restrict (fundamentalTube h₀)) :=
      eLpNorm_mono (fun x ↦ by
        simpa [Real.norm_eq_abs] using
          PiLp.norm_apply_le (liftField L (U₁_jet : PeriodicSobolevJet h₀).fst x) 2)
    have hN_fst : ‖(U₁_jet : PeriodicSobolevJet h₀).fst‖ =
        (eLpNorm (liftField L (U₁_jet : PeriodicSobolevJet h₀).fst) 2
          (volume.restrict (fundamentalTube h₀))).toReal := by
      rw [← Lp.norm_compMeasurePreserving (U₁_jet : PeriodicSobolevJet h₀).fst hPres₀, Lp.norm_def]
      exact congrArg ENNReal.toReal (eLpNorm_congr_ae (Lp.coeFn_compMeasurePreserving _ hPres₀))
    have hFinF : eLpNorm (liftField L (U₁_jet : PeriodicSobolevJet h₀).fst) 2
        (volume.restrict (fundamentalTube h₀)) ≠ ⊤ :=
      ((Lp.memLp _).comp_measurePreserving hPres₀).eLpNorm_lt_top.ne
    exact (ENNReal.toReal_mono hFinF hMono).trans (hN_fst ▸ hU₁_fst_le)
  exact (hCS.trans (mul_le_mul hf_bd hg_bd (norm_nonneg _) (mul_nonneg (mul_nonneg hkAsq0 hδ0) hVFT0))).trans_eq (by ring)

private theorem constraint_bound_of_pullback {L : ℝ} [Fact (0 < L)]
    {h₀ h₁ : AddCircle L → ℝ} {hc₀ : Continuous h₀}
    (hh₀1 : ContDiff ℝ 1 (liftCircle L h₀)) (hh₁1 : ContDiff ℝ 1 (liftCircle L h₁))
    (hp₀ : ∀ z, 0 < h₀ z) (hp₁ : ∀ z, 0 < h₁ z)
    (A₀ : PeriodicAveraging hc₀) {u₁ : Velocity L}
    (hs₁_velInt : ContDiffOn ℝ 2 (liftField L u₁) (liftedTube h₁))
    (hs₁_incomp : ∀ x ∈ liftedTube h₁,
      divergenceOf (fderivWithin ℝ (liftField L u₁) (liftedTube h₁) x) = 0)
    (hs₁_ax : (∫ x in fundamentalTube h₁, liftField L u₁ x 2) = 0)
    {δ kAsq kJ M₁norm : ℝ} (hδ0 : 0 ≤ δ) (hkAsq0 : 0 ≤ kAsq) (hkJ0 : 0 ≤ kJ) (hM_nn : 0 ≤ M₁norm)
    (haPos : ∀ z, 0 < radialRatio h₁ h₀ z)
    (ha2 : ContDiff ℝ 2 (radialRatio h₁ h₀))
    (ha1 : ContDiff ℝ 1 (radialRatio h₁ h₀))
    (haSq_bd : ∀ z, |radialRatio h₁ h₀ z ^ 2 - 1| ≤ kAsq * δ)
    (haSq_ub : ∀ z, radialRatio h₁ h₀ z ^ 2 ≤ 4)
    (hJ_bd : ∀ x ∈ fundamentalTube h₀,
      ‖inverseDifferential 1 (radialRatio h₁ h₀) x‖ ≤ 2 ∧
        ‖inverseDifferential 1 (radialRatio h₁ h₀) x - ContinuousLinearMap.id ℝ Cartesian‖ ≤ kJ * δ)
    (U₁_jet : periodicH1Graph hc₀)
    (hU₁_fst : ⇑(U₁_jet : PeriodicSobolevJet h₀).fst =ᵐ[volume.restrict (tube h₀)]
      (u₁ ∘ relPeriodic h₁ h₀))
    (hU₁_snd : ∀ᵐ x ∂volume.restrict (fundamentalTube h₀),
      gradientOperator (liftField L (U₁_jet : PeriodicSobolevJet h₀).snd x) =
        fderivWithin ℝ (liftField L (u₁ ∘ relPeriodic h₁ h₀)) (liftedClosedTube h₀) x)
    (hU₁_fix : U₁_jet ∈ fixedVelocity A₀)
    (hU₁_fst_le : ‖(U₁_jet : PeriodicSobolevJet h₀).fst‖ ≤ M₁norm)
    (hU₁_snd_le : ‖(U₁_jet : PeriodicSobolevJet h₀).snd‖ ≤ M₁norm) :
    ‖fixedConstraint A₀ ⟨U₁_jet, hU₁_fix⟩‖ ≤
      (3 * kJ + kAsq * ((volume.restrict (fundamentalTube h₀)).real univ) ^ (1 / 2 : ℝ)) *
        δ * M₁norm := by
  let V_FT : ℝ := ((volume.restrict (fundamentalTube h₀)).real univ) ^ (1 / 2 : ℝ)
  have hVFT0 : 0 ≤ V_FT := Real.rpow_nonneg MeasureTheory.measureReal_nonneg _
  let hDiv_bd : ‖((fixedConstraint A₀ ⟨U₁_jet, hU₁_fix⟩).fst : PeriodicSourceLp h₀)‖ ≤
      3 * kJ * δ * M₁norm :=
    div_bound_of_pullback hh₀1 hh₁1 hp₀ hp₁ A₀ hs₁_velInt hs₁_incomp hδ0 hkJ0
      haPos ha2 ha1 hJ_bd U₁_jet hU₁_snd hU₁_fix hU₁_snd_le
  have hAx_bd : |periodicAxialIntegral hc₀ U₁_jet| ≤ kAsq * δ * V_FT * M₁norm :=
    axial_bound_of_pullback hh₁1 hp₀ hp₁ hs₁_ax hδ0 hkAsq0 haPos ha1 haSq_bd haSq_ub
      U₁_jet hU₁_fst hU₁_fst_le
  have hkCon_nn : 0 ≤ (3 * kJ + kAsq * V_FT) * δ * M₁norm :=
    mul_nonneg (mul_nonneg (add_nonneg (mul_nonneg (by norm_num) hkJ0) (mul_nonneg hkAsq0 hVFT0)) hδ0) hM_nn
  have h1nn : 0 ≤ 3 * kJ * δ * M₁norm := mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hkJ0) hδ0) hM_nn
  have h2nn : 0 ≤ kAsq * δ * V_FT * M₁norm := mul_nonneg (mul_nonneg (mul_nonneg hkAsq0 hδ0) hVFT0) hM_nn
  have hD_sq := (sq_le_sq₀ (norm_nonneg _) h1nn).2 hDiv_bd
  have hA_sq := (sq_le_sq₀ (abs_nonneg _) h2nn).2 hAx_bd
  rw [sq_abs] at hA_sq
  have hSumSq : (3 * kJ * δ * M₁norm) ^ 2 + (kAsq * δ * V_FT * M₁norm) ^ 2 ≤
      ((3 * kJ + kAsq * V_FT) * δ * M₁norm) ^ 2 := by
    have hEq : ((3 * kJ + kAsq * V_FT) * δ * M₁norm) ^ 2 =
        (3 * kJ * δ * M₁norm) ^ 2 + (kAsq * δ * V_FT * M₁norm) ^ 2 +
          2 * ((3 * kJ * δ * M₁norm) * (kAsq * δ * V_FT * M₁norm)) := by ring
    rw [hEq]
    exact le_add_of_nonneg_right (mul_nonneg zero_le_two (mul_nonneg h1nn h2nn))
  have hSq : ‖fixedConstraint A₀ ⟨U₁_jet, hU₁_fix⟩‖ ^ 2 =
      ‖((fixedConstraint A₀ ⟨U₁_jet, hU₁_fix⟩).fst : PeriodicSourceLp h₀)‖ ^ 2 +
        (periodicAxialIntegral hc₀ U₁_jet) ^ 2 := by
    have hW := WithLp.prod_norm_sq_eq_of_L2 (fixedConstraint A₀ ⟨U₁_jet, hU₁_fix⟩)
    have hV : (fixedConstraint A₀ ⟨U₁_jet, hU₁_fix⟩).snd = periodicAxialIntegral hc₀ U₁_jet :=
      fixedConstraint_snd A₀ ⟨U₁_jet, hU₁_fix⟩
    have hS : ‖(fixedConstraint A₀ ⟨U₁_jet, hU₁_fix⟩).snd‖ ^ 2 =
        (periodicAxialIntegral hc₀ U₁_jet) ^ 2 := by
      calc ‖(fixedConstraint A₀ ⟨U₁_jet, hU₁_fix⟩).snd‖ ^ 2
          = |(fixedConstraint A₀ ⟨U₁_jet, hU₁_fix⟩).snd| ^ 2 := by rw [Real.norm_eq_abs]
        _ = (fixedConstraint A₀ ⟨U₁_jet, hU₁_fix⟩).snd ^ 2 := sq_abs _
        _ = (periodicAxialIntegral hc₀ U₁_jet) ^ 2 := congrArg (· ^ 2) hV
    exact hW.trans (congrArg (‖((fixedConstraint A₀ ⟨U₁_jet, hU₁_fix⟩).fst : PeriodicSourceLp h₀)‖ ^ 2 + ·) hS)
  exact le_of_sq_le_sq (hSq.le.trans ((add_le_add hD_sq hA_sq).trans hSumSq)) hkCon_nn

private theorem frobeniusPairing_smul_id_left (p_val : ℝ) (B : Tensor) :
    frobeniusPairing (p_val • ContinuousLinearMap.id ℝ Cartesian) B = p_val * divergenceOf B := by
  have hS : p_val • ContinuousLinearMap.id ℝ Cartesian = stress 1 (-p_val) 0 := by
    ext w : 1
    simp [stress, strain]
  have hZero : frobeniusPairing 0 B = 0 := by
    unfold frobeniusPairing
    simp
  have hStrain : strain (0 : Tensor) = 0 := by
    ext w : 1
    simp [strain]
  rw [hS, stress_pairing (-p_val) 0 B, hStrain, hZero, mul_zero, zero_sub, neg_mul, neg_neg]

private theorem periodicViscousForm_eq_fundamentalTube_integral {L : ℝ} [Fact (0 < L)]
    {h₀ : AddCircle L → ℝ} {hc₀ : Continuous h₀}
    (U v₀ : periodicH1Graph hc₀) :
    periodicViscousForm hc₀ 1 U v₀ =
      ∫ x in fundamentalTube h₀,
        frobeniusPairing ((2 : ℝ) • strain (gradientOperator (liftField L
            (U : PeriodicSobolevJet h₀).snd x)))
          (gradientOperator (liftField L (v₀ : PeriodicSobolevJet h₀).snd x)) := by
  rw [periodicViscousForm_eq_integral hc₀ 1]
  have hIntT : Integrable (fun q ↦
      frobeniusPairing (strain (gradientOperator ((U : PeriodicSobolevJet h₀).snd q)))
        (gradientOperator ((v₀ : PeriodicSobolevJet h₀).snd q))) (volume.restrict (tube h₀)) := by
    have h1 : MemLp (fun q ↦ cartesianFrobenius (strain (gradientOperator
        ((U : PeriodicSobolevJet h₀).snd q)))) 2 (volume.restrict (tube h₀)) :=
      (Lp.memLp (periodicStrain hc₀ U)).ae_eq (periodicStrain_coeFn hc₀ U)
    have h2 : MemLp (fun q ↦ cartesianFrobenius (gradientOperator
        ((v₀ : PeriodicSobolevJet h₀).snd q))) 2 (volume.restrict (tube h₀)) := by
      refine (Lp.memLp ((v₀ : PeriodicSobolevJet h₀).snd)).ae_eq ?_
      filter_upwards with q
      rw [cartesianFrobenius_gradientOperator]
    let h1_lp : Lp FrobeniusGradient 2 (volume.restrict (tube h₀)) := h1.toLp _
    let h2_lp : Lp FrobeniusGradient 2 (volume.restrict (tube h₀)) := h2.toLp _
    refine (MeasureTheory.L2.integrable_inner (𝕜 := ℝ) h1_lp h2_lp).congr ?_
    filter_upwards [h1.coeFn_toLp, h2.coeFn_toLp] with q hq1 hq2
    dsimp only [h1_lp, h2_lp]
    rw [hq1, hq2, frobeniusInner_eq_pairing]
  rw [integral_periodicProjection_tube hc₀ hIntT, ← integral_const_mul, mul_one]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only
  exact (frobeniusPairing_const_smul_left _ _ _).symm

private theorem periodicDivergence_inner_eq_integral {L : ℝ} [Fact (0 < L)]
    {h₀ : AddCircle L → ℝ} {hc₀ : Continuous h₀}
    (P : PeriodicSourceLp h₀) (v₀ : periodicH1Graph hc₀) :
    ⟪P, periodicDivergence h₀ v₀⟫_ℝ =
      ∫ x in fundamentalTube h₀,
        frobeniusPairing (liftField L P x • ContinuousLinearMap.id ℝ Cartesian)
          (gradientOperator (liftField L (v₀ : PeriodicSobolevJet h₀).snd x)) := by
  rw [L2.inner_def]
  have hEqD : (∫ q in tube h₀, ⟪P q, periodicDivergence h₀ v₀ q⟫_ℝ) =
      ∫ q in tube h₀, P q * divergenceOf (gradientOperator ((v₀ : PeriodicSobolevJet h₀).snd q)) := by
    refine integral_congr_ae ?_
    filter_upwards [(ContinuousLinearMap.coeFn_compLpL gradientTrace (p := 2)
      ((v₀ : PeriodicSobolevJet h₀).snd)).symm] with q hq
    have hTr : gradientTrace ((v₀ : PeriodicSobolevJet h₀).snd q) =
        periodicDivergence h₀ v₀ q := hq
    rw [← hTr, gradientTrace_apply, Real.inner_apply, divergenceOf_gradientOperator]
  have hIntD : Integrable (fun q ↦ P q *
        divergenceOf (gradientOperator ((v₀ : PeriodicSobolevJet h₀).snd q)))
      (volume.restrict (tube h₀)) := by
    refine (MeasureTheory.L2.integrable_inner (𝕜 := ℝ) P (periodicDivergence h₀ v₀)).congr ?_
    filter_upwards [(ContinuousLinearMap.coeFn_compLpL gradientTrace (p := 2)
      ((v₀ : PeriodicSobolevJet h₀).snd)).symm] with q hq
    have hTr : gradientTrace ((v₀ : PeriodicSobolevJet h₀).snd q) =
        periodicDivergence h₀ v₀ q := hq
    rw [← hTr, gradientTrace_apply, Real.inner_apply, divergenceOf_gradientOperator]
  rw [hEqD, integral_periodicProjection_tube hc₀ hIntD]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  exact (frobeniusPairing_smul_id_left _ _).symm

private theorem stress_inner_eq_integral_fundamentalTube {L : ℝ} [Fact (0 < L)]
    {h₀ : AddCircle L → ℝ} {hc₀ : Continuous h₀}
    (hPres₀ : MeasurePreserving (periodicProjection L)
      (volume.restrict (fundamentalTube h₀)) (volume.restrict (tube h₀)))
    (U v₀ : periodicH1Graph hc₀) (P : PeriodicSourceLp h₀) :
    periodicViscousForm hc₀ 1 U v₀ - ⟪P, periodicDivergence h₀ v₀⟫_ℝ =
      ∫ x in fundamentalTube h₀,
        frobeniusPairing (stress 1 (liftField L P x)
            (gradientOperator (liftField L (U : PeriodicSobolevJet h₀).snd x)))
          (gradientOperator (liftField L (v₀ : PeriodicSobolevJet h₀).snd x)) := by
  have hV := periodicViscousForm_eq_fundamentalTube_integral U v₀
  have hD := periodicDivergence_inner_eq_integral P v₀
  have hMem1 : IntegrableOn (fun x ↦
      frobeniusPairing ((2 : ℝ) • strain (gradientOperator (liftField L
          (U : PeriodicSobolevJet h₀).snd x)))
        (gradientOperator (liftField L (v₀ : PeriodicSobolevJet h₀).snd x)))
      (fundamentalTube h₀) volume := by
    have h1 : MemLp (fun x ↦ cartesianFrobenius ((2 : ℝ) • strain (gradientOperator (liftField L
        (U : PeriodicSobolevJet h₀).snd x))))
        2 (volume.restrict (fundamentalTube h₀)) := by
      refine ((((Lp.memLp (periodicStrain hc₀ U)).ae_eq
        (periodicStrain_coeFn hc₀ U)).const_smul (2 : ℝ)).comp_measurePreserving hPres₀).ae_eq ?_
      filter_upwards with x
      exact (map_smul cartesianFrobenius (2 : ℝ) _).symm
    have h2 : MemLp (fun x ↦ cartesianFrobenius (gradientOperator (liftField L
        (v₀ : PeriodicSobolevJet h₀).snd x)))
        2 (volume.restrict (fundamentalTube h₀)) := by
      refine ((Lp.memLp ((v₀ : PeriodicSobolevJet h₀).snd)).comp_measurePreserving hPres₀).ae_eq ?_
      filter_upwards with x
      rw [cartesianFrobenius_gradientOperator]
      rfl
    let h1_lp : Lp FrobeniusGradient 2 (volume.restrict (fundamentalTube h₀)) := h1.toLp _
    let h2_lp : Lp FrobeniusGradient 2 (volume.restrict (fundamentalTube h₀)) := h2.toLp _
    refine (MeasureTheory.L2.integrable_inner (𝕜 := ℝ) h1_lp h2_lp).congr ?_
    filter_upwards [h1.coeFn_toLp, h2.coeFn_toLp] with x hx1 hx2
    dsimp only [h1_lp, h2_lp]
    rw [hx1, hx2, frobeniusInner_eq_pairing]
  have hMem2 : IntegrableOn (fun x ↦
      frobeniusPairing (liftField L P x • ContinuousLinearMap.id ℝ Cartesian)
        (gradientOperator (liftField L (v₀ : PeriodicSobolevJet h₀).snd x)))
      (fundamentalTube h₀) volume := by
    have hP' : MemLp (liftField L P) 2 (volume.restrict (fundamentalTube h₀)) :=
      (Lp.memLp P).comp_measurePreserving hPres₀
    have hD' : MemLp (fun x ↦ divergenceOf (gradientOperator (liftField L
        (v₀ : PeriodicSobolevJet h₀).snd x)))
        2 (volume.restrict (fundamentalTube h₀)) :=
      ((Lp.memLp (periodicDivergence h₀ v₀)).comp_measurePreserving hPres₀).ae_eq (by
        filter_upwards [hPres₀.quasiMeasurePreserving.tendsto_ae.eventually
          (ContinuousLinearMap.coeFn_compLpL gradientTrace (p := 2)
            ((v₀ : PeriodicSobolevJet h₀).snd)).symm] with x hq
        have hTr : gradientTrace (liftField L ((v₀ : PeriodicSobolevJet h₀).snd) x) =
            liftField L (periodicDivergence h₀ v₀) x := hq
        change liftField L (periodicDivergence h₀ v₀) x =
          divergenceOf (gradientOperator (liftField L ((v₀ : PeriodicSobolevJet h₀).snd) x))
        rw [← hTr, gradientTrace_apply, divergenceOf_gradientOperator])
    refine (hP'.integrable_mul hD').congr ?_
    filter_upwards with x
    exact (frobeniusPairing_smul_id_left _ _).symm
  rw [hV, hD, ← integral_sub hMem1 hMem2]
  refine setIntegral_congr_fun (measurableSet_fundamentalTube hc₀) fun x _ ↦ ?_
  rw [← frobeniusPairing_sub_left]
  congr 1
  ext w : 1
  simp only [stress, add_apply, sub_apply, smul_apply, ContinuousLinearMap.id_apply, mul_one,
    neg_smul]
  abel

private theorem invLoadOf_eq_stress_integral {L : ℝ} [Fact (0 < L)]
    {h₀ : AddCircle L → ℝ} {hc₀ : Continuous h₀}
    (hPres₀ : MeasurePreserving (periodicProjection L)
      (volume.restrict (fundamentalTube h₀)) (volume.restrict (tube h₀)))
    (v : periodicH1Graph hc₀)
    (U : fixedVelocity (actualOrthogonalAveraging hc₀).toPeriodicAveraging)
    (P : fixedPressure (actualOrthogonalAveraging hc₀).toPeriodicAveraging) :
    ((invLoadOf (actualOrthogonalAveraging hc₀).toPeriodicAveraging U P :
        invariantLoad (actualOrthogonalAveraging hc₀).toPeriodicAveraging) :
        periodicH1Graph hc₀ →L[ℝ] ℝ) v =
      ∫ x in fundamentalTube h₀,
        frobeniusPairing (stress 1 (liftField L (P : PeriodicSourceLp h₀) x)
            (gradientOperator (liftField L ((U : periodicH1Graph hc₀) :
              PeriodicSobolevJet h₀).snd x)))
          (gradientOperator (liftField L (((actualOrthogonalAveraging hc₀).toPeriodicAveraging.velocity v :
            periodicH1Graph hc₀) : PeriodicSobolevJet h₀).snd x)) := by
  let A₀ := (actualOrthogonalAveraging hc₀).toPeriodicAveraging
  rw [invLoadOf_apply A₀ U P v]
  exact stress_inner_eq_integral_fundamentalTube hPres₀ (U : periodicH1Graph hc₀)
    (A₀.velocity v) (P : PeriodicSourceLp h₀)

private theorem capillaryLoad_wallParam_norm_le {L : ℝ} [Fact (0 < L)]
    {h₀ : AddCircle L → ℝ} (hp₀ : ∀ z, 0 < h₀ z)
    {m₀ M₂ : ℝ} (hm₀ : 0 < m₀)
    (hMin₀ : ∀ z : ℝ, m₀ ≤ liftCircle L h₀ z)
    (hBd2 : ∀ z : ℝ, |deriv (deriv (liftCircle L h₀)) z| ≤ M₂)
    (p : ℝ × ℝ) :
    ‖capillaryLoad 1 h₀ (periodicWallPoint h₀ p)‖ ≤ m₀⁻¹ + M₂ := by
  have hCapEq : capillaryLoad 1 h₀ (periodicWallPoint h₀ p) =
      (-1 * curvature h₀ p.2) • wallNormal (liftCircle L h₀) p.1 p.2 := by
    change liftField L (capillaryLoad 1 h₀) (wallParam (liftCircle L h₀) p.1 p.2) = _
    rw [liftField_capillaryLoad]
    have hZ : wallParam (liftCircle L h₀) p.1 p.2 2 = p.2 := rfl
    have hWP : (periodicProjection L (wallParam (liftCircle L h₀) p.1 p.2)).1 =
        WithLp.toLp 2 ![liftCircle L h₀ p.2 * Real.cos p.1,
          liftCircle L h₀ p.2 * Real.sin p.1] := by
      ext i; fin_cases i <;> rfl
    rw [hZ, hWP, ← wallNormal_liftCircle h₀ (hp₀ _) p.1]
  have hWNorm0 : ‖wallNormal (liftCircle L h₀) p.1 p.2‖ = 1 :=
    norm_eq_one_of_sq_eq_one _ (wallNormal_norm_sq (liftCircle L h₀) p.1 p.2)
  rw [hCapEq, norm_smul, Real.norm_eq_abs, neg_mul, abs_neg, one_mul, hWNorm0, mul_one]
  unfold curvature
  have hnf0 : 1 ≤ normalFactor (liftCircle L h₀) p.2 := by
    dsimp only [normalFactor]
    calc (1 : ℝ) = √1 := Real.sqrt_one.symm
      _ ≤ √(1 + deriv (liftCircle L h₀) p.2 ^ 2) :=
          Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))
  have h1 : 1 / (liftCircle L h₀ p.2 * normalFactor (liftCircle L h₀) p.2) ≤ m₀⁻¹ := by
    rw [one_div]
    exact inv_anti₀ hm₀
      (calc m₀ ≤ liftCircle L h₀ p.2 := hMin₀ p.2
        _ = liftCircle L h₀ p.2 * 1 := (mul_one _).symm
        _ ≤ liftCircle L h₀ p.2 * normalFactor (liftCircle L h₀) p.2 :=
            mul_le_mul_of_nonneg_left hnf0 (hp₀ _).le)
  have h2 : |deriv (deriv (liftCircle L h₀)) p.2 /
      normalFactor (liftCircle L h₀) p.2 ^ 3| ≤ M₂ := by
    have hnf3 : 1 ≤ normalFactor (liftCircle L h₀) p.2 ^ 3 := one_le_pow₀ hnf0
    rw [abs_div, abs_of_pos (pow_pos (normalFactor_pos _ _) 3)]
    exact (div_le_self (abs_nonneg _) hnf3).trans (hBd2 p.2)
  refine (abs_sub _ _).trans ?_
  have hDivPos : 0 < 1 / (liftCircle L h₀ p.2 * normalFactor (liftCircle L h₀) p.2) :=
    div_pos one_pos (mul_pos (hp₀ (p.2 : AddCircle L)) (normalFactor_pos _ _))
  dsimp only [normalFactor] at hDivPos
  rw [abs_of_pos hDivPos]
  exact add_le_add h1 h2

private theorem pulled_stress_memLp {L : ℝ} [Fact (0 < L)]
    {h₀ h₁ : AddCircle L → ℝ} {hc₀ : Continuous h₀}
    (ha1 : ContDiff ℝ 1 (radialRatio h₁ h₀))
    (haPos : ∀ z, 0 < radialRatio h₁ h₀ z)
    (hPres₀ : MeasurePreserving (periodicProjection L)
      (volume.restrict (fundamentalTube h₀)) (volume.restrict (tube h₀)))
    (U₁_jet : periodicH1Graph hc₀) (P₁_lp : PeriodicSourceLp h₀)
    (haSq_ub : ∀ z, radialRatio h₁ h₀ z ^ 2 ≤ 4)
    (hJ_ub : ∀ x ∈ fundamentalTube h₀, ‖inverseDifferential 1 (radialRatio h₁ h₀) x‖ ≤ 2) :
    MemLp (fun x ↦ cartesianFrobenius (stress 1 (liftField L P₁_lp x)
        (gradientOperator (liftField L (U₁_jet : PeriodicSobolevJet h₀).snd x))))
      2 (volume.restrict (fundamentalTube h₀)) ∧
    MemLp (fun x ↦ cartesianFrobenius ((radialRatio h₁ h₀ (x 2) ^ 2) •
        (stress 1 (liftField L P₁_lp x) ((gradientOperator (liftField L (U₁_jet :
          PeriodicSobolevJet h₀).snd x)).comp (inverseDifferential 1 (radialRatio h₁ h₀) x))).comp
          (inverseDifferential 1 (radialRatio h₁ h₀) x).adjoint))
      2 (volume.restrict (fundamentalTube h₀)) := by
  let a := radialRatio h₁ h₀
  let J := inverseDifferential 1 a
  let G_U₁ : Cartesian → Tensor := fun x ↦
    gradientOperator (liftField L (U₁_jet : PeriodicSobolevJet h₀).snd x)
  let S₁_tens : Cartesian → Tensor := fun x ↦
    (a (x 2) ^ 2) • (stress 1 (liftField L P₁_lp x) ((G_U₁ x).comp (J x))).comp (J x).adjoint
  have hMemP1 : MemLp (liftField L P₁_lp) 2 (volume.restrict (fundamentalTube h₀)) :=
    (Lp.memLp P₁_lp).comp_measurePreserving hPres₀
  have hMemU1snd : MemLp (liftField L (U₁_jet : PeriodicSobolevJet h₀).snd) 2
      (volume.restrict (fundamentalTube h₀)) :=
    (Lp.memLp (U₁_jet : PeriodicSobolevJet h₀).snd).comp_measurePreserving hPres₀
  have hJCont : Continuous J := by
    let Θ := graphChart one_pos ha1.continuous haPos
    have hJEq : (fun x ↦ J x) = fun x ↦ fderiv ℝ Θ.symm (Θ x) := funext fun x ↦
      (fderiv_graphChart_symm_image one_pos ha1 haPos x).symm
    change Continuous (fun x ↦ J x)
    rw [hJEq]
    exact ((graphChart_symm_contDiff one_pos ha1 haPos).continuous_fderiv one_ne_zero).comp Θ.continuous
  have hSt1_mem : MemLp (fun x ↦ cartesianFrobenius (stress 1 (liftField L P₁_lp x) (G_U₁ x)))
      2 (volume.restrict (fundamentalTube h₀)) := by
    have hAESM : AEStronglyMeasurable
        (fun x ↦ cartesianFrobenius (stress 1 (liftField L P₁_lp x) (G_U₁ x)))
        (volume.restrict (fundamentalTube h₀)) := by
      have hGU_m : AEStronglyMeasurable G_U₁ (volume.restrict (fundamentalTube h₀)) :=
        gradientOperator.continuous.comp_aestronglyMeasurable hMemU1snd.aestronglyMeasurable
      exact cartesianFrobenius.continuous.comp_aestronglyMeasurable
        (aestronglyMeasurable_stress hMemP1.aestronglyMeasurable hGU_m)
    have hBnd : MemLp (fun x ↦ 2 * |liftField L P₁_lp x| + 2 * ‖liftField L (U₁_jet : PeriodicSobolevJet h₀).snd x‖)
        2 (volume.restrict (fundamentalTube h₀)) :=
      (hMemP1.norm.const_mul 2).add (hMemU1snd.norm.const_mul 2)
    refine hBnd.mono' hAESM (ae_of_all _ fun x ↦ ?_)
    have hB := norm_cartesianFrobenius_stress_le (liftField L P₁_lp x) (G_U₁ x)
    dsimp only [G_U₁] at hB
    rw [cartesianFrobenius_gradientOperator] at hB
    simpa only [Real.norm_of_nonneg (by positivity : 0 ≤ 2 * |liftField L P₁_lp x| + 2 * ‖liftField L (U₁_jet : PeriodicSobolevJet h₀).snd x‖)]
      using hB
  have hS1_mem : MemLp (fun x ↦ cartesianFrobenius (S₁_tens x))
      2 (volume.restrict (fundamentalTube h₀)) := by
    have hA_m : Measurable (fun x : Cartesian ↦ a (x 2) ^ 2) :=
      ((ha1.continuous.comp (EuclideanSpace.proj (2 : Fin 3)).continuous).pow 2).measurable
    have hGU_m : AEStronglyMeasurable G_U₁ (volume.restrict (fundamentalTube h₀)) :=
      gradientOperator.continuous.comp_aestronglyMeasurable hMemU1snd.aestronglyMeasurable
    have hGcomp : AEStronglyMeasurable (fun x ↦ (G_U₁ x).comp (J x))
        (volume.restrict (fundamentalTube h₀)) :=
      (ContinuousLinearMap.compL ℝ Cartesian Cartesian Cartesian).continuous₂.comp_aestronglyMeasurable₂
        hGU_m hJCont.measurable.aestronglyMeasurable
    have hStrTot := aestronglyMeasurable_stress hMemP1.aestronglyMeasurable hGcomp
    have hS_aesm : AEStronglyMeasurable (fun x ↦ cartesianFrobenius (S₁_tens x))
        (volume.restrict (fundamentalTube h₀)) :=
      cartesianFrobenius.continuous.comp_aestronglyMeasurable
        (hA_m.aestronglyMeasurable.smul
          ((ContinuousLinearMap.compL ℝ Cartesian Cartesian Cartesian).continuous₂.comp_aestronglyMeasurable₂
            hStrTot (ContinuousLinearMap.adjoint.continuous.measurable.comp hJCont.measurable).aestronglyMeasurable))
    have hBnd : MemLp (fun x ↦ 16 * (2 * |liftField L P₁_lp x| + 8 * ‖liftField L (U₁_jet : PeriodicSobolevJet h₀).snd x‖))
        2 (volume.restrict (fundamentalTube h₀)) :=
      ((hMemP1.norm.const_mul 2).add (hMemU1snd.norm.const_mul 8)).const_mul 16
    refine hBnd.mono' hS_aesm ?_
    filter_upwards [ae_restrict_mem (measurableSet_fundamentalTube hc₀)] with x hxFT
    have hJx : ‖J x‖ ≤ 2 := hJ_ub x hxFT
    have hAx : |a (x 2) ^ 2| ≤ 4 := by
      rw [abs_of_nonneg (sq_nonneg _)]; exact haSq_ub (x 2)
    have h1 : ‖cartesianFrobenius (S₁_tens x)‖ ≤
        |a (x 2) ^ 2| * 2 * ‖(stress 1 (liftField L P₁_lp x) ((G_U₁ x).comp (J x))).comp (J x).adjoint‖ := by
      dsimp only [S₁_tens]
      rw [map_smul, norm_smul, Real.norm_eq_abs]
      exact (mul_le_mul_of_nonneg_left (norm_cartesianFrobenius_le _) (abs_nonneg _)).trans_eq (by ring)
    have h2 : ‖(stress 1 (liftField L P₁_lp x) ((G_U₁ x).comp (J x))).comp (J x).adjoint‖ ≤
        2 * ‖stress 1 (liftField L P₁_lp x) ((G_U₁ x).comp (J x))‖ := by
      refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right ((opNorm_adjoint_le (J x)).trans hJx) (norm_nonneg _)
    have h3 : ‖stress 1 (liftField L P₁_lp x) ((G_U₁ x).comp (J x))‖ ≤
        2 * |liftField L P₁_lp x| + 8 * ‖liftField L (U₁_jet : PeriodicSobolevJet h₀).snd x‖ := by
      rw [stress]
      refine (norm_add_le _ _).trans ?_
      have hP : ‖(-liftField L P₁_lp x) • ContinuousLinearMap.id ℝ Cartesian‖ ≤
          |liftField L P₁_lp x| := by
        rw [norm_smul, Real.norm_eq_abs, abs_neg]
        exact mul_le_of_le_one_right (abs_nonneg _) ContinuousLinearMap.norm_id_le
      have hGU : ‖G_U₁ x‖ ≤ ‖liftField L (U₁_jet : PeriodicSobolevJet h₀).snd x‖ := by
        have hB := opNorm_le_norm_cartesianFrobenius (G_U₁ x)
        dsimp only [G_U₁] at hB
        rwa [cartesianFrobenius_gradientOperator] at hB
      have hSt : ‖(2 * (1 : ℝ)) • strain ((G_U₁ x).comp (J x))‖ ≤
          4 * ‖liftField L (U₁_jet : PeriodicSobolevJet h₀).snd x‖ := by
        rw [mul_one, norm_smul, Real.norm_eq_abs, abs_of_pos two_pos]
        calc 2 * ‖strain ((G_U₁ x).comp (J x))‖
            ≤ 2 * ‖(G_U₁ x).comp (J x)‖ := mul_le_mul_of_nonneg_left (norm_strain_op_le _) two_pos.le
          _ ≤ 2 * (‖G_U₁ x‖ * ‖J x‖) :=
              mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) two_pos.le
          _ ≤ 2 * (‖liftField L (U₁_jet : PeriodicSobolevJet h₀).snd x‖ * 2) :=
              mul_le_mul_of_nonneg_left (mul_le_mul hGU hJx (norm_nonneg _) (norm_nonneg _)) two_pos.le
          _ = 4 * ‖liftField L (U₁_jet : PeriodicSobolevJet h₀).snd x‖ := by ring
      linarith [abs_nonneg (liftField L P₁_lp x),
        norm_nonneg (liftField L (U₁_jet : PeriodicSobolevJet h₀).snd x)]
    have h23 : ‖(stress 1 (liftField L P₁_lp x) ((G_U₁ x).comp (J x))).comp (J x).adjoint‖ ≤
        2 * (2 * |liftField L P₁_lp x| + 8 * ‖liftField L (U₁_jet : PeriodicSobolevJet h₀).snd x‖) :=
      h2.trans (mul_le_mul_of_nonneg_left h3 two_pos.le)
    calc ‖cartesianFrobenius (S₁_tens x)‖
        ≤ |a (x 2) ^ 2| * 2 * ‖(stress 1 (liftField L P₁_lp x) ((G_U₁ x).comp (J x))).comp (J x).adjoint‖ := h1
      _ ≤ 4 * 2 * (2 * (2 * |liftField L P₁_lp x| + 8 * ‖liftField L (U₁_jet : PeriodicSobolevJet h₀).snd x‖)) := by
          gcongr
      _ = 16 * (2 * |liftField L P₁_lp x| + 8 * ‖liftField L (U₁_jet : PeriodicSobolevJet h₀).snd x‖) := by ring
  exact ⟨hSt1_mem, hS1_mem⟩

private theorem continuous_wallPullback_rescaled {L : ℝ} [Fact (0 < L)]
    {h₀ h₁ : AddCircle L → ℝ}
    (hh₀1 : ContDiff ℝ 1 (liftCircle L h₀)) (hh₁ : ContDiff ℝ 2 (liftCircle L h₁))
    (hp₀ : ∀ z, 0 < h₀ z) (hp₁ : ∀ z, 0 < h₁ z) :
    Continuous (fun p : ℝ × ℝ ↦
      ((liftCircle L h₁ p.2 * normalFactor (liftCircle L h₁) p.2) /
          (liftCircle L h₀ p.2 * normalFactor (liftCircle L h₀) p.2)) •
        capillaryLoad 1 h₁ (periodicWallPoint h₁ p)) := by
  have hh₁1 : ContDiff ℝ 1 (liftCircle L h₁) := hh₁.of_le (by norm_num)
  have hNF0 : Continuous (fun z : ℝ ↦ normalFactor (liftCircle L h₀) z) := by
    unfold normalFactor
    exact (continuous_const.add (hh₀1.continuous_deriv_one.pow 2)).sqrt
  have hNF1 : Continuous (fun z : ℝ ↦ normalFactor (liftCircle L h₁) z) := by
    unfold normalFactor
    exact (continuous_const.add (hh₁1.continuous_deriv_one.pow 2)).sqrt
  have hNum : Continuous (fun z : ℝ ↦ liftCircle L h₁ z * normalFactor (liftCircle L h₁) z) :=
    hh₁1.continuous.mul hNF1
  have hDen : Continuous (fun z : ℝ ↦ liftCircle L h₀ z * normalFactor (liftCircle L h₀) z) :=
    hh₀1.continuous.mul hNF0
  have hNe : ∀ z : ℝ, liftCircle L h₀ z * normalFactor (liftCircle L h₀) z ≠ 0 := fun z ↦
    (mul_pos (hp₀ (z : AddCircle L)) (normalFactor_pos _ z)).ne'
  have hRat : Continuous (fun p : ℝ × ℝ ↦
      (liftCircle L h₁ p.2 * normalFactor (liftCircle L h₁) p.2) /
        (liftCircle L h₀ p.2 * normalFactor (liftCircle L h₀) p.2)) :=
    (hNum.div hDen hNe).comp continuous_snd
  exact hRat.smul (continuousOn_univ.mp (continuousOn_wallPullback_capillary 1 hh₁ hp₁))

private theorem inverseDifferential_self_eq_id {L : ℝ} [Fact (0 < L)]
    {h₀ : AddCircle L → ℝ} (hp₀ : ∀ z, 0 < h₀ z) (x : Cartesian) :
    inverseDifferential 1 (radialRatio h₀ h₀) x = ContinuousLinearMap.id ℝ Cartesian := by
  have ha0Eq : radialRatio h₀ h₀ = fun _ ↦ 1 := funext fun z ↦ div_self (hp₀ _).ne'
  have hD_id : differential 1 (radialRatio h₀ h₀) x = ContinuousLinearMap.id ℝ Cartesian := by
    ext w i; fin_cases i
    · change (radialRatio h₀ h₀ (x 2)) / 1 * w 0 +
          deriv (radialRatio h₀ h₀) (x 2) / 1 * x 0 * w 2 = w 0
      rw [ha0Eq, deriv_const, zero_div, zero_mul, zero_mul, add_zero, div_one, one_mul]
    · change (radialRatio h₀ h₀ (x 2)) / 1 * w 1 +
          deriv (radialRatio h₀ h₀) (x 2) / 1 * x 1 * w 2 = w 1
      rw [ha0Eq, deriv_const, zero_div, zero_mul, zero_mul, add_zero, div_one, one_mul]
    · rfl
  have hComp := differential_comp_inverse (R := 1) one_ne_zero
    (radialRatio_pos hp₀ hp₀ (x 2)).ne' (h := radialRatio h₀ h₀) (x := x)
  rw [hD_id, ContinuousLinearMap.id_comp] at hComp
  exact hComp

private theorem stress_pullback_self {L : ℝ} [Fact (0 < L)]
    {h₀ : AddCircle L → ℝ} (hp₀ : ∀ z, 0 < h₀ z) (p : ℝ) (G : Tensor) (x : Cartesian) :
    stress 1 p G =
      (radialRatio h₀ h₀ (x 2) ^ 2) •
        (stress 1 p (G.comp (inverseDifferential 1 (radialRatio h₀ h₀) x))).comp
          (inverseDifferential 1 (radialRatio h₀ h₀) x).adjoint := by
  have hA0 : radialRatio h₀ h₀ (x 2) ^ 2 = 1 := by
    change (h₀ ((x 2 : ℝ) : AddCircle L) / h₀ ((x 2 : ℝ) : AddCircle L)) ^ 2 = 1
    rw [div_self (hp₀ _).ne', one_pow]
  rw [inverseDifferential_self_eq_id hp₀ x, hA0, one_smul, ContinuousLinearMap.comp_id,
    ContinuousLinearMap.adjoint_id, ContinuousLinearMap.comp_id]

private theorem stress_integral_base_eq_wall_integral {L : ℝ} [Fact (0 < L)]
    {h₀ : AddCircle L → ℝ} {hc₀ : Continuous h₀}
    (hh₀ : ContDiff ℝ 2 (liftCircle L h₀)) (hh₀1 : ContDiff ℝ 1 (liftCircle L h₀))
    (hp₀ : ∀ z, 0 < h₀ z) {u₀ : Velocity L} {p₀ : Pressure L} (hs₀ : ClassicalStokes 1 1 h₀ u₀ p₀)
    (U₀ : fixedVelocity (actualOrthogonalAveraging hc₀).toPeriodicAveraging)
    (P₀ : fixedPressure (actualOrthogonalAveraging hc₀).toPeriodicAveraging)
    (hU₀_snd : ∀ᵐ x ∂volume.restrict (fundamentalTube h₀),
      gradientOperator (liftField L ((U₀ : periodicH1Graph hc₀) : PeriodicSobolevJet h₀).snd x) =
        fderivWithin ℝ (liftField L u₀) (liftedClosedTube h₀) x)
    (hP₀_ae : ⇑(P₀ : PeriodicSourceLp h₀) =ᵐ[volume.restrict (tube h₀)] p₀)
    (v₀ : periodicH1Graph hc₀) :
    (∫ x in fundamentalTube h₀,
        frobeniusPairing (stress 1 (liftField L (P₀ : PeriodicSourceLp h₀) x)
            (gradientOperator (liftField L ((U₀ : periodicH1Graph hc₀) : PeriodicSobolevJet h₀).snd x)))
          (gradientOperator (liftField L (v₀ : PeriodicSobolevJet h₀).snd x))) =
      ∫ p, ⟪capillaryLoad 1 h₀ (periodicWallPoint h₀ p),
        (periodicWallTrace hc₀ hh₀1 hp₀).trace v₀ p⟫_ℝ
        ∂periodicWallMeasure h₀ := by
  have hU₀_snd' : ∀ᵐ x ∂volume.restrict (fundamentalTube h₀),
      gradientOperator (liftField L ((U₀ : periodicH1Graph hc₀) : PeriodicSobolevJet h₀).snd x) =
        fderivWithin ℝ (liftField L (u₀ ∘ relPeriodic h₀ h₀)) (liftedClosedTube h₀) x := by
    rw [relPeriodic_self hp₀, Function.comp_id]; exact hU₀_snd
  have hP₀_ae' : ⇑(P₀ : PeriodicSourceLp h₀) =ᵐ[volume.restrict (tube h₀)] (p₀ ∘ relPeriodic h₀ h₀) := by
    rw [relPeriodic_self hp₀, Function.comp_id]; exact hP₀_ae
  have hPulled0 :
      (∫ x in fundamentalTube h₀,
          frobeniusPairing
            ((radialRatio h₀ h₀ (x 2) ^ 2) • (stress 1 (liftField L (P₀ : PeriodicSourceLp h₀) x)
              ((gradientOperator (liftField L ((U₀ : periodicH1Graph hc₀) : PeriodicSobolevJet h₀).snd x)).comp
                (inverseDifferential 1 (radialRatio h₀ h₀) x))).comp
                (inverseDifferential 1 (radialRatio h₀ h₀) x).adjoint)
            (gradientOperator (liftField L (v₀ : PeriodicSobolevJet h₀).snd x))) =
        ∫ p, ⟪((liftCircle L h₀ p.2 * normalFactor (liftCircle L h₀) p.2) /
            (liftCircle L h₀ p.2 * normalFactor (liftCircle L h₀) p.2)) •
              capillaryLoad 1 h₀ (periodicWallPoint h₀ p),
            (periodicWallTrace hc₀ hh₀1 hp₀).trace v₀ p⟫_ℝ
          ∂periodicWallMeasure h₀ :=
    pulled_weak_identity hh₀ hh₀ hp₀ hp₀ hs₀ U₀ P₀ hU₀_snd' hP₀_ae' v₀
  have hRat0 (z : ℝ) : (liftCircle L h₀ z * normalFactor (liftCircle L h₀) z) /
      (liftCircle L h₀ z * normalFactor (liftCircle L h₀) z) = 1 :=
    div_self (mul_pos (hp₀ _) (normalFactor_pos _ _)).ne'
  have hP0' :
      (∫ x in fundamentalTube h₀,
          frobeniusPairing (stress 1 (liftField L (P₀ : PeriodicSourceLp h₀) x)
              (gradientOperator (liftField L ((U₀ : periodicH1Graph hc₀) : PeriodicSobolevJet h₀).snd x)))
            (gradientOperator (liftField L (v₀ : PeriodicSobolevJet h₀).snd x))) =
        ∫ x in fundamentalTube h₀,
          frobeniusPairing
            ((radialRatio h₀ h₀ (x 2) ^ 2) • (stress 1 (liftField L (P₀ : PeriodicSourceLp h₀) x)
              ((gradientOperator (liftField L ((U₀ : periodicH1Graph hc₀) : PeriodicSobolevJet h₀).snd x)).comp
                (inverseDifferential 1 (radialRatio h₀ h₀) x))).comp
                (inverseDifferential 1 (radialRatio h₀ h₀) x).adjoint)
            (gradientOperator (liftField L (v₀ : PeriodicSobolevJet h₀).snd x)) := by
    refine setIntegral_congr_fun (measurableSet_fundamentalTube hc₀) fun x _ ↦ ?_
    exact congrArg (fun S : Tensor ↦ frobeniusPairing S _) (stress_pullback_self hp₀ _ _ x)
  rw [hP0', hPulled0]
  refine integral_congr_ae (ae_of_all _ fun p ↦ ?_)
  have hRat1 : ((liftCircle L h₀ p.2 * normalFactor (liftCircle L h₀) p.2) /
      (liftCircle L h₀ p.2 * normalFactor (liftCircle L h₀) p.2)) •
        capillaryLoad 1 h₀ (periodicWallPoint h₀ p) =
      capillaryLoad 1 h₀ (periodicWallPoint h₀ p) := by
    rw [hRat0 p.2, one_smul]
  exact congrArg (fun x : Cartesian ↦ ⟪x, (periodicWallTrace hc₀ hh₀1 hp₀).trace v₀ p⟫_ℝ) hRat1

private theorem base_load_eq_wall_integral {L : ℝ} [Fact (0 < L)]
    {h₀ : AddCircle L → ℝ} {hc₀ : Continuous h₀}
    (hh₀ : ContDiff ℝ 2 (liftCircle L h₀)) (hh₀1 : ContDiff ℝ 1 (liftCircle L h₀))
    (hp₀ : ∀ z, 0 < h₀ z) {u₀ : Velocity L} {p₀ : Pressure L} (hs₀ : ClassicalStokes 1 1 h₀ u₀ p₀)
    (hPres₀ : MeasurePreserving (periodicProjection L)
      (volume.restrict (fundamentalTube h₀)) (volume.restrict (tube h₀)))
    (U₀ : fixedVelocity (actualOrthogonalAveraging hc₀).toPeriodicAveraging)
    (P₀ : fixedPressure (actualOrthogonalAveraging hc₀).toPeriodicAveraging)
    (hU₀_snd : ∀ᵐ x ∂volume.restrict (fundamentalTube h₀),
      gradientOperator (liftField L ((U₀ : periodicH1Graph hc₀) : PeriodicSobolevJet h₀).snd x) =
        fderivWithin ℝ (liftField L u₀) (liftedClosedTube h₀) x)
    (hP₀_ae : ⇑(P₀ : PeriodicSourceLp h₀) =ᵐ[volume.restrict (tube h₀)] p₀)
    (v : periodicH1Graph hc₀) :
    ((invLoadOf (actualOrthogonalAveraging hc₀).toPeriodicAveraging U₀ P₀ :
        invariantLoad (actualOrthogonalAveraging hc₀).toPeriodicAveraging) :
        periodicH1Graph hc₀ →L[ℝ] ℝ) v =
      ∫ p, ⟪capillaryLoad 1 h₀ (periodicWallPoint h₀ p),
        (periodicWallTrace hc₀ hh₀1 hp₀).trace
          ((actualOrthogonalAveraging hc₀).toPeriodicAveraging.velocity v) p⟫_ℝ
        ∂periodicWallMeasure h₀ := by
  rw [invLoadOf_eq_stress_integral hPres₀ v U₀ P₀]
  exact stress_integral_base_eq_wall_integral hh₀ hh₀1 hp₀ hs₀ U₀ P₀ hU₀_snd hP₀_ae _

private theorem wallPullback_diff_memLp {L : ℝ} [Fact (0 < L)]
    {h₀ h₁ : AddCircle L → ℝ} {hc₀ : Continuous h₀}
    (hh₀ : ContDiff ℝ 2 (liftCircle L h₀)) (hh₀1 : ContDiff ℝ 1 (liftCircle L h₀))
    (hh₁ : ContDiff ℝ 2 (liftCircle L h₁))
    (hp₀ : ∀ z, 0 < h₀ z) (hp₁ : ∀ z, 0 < h₁ z)
    (hFinWall₀ : IsFiniteMeasure (periodicWallMeasure h₀))
    {m₀ M₂ Cw δ : ℝ}
    (hm₀ : 0 < m₀) (hMin₀ : ∀ z : ℝ, m₀ ≤ liftCircle L h₀ z)
    (hBd2 : ∀ z : ℝ, |deriv (deriv (liftCircle L h₀)) z| ≤ M₂)
    (hCw0 : 0 ≤ Cw) (hδ0 : 0 ≤ δ)
    (V_W A₀_norm v_norm : ℝ)
    (hVW_eq : ((periodicWallMeasure h₀).real univ) ^ (1 / 2 : ℝ) = V_W)
    (hWallPt : ∀ p : ℝ × ℝ,
      ‖((liftCircle L h₁ p.2 * normalFactor (liftCircle L h₁) p.2) /
          (liftCircle L h₀ p.2 * normalFactor (liftCircle L h₀) p.2)) •
          capillaryLoad 1 h₁ (periodicWallPoint h₁ p) -
          capillaryLoad 1 h₀ (periodicWallPoint h₀ p)‖ ≤ Cw * δ)
    (v₀_jet : periodicH1Graph hc₀) (hv₀_norm : ‖v₀_jet‖ ≤ A₀_norm * v_norm) :
    MemLp (fun p : ℝ × ℝ ↦ capillaryLoad 1 h₀ (periodicWallPoint h₀ p)) 2 (periodicWallMeasure h₀) ∧
      MemLp (fun p : ℝ × ℝ ↦
        ((liftCircle L h₁ p.2 * normalFactor (liftCircle L h₁) p.2) /
          (liftCircle L h₀ p.2 * normalFactor (liftCircle L h₀) p.2)) •
          capillaryLoad 1 h₁ (periodicWallPoint h₁ p)) 2 (periodicWallMeasure h₀) ∧
      |∫ p, ⟪(((liftCircle L h₁ p.2 * normalFactor (liftCircle L h₁) p.2) /
          (liftCircle L h₀ p.2 * normalFactor (liftCircle L h₀) p.2)) •
          capillaryLoad 1 h₁ (periodicWallPoint h₁ p)) -
          capillaryLoad 1 h₀ (periodicWallPoint h₀ p),
        (periodicWallTrace hc₀ hh₀1 hp₀).trace v₀_jet p⟫_ℝ ∂periodicWallMeasure h₀| ≤
        (Cw * V_W * ‖(periodicWallTrace hc₀ hh₀1 hp₀).trace‖ * A₀_norm * δ) * v_norm := by
  let B₁_fn : ℝ × ℝ → Cartesian := fun p ↦
    ((liftCircle L h₁ p.2 * normalFactor (liftCircle L h₁) p.2) /
      (liftCircle L h₀ p.2 * normalFactor (liftCircle L h₀) p.2)) •
      capillaryLoad 1 h₁ (periodicWallPoint h₁ p)
  let B₀_fn : ℝ × ℝ → Cartesian := fun p ↦ capillaryLoad 1 h₀ (periodicWallPoint h₀ p)
  let T₀ := periodicWallTrace hc₀ hh₀1 hp₀
  have hB₀_bd : ∀ p : ℝ × ℝ, ‖B₀_fn p‖ ≤ m₀⁻¹ + M₂ :=
    capillaryLoad_wallParam_norm_le hp₀ hm₀ hMin₀ hBd2
  have hBC1 : Continuous B₁_fn :=
    continuous_wallPullback_rescaled hh₀1 hh₁ hp₀ hp₁
  have hC0 : Continuous B₀_fn :=
    continuousOn_univ.mp (continuousOn_wallPullback_capillary 1 hh₀ hp₀)
  have hB0_mem : MemLp B₀_fn 2 (periodicWallMeasure h₀) :=
    MemLp.of_bound hC0.aestronglyMeasurable (m₀⁻¹ + M₂) (ae_of_all _ hB₀_bd)
  have hB1_pt : ∀ p : ℝ × ℝ, ‖B₁_fn p‖ ≤ Cw * δ + (m₀⁻¹ + M₂) := fun p ↦ by
    have hTri := norm_add_le (B₁_fn p - B₀_fn p) (B₀_fn p)
    rw [sub_add_cancel] at hTri
    exact hTri.trans (add_le_add (hWallPt p) (hB₀_bd p))
  have hB1_mem : MemLp B₁_fn 2 (periodicWallMeasure h₀) :=
    MemLp.of_bound hBC1.aestronglyMeasurable (Cw * δ + (m₀⁻¹ + M₂)) (ae_of_all _ hB1_pt)
  have hWall_abs :
      |∫ p, ⟪B₁_fn p - B₀_fn p, T₀.trace v₀_jet p⟫_ℝ ∂periodicWallMeasure h₀| ≤
        (Cw * V_W * ‖T₀.trace‖ * A₀_norm * δ) * v_norm := by
    let B_diff := (hB1_mem.sub hB0_mem).toLp (B₁_fn - B₀_fn)
    have hEqIn : (∫ p, ⟪B₁_fn p - B₀_fn p, T₀.trace v₀_jet p⟫_ℝ ∂periodicWallMeasure h₀) =
        ⟪B_diff, T₀.trace v₀_jet⟫_ℝ := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [(hB1_mem.sub hB0_mem).coeFn_toLp] with p hp
      change ⟪(B₁_fn - B₀_fn) p, T₀.trace v₀_jet p⟫_ℝ = ⟪B_diff p, T₀.trace v₀_jet p⟫_ℝ
      rw [hp]
    rw [hEqIn]
    have hCS := abs_real_inner_le_norm B_diff (T₀.trace v₀_jet)
    have hVW0 : 0 ≤ V_W := by
      rw [← hVW_eq]
      exact Real.rpow_nonneg MeasureTheory.measureReal_nonneg _
    have hBdNorm : ‖B_diff‖ ≤ Cw * δ * V_W := by
      rw [Lp.norm_toLp]
      have hLe := eLpNorm_le_of_ae_bound (p := (2 : ℝ≥0∞)) (μ := periodicWallMeasure h₀)
        (f := B₁_fn - B₀_fn) (C := Cw * δ) (ae_of_all _ hWallPt)
      have hLe' : (eLpNorm (B₁_fn - B₀_fn) 2 (periodicWallMeasure h₀)).toReal ≤
          ((periodicWallMeasure h₀) univ ^ (1 / (2 : ℝ≥0∞).toReal) * ENNReal.ofReal (Cw * δ)).toReal :=
        ENNReal.toReal_mono (ENNReal.mul_ne_top
          (ENNReal.rpow_ne_top_of_nonneg (by positivity) (measure_ne_top _ _))
          ENNReal.ofReal_ne_top) (by simpa [one_div] using hLe)
      refine hLe'.trans_eq ?_
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), ← ENNReal.toReal_rpow,
        (by norm_num : (2 : ℝ≥0∞).toReal = 2)]
      rw [← Measure.real_def, hVW_eq]
      ring
    have hTrNorm : ‖T₀.trace v₀_jet‖ ≤ ‖T₀.trace‖ * (A₀_norm * v_norm) :=
      (T₀.trace.le_opNorm _).trans
        (mul_le_mul_of_nonneg_left hv₀_norm (ContinuousLinearMap.opNorm_nonneg T₀.trace))
    calc |⟪B_diff, T₀.trace v₀_jet⟫_ℝ|
        ≤ ‖B_diff‖ * ‖T₀.trace v₀_jet‖ := hCS
      _ ≤ (Cw * δ * V_W) * (‖T₀.trace‖ * (A₀_norm * v_norm)) :=
          mul_le_mul hBdNorm hTrNorm (norm_nonneg _) (by positivity)
      _ = (Cw * V_W * ‖T₀.trace‖ * A₀_norm * δ) * v_norm := by ring
  exact ⟨hB0_mem, hB1_mem, hWall_abs⟩

private theorem pulled_stress_diff_pointwise
    (P_val : ℝ) (G_U₁ : Tensor) (U_norm a_val : ℝ) (J : Tensor)
    {kAsq kJ kBulkOp δ : ℝ}
    (hδ0 : 0 ≤ δ) (hkAsq0 : 0 ≤ kAsq) (hkJ0 : 0 ≤ kJ)
    (hU_nn : 0 ≤ U_norm) (hGU : ‖G_U₁‖ ≤ U_norm)
    (hJx : ‖J‖ ≤ 2) (hJdiff : ‖J - ContinuousLinearMap.id ℝ Cartesian‖ ≤ kJ * δ)
    (hAx : |1 - a_val ^ 2| ≤ kAsq * δ)
    (hkBulkOp : kAsq * 4 * 2 * (2 + 4 * 2) + (2 + 4 * 2) * kJ + 4 * kJ = kBulkOp) :
    ‖cartesianFrobenius (stress 1 P_val G_U₁ -
        (a_val ^ 2) • (stress 1 P_val (G_U₁.comp J)).comp J.adjoint)‖ ≤
      kBulkOp * δ * (U_norm + |P_val|) := by
  let St₁ := stress 1 P_val (G_U₁.comp J)
  have hSt₁_op : ‖St₁‖ ≤ 4 * U_norm + |P_val| := by
    dsimp only [St₁]; rw [stress]
    refine (norm_add_le _ _).trans ?_
    have hP : ‖(-P_val) • ContinuousLinearMap.id ℝ Cartesian‖ ≤ |P_val| := by
      rw [norm_smul, Real.norm_eq_abs, abs_neg]
      exact mul_le_of_le_one_right (abs_nonneg _) ContinuousLinearMap.norm_id_le
    have hSt : ‖(2 * (1 : ℝ)) • strain (G_U₁.comp J)‖ ≤ 4 * U_norm := by
      rw [mul_one, norm_smul, Real.norm_eq_abs, abs_of_pos two_pos]
      calc 2 * ‖strain (G_U₁.comp J)‖
          ≤ 2 * ‖G_U₁.comp J‖ := mul_le_mul_of_nonneg_left (norm_strain_op_le _) two_pos.le
        _ ≤ 2 * (‖G_U₁‖ * ‖J‖) :=
            mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) two_pos.le
        _ ≤ 2 * (U_norm * 2) :=
            mul_le_mul_of_nonneg_left (mul_le_mul hGU hJx (norm_nonneg _) hU_nn) two_pos.le
        _ = 4 * U_norm := by ring
    linarith
  let T_A : Tensor := (1 - a_val ^ 2) • St₁.comp J.adjoint
  let T_B : Tensor := St₁.comp (ContinuousLinearMap.id ℝ Cartesian - J.adjoint)
  let T_C : Tensor := (2 : ℝ) • strain (G_U₁.comp (ContinuousLinearMap.id ℝ Cartesian - J))
  have hDecomp : stress 1 P_val G_U₁ - (a_val ^ 2) • (stress 1 P_val (G_U₁.comp J)).comp J.adjoint =
      T_A + T_B + T_C := by
    have hTA_TB : T_A + T_B = St₁ - (a_val ^ 2) • St₁.comp J.adjoint := by
      ext w : 1
      simp only [T_A, T_B, add_apply, sub_apply, smul_apply,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, map_sub]
      rw [sub_smul, one_smul]
      abel
    have hTC : T_C = stress 1 P_val G_U₁ - St₁ := by
      have hG : G_U₁.comp (ContinuousLinearMap.id ℝ Cartesian - J) = G_U₁ - G_U₁.comp J := by
        rw [ContinuousLinearMap.comp_sub, ContinuousLinearMap.comp_id]
      have hStrainSub (A B : Tensor) : strain (A - B) = strain A - strain B := by
        simp only [strain, map_sub, smul_add, smul_sub]
        abel
      dsimp only [T_C, St₁]
      rw [hG, hStrainSub, smul_sub]
      simp only [stress, mul_one]
      abel
    rw [hTA_TB, hTC]
    abel
  have hTA : ‖cartesianFrobenius T_A‖ ≤ (kAsq * 4 * 2 * (2 + 4 * 2)) * δ * (U_norm + |P_val|) := by
    dsimp only [T_A]
    rw [map_smul, norm_smul, Real.norm_eq_abs]
    have hC : ‖cartesianFrobenius (St₁.comp J.adjoint)‖ ≤ 4 * 2 * (2 + 4 * 2) * (U_norm + |P_val|) := by
      refine (norm_cartesianFrobenius_le _).trans ?_
      have hOp : ‖St₁.comp J.adjoint‖ ≤ ‖St₁‖ * 2 :=
        (ContinuousLinearMap.opNorm_comp_le _ _).trans
          (mul_le_mul_of_nonneg_left ((opNorm_adjoint_le J).trans hJx) (norm_nonneg _))
      nlinarith [abs_nonneg P_val]
    calc |1 - a_val ^ 2| * ‖cartesianFrobenius (St₁.comp J.adjoint)‖
        ≤ (kAsq * δ) * (4 * 2 * (2 + 4 * 2) * (U_norm + |P_val|)) :=
            mul_le_mul hAx hC (norm_nonneg _) (by positivity)
      _ = (kAsq * 4 * 2 * (2 + 4 * 2)) * δ * (U_norm + |P_val|) := by ring
  have hTB : ‖cartesianFrobenius T_B‖ ≤ ((2 + 4 * 2) * kJ) * δ * (U_norm + |P_val|) := by
    dsimp only [T_B]
    have hAdj : ‖ContinuousLinearMap.id ℝ Cartesian - J.adjoint‖ ≤ kJ * δ := by
      rw [← ContinuousLinearMap.adjoint_id, ← map_sub]
      exact (opNorm_adjoint_le _).trans (by rw [norm_sub_rev]; exact hJdiff)
    have hOp : ‖St₁.comp (ContinuousLinearMap.id ℝ Cartesian - J.adjoint)‖ ≤ ‖St₁‖ * (kJ * δ) :=
      (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_left hAdj (norm_nonneg _))
    have hProd : 2 * ‖St₁.comp (ContinuousLinearMap.id ℝ Cartesian - J.adjoint)‖ ≤
        (2 * (4 * U_norm + |P_val|)) * (kJ * δ) := by
      calc 2 * ‖St₁.comp (ContinuousLinearMap.id ℝ Cartesian - J.adjoint)‖
          ≤ 2 * (‖St₁‖ * (kJ * δ)) := mul_le_mul_of_nonneg_left hOp two_pos.le
        _ ≤ 2 * ((4 * U_norm + |P_val|) * (kJ * δ)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hSt₁_op (mul_nonneg hkJ0 hδ0)) two_pos.le
        _ = (2 * (4 * U_norm + |P_val|)) * (kJ * δ) := by ring
    have h24 : 2 * (4 * U_norm + |P_val|) ≤ (2 + 4 * 2) * (U_norm + |P_val|) := by
      linarith [hU_nn, abs_nonneg P_val]
    calc ‖cartesianFrobenius (St₁.comp (ContinuousLinearMap.id ℝ Cartesian - J.adjoint))‖
        ≤ 2 * ‖St₁.comp (ContinuousLinearMap.id ℝ Cartesian - J.adjoint)‖ :=
          norm_cartesianFrobenius_le _
      _ ≤ (2 * (4 * U_norm + |P_val|)) * (kJ * δ) := hProd
      _ ≤ ((2 + 4 * 2) * (U_norm + |P_val|)) * (kJ * δ) :=
          mul_le_mul_of_nonneg_right h24 (mul_nonneg hkJ0 hδ0)
      _ = ((2 + 4 * 2) * kJ) * δ * (U_norm + |P_val|) := by ring
  have hTC_bd : ‖cartesianFrobenius T_C‖ ≤ (4 * kJ) * δ * (U_norm + |P_val|) := by
    dsimp only [T_C]
    rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos two_pos]
    have h1 : ‖cartesianFrobenius (strain (G_U₁.comp (ContinuousLinearMap.id ℝ Cartesian - J)))‖ ≤
        ‖cartesianFrobenius (G_U₁.comp (ContinuousLinearMap.id ℝ Cartesian - J))‖ :=
      norm_cartesianFrobenius_strain_le _
    have h2 : ‖cartesianFrobenius (G_U₁.comp (ContinuousLinearMap.id ℝ Cartesian - J))‖ ≤
        2 * ‖G_U₁.comp (ContinuousLinearMap.id ℝ Cartesian - J)‖ :=
      norm_cartesianFrobenius_le _
    have h3 : ‖G_U₁.comp (ContinuousLinearMap.id ℝ Cartesian - J)‖ ≤ U_norm * (kJ * δ) :=
      (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul hGU (by rw [norm_sub_rev]; exact hJdiff) (norm_nonneg _) hU_nn)
    calc 2 * ‖cartesianFrobenius (strain (G_U₁.comp (ContinuousLinearMap.id ℝ Cartesian - J)))‖
        ≤ 2 * (2 * (U_norm * (kJ * δ))) := by linarith [h1, h2, h3]
      _ = 4 * kJ * δ * U_norm := by ring
      _ ≤ 4 * kJ * δ * (U_norm + |P_val|) :=
          mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (abs_nonneg P_val))
            (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) hkJ0) hδ0)
  rw [hDecomp, map_add, map_add]
  refine (norm_add_le _ _).trans ?_
  have h12 : ‖cartesianFrobenius T_A + cartesianFrobenius T_B‖ ≤
      ‖cartesianFrobenius T_A‖ + ‖cartesianFrobenius T_B‖ := norm_add_le _ _
  rw [← hkBulkOp]
  linarith

private theorem loadDiff_bulk_abs {L : ℝ} [Fact (0 < L)]
    {h₀ h₁ : AddCircle L → ℝ} {hc₀ : Continuous h₀}
    (hPres₀ : MeasurePreserving (periodicProjection L)
      (volume.restrict (fundamentalTube h₀)) (volume.restrict (tube h₀)))
    (U₁_jet : periodicH1Graph hc₀) (P₁_lp : PeriodicSourceLp h₀) (v₀_jet : periodicH1Graph hc₀)
    (hSt1_mem : MemLp (fun x ↦ cartesianFrobenius
      (stress 1 (liftField L P₁_lp x)
        (gradientOperator (liftField L (U₁_jet : PeriodicSobolevJet h₀).snd x))))
      2 (volume.restrict (fundamentalTube h₀)))
    (hS1_mem : MemLp (fun x ↦ cartesianFrobenius
      ((radialRatio h₁ h₀ (x 2) ^ 2) • (stress 1 (liftField L P₁_lp x)
        ((gradientOperator (liftField L (U₁_jet : PeriodicSobolevJet h₀).snd x)).comp
          (inverseDifferential 1 (radialRatio h₁ h₀) x))).comp
          (inverseDifferential 1 (radialRatio h₁ h₀) x).adjoint))
      2 (volume.restrict (fundamentalTube h₀)))
    {δ kAsq kJ kBulkOp M₁norm A₀_norm v_norm : ℝ}
    (hδ0 : 0 ≤ δ) (hkAsq0 : 0 ≤ kAsq) (hkJ0 : 0 ≤ kJ) (hM₁_nn : 0 ≤ M₁norm)
    (hU₁_snd_le : ‖(U₁_jet : PeriodicSobolevJet h₀).snd‖ ≤ M₁norm)
    (hP₁_le : ‖P₁_lp‖ ≤ M₁norm)
    (hv₀_norm : ‖v₀_jet‖ ≤ A₀_norm * v_norm)
    (haSq_bd : ∀ z, |radialRatio h₁ h₀ z ^ 2 - 1| ≤ kAsq * δ)
    (hJ_bd : ∀ x ∈ fundamentalTube h₀,
      ‖inverseDifferential 1 (radialRatio h₁ h₀) x‖ ≤ 2 ∧
        ‖inverseDifferential 1 (radialRatio h₁ h₀) x - ContinuousLinearMap.id ℝ Cartesian‖ ≤ kJ * δ)
    (hkBulkOp : kAsq * 4 * 2 * (2 + 4 * 2) + (2 + 4 * 2) * kJ + 4 * kJ = kBulkOp) :
    |∫ x in fundamentalTube h₀,
        frobeniusPairing
          (stress 1 (liftField L P₁_lp x)
              (gradientOperator (liftField L (U₁_jet : PeriodicSobolevJet h₀).snd x)) -
            (radialRatio h₁ h₀ (x 2) ^ 2) • (stress 1 (liftField L P₁_lp x)
              ((gradientOperator (liftField L (U₁_jet : PeriodicSobolevJet h₀).snd x)).comp
                (inverseDifferential 1 (radialRatio h₁ h₀) x))).comp
                (inverseDifferential 1 (radialRatio h₁ h₀) x).adjoint)
          (gradientOperator (liftField L (v₀_jet : PeriodicSobolevJet h₀).snd x))| ≤
      (2 * kBulkOp * A₀_norm * δ * M₁norm) * v_norm := by
  have hkBulkOp0 : 0 ≤ kBulkOp := by rw [← hkBulkOp]; positivity
  let a := radialRatio h₁ h₀
  let J := inverseDifferential 1 a
  let G_U₁ : Cartesian → Tensor := fun x ↦
    gradientOperator (liftField L (U₁_jet : PeriodicSobolevJet h₀).snd x)
  let G_v₀ : Cartesian → Tensor := fun x ↦
    gradientOperator (liftField L (v₀_jet : PeriodicSobolevJet h₀).snd x)
  let S₁_tens : Cartesian → Tensor := fun x ↦
    (a (x 2) ^ 2) • (stress 1 (liftField L P₁_lp x) ((G_U₁ x).comp (J x))).comp (J x).adjoint
  have hMemP1 : MemLp (liftField L P₁_lp) 2 (volume.restrict (fundamentalTube h₀)) :=
    (Lp.memLp P₁_lp).comp_measurePreserving hPres₀
  have hMemU1snd : MemLp (liftField L (U₁_jet : PeriodicSobolevJet h₀).snd) 2
      (volume.restrict (fundamentalTube h₀)) :=
    (Lp.memLp (U₁_jet : PeriodicSobolevJet h₀).snd).comp_measurePreserving hPres₀
  let D_fn : Cartesian → FrobeniusGradient := fun x ↦
    cartesianFrobenius (stress 1 (liftField L P₁_lp x) (G_U₁ x) - S₁_tens x)
  have hD_mem : MemLp D_fn 2 (volume.restrict (fundamentalTube h₀)) := by
    refine (hSt1_mem.sub hS1_mem).ae_eq (Filter.Eventually.of_forall fun x ↦ ?_)
    exact (map_sub cartesianFrobenius _ _).symm
  let D_lp := hD_mem.toLp D_fn
  have hGv_mem : MemLp (fun x ↦ cartesianFrobenius (G_v₀ x)) 2
      (volume.restrict (fundamentalTube h₀)) := by
    refine ((Lp.memLp (v₀_jet : PeriodicSobolevJet h₀).snd).comp_measurePreserving
      hPres₀).ae_eq (Filter.Eventually.of_forall fun x ↦ ?_)
    exact (cartesianFrobenius_gradientOperator _).symm
  let Gv_lp := hGv_mem.toLp (fun x ↦ cartesianFrobenius (G_v₀ x))
  have hEqIn :
      (∫ x in fundamentalTube h₀,
          frobeniusPairing (stress 1 (liftField L P₁_lp x) (G_U₁ x) - S₁_tens x) (G_v₀ x)) =
        ⟪D_lp, Gv_lp⟫_ℝ := by
    rw [L2.inner_def]
    refine setIntegral_congr_ae (measurableSet_fundamentalTube hc₀) ?_
    rw [← ae_restrict_iff' (measurableSet_fundamentalTube hc₀)]
    filter_upwards [hD_mem.coeFn_toLp, hGv_mem.coeFn_toLp] with x hxD hxG
    rw [hxD, hxG, frobeniusInner_eq_pairing]
  rw [hEqIn]
  have hD_pt : ∀ᵐ x ∂volume.restrict (fundamentalTube h₀),
      ‖cartesianFrobenius (stress 1 (liftField L P₁_lp x) (G_U₁ x) - S₁_tens x)‖ ≤
        kBulkOp * δ * (‖liftField L (U₁_jet : PeriodicSobolevJet h₀).snd x‖ + |liftField L P₁_lp x|) := by
    filter_upwards [ae_restrict_mem (measurableSet_fundamentalTube hc₀)] with x hxFT
    have hAx : |1 - a (x 2) ^ 2| ≤ kAsq * δ := by
      rw [abs_sub_comm]; exact haSq_bd (x 2)
    have hGU : ‖G_U₁ x‖ ≤ ‖liftField L (U₁_jet : PeriodicSobolevJet h₀).snd x‖ := by
      have hB := opNorm_le_norm_cartesianFrobenius (G_U₁ x)
      dsimp only [G_U₁] at hB
      rwa [cartesianFrobenius_gradientOperator] at hB
    exact pulled_stress_diff_pointwise (liftField L P₁_lp x) (G_U₁ x)
      ‖liftField L (U₁_jet : PeriodicSobolevJet h₀).snd x‖ (a (x 2)) (J x)
      hδ0 hkAsq0 hkJ0 (norm_nonneg _) hGU (hJ_bd x hxFT).1 (hJ_bd x hxFT).2 hAx hkBulkOp
  have hCS := abs_real_inner_le_norm D_lp Gv_lp
  have hD_norm : ‖D_lp‖ ≤ kBulkOp * δ * (2 * M₁norm) := by
    rw [Lp.norm_toLp]
    have hElp : eLpNorm D_fn 2 (volume.restrict (fundamentalTube h₀)) ≤
        ENNReal.ofReal (kBulkOp * δ) *
          (eLpNorm (liftField L (U₁_jet : PeriodicSobolevJet h₀).snd) 2 (volume.restrict (fundamentalTube h₀)) +
           eLpNorm (liftField L P₁_lp) 2 (volume.restrict (fundamentalTube h₀))) := by
      calc eLpNorm D_fn 2 (volume.restrict (fundamentalTube h₀))
          ≤ eLpNorm (fun x ↦ kBulkOp * δ *
              (‖liftField L (U₁_jet : PeriodicSobolevJet h₀).snd x‖ + |liftField L P₁_lp x|))
              2 (volume.restrict (fundamentalTube h₀)) := by
            refine eLpNorm_mono_ae (hD_pt.mono fun x hx ↦ ?_)
            rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg hkBulkOp0 hδ0)
              (add_nonneg (norm_nonneg _) (abs_nonneg _)))]
            exact hx
        _ ≤ ENNReal.ofReal (kBulkOp * δ) *
              (eLpNorm (liftField L (U₁_jet : PeriodicSobolevJet h₀).snd) 2 (volume.restrict (fundamentalTube h₀)) +
               eLpNorm (liftField L P₁_lp) 2 (volume.restrict (fundamentalTube h₀))) := by
            have hC : (fun x ↦ kBulkOp * δ *
                (‖liftField L (U₁_jet : PeriodicSobolevJet h₀).snd x‖ + |liftField L P₁_lp x|)) =
                (kBulkOp * δ) • (fun x ↦ ‖liftField L (U₁_jet : PeriodicSobolevJet h₀).snd x‖ + |liftField L P₁_lp x|) :=
              rfl
            rw [hC, eLpNorm_const_smul, Real.enorm_eq_ofReal_abs,
              abs_of_nonneg (mul_nonneg hkBulkOp0 hδ0)]
            gcongr
            exact (eLpNorm_add_le hMemU1snd.norm.aestronglyMeasurable hMemP1.norm.aestronglyMeasurable
              (by norm_num)).trans (add_le_add (eLpNorm_norm _).le (eLpNorm_norm (liftField L P₁_lp)).le)
    have hN_u1 : ‖(U₁_jet : PeriodicSobolevJet h₀).snd‖ =
        (eLpNorm (liftField L (U₁_jet : PeriodicSobolevJet h₀).snd) 2
          (volume.restrict (fundamentalTube h₀))).toReal := by
      rw [← Lp.norm_compMeasurePreserving (U₁_jet : PeriodicSobolevJet h₀).snd hPres₀, Lp.norm_def]
      exact congrArg ENNReal.toReal (eLpNorm_congr_ae (Lp.coeFn_compMeasurePreserving _ hPres₀))
    have hN_p1 : ‖P₁_lp‖ =
        (eLpNorm (liftField L P₁_lp) 2 (volume.restrict (fundamentalTube h₀))).toReal := by
      rw [← Lp.norm_compMeasurePreserving P₁_lp hPres₀, Lp.norm_def]
      exact congrArg ENNReal.toReal (eLpNorm_congr_ae (Lp.coeFn_compMeasurePreserving _ hPres₀))
    have hFinU := hMemU1snd.eLpNorm_lt_top.ne
    have hFinP := hMemP1.eLpNorm_lt_top.ne
    have hLe' := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.add_ne_top.mpr ⟨hFinU, hFinP⟩)) hElp
    rw [ENNReal.toReal_mul, ENNReal.toReal_add hFinU hFinP,
      ENNReal.toReal_ofReal (by positivity), ← hN_u1, ← hN_p1] at hLe'
    calc (eLpNorm D_fn 2 (volume.restrict (fundamentalTube h₀))).toReal
        ≤ kBulkOp * δ * (‖(U₁_jet : PeriodicSobolevJet h₀).snd‖ + ‖P₁_lp‖) := hLe'
      _ ≤ kBulkOp * δ * (2 * M₁norm) :=
          mul_le_mul_of_nonneg_left (by linarith [hU₁_snd_le, hP₁_le]) (mul_nonneg hkBulkOp0 hδ0)
  have hGv_norm : ‖Gv_lp‖ ≤ A₀_norm * v_norm := by
    rw [Lp.norm_toLp]
    have hEqG : ‖(v₀_jet : PeriodicSobolevJet h₀).snd‖ =
        (eLpNorm (fun x ↦ cartesianFrobenius (G_v₀ x)) 2
          (volume.restrict (fundamentalTube h₀))).toReal := by
      rw [← Lp.norm_compMeasurePreserving (v₀_jet : PeriodicSobolevJet h₀).snd hPres₀, Lp.norm_def]
      congr 1
      exact (eLpNorm_congr_ae (Lp.coeFn_compMeasurePreserving _ hPres₀)).trans
        (eLpNorm_congr_ae (Filter.Eventually.of_forall fun x ↦
          (cartesianFrobenius_gradientOperator _).symm))
    have hJetSq := WithLp.prod_norm_sq_eq_of_L2 (v₀_jet : PeriodicSobolevJet h₀)
    have hSndV : ‖(v₀_jet : PeriodicSobolevJet h₀).snd‖ ≤ ‖v₀_jet‖ := by
      change ‖WithLp.snd (v₀_jet : PeriodicSobolevJet h₀)‖ ≤ ‖(v₀_jet : PeriodicSobolevJet h₀)‖
      exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by
        linarith [sq_nonneg ‖WithLp.fst (v₀_jet : PeriodicSobolevJet h₀)‖, hJetSq])
    rw [← hEqG]
    exact hSndV.trans hv₀_norm
  calc |⟪D_lp, Gv_lp⟫_ℝ| ≤ ‖D_lp‖ * ‖Gv_lp‖ := hCS
    _ ≤ (kBulkOp * δ * (2 * M₁norm)) * (A₀_norm * v_norm) :=
        mul_le_mul hD_norm hGv_norm (norm_nonneg _) (by positivity)
    _ = (2 * kBulkOp * A₀_norm * δ * M₁norm) * v_norm := by ring

private theorem loadDiff_wall_bulk_split {L : ℝ} [Fact (0 < L)]
    {h₀ : AddCircle L → ℝ} {hc₀ : Continuous h₀}
    (hh₀1 : ContDiff ℝ 1 (liftCircle L h₀)) (hp₀ : ∀ z, 0 < h₀ z)
    (hPres₀ : MeasurePreserving (periodicProjection L)
      (volume.restrict (fundamentalTube h₀)) (volume.restrict (tube h₀)))
    (U₁_jet v₀_jet : periodicH1Graph hc₀) (P₁_lp : PeriodicSourceLp h₀)
    (a : ℝ → ℝ) (J : Cartesian → Tensor)
    (B₁_fn B₀_fn : ℝ × ℝ → Cartesian)
    (hB0_mem : MemLp B₀_fn 2 (periodicWallMeasure h₀))
    (hB1_mem : MemLp B₁_fn 2 (periodicWallMeasure h₀))
    (hSt1_mem : MemLp (fun x ↦ cartesianFrobenius
      (stress 1 (liftField L P₁_lp x) (gradientOperator (liftField L (U₁_jet : PeriodicSobolevJet h₀).snd x))))
      2 (volume.restrict (fundamentalTube h₀)))
    (hS1_mem : MemLp (fun x ↦ cartesianFrobenius
      ((a (x 2) ^ 2) • (stress 1 (liftField L P₁_lp x)
        ((gradientOperator (liftField L (U₁_jet : PeriodicSobolevJet h₀).snd x)).comp (J x))).comp (J x).adjoint))
      2 (volume.restrict (fundamentalTube h₀)))
    (hPulled1 :
      (∫ x in fundamentalTube h₀,
          frobeniusPairing
            ((a (x 2) ^ 2) • (stress 1 (liftField L P₁_lp x)
              ((gradientOperator (liftField L (U₁_jet : PeriodicSobolevJet h₀).snd x)).comp (J x))).comp
                (J x).adjoint)
            (gradientOperator (liftField L (v₀_jet : PeriodicSobolevJet h₀).snd x))) =
        ∫ p, ⟪B₁_fn p, (periodicWallTrace hc₀ hh₀1 hp₀).trace v₀_jet p⟫_ℝ ∂periodicWallMeasure h₀)
    (L1 L0 : ℝ)
    (hL1 : L1 = ∫ x in fundamentalTube h₀,
        frobeniusPairing (stress 1 (liftField L P₁_lp x)
            (gradientOperator (liftField L (U₁_jet : PeriodicSobolevJet h₀).snd x)))
          (gradientOperator (liftField L (v₀_jet : PeriodicSobolevJet h₀).snd x)))
    (hL0 : L0 = ∫ p, ⟪B₀_fn p, (periodicWallTrace hc₀ hh₀1 hp₀).trace v₀_jet p⟫_ℝ ∂periodicWallMeasure h₀) :
    L1 - L0 =
      (∫ p, ⟪B₁_fn p - B₀_fn p, (periodicWallTrace hc₀ hh₀1 hp₀).trace v₀_jet p⟫_ℝ ∂periodicWallMeasure h₀) +
        ∫ x in fundamentalTube h₀,
          frobeniusPairing (stress 1 (liftField L P₁_lp x)
              (gradientOperator (liftField L (U₁_jet : PeriodicSobolevJet h₀).snd x)) -
            (a (x 2) ^ 2) • (stress 1 (liftField L P₁_lp x)
              ((gradientOperator (liftField L (U₁_jet : PeriodicSobolevJet h₀).snd x)).comp (J x))).comp
                (J x).adjoint)
            (gradientOperator (liftField L (v₀_jet : PeriodicSobolevJet h₀).snd x)) := by
  let T₀ := periodicWallTrace hc₀ hh₀1 hp₀
  let G_U₁ : Cartesian → Tensor := fun x ↦
    gradientOperator (liftField L (U₁_jet : PeriodicSobolevJet h₀).snd x)
  let G_v₀ : Cartesian → Tensor := fun x ↦
    gradientOperator (liftField L (v₀_jet : PeriodicSobolevJet h₀).snd x)
  let S₁_tens : Cartesian → Tensor := fun x ↦
    (a (x 2) ^ 2) • (stress 1 (liftField L P₁_lp x) ((G_U₁ x).comp (J x))).comp (J x).adjoint
  rw [hL1, hL0]
  have hW1 : Integrable (fun p ↦ ⟪B₁_fn p, T₀.trace v₀_jet p⟫_ℝ) (periodicWallMeasure h₀) :=
    (MeasureTheory.L2.integrable_inner (𝕜 := ℝ) (hB1_mem.toLp B₁_fn)
      (T₀.trace v₀_jet)).congr (by
      filter_upwards [hB1_mem.coeFn_toLp] with p hp; rw [hp])
  have hW0 : Integrable (fun p ↦ ⟪B₀_fn p, T₀.trace v₀_jet p⟫_ℝ) (periodicWallMeasure h₀) :=
    (MeasureTheory.L2.integrable_inner (𝕜 := ℝ) (hB0_mem.toLp B₀_fn)
      (T₀.trace v₀_jet)).congr (by
      filter_upwards [hB0_mem.coeFn_toLp] with p hp; rw [hp])
  have hW_sub : (∫ p, ⟪B₁_fn p, T₀.trace v₀_jet p⟫_ℝ ∂periodicWallMeasure h₀) -
        (∫ p, ⟪B₀_fn p, T₀.trace v₀_jet p⟫_ℝ ∂periodicWallMeasure h₀) =
      ∫ p, ⟪B₁_fn p - B₀_fn p, T₀.trace v₀_jet p⟫_ℝ ∂periodicWallMeasure h₀ := by
    rw [← integral_sub hW1 hW0]
    refine integral_congr_ae (ae_of_all _ fun p ↦ ?_)
    exact (inner_sub_left (B₁_fn p) (B₀_fn p) _).symm
  have hGv_mem : MemLp (fun x ↦ cartesianFrobenius (G_v₀ x)) 2
      (volume.restrict (fundamentalTube h₀)) := by
    refine ((Lp.memLp (v₀_jet : PeriodicSobolevJet h₀).snd).comp_measurePreserving
      hPres₀).ae_eq (Filter.Eventually.of_forall fun x ↦ ?_)
    exact (cartesianFrobenius_gradientOperator _).symm
  have hBk1 : IntegrableOn (fun x ↦ frobeniusPairing (stress 1 (liftField L P₁_lp x) (G_U₁ x)) (G_v₀ x))
      (fundamentalTube h₀) volume :=
    (MeasureTheory.L2.integrable_inner (𝕜 := ℝ)
      (hSt1_mem.toLp _) (hGv_mem.toLp _)).congr (by
        filter_upwards [hSt1_mem.coeFn_toLp, hGv_mem.coeFn_toLp] with x hx1 hx2
        rw [hx1, hx2, frobeniusInner_eq_pairing])
  have hBk2 : IntegrableOn (fun x ↦ frobeniusPairing (S₁_tens x) (G_v₀ x))
      (fundamentalTube h₀) volume :=
    (MeasureTheory.L2.integrable_inner (𝕜 := ℝ)
      (hS1_mem.toLp _) (hGv_mem.toLp _)).congr (by
        filter_upwards [hS1_mem.coeFn_toLp, hGv_mem.coeFn_toLp] with x hx1 hx2
        rw [hx1, hx2, frobeniusInner_eq_pairing])
  have hBk_sub :
      (∫ x in fundamentalTube h₀,
          frobeniusPairing (stress 1 (liftField L P₁_lp x) (G_U₁ x)) (G_v₀ x)) -
        (∫ x in fundamentalTube h₀, frobeniusPairing (S₁_tens x) (G_v₀ x)) =
      ∫ x in fundamentalTube h₀,
        frobeniusPairing (stress 1 (liftField L P₁_lp x) (G_U₁ x) - S₁_tens x) (G_v₀ x) := by
    rw [← integral_sub hBk1 hBk2]
    refine setIntegral_congr_fun (measurableSet_fundamentalTube hc₀) fun x _ ↦ ?_
    exact (frobeniusPairing_sub_left _ _ _).symm
  rw [← hW_sub, ← hBk_sub, ← hPulled1]
  ring

private theorem loadDiff_bound_of_pullback {L : ℝ} [Fact (0 < L)]
    {h₀ h₁ : AddCircle L → ℝ} {hc₀ : Continuous h₀}
    (hh₀ : ContDiff ℝ 2 (liftCircle L h₀)) (hh₁ : ContDiff ℝ 2 (liftCircle L h₁))
    (hh₀1 : ContDiff ℝ 1 (liftCircle L h₀))
    (hp₀ : ∀ z, 0 < h₀ z) (hp₁ : ∀ z, 0 < h₁ z)
    {u₀ : Velocity L} {p₀ : Pressure L} (hs₀ : ClassicalStokes 1 1 h₀ u₀ p₀)
    {u₁ : Velocity L} {p₁ : Pressure L} (hs₁ : ClassicalStokes 1 1 h₁ u₁ p₁)
    (hPres₀ : MeasurePreserving (periodicProjection L)
      (volume.restrict (fundamentalTube h₀)) (volume.restrict (tube h₀)))
    (_hFinTube₀ : IsFiniteMeasure (volume.restrict (tube h₀)))
    (_hFinFT₀ : IsFiniteMeasure (volume.restrict (fundamentalTube h₀)))
    (hFinWall₀ : IsFiniteMeasure (periodicWallMeasure h₀))
    (U₀ : fixedVelocity (actualOrthogonalAveraging hc₀).toPeriodicAveraging)
    (P₀ : fixedPressure (actualOrthogonalAveraging hc₀).toPeriodicAveraging)
    (hU₀_snd : ∀ᵐ x ∂volume.restrict (fundamentalTube h₀),
      gradientOperator (liftField L ((U₀ : periodicH1Graph hc₀) : PeriodicSobolevJet h₀).snd x) =
        fderivWithin ℝ (liftField L u₀) (liftedClosedTube h₀) x)
    (hP₀_ae : ⇑(P₀ : PeriodicSourceLp h₀) =ᵐ[volume.restrict (tube h₀)] p₀)
    (U₁ : fixedVelocity (actualOrthogonalAveraging hc₀).toPeriodicAveraging)
    (P₁ : fixedPressure (actualOrthogonalAveraging hc₀).toPeriodicAveraging)
    (hU₁_snd : ∀ᵐ x ∂volume.restrict (fundamentalTube h₀),
      gradientOperator (liftField L ((U₁ : periodicH1Graph hc₀) : PeriodicSobolevJet h₀).snd x) =
        fderivWithin ℝ (liftField L (u₁ ∘ relPeriodic h₁ h₀)) (liftedClosedTube h₀) x)
    (hP₁_ae : ⇑(P₁ : PeriodicSourceLp h₀) =ᵐ[volume.restrict (tube h₀)] (p₁ ∘ relPeriodic h₁ h₀))
    {m₀ M₂ Cw δ kAsq kJ M₁norm : ℝ}
    (hm₀ : 0 < m₀) (hMin₀ : ∀ z : ℝ, m₀ ≤ liftCircle L h₀ z)
    (hBd2 : ∀ z : ℝ, |deriv (deriv (liftCircle L h₀)) z| ≤ M₂)
    (hCw0 : 0 ≤ Cw) (hδ0 : 0 ≤ δ) (hkAsq0 : 0 ≤ kAsq) (hkJ0 : 0 ≤ kJ) (hM₁_nn : 0 ≤ M₁norm)
    (hU₁_snd_le : ‖((U₁ : periodicH1Graph hc₀) : PeriodicSobolevJet h₀).snd‖ ≤ M₁norm)
    (hP₁_le : ‖(P₁ : PeriodicSourceLp h₀)‖ ≤ M₁norm)
    (haPos : ∀ z, 0 < radialRatio h₁ h₀ z) (ha1 : ContDiff ℝ 1 (radialRatio h₁ h₀))
    (haSq_bd : ∀ z, |radialRatio h₁ h₀ z ^ 2 - 1| ≤ kAsq * δ)
    (haSq_ub : ∀ z, radialRatio h₁ h₀ z ^ 2 ≤ 4)
    (hJ_bd : ∀ x ∈ fundamentalTube h₀,
      ‖inverseDifferential 1 (radialRatio h₁ h₀) x‖ ≤ 2 ∧
        ‖inverseDifferential 1 (radialRatio h₁ h₀) x - ContinuousLinearMap.id ℝ Cartesian‖ ≤ kJ * δ)
    (hWallPt : ∀ p : ℝ × ℝ,
      ‖((liftCircle L h₁ p.2 * normalFactor (liftCircle L h₁) p.2) /
          (liftCircle L h₀ p.2 * normalFactor (liftCircle L h₀) p.2)) •
          capillaryLoad 1 h₁ (periodicWallPoint h₁ p) -
          capillaryLoad 1 h₀ (periodicWallPoint h₀ p)‖ ≤ Cw * δ) :
    ‖invLoadOf (actualOrthogonalAveraging hc₀).toPeriodicAveraging U₁ P₁ -
        invLoadOf (actualOrthogonalAveraging hc₀).toPeriodicAveraging U₀ P₀‖ ≤
      (Cw * (((periodicWallMeasure h₀).real univ) ^ (1 / 2 : ℝ)) *
          ‖(periodicWallTrace hc₀ hh₀1 hp₀).trace‖) *
          ‖(actualOrthogonalAveraging hc₀).toPeriodicAveraging.velocity‖ * δ +
        2 * (kAsq * 4 * 2 * (2 + 4 * 2) + (2 + 4 * 2) * kJ + 4 * kJ) *
          ‖(actualOrthogonalAveraging hc₀).toPeriodicAveraging.velocity‖ * δ * M₁norm := by
  let V_W : ℝ := ((periodicWallMeasure h₀).real univ) ^ (1 / 2 : ℝ)
  have hVW0 : 0 ≤ V_W := Real.rpow_nonneg MeasureTheory.measureReal_nonneg _
  let kWallOp : ℝ := Cw * V_W * ‖(periodicWallTrace hc₀ hh₀1 hp₀).trace‖
  have hkWallOp0 : 0 ≤ kWallOp :=
    mul_nonneg (mul_nonneg hCw0 hVW0)
      (ContinuousLinearMap.opNorm_nonneg (periodicWallTrace hc₀ hh₀1 hp₀).trace)
  let kBulkOp : ℝ := kAsq * 4 * 2 * (2 + 4 * 2) + (2 + 4 * 2) * kJ + 4 * kJ
  have hkBulkOp0 : 0 ≤ kBulkOp := by positivity
  let a := radialRatio h₁ h₀
  let J := inverseDifferential 1 a
  let U₀_jet : periodicH1Graph hc₀ := (U₀ : periodicH1Graph hc₀)
  let P₀_lp : PeriodicSourceLp h₀ := (P₀ : PeriodicSourceLp h₀)
  let U₁_jet : periodicH1Graph hc₀ := (U₁ : periodicH1Graph hc₀)
  let P₁_lp : PeriodicSourceLp h₀ := (P₁ : PeriodicSourceLp h₀)
  have hkLrhs :
      0 ≤ kWallOp * ‖(actualOrthogonalAveraging hc₀).toPeriodicAveraging.velocity‖ * δ +
        2 * kBulkOp * ‖(actualOrthogonalAveraging hc₀).toPeriodicAveraging.velocity‖ * δ * M₁norm :=
    add_nonneg
      (mul_nonneg
        (mul_nonneg hkWallOp0
          (ContinuousLinearMap.opNorm_nonneg
            (actualOrthogonalAveraging hc₀).toPeriodicAveraging.velocity))
        hδ0)
      (mul_nonneg
        (mul_nonneg
          (mul_nonneg (mul_nonneg zero_le_two hkBulkOp0)
            (ContinuousLinearMap.opNorm_nonneg
              (actualOrthogonalAveraging hc₀).toPeriodicAveraging.velocity))
          hδ0)
        hM₁_nn)
  apply ContinuousLinearMap.opNorm_le_bound
    ((invLoadOf (actualOrthogonalAveraging hc₀).toPeriodicAveraging U₁ P₁ -
        invLoadOf (actualOrthogonalAveraging hc₀).toPeriodicAveraging U₀ P₀ :
        invariantLoad (actualOrthogonalAveraging hc₀).toPeriodicAveraging) :
      periodicH1Graph hc₀ →L[ℝ] ℝ)
    hkLrhs
  intro v
  let v₀ := (actualOrthogonalAveraging hc₀).toPeriodicAveraging.velocity v
  have hv₀_norm :
      ‖(v₀ : periodicH1Graph hc₀)‖ ≤
        ‖(actualOrthogonalAveraging hc₀).toPeriodicAveraging.velocity‖ * ‖v‖ :=
    (actualOrthogonalAveraging hc₀).toPeriodicAveraging.velocity.le_opNorm v
  have hPulled1 :
      (∫ x in fundamentalTube h₀,
          frobeniusPairing
            ((a (x 2) ^ 2) • (stress 1 (liftField L P₁_lp x)
              ((gradientOperator (liftField L (U₁_jet : PeriodicSobolevJet h₀).snd x)).comp (J x))).comp
                (J x).adjoint)
            (gradientOperator (liftField L ((v₀ : periodicH1Graph hc₀) :
              PeriodicSobolevJet h₀).snd x))) =
        ∫ p, ⟪((liftCircle L h₁ p.2 * normalFactor (liftCircle L h₁) p.2) /
            (liftCircle L h₀ p.2 * normalFactor (liftCircle L h₀) p.2)) •
              capillaryLoad 1 h₁ (periodicWallPoint h₁ p),
            (periodicWallTrace hc₀ hh₀1 hp₀).trace (v₀ : periodicH1Graph hc₀) p⟫_ℝ
          ∂periodicWallMeasure h₀ :=
    pulled_weak_identity hh₀ hh₁ hp₀ hp₁ hs₁ U₁ P₁ hU₁_snd hP₁_ae (v₀ : periodicH1Graph hc₀)
  have hLhs_eq
      (U : fixedVelocity (actualOrthogonalAveraging hc₀).toPeriodicAveraging)
      (P : fixedPressure (actualOrthogonalAveraging hc₀).toPeriodicAveraging) :
      ((invLoadOf (actualOrthogonalAveraging hc₀).toPeriodicAveraging U P :
          invariantLoad (actualOrthogonalAveraging hc₀).toPeriodicAveraging) :
          periodicH1Graph hc₀ →L[ℝ] ℝ) v =
        ∫ x in fundamentalTube h₀,
          frobeniusPairing (stress 1 (liftField L (P : PeriodicSourceLp h₀) x)
              (gradientOperator (liftField L ((U : periodicH1Graph hc₀) :
                PeriodicSobolevJet h₀).snd x)))
            (gradientOperator (liftField L ((v₀ : periodicH1Graph hc₀) :
              PeriodicSobolevJet h₀).snd x)) :=
    invLoadOf_eq_stress_integral hPres₀ v U P
  have hL0_eq :
      ((invLoadOf (actualOrthogonalAveraging hc₀).toPeriodicAveraging U₀ P₀ :
          invariantLoad (actualOrthogonalAveraging hc₀).toPeriodicAveraging) :
          periodicH1Graph hc₀ →L[ℝ] ℝ) v =
      ∫ p, ⟪capillaryLoad 1 h₀ (periodicWallPoint h₀ p),
        (periodicWallTrace hc₀ hh₀1 hp₀).trace (v₀ : periodicH1Graph hc₀) p⟫_ℝ
        ∂periodicWallMeasure h₀ :=
    base_load_eq_wall_integral hh₀ hh₀1 hp₀ hs₀ hPres₀ U₀ P₀ hU₀_snd hP₀_ae v
  let B₁_fn : ℝ × ℝ → Cartesian := fun p ↦
    ((liftCircle L h₁ p.2 * normalFactor (liftCircle L h₁) p.2) /
      (liftCircle L h₀ p.2 * normalFactor (liftCircle L h₀) p.2)) •
      capillaryLoad 1 h₁ (periodicWallPoint h₁ p)
  let B₀_fn : ℝ × ℝ → Cartesian := fun p ↦
    capillaryLoad 1 h₀ (periodicWallPoint h₀ p)
  let G_U₁ : Cartesian → Tensor := fun x ↦
    gradientOperator (liftField L (U₁_jet : PeriodicSobolevJet h₀).snd x)
  let G_v₀ : Cartesian → Tensor := fun x ↦
    gradientOperator (liftField L ((v₀ : periodicH1Graph hc₀) : PeriodicSobolevJet h₀).snd x)
  let S₁_tens : Cartesian → Tensor := fun x ↦
    (a (x 2) ^ 2) • (stress 1 (liftField L P₁_lp x) ((G_U₁ x).comp (J x))).comp (J x).adjoint
  have hWallRes :=
    wallPullback_diff_memLp hh₀ hh₀1 hh₁ hp₀ hp₁ hFinWall₀ hm₀ hMin₀ hBd2 hCw0 hδ0
      V_W ‖(actualOrthogonalAveraging hc₀).toPeriodicAveraging.velocity‖ ‖v‖
      rfl hWallPt (v₀ : periodicH1Graph hc₀) hv₀_norm
  have hB0_mem : MemLp B₀_fn 2 (periodicWallMeasure h₀) := hWallRes.1
  have hB1_mem : MemLp B₁_fn 2 (periodicWallMeasure h₀) := hWallRes.2.1
  have hWall_abs_raw := hWallRes.2.2
  have hPulledMem :=
    pulled_stress_memLp ha1 haPos hPres₀ U₁_jet P₁_lp haSq_ub (fun x hx ↦ (hJ_bd x hx).1)
  have hSt1_mem := hPulledMem.1
  have hS1_mem := hPulledMem.2
  have hDiffEq :
      ((invLoadOf (actualOrthogonalAveraging hc₀).toPeriodicAveraging U₁ P₁ -
          invLoadOf (actualOrthogonalAveraging hc₀).toPeriodicAveraging U₀ P₀ :
          invariantLoad (actualOrthogonalAveraging hc₀).toPeriodicAveraging) :
        periodicH1Graph hc₀ →L[ℝ] ℝ) v =
        (∫ p, ⟪B₁_fn p - B₀_fn p,
          (periodicWallTrace hc₀ hh₀1 hp₀).trace (v₀ : periodicH1Graph hc₀) p⟫_ℝ
          ∂periodicWallMeasure h₀) +
        ∫ x in fundamentalTube h₀,
          frobeniusPairing (stress 1 (liftField L P₁_lp x) (G_U₁ x) - S₁_tens x) (G_v₀ x) := by
    change ((invLoadOf (actualOrthogonalAveraging hc₀).toPeriodicAveraging U₁ P₁ :
          invariantLoad (actualOrthogonalAveraging hc₀).toPeriodicAveraging) :
          periodicH1Graph hc₀ →L[ℝ] ℝ) v -
        ((invLoadOf (actualOrthogonalAveraging hc₀).toPeriodicAveraging U₀ P₀ :
          invariantLoad (actualOrthogonalAveraging hc₀).toPeriodicAveraging) :
          periodicH1Graph hc₀ →L[ℝ] ℝ) v = _
    exact loadDiff_wall_bulk_split hh₀1 hp₀ hPres₀ U₁_jet (v₀ : periodicH1Graph hc₀) P₁_lp
      a J B₁_fn B₀_fn hB0_mem hB1_mem hSt1_mem hS1_mem hPulled1 _ _ (hLhs_eq U₁ P₁) hL0_eq
  rw [hDiffEq]
  have hWall_abs :
      |∫ p, ⟪B₁_fn p - B₀_fn p,
          (periodicWallTrace hc₀ hh₀1 hp₀).trace (v₀ : periodicH1Graph hc₀) p⟫_ℝ
          ∂periodicWallMeasure h₀| ≤
        (kWallOp * ‖(actualOrthogonalAveraging hc₀).toPeriodicAveraging.velocity‖ * δ) * ‖v‖ := by
    refine hWall_abs_raw.trans_eq ?_
    dsimp [kWallOp]
  have hBulk_abs :
      |∫ x in fundamentalTube h₀,
          frobeniusPairing (stress 1 (liftField L P₁_lp x) (G_U₁ x) - S₁_tens x) (G_v₀ x)| ≤
        (2 * kBulkOp * ‖(actualOrthogonalAveraging hc₀).toPeriodicAveraging.velocity‖ * δ * M₁norm) *
          ‖v‖ :=
    loadDiff_bulk_abs hPres₀ U₁_jet P₁_lp (v₀ : periodicH1Graph hc₀) hSt1_mem hS1_mem
      hδ0 hkAsq0 hkJ0 hM₁_nn hU₁_snd_le hP₁_le hv₀_norm haSq_bd hJ_bd rfl
  calc |(∫ p, ⟪B₁_fn p - B₀_fn p,
          (periodicWallTrace hc₀ hh₀1 hp₀).trace (v₀ : periodicH1Graph hc₀) p⟫_ℝ
          ∂periodicWallMeasure h₀) +
        ∫ x in fundamentalTube h₀,
          frobeniusPairing (stress 1 (liftField L P₁_lp x) (G_U₁ x) - S₁_tens x) (G_v₀ x)|
      ≤ |∫ p, ⟪B₁_fn p - B₀_fn p,
            (periodicWallTrace hc₀ hh₀1 hp₀).trace (v₀ : periodicH1Graph hc₀) p⟫_ℝ
            ∂periodicWallMeasure h₀| +
        |∫ x in fundamentalTube h₀,
          frobeniusPairing (stress 1 (liftField L P₁_lp x) (G_U₁ x) - S₁_tens x) (G_v₀ x)| :=
        abs_add_le _ _
    _ ≤ (kWallOp * ‖(actualOrthogonalAveraging hc₀).toPeriodicAveraging.velocity‖ * δ) * ‖v‖ +
          (2 * kBulkOp * ‖(actualOrthogonalAveraging hc₀).toPeriodicAveraging.velocity‖ * δ * M₁norm) *
            ‖v‖ :=
        add_le_add hWall_abs hBulk_abs
    _ = (kWallOp * ‖(actualOrthogonalAveraging hc₀).toPeriodicAveraging.velocity‖ * δ +
          2 * kBulkOp * ‖(actualOrthogonalAveraging hc₀).toPeriodicAveraging.velocity‖ * δ * M₁norm) *
          ‖v‖ := by ring

private theorem l1_le_vft_l2 {L : ℝ} [Fact (0 < L)]
    {h₀ : AddCircle L → ℝ} (hc₀ : Continuous h₀)
    (hPres₀ : MeasurePreserving (periodicProjection L)
      (volume.restrict (fundamentalTube h₀)) (volume.restrict (tube h₀)))
    (hFinFT₀ : IsFiniteMeasure (volume.restrict (fundamentalTube h₀)))
    {E : Type*} [NormedAddCommGroup E] (f : Lp E 2 (volume.restrict (tube h₀))) :
    (∫ x in fundamentalTube h₀, ‖liftField L f x‖) ≤
      (((volume.restrict (fundamentalTube h₀)).real univ) ^ (1 / 2 : ℝ)) * ‖f‖ := by
  let V_FT : ℝ := ((volume.restrict (fundamentalTube h₀)).real univ) ^ (1 / 2 : ℝ)
  have hVFT0 : 0 ≤ V_FT := Real.rpow_nonneg MeasureTheory.measureReal_nonneg _
  have hMemF : MemLp (fun x ↦ ‖liftField L f x‖) 2 (volume.restrict (fundamentalTube h₀)) :=
    ((Lp.memLp f).comp_measurePreserving hPres₀).norm
  have hMemOne : MemLp (fun _ : Cartesian ↦ (1 : ℝ)) 2 (volume.restrict (fundamentalTube h₀)) :=
    memLp_const 1
  let f_lp : Lp ℝ 2 (volume.restrict (fundamentalTube h₀)) :=
    hMemF.toLp (fun x ↦ ‖liftField L f x‖)
  let o_lp : Lp ℝ 2 (volume.restrict (fundamentalTube h₀)) :=
    hMemOne.toLp (fun _ : Cartesian ↦ (1 : ℝ))
  have hEqI : (∫ x in fundamentalTube h₀, ‖liftField L f x‖) = ⟪o_lp, f_lp⟫_ℝ := by
    rw [L2.inner_def]
    refine setIntegral_congr_ae (measurableSet_fundamentalTube hc₀) ?_
    rw [← ae_restrict_iff' (measurableSet_fundamentalTube hc₀)]
    filter_upwards [hMemOne.coeFn_toLp, hMemF.coeFn_toLp] with x h1 h2
    rw [h1, h2, Real.inner_apply, one_mul]
  have ho : ‖o_lp‖ ≤ V_FT := by
    rw [Lp.norm_toLp]
    have hLe := eLpNorm_le_of_ae_bound (p := (2 : ℝ≥0∞)) (μ := volume.restrict (fundamentalTube h₀))
      (f := fun _ : Cartesian ↦ (1 : ℝ)) (C := 1) (ae_of_all _ fun _ ↦ by simp)
    have hLe' : (eLpNorm (fun _ : Cartesian ↦ (1 : ℝ)) 2 (volume.restrict (fundamentalTube h₀))).toReal ≤
        ((volume.restrict (fundamentalTube h₀)) univ ^ (1 / (2 : ℝ≥0∞).toReal) * ENNReal.ofReal 1).toReal :=
      ENNReal.toReal_mono (ENNReal.mul_ne_top
        (ENNReal.rpow_ne_top_of_nonneg (by positivity) (measure_ne_top _ _))
        ENNReal.ofReal_ne_top) (by simpa [one_div] using hLe)
    refine hLe'.trans_eq ?_
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal zero_le_one, mul_one, ← ENNReal.toReal_rpow,
      (by norm_num : (2 : ℝ≥0∞).toReal = 2)]
    simp only [Measure.real_def, V_FT, one_div]
  have hf : ‖f_lp‖ ≤ ‖f‖ := by
    rw [Lp.norm_toLp, ← Lp.norm_compMeasurePreserving f hPres₀, Lp.norm_def]
    exact le_of_eq (congrArg ENNReal.toReal ((eLpNorm_norm (liftField L f)).trans
      (eLpNorm_congr_ae (Lp.coeFn_compMeasurePreserving f hPres₀).symm)))
  rw [hEqI]
  exact (abs_real_inner_le_norm o_lp f_lp |>.trans' (le_abs_self _)).trans
    (mul_le_mul ho hf (norm_nonneg _) hVFT0)

private theorem capillary_tension_diff_bound {L : ℝ} [Fact (0 < L)]
    {h₀ h₁ : AddCircle L → ℝ}
    (hh₀1 : ContDiff ℝ 1 (liftCircle L h₀)) (hh₁1 : ContDiff ℝ 1 (liftCircle L h₁))
    {M₀ M₁ δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hBd0 : ∀ z : ℝ, |liftCircle L h₀ z| ≤ M₀)
    (hBd1 : ∀ z : ℝ, |deriv (liftCircle L h₀) z| ≤ M₁)
    (hD0 : ∀ z, |liftCircle L h₁ z - liftCircle L h₀ z| ≤ δ)
    (hD1 : ∀ z, |deriv (liftCircle L h₁) z - deriv (liftCircle L h₀) z| ≤ δ) :
    |(∫ z in (0 : ℝ)..L, liftCircle L h₁ z / normalFactor (liftCircle L h₁) z) -
      (∫ z in (0 : ℝ)..L, liftCircle L h₀ z / normalFactor (liftCircle L h₀) z)| ≤
        L * (1 + (M₀ + 1) * (2 * M₁ + 1)) * δ := by
  have hL : (0 : ℝ) < L := Fact.out
  have hInt1 : IntervalIntegrable (fun z ↦ liftCircle L h₁ z / normalFactor (liftCircle L h₁) z)
      volume 0 L :=
    ((hh₁1.continuous.div ((continuous_const.add (hh₁1.continuous_deriv_one.pow 2)).sqrt)
      fun z ↦ (normalFactor_pos _ _).ne').intervalIntegrable 0 L)
  have hInt0 : IntervalIntegrable (fun z ↦ liftCircle L h₀ z / normalFactor (liftCircle L h₀) z)
      volume 0 L :=
    ((hh₀1.continuous.div ((continuous_const.add (hh₀1.continuous_deriv_one.pow 2)).sqrt)
      fun z ↦ (normalFactor_pos _ _).ne').intervalIntegrable 0 L)
  rw [← intervalIntegral.integral_sub hInt1 hInt0]
  refine (intervalIntegral.abs_integral_le_integral_abs hL.le).trans ?_
  have hMono := intervalIntegral.integral_mono_on hL.le (hInt1.sub hInt0).abs
    intervalIntegrable_const (fun z _ ↦ by
      let nf₀ := normalFactor (liftCircle L h₀) z
      let nf₁ := normalFactor (liftCircle L h₁) z
      have hnf₀ : 1 ≤ nf₀ := by
        rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))
      have hnf₁ : 1 ≤ nf₁ := by
        rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))
      have hd1_ub : |deriv (liftCircle L h₁) z| ≤ M₁ + 1 := by
        have := abs_sub_abs_le_abs_sub (deriv (liftCircle L h₁) z) (deriv (liftCircle L h₀) z)
        linarith [hBd1 z, hD1 z, hδ1]
      have hH1_ub : |liftCircle L h₁ z| ≤ M₀ + 1 := by
        have := abs_sub_abs_le_abs_sub (liftCircle L h₁ z) (liftCircle L h₀ z)
        linarith [hBd0 z, hD0 z, hδ1]
      have hnfDiff : |nf₁ - nf₀| ≤ (2 * M₁ + 1) * δ := by
        have hSq : nf₁ ^ 2 - nf₀ ^ 2 = (deriv (liftCircle L h₁) z - deriv (liftCircle L h₀) z) *
            (deriv (liftCircle L h₁) z + deriv (liftCircle L h₀) z) := by
          dsimp only [nf₁, nf₀, normalFactor]
          rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
          ring
        have hMul : |nf₁ - nf₀| * (nf₁ + nf₀) = |nf₁ ^ 2 - nf₀ ^ 2| := by
          rw [← abs_of_pos (by linarith : 0 < nf₁ + nf₀), ← abs_mul]
          congr 1; ring
        have hNum : |nf₁ ^ 2 - nf₀ ^ 2| ≤ (2 * M₁ + 1) * δ := by
          rw [hSq, abs_mul]
          have hSum : |deriv (liftCircle L h₁) z + deriv (liftCircle L h₀) z| ≤ 2 * M₁ + 1 :=
            (abs_add_le _ _).trans (by linarith [hBd1 z])
          exact (mul_le_mul (hD1 z) hSum (abs_nonneg _) hδ0).trans_eq (by ring)
        have hMulGe : 2 * |nf₁ - nf₀| ≤ |nf₁ - nf₀| * (nf₁ + nf₀) := by nlinarith [abs_nonneg (nf₁ - nf₀)]
        have hM1_nn : 0 ≤ M₁ := (abs_nonneg _).trans (hBd1 z)
        have hRhs_nn : 0 ≤ (2 * M₁ + 1) * δ := mul_nonneg (by linarith) hδ0
        linarith
      have hInvNF : |nf₁⁻¹ - nf₀⁻¹| ≤ (2 * M₁ + 1) * δ := by
        rw [inv_sub_inv' (by linarith : nf₁ ≠ 0) (by linarith : nf₀ ≠ 0), abs_mul, abs_mul,
          abs_inv, abs_inv, abs_of_pos (by linarith : 0 < nf₁), abs_of_pos (by linarith : 0 < nf₀),
          abs_sub_comm]
        have hInv1 : nf₁⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hnf₁
        have hInv0 : nf₀⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hnf₀
        calc nf₁⁻¹ * |nf₁ - nf₀| * nf₀⁻¹
            ≤ 1 * |nf₁ - nf₀| * 1 := by gcongr
          _ = |nf₁ - nf₀| := by ring
          _ ≤ (2 * M₁ + 1) * δ := hnfDiff
      have hSplit : liftCircle L h₁ z / nf₁ - liftCircle L h₀ z / nf₀ =
          (liftCircle L h₁ z - liftCircle L h₀ z) / nf₀ + liftCircle L h₁ z * (nf₁⁻¹ - nf₀⁻¹) := by
        field_simp [(by linarith : nf₁ ≠ 0), (by linarith : nf₀ ≠ 0)]; ring
      rw [hSplit]
      have hA : |liftCircle L h₁ z - liftCircle L h₀ z| / nf₀ ≤ 1 * δ := by
        simpa [one_mul] using (div_le_self (abs_nonneg _) hnf₀).trans (hD0 z)
      have hB : |liftCircle L h₁ z| * |nf₁⁻¹ - nf₀⁻¹| ≤ (M₀ + 1) * (2 * M₁ + 1) * δ :=
        (mul_le_mul hH1_ub hInvNF (abs_nonneg _) ((abs_nonneg _).trans hH1_ub)).trans_eq (by ring)
      calc |(liftCircle L h₁ z - liftCircle L h₀ z) / nf₀ + liftCircle L h₁ z * (nf₁⁻¹ - nf₀⁻¹)|
          ≤ |(liftCircle L h₁ z - liftCircle L h₀ z) / nf₀| + |liftCircle L h₁ z * (nf₁⁻¹ - nf₀⁻¹)| :=
            abs_add_le _ _
        _ = |liftCircle L h₁ z - liftCircle L h₀ z| / nf₀ + |liftCircle L h₁ z| * |nf₁⁻¹ - nf₀⁻¹| := by
            rw [abs_div, abs_of_pos (by linarith : 0 < nf₀), abs_mul]
        _ ≤ 1 * δ + (M₀ + 1) * (2 * M₁ + 1) * δ := add_le_add hA hB
        _ = (1 + (M₀ + 1) * (2 * M₁ + 1)) * δ := by ring)
  refine hMono.trans_eq ?_
  rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero]
  ring

private theorem bulk_tension_diff_bound {L : ℝ} [Fact (0 < L)]
    {h₀ h₁ : AddCircle L → ℝ} {hc₀ : Continuous h₀}
    (hh₀1 : ContDiff ℝ 1 (liftCircle L h₀)) (hh₁1 : ContDiff ℝ 1 (liftCircle L h₁))
    (hp₀ : ∀ z, 0 < h₀ z) (hp₁ : ∀ z, 0 < h₁ z)
    {u₀ : Velocity L} {p₀ : Pressure L}
    {u₁ : Velocity L} {p₁ : Pressure L} (hs₁ : ClassicalStokes 1 1 h₁ u₁ p₁)
    (hPres₀ : MeasurePreserving (periodicProjection L)
      (volume.restrict (fundamentalTube h₀)) (volume.restrict (tube h₀)))
    (hFinFT₀ : IsFiniteMeasure (volume.restrict (fundamentalTube h₀)))
    (U₀_jet U₁_jet : periodicH1Graph hc₀) (P₀_lp P₁_lp : PeriodicSourceLp h₀)
    (hU₀_snd : ∀ᵐ x ∂volume.restrict (fundamentalTube h₀),
      gradientOperator (liftField L (U₀_jet : PeriodicSobolevJet h₀).snd x) =
        fderivWithin ℝ (liftField L u₀) (liftedClosedTube h₀) x)
    (hP₀_ae : ⇑P₀_lp =ᵐ[volume.restrict (tube h₀)] p₀)
    (hU₁_snd : ∀ᵐ x ∂volume.restrict (fundamentalTube h₀),
      gradientOperator (liftField L (U₁_jet : PeriodicSobolevJet h₀).snd x) =
        fderivWithin ℝ (liftField L (u₁ ∘ relPeriodic h₁ h₀)) (liftedClosedTube h₀) x)
    (hP₁_ae : ⇑P₁_lp =ᵐ[volume.restrict (tube h₀)] (p₁ ∘ relPeriodic h₁ h₀))
    (ha2 : ContDiff ℝ 2 (radialRatio h₁ h₀)) (haPos : ∀ z, 0 < radialRatio h₁ h₀ z)
    {δ kAsq kJ M₁ub Mdiff : ℝ} (hδ0 : 0 ≤ δ) (hkAsq0 : 0 ≤ kAsq) (hkJ0 : 0 ≤ kJ)
    (haSq_bd : ∀ z, |radialRatio h₁ h₀ z ^ 2 - 1| ≤ kAsq * δ)
    (haSq_ub : ∀ z, radialRatio h₁ h₀ z ^ 2 ≤ 4)
    (hJ_bd : ∀ x ∈ fundamentalTube h₀,
      ‖inverseDifferential 1 (radialRatio h₁ h₀) x‖ ≤ 2 ∧
        ‖inverseDifferential 1 (radialRatio h₁ h₀) x - ContinuousLinearMap.id ℝ Cartesian‖ ≤ kJ * δ)
    (hU₁_le : ‖(U₁_jet : PeriodicSobolevJet h₀).snd‖ ≤ M₁ub) (hP₁_le : ‖P₁_lp‖ ≤ M₁ub)
    (hdU_le : ‖(U₁_jet : PeriodicSobolevJet h₀).snd - (U₀_jet : PeriodicSobolevJet h₀).snd‖ ≤ Mdiff)
    (hdP_le : ‖P₁_lp - P₀_lp‖ ≤ Mdiff) :
    |(∫ y in fundamentalTube h₁, (axialStressColumn 1 h₁ u₁ p₁ y).ofLp 2) -
      (∫ x in fundamentalTube h₀, (axialStressColumn 1 h₀ u₀ p₀ x).ofLp 2)| ≤
        ((5 * kAsq + 2 * kJ) * (((volume.restrict (fundamentalTube h₀)).real univ) ^ (1 / 2 : ℝ)) * δ) * M₁ub +
          3 * (((volume.restrict (fundamentalTube h₀)).real univ) ^ (1 / 2 : ℝ)) * Mdiff := by
  let V_FT : ℝ := ((volume.restrict (fundamentalTube h₀)).real univ) ^ (1 / 2 : ℝ)
  have hVFT0 : 0 ≤ V_FT := Real.rpow_nonneg MeasureTheory.measureReal_nonneg _
  have hc₁ : Continuous h₁ := continuous_coinduced_dom.mpr hh₁1.continuous
  let a := radialRatio h₁ h₀
  have ha1 : ContDiff ℝ 1 a := ha2.of_le (by norm_num)
  let Θ := graphChart one_pos ha1.continuous haPos
  let J := inverseDifferential 1 a
  let uTil : Velocity L := u₁ ∘ relPeriodic h₁ h₀
  let pTil : Pressure L := p₁ ∘ relPeriodic h₁ h₀
  have hLiftU : liftField L uTil = liftField L u₁ ∘ Θ := by
    funext x
    change u₁ (relPeriodic h₁ h₀ (periodicProjection L x)) = u₁ (periodicProjection L (Θ x))
    rw [relPeriodic_projection ha1.continuous haPos x]
  have hLiftP : liftField L pTil = liftField L p₁ ∘ Θ := by
    funext x
    change p₁ (relPeriodic h₁ h₀ (periodicProjection L x)) = p₁ (periodicProjection L (Θ x))
    rw [relPeriodic_projection ha1.continuous haPos x]
  let G_U₁ : Cartesian → Tensor := fun x ↦
    gradientOperator (liftField L (U₁_jet : PeriodicSobolevJet h₀).snd x)
  let G_U₀ : Cartesian → Tensor := fun x ↦
    gradientOperator (liftField L (U₀_jet : PeriodicSobolevJet h₀).snd x)
  let fB₁ : Cartesian → ℝ := fun x ↦
    a (x 2) ^ 2 * ((stress 1 (liftField L P₁_lp x) ((G_U₁ x).comp (J x))) (EuclideanSpace.single 2 1)).ofLp 2
  let fB₀ : Cartesian → ℝ := fun x ↦
    ((stress 1 (liftField L P₀_lp x) (G_U₀ x)) (EuclideanSpace.single 2 1)).ofLp 2
  have hOpen₀ := isOpen_liftedTube hc₀
  have hOpen₁ := isOpen_liftedTube hc₁
  have hUnique₀ := uniqueDiffOn_liftedClosedTube hc₀ hp₀ (hh₀1.differentiable one_ne_zero)
  have hUnique₁ := uniqueDiffOn_liftedClosedTube hc₁ hp₁ (hh₁1.differentiable one_ne_zero)
  have hΘInv1 : ContDiff ℝ 1 Θ.symm := graphChart_symm_contDiff one_pos ha1 haPos
  have hJCont : Continuous J := by
    have hJEq : (fun x ↦ J x) = fun x ↦ fderiv ℝ Θ.symm (Θ x) := funext fun x ↦
      (fderiv_graphChart_symm_image one_pos ha1 haPos x).symm
    change Continuous (fun x ↦ J x)
    rw [hJEq]
    exact (hΘInv1.continuous_fderiv one_ne_zero).comp Θ.continuous
  have hMemP1 : MemLp (liftField L P₁_lp) 2 (volume.restrict (fundamentalTube h₀)) :=
    (Lp.memLp P₁_lp).comp_measurePreserving hPres₀
  have hMemU1snd : MemLp (liftField L (U₁_jet : PeriodicSobolevJet h₀).snd) 2
      (volume.restrict (fundamentalTube h₀)) :=
    (Lp.memLp (U₁_jet : PeriodicSobolevJet h₀).snd).comp_measurePreserving hPres₀
  have hMemP0 : MemLp (liftField L P₀_lp) 2 (volume.restrict (fundamentalTube h₀)) :=
    (Lp.memLp P₀_lp).comp_measurePreserving hPres₀
  have hMemU0snd : MemLp (liftField L (U₀_jet : PeriodicSobolevJet h₀).snd) 2
      (volume.restrict (fundamentalTube h₀)) :=
    (Lp.memLp (U₀_jet : PeriodicSobolevJet h₀).snd).comp_measurePreserving hPres₀
  have hB₁_eq : (∫ y in fundamentalTube h₁, (axialStressColumn 1 h₁ u₁ p₁ y).ofLp 2) =
      ∫ x in fundamentalTube h₀, fB₁ x := by
    rw [← graphChart_image_fundamentalTube ha1.continuous hp₁ hp₀,
      integral_graphChart one_pos ha1 haPos (measurableSet_fundamentalTube hc₀)]
    refine setIntegral_congr_ae (measurableSet_fundamentalTube hc₀) ?_
    rw [← ae_restrict_iff' (measurableSet_fundamentalTube hc₀)]
    have hP_fund := hPres₀.quasiMeasurePreserving.tendsto_ae.eventually hP₁_ae
    filter_upwards [hP_fund, hU₁_snd, ae_restrict_mem (measurableSet_fundamentalTube hc₀)]
      with x hxP hxU hxFT
    have hΘx : Θ x ∈ liftedTube h₁ :=
      (graphChart_mem_liftedTube_iff ha1.continuous hp₁ hp₀ x).2 hxFT.1
    have hDiffU₁ : DifferentiableAt ℝ (liftField L u₁) (Θ x) :=
      (hs₁.velocityInterior.contDiffAt (hOpen₁.mem_nhds hΘx)).differentiableAt (by simp)
    have hDiffUTil : DifferentiableAt ℝ (liftField L uTil) x :=
      (hs₁.velocityInterior.comp (contDiff_radialMap (ha2.div_const 1)).contDiffOn
        (fun y hy ↦ (graphChart_mem_liftedTube_iff ha1.continuous hp₁ hp₀ y).2 hy)
        |>.congr (fun y _ ↦ hLiftU ▸ rfl)).contDiffAt (hOpen₀.mem_nhds hxFT.1) |>.differentiableAt (by simp)
    have hDu₁ : fderivWithin ℝ (liftField L u₁) (liftedClosedTube h₁) (Θ x) = (G_U₁ x).comp (J x) := by
      rw [hDiffU₁.hasFDerivAt.hasFDerivWithinAt.fderivWithin (hUnique₁ (Θ x) (subset_closure hΘx)),
        ← fderiv_pullback_comp_inverse one_pos ha1 haPos hDiffU₁,
        show liftField L u₁ ∘ Θ = liftField L uTil from hLiftU.symm,
        ← hDiffUTil.hasFDerivAt.hasFDerivWithinAt.fderivWithin (hUnique₀ x (subset_closure hxFT.1)),
        ← hxU]
    have hpEq : liftField L p₁ (Θ x) = liftField L P₁_lp x :=
      (congrArg (fun f : Cartesian → ℝ ↦ f x) hLiftP.symm).trans hxP.symm
    simp only [fB₁, axialStressColumn, div_one]
    rw [hpEq, hDu₁]
  have hB₀_eq : (∫ x in fundamentalTube h₀, (axialStressColumn 1 h₀ u₀ p₀ x).ofLp 2) =
      ∫ x in fundamentalTube h₀, fB₀ x := by
    refine setIntegral_congr_ae (measurableSet_fundamentalTube hc₀) ?_
    rw [← ae_restrict_iff' (measurableSet_fundamentalTube hc₀)]
    have hP0_fund := hPres₀.quasiMeasurePreserving.tendsto_ae.eventually hP₀_ae
    filter_upwards [hP0_fund, hU₀_snd] with x hxP hxU
    have hDu₀ : fderivWithin ℝ (liftField L u₀) (liftedClosedTube h₀) x = G_U₀ x := hxU.symm
    have hp0Eq : liftField L p₀ x = liftField L P₀_lp x := hxP.symm
    simp only [fB₀, axialStressColumn]
    rw [hp0Eq, hDu₀]
  have hColOp (M : Tensor) : |((M (EuclideanSpace.single 2 1)).ofLp 2)| ≤ ‖M‖ := by
    have h1 : |((M (EuclideanSpace.single 2 1)).ofLp 2)| ≤ ‖M (EuclideanSpace.single 2 1)‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (M (EuclideanSpace.single 2 1)) 2
    have h2 := M.le_opNorm (EuclideanSpace.single 2 (1 : ℝ))
    have hN : ‖(EuclideanSpace.single 2 (1 : ℝ) : Cartesian)‖ = 1 := by simp [PiLp.norm_single]
    rw [hN, mul_one] at h2
    exact h1.trans h2
  let col22CLM : Tensor →L[ℝ] ℝ :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 2).comp
      (ContinuousLinearMap.apply ℝ Cartesian (EuclideanSpace.single 2 1))
  have hIntB1 : IntegrableOn fB₁ (fundamentalTube h₀) volume := by
    have hA_m : Measurable (fun x : Cartesian ↦ a (x 2) ^ 2) :=
      ((ha1.continuous.comp (EuclideanSpace.proj (2 : Fin 3)).continuous).pow 2).measurable
    have hGU_m : AEStronglyMeasurable G_U₁ (volume.restrict (fundamentalTube h₀)) :=
      gradientOperator.continuous.comp_aestronglyMeasurable hMemU1snd.aestronglyMeasurable
    have hGcomp : AEStronglyMeasurable (fun x ↦ (G_U₁ x).comp (J x))
        (volume.restrict (fundamentalTube h₀)) :=
      (ContinuousLinearMap.compL ℝ Cartesian Cartesian Cartesian).continuous₂.comp_aestronglyMeasurable₂
        hGU_m hJCont.measurable.aestronglyMeasurable
    have hStrTot := aestronglyMeasurable_stress hMemP1.aestronglyMeasurable hGcomp
    have hAESM : AEStronglyMeasurable fB₁ (volume.restrict (fundamentalTube h₀)) :=
      hA_m.aestronglyMeasurable.mul (col22CLM.continuous.comp_aestronglyMeasurable hStrTot)
    have hBnd : MemLp (fun x ↦ 4 * (4 * ‖liftField L (U₁_jet : PeriodicSobolevJet h₀).snd x‖ + |liftField L P₁_lp x|))
        2 (volume.restrict (fundamentalTube h₀)) :=
      ((hMemU1snd.norm.const_mul 4).add hMemP1.norm).const_mul 4
    refine (hBnd.mono' hAESM ?_).integrable one_le_two
    filter_upwards [ae_restrict_mem (measurableSet_fundamentalTube hc₀)] with x hxFT
    have hJx : ‖J x‖ ≤ 2 := (hJ_bd x hxFT).1
    have hGU : ‖G_U₁ x‖ ≤ ‖liftField L (U₁_jet : PeriodicSobolevJet h₀).snd x‖ := by
      have hB := opNorm_le_norm_cartesianFrobenius (G_U₁ x)
      dsimp only [G_U₁] at hB
      rwa [cartesianFrobenius_gradientOperator] at hB
    have hSt : ‖stress 1 (liftField L P₁_lp x) ((G_U₁ x).comp (J x))‖ ≤
        4 * ‖liftField L (U₁_jet : PeriodicSobolevJet h₀).snd x‖ + |liftField L P₁_lp x| := by
      rw [stress]
      refine (norm_add_le _ _).trans ?_
      have hP : ‖(-liftField L P₁_lp x) • ContinuousLinearMap.id ℝ Cartesian‖ ≤ |liftField L P₁_lp x| := by
        rw [norm_smul, Real.norm_eq_abs, abs_neg]
        exact mul_le_of_le_one_right (abs_nonneg _) ContinuousLinearMap.norm_id_le
      have hS : ‖(2 * (1 : ℝ)) • strain ((G_U₁ x).comp (J x))‖ ≤
          4 * ‖liftField L (U₁_jet : PeriodicSobolevJet h₀).snd x‖ := by
        rw [mul_one, norm_smul, Real.norm_eq_abs, abs_of_pos two_pos]
        calc 2 * ‖strain ((G_U₁ x).comp (J x))‖
            ≤ 2 * ‖(G_U₁ x).comp (J x)‖ := mul_le_mul_of_nonneg_left (norm_strain_op_le _) two_pos.le
          _ ≤ 2 * (‖G_U₁ x‖ * ‖J x‖) :=
              mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) two_pos.le
          _ ≤ 2 * (‖liftField L (U₁_jet : PeriodicSobolevJet h₀).snd x‖ * 2) :=
              mul_le_mul_of_nonneg_left (mul_le_mul hGU hJx (norm_nonneg _) (norm_nonneg _)) two_pos.le
          _ = 4 * ‖liftField L (U₁_jet : PeriodicSobolevJet h₀).snd x‖ := by ring
      linarith
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg (a (x 2)))]
    exact mul_le_mul (haSq_ub (x 2)) ((hColOp _).trans hSt) (abs_nonneg _) (by positivity)
  have hIntB0 : IntegrableOn fB₀ (fundamentalTube h₀) volume := by
    have hGU_m : AEStronglyMeasurable G_U₀ (volume.restrict (fundamentalTube h₀)) :=
      gradientOperator.continuous.comp_aestronglyMeasurable hMemU0snd.aestronglyMeasurable
    have hStrTot := aestronglyMeasurable_stress hMemP0.aestronglyMeasurable hGU_m
    have hAESM : AEStronglyMeasurable fB₀ (volume.restrict (fundamentalTube h₀)) :=
      col22CLM.continuous.comp_aestronglyMeasurable hStrTot
    have hBnd : MemLp (fun x ↦ 2 * ‖liftField L (U₀_jet : PeriodicSobolevJet h₀).snd x‖ + |liftField L P₀_lp x|)
        2 (volume.restrict (fundamentalTube h₀)) :=
      (hMemU0snd.norm.const_mul 2).add hMemP0.norm
    refine (hBnd.mono' hAESM (ae_of_all _ fun x ↦ ?_)).integrable one_le_two
    have hGU0 : ‖G_U₀ x‖ ≤ ‖liftField L (U₀_jet : PeriodicSobolevJet h₀).snd x‖ := by
      have hB := opNorm_le_norm_cartesianFrobenius (G_U₀ x)
      dsimp only [G_U₀] at hB
      rwa [cartesianFrobenius_gradientOperator] at hB
    have hSt : ‖stress 1 (liftField L P₀_lp x) (G_U₀ x)‖ ≤
        2 * ‖liftField L (U₀_jet : PeriodicSobolevJet h₀).snd x‖ + |liftField L P₀_lp x| := by
      rw [stress]
      refine (norm_add_le _ _).trans ?_
      have hP : ‖(-liftField L P₀_lp x) • ContinuousLinearMap.id ℝ Cartesian‖ ≤ |liftField L P₀_lp x| := by
        rw [norm_smul, Real.norm_eq_abs, abs_neg]
        exact mul_le_of_le_one_right (abs_nonneg _) ContinuousLinearMap.norm_id_le
      have hS : ‖(2 * (1 : ℝ)) • strain (G_U₀ x)‖ ≤
          2 * ‖liftField L (U₀_jet : PeriodicSobolevJet h₀).snd x‖ := by
        rw [mul_one, norm_smul, Real.norm_eq_abs, abs_of_pos two_pos]
        exact mul_le_mul_of_nonneg_left ((norm_strain_op_le _).trans hGU0) two_pos.le
      linarith
    rw [Real.norm_eq_abs]
    exact (hColOp _).trans hSt
  rw [hB₁_eq, hB₀_eq, ← integral_sub hIntB1 hIntB0]
  have hDiffInt : Integrable (fun x ↦ fB₁ x - fB₀ x) (volume.restrict (fundamentalTube h₀)) :=
    hIntB1.sub hIntB0
  let dU : Lp FrobeniusGradient 2 (volume.restrict (tube h₀)) :=
    (U₁_jet : PeriodicSobolevJet h₀).snd - (U₀_jet : PeriodicSobolevJet h₀).snd
  let dP : PeriodicSourceLp h₀ := P₁_lp - P₀_lp
  have hI1 : Integrable (fun x ↦ ‖liftField L (U₁_jet : PeriodicSobolevJet h₀).snd x‖)
      (volume.restrict (fundamentalTube h₀)) :=
    (hMemU1snd.integrable one_le_two).norm
  have hI2 : Integrable (fun x ↦ |liftField L P₁_lp x|)
      (volume.restrict (fundamentalTube h₀)) :=
    (hMemP1.integrable one_le_two).norm
  have hI3 : Integrable (fun x ↦ ‖liftField L dU x‖) (volume.restrict (fundamentalTube h₀)) :=
    (((Lp.memLp dU).comp_measurePreserving hPres₀).integrable one_le_two).norm
  have hI4 : Integrable (fun x ↦ |liftField L dP x|) (volume.restrict (fundamentalTube h₀)) :=
    (((Lp.memLp dP).comp_measurePreserving hPres₀).integrable one_le_two).norm
  let rhs : Cartesian → ℝ := fun x ↦
    ((4 * kAsq + 2 * kJ) * δ) * ‖liftField L (U₁_jet : PeriodicSobolevJet h₀).snd x‖ +
      (kAsq * δ) * |liftField L P₁_lp x| +
      2 * ‖liftField L dU x‖ +
      |liftField L dP x|
  have hIRhs : Integrable rhs (volume.restrict (fundamentalTube h₀)) :=
    (((hI1.const_mul _).add (hI2.const_mul _)).add (hI3.const_mul 2)).add hI4
  have hPt : ∀ᵐ x ∂volume.restrict (fundamentalTube h₀), |fB₁ x - fB₀ x| ≤ rhs x := by
    have hSubU := hPres₀.quasiMeasurePreserving.tendsto_ae.eventually
      (Lp.coeFn_sub (U₁_jet : PeriodicSobolevJet h₀).snd (U₀_jet : PeriodicSobolevJet h₀).snd)
    have hSubP := hPres₀.quasiMeasurePreserving.tendsto_ae.eventually (Lp.coeFn_sub P₁_lp P₀_lp)
    filter_upwards [ae_restrict_mem (measurableSet_fundamentalTube hc₀), hSubU, hSubP]
      with x hxFT hxSU hxSP
    have hJx : ‖J x‖ ≤ 2 := (hJ_bd x hxFT).1
    have hJdiff : ‖J x - ContinuousLinearMap.id ℝ Cartesian‖ ≤ kJ * δ := (hJ_bd x hxFT).2
    have hGU : ‖G_U₁ x‖ ≤ ‖liftField L (U₁_jet : PeriodicSobolevJet h₀).snd x‖ := by
      have hB := opNorm_le_norm_cartesianFrobenius (G_U₁ x)
      dsimp only [G_U₁] at hB
      rwa [cartesianFrobenius_gradientOperator] at hB
    let St₁ := stress 1 (liftField L P₁_lp x) ((G_U₁ x).comp (J x))
    let St₀ := stress 1 (liftField L P₀_lp x) (G_U₀ x)
    have hSt₁ : ‖St₁‖ ≤ 4 * ‖liftField L (U₁_jet : PeriodicSobolevJet h₀).snd x‖ + |liftField L P₁_lp x| := by
      dsimp only [St₁]; rw [stress]
      refine (norm_add_le _ _).trans ?_
      have hP : ‖(-liftField L P₁_lp x) • ContinuousLinearMap.id ℝ Cartesian‖ ≤ |liftField L P₁_lp x| := by
        rw [norm_smul, Real.norm_eq_abs, abs_neg]
        exact mul_le_of_le_one_right (abs_nonneg _) ContinuousLinearMap.norm_id_le
      have hS : ‖(2 * (1 : ℝ)) • strain ((G_U₁ x).comp (J x))‖ ≤
          4 * ‖liftField L (U₁_jet : PeriodicSobolevJet h₀).snd x‖ := by
        rw [mul_one, norm_smul, Real.norm_eq_abs, abs_of_pos two_pos]
        calc 2 * ‖strain ((G_U₁ x).comp (J x))‖
            ≤ 2 * ‖(G_U₁ x).comp (J x)‖ := mul_le_mul_of_nonneg_left (norm_strain_op_le _) two_pos.le
          _ ≤ 2 * (‖G_U₁ x‖ * ‖J x‖) :=
              mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) two_pos.le
          _ ≤ 2 * (‖liftField L (U₁_jet : PeriodicSobolevJet h₀).snd x‖ * 2) :=
              mul_le_mul_of_nonneg_left (mul_le_mul hGU hJx (norm_nonneg _) (norm_nonneg _)) two_pos.le
          _ = 4 * ‖liftField L (U₁_jet : PeriodicSobolevJet h₀).snd x‖ := by ring
      linarith
    have hStDiff : ‖St₁ - St₀‖ ≤ 2 * kJ * δ * ‖liftField L (U₁_jet : PeriodicSobolevJet h₀).snd x‖ +
        2 * ‖liftField L dU x‖ + |liftField L dP x| := by
      have hEqS : St₁ - St₀ = (2 : ℝ) • strain ((G_U₁ x).comp (J x - ContinuousLinearMap.id ℝ Cartesian)) +
          (2 : ℝ) • strain (G_U₁ x - G_U₀ x) +
          (-(liftField L P₁_lp x - liftField L P₀_lp x)) • ContinuousLinearMap.id ℝ Cartesian := by
        have hGradSplit : (G_U₁ x).comp (J x) - G_U₀ x =
            (G_U₁ x).comp (J x - ContinuousLinearMap.id ℝ Cartesian) + (G_U₁ x - G_U₀ x) := by
          rw [ContinuousLinearMap.comp_sub, ContinuousLinearMap.comp_id]
          abel
        have hStrainAdd (A B : Tensor) : strain (A + B) = strain A + strain B := by
          simp only [strain, map_add, smul_add]
          abel
        have hStrainSub (A B : Tensor) : strain (A - B) = strain A - strain B := by
          simp only [strain, map_sub, smul_add, smul_sub]
          abel
        have hStrainDiff : strain ((G_U₁ x).comp (J x)) - strain (G_U₀ x) =
            strain ((G_U₁ x).comp (J x - ContinuousLinearMap.id ℝ Cartesian)) + strain (G_U₁ x - G_U₀ x) := by
          rw [← hStrainSub, hGradSplit, hStrainAdd]
        have hStEq : strain ((G_U₁ x).comp (J x)) =
            strain ((G_U₁ x).comp (J x - ContinuousLinearMap.id ℝ Cartesian)) +
              strain (G_U₁ x - G_U₀ x) + strain (G_U₀ x) :=
          eq_add_of_sub_eq hStrainDiff
        have hSmulId (r s : ℝ) (T : Tensor) : r • T - s • T = (r - s) • T := (sub_smul r s T).symm
        dsimp only [St₁, St₀]
        simp only [stress, mul_one]
        rw [hStEq, smul_add, smul_add]
        calc ((-liftField L P₁_lp x) • ContinuousLinearMap.id ℝ Cartesian +
              ((2 : ℝ) • strain ((G_U₁ x).comp (J x - ContinuousLinearMap.id ℝ Cartesian)) +
                (2 : ℝ) • strain (G_U₁ x - G_U₀ x) + (2 : ℝ) • strain (G_U₀ x))) -
              ((-liftField L P₀_lp x) • ContinuousLinearMap.id ℝ Cartesian + (2 : ℝ) • strain (G_U₀ x))
            = (2 : ℝ) • strain ((G_U₁ x).comp (J x - ContinuousLinearMap.id ℝ Cartesian)) +
                (2 : ℝ) • strain (G_U₁ x - G_U₀ x) +
                ((-liftField L P₁_lp x) • ContinuousLinearMap.id ℝ Cartesian -
                  (-liftField L P₀_lp x) • ContinuousLinearMap.id ℝ Cartesian) := by abel
          _ = _ := by
                rw [hSmulId (-liftField L P₁_lp x) (-liftField L P₀_lp x)
                  (ContinuousLinearMap.id ℝ Cartesian)]
                congr 2
                ring
      rw [hEqS]
      refine (norm_add_le _ _).trans ?_
      have h12 := norm_add_le
        ((2 : ℝ) • strain ((G_U₁ x).comp (J x - ContinuousLinearMap.id ℝ Cartesian)))
        ((2 : ℝ) • strain (G_U₁ x - G_U₀ x))
      have hT1 : ‖(2 : ℝ) • strain ((G_U₁ x).comp (J x - ContinuousLinearMap.id ℝ Cartesian))‖ ≤
          2 * kJ * δ * ‖liftField L (U₁_jet : PeriodicSobolevJet h₀).snd x‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos two_pos]
        calc 2 * ‖strain ((G_U₁ x).comp (J x - ContinuousLinearMap.id ℝ Cartesian))‖
            ≤ 2 * ‖(G_U₁ x).comp (J x - ContinuousLinearMap.id ℝ Cartesian)‖ :=
                mul_le_mul_of_nonneg_left (norm_strain_op_le _) two_pos.le
          _ ≤ 2 * (‖G_U₁ x‖ * ‖J x - ContinuousLinearMap.id ℝ Cartesian‖) :=
                mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) two_pos.le
          _ ≤ 2 * (‖liftField L (U₁_jet : PeriodicSobolevJet h₀).snd x‖ * (kJ * δ)) :=
                mul_le_mul_of_nonneg_left (mul_le_mul hGU hJdiff (norm_nonneg _) (norm_nonneg _)) two_pos.le
          _ = 2 * kJ * δ * ‖liftField L (U₁_jet : PeriodicSobolevJet h₀).snd x‖ := by ring
      have hT2 : ‖(2 : ℝ) • strain (G_U₁ x - G_U₀ x)‖ ≤ 2 * ‖liftField L dU x‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos two_pos]
        have hSubG : G_U₁ x - G_U₀ x = gradientOperator (liftField L dU x) := by
          have hxU : liftField L (U₁_jet : PeriodicSobolevJet h₀).snd x -
              liftField L (U₀_jet : PeriodicSobolevJet h₀).snd x = liftField L dU x :=
            hxSU.symm
          dsimp only [G_U₁, G_U₀]
          rw [← map_sub, hxU]
        have hG : ‖G_U₁ x - G_U₀ x‖ ≤ ‖liftField L dU x‖ := by
          rw [hSubG]
          exact (opNorm_le_norm_cartesianFrobenius _).trans_eq
            (by rw [cartesianFrobenius_gradientOperator])
        exact mul_le_mul_of_nonneg_left ((norm_strain_op_le _).trans hG) two_pos.le
      have hT3 : ‖(-(liftField L P₁_lp x - liftField L P₀_lp x)) • ContinuousLinearMap.id ℝ Cartesian‖ ≤
          |liftField L dP x| := by
        rw [norm_smul, Real.norm_eq_abs, abs_neg]
        have hxP : liftField L P₁_lp x - liftField L P₀_lp x = liftField L dP x := hxSP.symm
        rw [hxP]
        exact mul_le_of_le_one_right (abs_nonneg _) ContinuousLinearMap.norm_id_le
      linarith
    have hSplitF : fB₁ x - fB₀ x =
        (a (x 2) ^ 2 - 1) * (St₁ (EuclideanSpace.single 2 1)).ofLp 2 +
        ((St₁ - St₀) (EuclideanSpace.single 2 1)).ofLp 2 := by
      dsimp only [fB₁, fB₀, St₁, St₀]
      simp only [sub_apply, PiLp.sub_apply]
      ring
    rw [hSplitF]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul]
    have hPart1 : |a (x 2) ^ 2 - 1| * |(St₁ (EuclideanSpace.single 2 1)).ofLp 2| ≤
        (kAsq * δ) * (4 * ‖liftField L (U₁_jet : PeriodicSobolevJet h₀).snd x‖ + |liftField L P₁_lp x|) :=
      mul_le_mul (haSq_bd (x 2)) ((hColOp St₁).trans hSt₁) (abs_nonneg _) (by positivity)
    have hPart2 : |((St₁ - St₀) (EuclideanSpace.single 2 1)).ofLp 2| ≤
        2 * kJ * δ * ‖liftField L (U₁_jet : PeriodicSobolevJet h₀).snd x‖ +
        2 * ‖liftField L dU x‖ + |liftField L dP x| :=
      (hColOp (St₁ - St₀)).trans hStDiff
    dsimp only [rhs]
    linarith
  have hL1_le_L2 {E : Type} [NormedAddCommGroup E] (f : Lp E 2 (volume.restrict (tube h₀))) :
      (∫ x in fundamentalTube h₀, ‖liftField L f x‖) ≤ V_FT * ‖f‖ :=
    l1_le_vft_l2 hc₀ hPres₀ hFinFT₀ f
  have hNonnegCoeff : 0 ≤ (4 * kAsq + 2 * kJ) * δ :=
    mul_nonneg (add_nonneg (mul_nonneg (by norm_num) hkAsq0) (mul_nonneg zero_le_two hkJ0)) hδ0
  have hNonnegP : 0 ≤ kAsq * δ := mul_nonneg hkAsq0 hδ0
  have hAdd12 : Integrable (fun x ↦ ((4 * kAsq + 2 * kJ) * δ) *
      ‖liftField L (U₁_jet : PeriodicSobolevJet h₀).snd x‖ +
      (kAsq * δ) * |liftField L P₁_lp x|) (volume.restrict (fundamentalTube h₀)) :=
    (hI1.const_mul _).add (hI2.const_mul _)
  have hAdd123 : Integrable (fun x ↦ ((4 * kAsq + 2 * kJ) * δ) *
      ‖liftField L (U₁_jet : PeriodicSobolevJet h₀).snd x‖ +
      (kAsq * δ) * |liftField L P₁_lp x| + 2 * ‖liftField L dU x‖)
      (volume.restrict (fundamentalTube h₀)) :=
    hAdd12.add (hI3.const_mul 2)
  calc |∫ x in fundamentalTube h₀, fB₁ x - fB₀ x|
      ≤ ∫ x in fundamentalTube h₀, |fB₁ x - fB₀ x| := abs_integral_le_integral_abs
    _ ≤ ∫ x in fundamentalTube h₀, rhs x := integral_mono_ae hDiffInt.abs hIRhs hPt
    _ = ((4 * kAsq + 2 * kJ) * δ) * (∫ x in fundamentalTube h₀,
            ‖liftField L (U₁_jet : PeriodicSobolevJet h₀).snd x‖) +
          (kAsq * δ) * (∫ x in fundamentalTube h₀, |liftField L P₁_lp x|) +
          2 * (∫ x in fundamentalTube h₀, ‖liftField L dU x‖) +
          (∫ x in fundamentalTube h₀, |liftField L dP x|) := by
        dsimp only [rhs]
        rw [integral_add hAdd123 hI4, integral_add hAdd12 (hI3.const_mul 2),
          integral_add (hI1.const_mul _) (hI2.const_mul _),
          integral_const_mul, integral_const_mul, integral_const_mul]
    _ ≤ ((4 * kAsq + 2 * kJ) * δ) * (V_FT * ‖(U₁_jet : PeriodicSobolevJet h₀).snd‖) +
          (kAsq * δ) * (V_FT * ‖P₁_lp‖) +
          2 * (V_FT * ‖dU‖) +
          (V_FT * ‖dP‖) := by
        have hL1 := hL1_le_L2 (U₁_jet : PeriodicSobolevJet h₀).snd
        have hL2 := hL1_le_L2 P₁_lp
        have hL3 := hL1_le_L2 dU
        have hL4 := hL1_le_L2 dP
        simp only [Real.norm_eq_abs] at hL2 hL4
        gcongr
    _ ≤ ((4 * kAsq + 2 * kJ) * δ) * (V_FT * M₁ub) + (kAsq * δ) * (V_FT * M₁ub) +
          2 * (V_FT * Mdiff) + (V_FT * Mdiff) := by
        have hdU' : ‖dU‖ ≤ Mdiff := hdU_le
        have hdP' : ‖dP‖ ≤ Mdiff := hdP_le
        gcongr
    _ = ((5 * kAsq + 2 * kJ) * V_FT * δ) * M₁ub + 3 * V_FT * Mdiff := by ring

private theorem pullback_stokes_equivariant {L : ℝ} [Fact (0 < L)]
    {h₀ h₁ : AddCircle L → ℝ} {hc₀ : Continuous h₀}
    (hh₀ : ContDiff ℝ 2 (liftCircle L h₀)) (hh₁ : ContDiff ℝ 2 (liftCircle L h₁))
    (hp₀ : ∀ z, 0 < h₀ z) (hp₁ : ∀ z, 0 < h₁ z)
    {u₁ : Velocity L} {p₁ : Pressure L} (hs₁ : ClassicalStokes 1 1 h₁ u₁ p₁) :
    ∃ (U₁ : fixedVelocity (actualOrthogonalAveraging hc₀).toPeriodicAveraging)
      (P₁ : fixedPressure (actualOrthogonalAveraging hc₀).toPeriodicAveraging),
      (⇑((U₁ : periodicH1Graph hc₀) : PeriodicSobolevJet h₀).fst =ᵐ[volume.restrict (tube h₀)]
        (u₁ ∘ relPeriodic h₁ h₀)) ∧
      (∀ᵐ x ∂volume.restrict (fundamentalTube h₀),
        gradientOperator (liftField L ((U₁ : periodicH1Graph hc₀) : PeriodicSobolevJet h₀).snd x) =
          fderivWithin ℝ (liftField L (u₁ ∘ relPeriodic h₁ h₀)) (liftedClosedTube h₀) x) ∧
      (⇑(P₁ : PeriodicSourceLp h₀) =ᵐ[volume.restrict (tube h₀)] (p₁ ∘ relPeriodic h₁ h₀)) := by
  have hh₀1 : ContDiff ℝ 1 (liftCircle L h₀) := hh₀.of_le (by norm_num)
  have hc₁ : Continuous h₁ := continuous_coinduced_dom.mpr hh₁.continuous
  have hSubHc : hc₀ = continuous_coinduced_dom.mpr hh₀1.continuous := Subsingleton.elim _ _
  let a := radialRatio h₁ h₀
  have haPos : ∀ z, 0 < a z := radialRatio_pos hp₁ hp₀
  have ha2 : ContDiff ℝ 2 a := radialRatio_contDiff hh₁ hh₀ hp₀
  have ha1 : ContDiff ℝ 1 a := ha2.of_le (by norm_num)
  let Θ := graphChart one_pos ha1.continuous haPos
  let Φ := relPeriodic h₁ h₀
  let uTil : Velocity L := u₁ ∘ Φ
  let pTil : Pressure L := p₁ ∘ Φ
  have hLiftU : liftField L uTil = liftField L u₁ ∘ Θ := by
    funext x
    change u₁ (Φ (periodicProjection L x)) = u₁ (periodicProjection L (Θ x))
    dsimp only [Φ]
    rw [relPeriodic_projection ha1.continuous haPos x]
  have hLiftP : liftField L pTil = liftField L p₁ ∘ Θ := by
    funext x
    change p₁ (Φ (periodicProjection L x)) = p₁ (periodicProjection L (Θ x))
    dsimp only [Φ]
    rw [relPeriodic_projection ha1.continuous haPos x]
  have hMapCl : MapsTo Θ (liftedClosedTube h₀) (liftedClosedTube h₁) :=
    fun x hx ↦ (graphChart_mem_liftedClosedTube_iff hc₁ hc₀ ha1.continuous hp₁ hp₀ x).2 hx
  have huTilCont1 : ContDiffOn ℝ 1 (liftField L uTil) (liftedClosedTube h₀) := by
    rw [hLiftU]
    exact hs₁.velocityClosure.comp (graphChart_contDiff one_pos ha1 haPos).contDiffOn hMapCl
  have hpTilCont0 : ContinuousOn (liftField L pTil) (liftedClosedTube h₀) := by
    rw [hLiftP]
    exact hs₁.pressureClosure.comp Θ.continuous.continuousOn hMapCl
  obtain ⟨U₁_jet', hU₁_fst, hU₁_snd⟩ := periodicH1Graph_of_contDiffOn hh₀1 hp₀ huTilCont1
  let U₁_jet : periodicH1Graph hc₀ := ⟨U₁_jet'.1, hSubHc ▸ U₁_jet'.2⟩
  obtain ⟨P₁_lp, hP₁_ae⟩ := periodicSourceLp_of_continuousOn hc₀ hpTilCont0
  let A₀ := (actualOrthogonalAveraging hc₀).toPeriodicAveraging
  have hU₁_fix : U₁_jet ∈ fixedVelocity A₀ := by
    change (actualOrthogonalAveraging hc₀).velocity U₁_jet - U₁_jet = 0
    rw [sub_eq_zero, (actualOrthogonalAveraging hc₀).velocity_characterization U₁_jet]
    have hu₁Eq := velocityO2EquivariantOn_of_axisymmetric_swirlFree_closure_tube
      hs₁.axisymmetric hs₁.swirlFree
    have huTilEq : VelocityO2EquivariantOn (closure (tube h₀)) uTil := by
      have hMapTubeCl : MapsTo Φ (closure (tube h₀)) (closure (tube h₁)) := by
        intro q hq
        obtain ⟨x, hx⟩ : ∃ x : Cartesian, periodicProjection L x = q := by
          obtain ⟨s, hs⟩ := QuotientAddGroup.mk_surjective q.2
          exact ⟨WithLp.toLp 2 ![q.1 0, q.1 1, s], Prod.ext (by ext i; fin_cases i <;> rfl) hs⟩
        dsimp only [Φ]
        rw [← hx, relPeriodic_projection ha1.continuous haPos x]
        exact (graphChart_mem_liftedClosedTube_iff hc₁ hc₀ ha1.continuous hp₁ hp₀ x).2
          (by simpa [liftedClosedTube, hx] using hq)
      intro q hq
      constructor
      · intro θ
        change u₁ (Φ (rotateTransverse θ q.1, q.2)) = _
        dsimp only [Φ]
        rw [relPeriodic_o2_comm_rot]
        exact (hu₁Eq (Φ q) (hMapTubeCl hq)).1 θ
      · change u₁ (Φ (WithLp.toLp 2 ![q.1 0, -q.1 1], q.2)) = _
        dsimp only [Φ]
        rw [relPeriodic_o2_comm_ref]
        exact (hu₁Eq (Φ q) (hMapTubeCl hq)).2
    exact (velocityEquivariantAE_of_o2 hc₀ huTilEq).congr hc₀ hU₁_fst.symm
  have hP₁_fix : P₁_lp ∈ fixedPressure A₀ := by
    change (actualOrthogonalAveraging hc₀).pressure P₁_lp - P₁_lp = 0
    rw [sub_eq_zero, (actualOrthogonalAveraging hc₀).scalar_characterization P₁_lp]
    have hp₁Inv := scalarO2InvariantOn_of_classicalStokes one_pos hh₁ hp₁ hs₁
    have hpTilInv : ScalarO2InvariantOn (closure (tube h₀)) pTil := by
      have hMapTubeCl : MapsTo Φ (closure (tube h₀)) (closure (tube h₁)) := by
        intro q hq
        obtain ⟨x, hx⟩ : ∃ x : Cartesian, periodicProjection L x = q := by
          obtain ⟨s, hs⟩ := QuotientAddGroup.mk_surjective q.2
          exact ⟨WithLp.toLp 2 ![q.1 0, q.1 1, s], Prod.ext (by ext i; fin_cases i <;> rfl) hs⟩
        dsimp only [Φ]
        rw [← hx, relPeriodic_projection ha1.continuous haPos x]
        exact (graphChart_mem_liftedClosedTube_iff hc₁ hc₀ ha1.continuous hp₁ hp₀ x).2
          (by simpa [liftedClosedTube, hx] using hq)
      intro q hq
      constructor
      · intro θ
        change p₁ (Φ (rotateTransverse θ q.1, q.2)) = p₁ (Φ q)
        dsimp only [Φ]
        rw [relPeriodic_o2_comm_rot]
        exact (hp₁Inv (Φ q) (hMapTubeCl hq)).1 θ
      · change p₁ (Φ (WithLp.toLp 2 ![q.1 0, -q.1 1], q.2)) = p₁ (Φ q)
        dsimp only [Φ]
        rw [relPeriodic_o2_comm_ref]
        exact (hp₁Inv (Φ q) (hMapTubeCl hq)).2
    exact (scalarInvariantAE_of_o2 hc₀ hpTilInv).congr hc₀ hP₁_ae.symm
  exact ⟨⟨U₁_jet, hU₁_fix⟩, ⟨P₁_lp, hP₁_fix⟩, hU₁_fst, hU₁_snd, hP₁_ae⟩

private theorem radialRatio_jacobian_bounds {L : ℝ} [Fact (0 < L)]
    {h₀ h₁ : AddCircle L → ℝ}
    (hh₀1 : ContDiff ℝ 1 (liftCircle L h₀)) (hh₁1 : ContDiff ℝ 1 (liftCircle L h₁))
    (hp₀ : ∀ z, 0 < h₀ z) (hp₁ : ∀ z, 0 < h₁ z)
    {m₀ M₀ M₁ R₀ δ : ℝ} (hm₀ : 0 < m₀) (hM0_nn : 0 ≤ M₀) (hM1_nn : 0 ≤ M₁)
    (hMin₀ : ∀ z : ℝ, m₀ ≤ liftCircle L h₀ z)
    (hBd0 : ∀ z : ℝ, |liftCircle L h₀ z| ≤ M₀)
    (hBd1 : ∀ z : ℝ, |deriv (liftCircle L h₀) z| ≤ M₁)
    (hR₀Pos : 0 < R₀) (hFTSub : fundamentalTube h₀ ⊆ Metric.closedBall (0 : Cartesian) R₀)
    (hδ0 : 0 ≤ δ) (hδm : δ ≤ min (m₀ / 2) 1)
    (hδ_J : 2 * (1 + R₀) * ((1 / m₀ + (M₀ + M₁) / m₀ ^ 2) * δ) ≤ 1 / 2)
    (hD0 : ∀ z, |liftCircle L h₁ z - liftCircle L h₀ z| ≤ δ)
    (hD1 : ∀ z, |deriv (liftCircle L h₁) z - deriv (liftCircle L h₀) z| ≤ δ) :
    let a := radialRatio h₁ h₀
    let kRatio := 1 / m₀ + (M₀ + M₁) / m₀ ^ 2
    let kAsq := 5 / (2 * m₀)
    let kJ := 4 * (1 + R₀) * kRatio
    (∀ z, |a z ^ 2 - 1| ≤ kAsq * δ) ∧ (∀ z, a z ^ 2 ≤ 4) ∧
      ∀ x ∈ fundamentalTube h₀,
        ‖inverseDifferential 1 a x‖ ≤ 2 ∧
          ‖inverseDifferential 1 a x - ContinuousLinearMap.id ℝ Cartesian‖ ≤ kJ * δ := by
  let a := radialRatio h₁ h₀
  let kRatio := 1 / m₀ + (M₀ + M₁) / m₀ ^ 2
  let kAsq := 5 / (2 * m₀)
  let kJ := 4 * (1 + R₀) * kRatio
  have hkRatio0 : 0 ≤ kRatio := by positivity
  have haPos : ∀ z, 0 < a z := radialRatio_pos hp₁ hp₀
  have ha0_bd : ∀ z, |a z - 1| ≤ kRatio * δ := fun z ↦ by
    have hp0z : 0 < liftCircle L h₀ z := hp₀ (z : AddCircle L)
    have hEq : a z - 1 = (liftCircle L h₁ z - liftCircle L h₀ z) / liftCircle L h₀ z := by
      dsimp only [a, radialRatio]
      rw [div_sub_one hp0z.ne']
    rw [hEq, abs_div, abs_of_pos hp0z]
    have hDen : (liftCircle L h₀ z)⁻¹ ≤ m₀⁻¹ := (inv_le_inv₀ hp0z hm₀).2 (hMin₀ z)
    calc |liftCircle L h₁ z - liftCircle L h₀ z| / liftCircle L h₀ z
        = |liftCircle L h₁ z - liftCircle L h₀ z| * (liftCircle L h₀ z)⁻¹ := div_eq_mul_inv _ _
      _ ≤ δ * m₀⁻¹ := mul_le_mul (hD0 z) hDen (inv_nonneg.mpr hp0z.le) hδ0
      _ = (1 / m₀) * δ := by ring
      _ ≤ kRatio * δ := by
          dsimp [kRatio]
          exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right
            (div_nonneg (add_nonneg hM0_nn hM1_nn) (sq_nonneg _))) hδ0
  have ha1_bd : ∀ z, |deriv a z| ≤ kRatio * δ := fun z ↦ by
    have hp0z : 0 < liftCircle L h₀ z := hp₀ (z : AddCircle L)
    have hD_h1 : HasDerivAt (liftCircle L h₁) (deriv (liftCircle L h₁) z) z :=
      (hh₁1.differentiable one_ne_zero z).hasDerivAt
    have hD_h0 : HasDerivAt (liftCircle L h₀) (deriv (liftCircle L h₀) z) z :=
      (hh₀1.differentiable one_ne_zero z).hasDerivAt
    have hDa : deriv a z =
        ((deriv (liftCircle L h₁) z - deriv (liftCircle L h₀) z) * liftCircle L h₀ z -
          (liftCircle L h₁ z - liftCircle L h₀ z) * deriv (liftCircle L h₀) z) /
          liftCircle L h₀ z ^ 2 := by
      dsimp only [a]
      change deriv (liftCircle L h₁ / liftCircle L h₀) z = _
      rw [(hD_h1.div hD_h0 hp0z.ne').deriv]
      ring
    rw [hDa, abs_div, abs_of_pos (sq_pos_of_pos hp0z)]
    have hNum : |(deriv (liftCircle L h₁) z - deriv (liftCircle L h₀) z) * liftCircle L h₀ z -
          (liftCircle L h₁ z - liftCircle L h₀ z) * deriv (liftCircle L h₀) z| ≤
        (M₀ + M₁) * δ := by
      refine (abs_sub _ _).trans ?_
      rw [abs_mul, abs_mul]
      calc |deriv (liftCircle L h₁) z - deriv (liftCircle L h₀) z| * |liftCircle L h₀ z| +
            |liftCircle L h₁ z - liftCircle L h₀ z| * |deriv (liftCircle L h₀) z|
          ≤ δ * M₀ + δ * M₁ := by gcongr; exact hD1 z; exact hBd0 z; exact hD0 z; exact hBd1 z
        _ = (M₀ + M₁) * δ := by ring
    have hDen : (liftCircle L h₀ z ^ 2)⁻¹ ≤ (m₀ ^ 2)⁻¹ :=
      (inv_le_inv₀ (sq_pos_of_pos hp0z) (sq_pos_of_pos hm₀)).2
        (pow_le_pow_left₀ hm₀.le (hMin₀ z) 2)
    calc _ = _ * (liftCircle L h₀ z ^ 2)⁻¹ := div_eq_mul_inv _ _
      _ ≤ (M₀ + M₁) * δ * (m₀ ^ 2)⁻¹ := mul_le_mul hNum hDen (inv_nonneg.mpr (sq_nonneg _)) (by positivity)
      _ = ((M₀ + M₁) / m₀ ^ 2) * δ := by ring
      _ ≤ kRatio * δ := by
          dsimp [kRatio]
          exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (div_nonneg zero_le_one hm₀.le)) hδ0
  have haSq_bd : ∀ z, |a z ^ 2 - 1| ≤ kAsq * δ := fun z ↦ by
    have hp0z : 0 < liftCircle L h₀ z := hp₀ (z : AddCircle L)
    have haLo : 1 / 2 ≤ a z := by
      dsimp only [a, radialRatio]
      rw [le_div_iff₀ hp0z]
      linarith [hMin₀ z, hδm.trans (min_le_left _ _), (abs_le.mp (hD0 z)).1]
    have haHi : a z ≤ 3 / 2 := by
      dsimp only [a, radialRatio]
      rw [div_le_iff₀ hp0z]
      have hUp : liftCircle L h₁ z ≤ liftCircle L h₀ z + m₀ / 2 := by
        linarith [(abs_le.mp (hD0 z)).2, hδm.trans (min_le_left _ _)]
      linarith [hMin₀ z]
    have haAbs : |a z - 1| ≤ (1 / m₀) * δ := by
      have hEq : a z - 1 = (liftCircle L h₁ z - liftCircle L h₀ z) / liftCircle L h₀ z := by
        dsimp only [a, radialRatio]; rw [div_sub_one hp0z.ne']
      rw [hEq, abs_div, abs_of_pos hp0z, div_eq_mul_inv]
      calc |liftCircle L h₁ z - liftCircle L h₀ z| * (liftCircle L h₀ z)⁻¹
          ≤ δ * m₀⁻¹ := mul_le_mul (hD0 z) ((inv_le_inv₀ hp0z hm₀).2 (hMin₀ z))
              (inv_nonneg.mpr hp0z.le) hδ0
        _ = (1 / m₀) * δ := by ring
    rw [show a z ^ 2 - 1 = (a z - 1) * (a z + 1) by ring, abs_mul, abs_of_pos (by linarith : 0 < a z + 1)]
    calc |a z - 1| * (a z + 1) ≤ (1 / m₀ * δ) * (5 / 2) :=
            mul_le_mul haAbs (by linarith) (by linarith) (by positivity)
      _ = kAsq * δ := by dsimp [kAsq]; ring
  have haSq_ub : ∀ z, a z ^ 2 ≤ 4 := fun z ↦ by
    have := haSq_bd z
    have hk : kAsq * δ ≤ 5 / 4 := by
      have hm_le := hδm.trans (min_le_left _ _)
      dsimp [kAsq]; rw [div_mul_eq_mul_div, mul_comm 5 δ]
      have : δ * 5 ≤ (m₀ / 2) * 5 := mul_le_mul_of_nonneg_right hm_le (by norm_num)
      rw [div_le_iff₀ (by positivity : 0 < 2 * m₀)]; linarith
    linarith [(abs_le.mp this).2]
  refine ⟨haSq_bd, haSq_ub, fun x hx ↦ ?_⟩
  have hB := inverseDifferential_opNorm_bounds (haPos (x 2)).ne'
    (mem_closedBall_zero_iff.mp (hFTSub hx))
    (ha0_bd (x 2)) (ha1_bd (x 2)) hR₀Pos.le (mul_nonneg hkRatio0 hδ0) hδ_J
  exact ⟨hB.1, hB.2.trans_eq (by ring)⟩

private theorem base_stokes_equivariant {L : ℝ} [Fact (0 < L)]
    {h₀ : AddCircle L → ℝ} {hc₀ : Continuous h₀}
    (hh₀ : ContDiff ℝ 2 (liftCircle L h₀)) (hp₀ : ∀ z, 0 < h₀ z)
    {u₀ : Velocity L} {p₀ : Pressure L} (hs₀ : ClassicalStokes 1 1 h₀ u₀ p₀) :
    ∃ (U₀ : fixedVelocity (actualOrthogonalAveraging hc₀).toPeriodicAveraging)
      (P₀ : fixedPressure (actualOrthogonalAveraging hc₀).toPeriodicAveraging),
      (⇑((U₀ : periodicH1Graph hc₀) : PeriodicSobolevJet h₀).fst =ᵐ[volume.restrict (tube h₀)] u₀) ∧
      (∀ᵐ x ∂volume.restrict (fundamentalTube h₀),
        gradientOperator (liftField L ((U₀ : periodicH1Graph hc₀) : PeriodicSobolevJet h₀).snd x) =
          fderivWithin ℝ (liftField L u₀) (liftedClosedTube h₀) x) ∧
      (⇑(P₀ : PeriodicSourceLp h₀) =ᵐ[volume.restrict (tube h₀)] p₀) := by
  have hh₀1 : ContDiff ℝ 1 (liftCircle L h₀) := hh₀.of_le (by norm_num)
  have hSubHc : hc₀ = continuous_coinduced_dom.mpr hh₀1.continuous := Subsingleton.elim _ _
  let A₀ := (actualOrthogonalAveraging hc₀).toPeriodicAveraging
  obtain ⟨U₀_jet', hU₀_fst, hU₀_snd⟩ := periodicH1Graph_of_contDiffOn hh₀1 hp₀ hs₀.velocityClosure
  let U₀_jet : periodicH1Graph hc₀ := ⟨U₀_jet'.1, hSubHc ▸ U₀_jet'.2⟩
  obtain ⟨P₀_lp, hP₀_ae⟩ := periodicSourceLp_of_continuousOn hc₀ hs₀.pressureClosure
  have hU₀_fix_mem : U₀_jet ∈ fixedVelocity A₀ := by
    change (actualOrthogonalAveraging hc₀).velocity U₀_jet - U₀_jet = 0
    rw [sub_eq_zero, (actualOrthogonalAveraging hc₀).velocity_characterization U₀_jet]
    have hEquiv₀ := velocityEquivariantAE_of_o2 hc₀
      (velocityO2EquivariantOn_of_axisymmetric_swirlFree_closure_tube hs₀.axisymmetric hs₀.swirlFree)
    exact hEquiv₀.congr hc₀ hU₀_fst.symm
  have hP₀_fix_mem : P₀_lp ∈ fixedPressure A₀ := by
    change (actualOrthogonalAveraging hc₀).pressure P₀_lp - P₀_lp = 0
    rw [sub_eq_zero, (actualOrthogonalAveraging hc₀).scalar_characterization P₀_lp]
    have hInv₀ := scalarInvariantAE_of_o2 hc₀ (scalarO2InvariantOn_of_classicalStokes one_pos hh₀ hp₀ hs₀)
    exact hInv₀.congr hc₀ hP₀_ae.symm
  exact ⟨⟨U₀_jet, hU₀_fix_mem⟩, ⟨P₀_lp, hP₀_fix_mem⟩, hU₀_fst, hU₀_snd, hP₀_ae⟩

private theorem datum_proj_norm_le {L : ℝ} [Fact (0 < L)] {h₀ : AddCircle L → ℝ} {hc₀ : Continuous h₀}
    (A₀ : PeriodicAveraging hc₀) (w : fixedVelocity A₀ × FixedDatum A₀) :
    ‖((w.1 : periodicH1Graph hc₀) : PeriodicSobolevJet h₀).fst‖ ≤ ‖w‖ ∧
      ‖((w.1 : periodicH1Graph hc₀) : PeriodicSobolevJet h₀).snd‖ ≤ ‖w‖ ∧
      ‖((WithLp.fst w.2 : fixedPressure A₀) : PeriodicSourceLp h₀)‖ ≤ ‖w‖ := by
  let u : PeriodicSobolevJet h₀ := (w.1 : periodicH1Graph hc₀)
  have h1 : ‖u‖ ≤ ‖w‖ := by
    change ‖w.1‖ ≤ max ‖w.1‖ ‖w.2‖
    exact le_max_left _ _
  have h2 : ‖w.2‖ ≤ ‖w‖ := by
    change ‖w.2‖ ≤ max ‖w.1‖ ‖w.2‖
    exact le_max_right _ _
  have hw₂Sq := WithLp.prod_norm_sq_eq_of_L2 w.2
  have hPSq : ‖((WithLp.fst w.2 : fixedPressure A₀) : PeriodicSourceLp h₀)‖ ≤ ‖w.2‖ := by
    change ‖WithLp.fst w.2‖ ≤ ‖w.2‖
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      (by linarith [sq_nonneg ‖WithLp.snd w.2‖, hw₂Sq])
  have hJetSq := WithLp.prod_norm_sq_eq_of_L2 u
  have hFst : ‖u.fst‖ ≤ ‖u‖ :=
    (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      (by linarith [sq_nonneg ‖WithLp.snd u‖, hJetSq])
  have hSnd : ‖u.snd‖ ≤ ‖u‖ :=
    (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      (by linarith [sq_nonneg ‖WithLp.fst u‖, hJetSq])
  exact ⟨hFst.trans h1, hSnd.trans h1, hPSq.trans h2⟩

private theorem weakTraction_contraction_step
    {E F G : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F] [NormedAddCommGroup G]
    (S₀ : E × G → F)
    {C_S0 kWallOp kBulkOp kCon A₀_norm δ δ_max w₀Norm kW_final : ℝ}
    (hC_S0_pos : 0 < C_S0) (hS0_bd : ∀ x, ‖S₀ x‖ ≤ C_S0 * ‖x‖)
    (hS0_sub : ∀ x y, S₀ (x - y) = S₀ x - S₀ y)
    (hkWallOp0 : 0 ≤ kWallOp) (hkBulkOp0 : 0 ≤ kBulkOp) (hkCon0 : 0 ≤ kCon)
    (hA0_nn : 0 ≤ A₀_norm) (hδ0 : 0 ≤ δ) (hδle : δ ≤ δ_max)
    (w₀ w₁ : F) (L₀ L₁ : E) (c₁ : G)
    (hw₀_eq : w₀ = S₀ (L₀, 0)) (hw₁_eq : w₁ = S₀ (L₁, c₁))
    (hw₀Norm : ‖w₀‖ = w₀Norm)
    (hkW_eq : 2 * C_S0 * (kWallOp * A₀_norm + (2 * kBulkOp * A₀_norm + kCon) * w₀Norm) = kW_final)
    (hkW0 : 0 ≤ kW_final)
    (hkAbsorb_le : C_S0 * (2 * kBulkOp * A₀_norm + kCon) * δ ≤ 1 / 2)
    (hCon₁_bd : ‖c₁‖ ≤ kCon * δ * ‖w₁‖)
    (hL_bd : ‖L₁ - L₀‖ ≤ kWallOp * A₀_norm * δ + 2 * kBulkOp * A₀_norm * δ * ‖w₁‖) :
    ‖w₁‖ ≤ w₀Norm + kW_final * δ_max ∧ ‖w₁ - w₀‖ ≤ kW_final * δ := by
  let kAbsorb := C_S0 * (2 * kBulkOp * A₀_norm + kCon)
  have hSub : w₁ - w₀ = S₀ (L₁ - L₀, c₁) := by
    rw [hw₁_eq, hw₀_eq, ← hS0_sub, Prod.mk_sub_mk, sub_zero]
  have hPair : ‖(L₁ - L₀, c₁)‖ ≤
      kWallOp * A₀_norm * δ + (2 * kBulkOp * A₀_norm * δ + kCon * δ) * ‖w₁‖ := by
    rw [Prod.norm_def]
    refine max_le ?_ ?_
    · refine hL_bd.trans ?_
      have : 0 ≤ kCon * δ * ‖w₁‖ := (norm_nonneg c₁).trans hCon₁_bd
      linarith
    · have : 0 ≤ kWallOp * A₀_norm * δ := mul_nonneg (mul_nonneg hkWallOp0 hA0_nn) hδ0
      have : 0 ≤ 2 * kBulkOp * A₀_norm * δ * ‖w₁‖ := by positivity
      linarith [hCon₁_bd]
  have hw₁_tri : ‖w₁‖ ≤ w₀Norm + ‖w₁ - w₀‖ := by
    rw [← hw₀Norm]
    calc ‖w₁‖ = ‖w₀ + (w₁ - w₀)‖ := congrArg norm (add_sub_cancel w₀ w₁).symm
      _ ≤ ‖w₀‖ + ‖w₁ - w₀‖ := norm_add_le w₀ (w₁ - w₀)
  have hStep : ‖w₁ - w₀‖ ≤
      C_S0 * (kWallOp * A₀_norm + (2 * kBulkOp * A₀_norm + kCon) * w₀Norm) * δ +
        (1 / 2 : ℝ) * ‖w₁ - w₀‖ := by
    calc ‖w₁ - w₀‖
        ≤ C_S0 * ‖(L₁ - L₀, c₁)‖ := by rw [hSub]; exact hS0_bd _
      _ ≤ C_S0 * (kWallOp * A₀_norm * δ + (2 * kBulkOp * A₀_norm + kCon) * δ * ‖w₁‖) :=
            mul_le_mul_of_nonneg_left (hPair.trans_eq (by ring)) hC_S0_pos.le
      _ ≤ C_S0 * (kWallOp * A₀_norm * δ +
            (2 * kBulkOp * A₀_norm + kCon) * δ * (w₀Norm + ‖w₁ - w₀‖)) := by
            gcongr
      _ = C_S0 * (kWallOp * A₀_norm + (2 * kBulkOp * A₀_norm + kCon) * w₀Norm) * δ +
            (kAbsorb * δ) * ‖w₁ - w₀‖ := by dsimp only [kAbsorb]; ring
      _ ≤ C_S0 * (kWallOp * A₀_norm + (2 * kBulkOp * A₀_norm + kCon) * w₀Norm) * δ +
            (1 / 2 : ℝ) * ‖w₁ - w₀‖ :=
            add_le_add le_rfl (mul_le_mul_of_nonneg_right hkAbsorb_le (norm_nonneg (w₁ - w₀)))
  have hw_diff : ‖w₁ - w₀‖ ≤ kW_final * δ := by
    rw [← hkW_eq]
    linarith
  have hw₁_ub : ‖w₁‖ ≤ w₀Norm + kW_final * δ_max := by
    calc ‖w₁‖ ≤ w₀Norm + ‖w₁ - w₀‖ := hw₁_tri
      _ ≤ w₀Norm + kW_final * δ := add_le_add le_rfl hw_diff
      _ ≤ w₀Norm + kW_final * δ_max := add_le_add le_rfl (mul_le_mul_of_nonneg_left hδle hkW0)
  exact ⟨hw₁_ub, hw_diff⟩

private theorem weakTraction_zero_of_eq {L : ℝ} [Fact (0 < L)]
    {h₀ : AddCircle L → ℝ} {hc₀ : Continuous h₀}
    (A₀ : PeriodicAveraging hc₀)
    (S₀ : (↥(invariantLoad A₀) × FixedDatum A₀) →L[ℝ] (↥(fixedVelocity A₀) × FixedDatum A₀))
    (hS₀ : ∀ y, IsPeriodicWeakTraction A₀ 1 y.1 y.2 (S₀ y) ∧
      ∀ x, IsPeriodicWeakTraction A₀ 1 y.1 y.2 x → x = S₀ y)
    (L₀ : invariantLoad A₀) (w₀ : fixedVelocity A₀ × FixedDatum A₀)
    (c : FixedDatum A₀) (hc : c = 0)
    (hw : IsPeriodicWeakTraction A₀ 1 L₀ c w₀) :
    w₀ = S₀ (L₀, 0) := by
  subst hc
  exact (hS₀ (L₀, 0)).2 w₀ hw

private theorem perturbation_state_diff_bound {L : ℝ} [Fact (0 < L)]
    {h₀ h₁ : AddCircle L → ℝ} {hc₀ : Continuous h₀}
    (hh₀ : ContDiff ℝ 2 (liftCircle L h₀)) (hh₁ : ContDiff ℝ 2 (liftCircle L h₁))
    (hh₀1 : ContDiff ℝ 1 (liftCircle L h₀))
    (hp₀ : ∀ z, 0 < h₀ z) (hp₁ : ∀ z, 0 < h₁ z)
    {u₀ : Velocity L} {p₀ : Pressure L} (hs₀ : ClassicalStokes 1 1 h₀ u₀ p₀)
    {u₁ : Velocity L} {p₁ : Pressure L} (hs₁ : ClassicalStokes 1 1 h₁ u₁ p₁)
    (hPres₀ : MeasurePreserving (periodicProjection L)
      (volume.restrict (fundamentalTube h₀)) (volume.restrict (tube h₀)))
    (hFinTube₀ : IsFiniteMeasure (volume.restrict (tube h₀)))
    (hFinFT₀ : IsFiniteMeasure (volume.restrict (fundamentalTube h₀)))
    (hFinWall₀ : IsFiniteMeasure (periodicWallMeasure h₀))
    (U₀ : fixedVelocity (actualOrthogonalAveraging hc₀).toPeriodicAveraging)
    (P₀ : fixedPressure (actualOrthogonalAveraging hc₀).toPeriodicAveraging)
    (hU₀_snd : ∀ᵐ x ∂volume.restrict (fundamentalTube h₀),
      gradientOperator (liftField L ((U₀ : periodicH1Graph hc₀) : PeriodicSobolevJet h₀).snd x) =
        fderivWithin ℝ (liftField L u₀) (liftedClosedTube h₀) x)
    (hP₀_ae : ⇑(P₀ : PeriodicSourceLp h₀) =ᵐ[volume.restrict (tube h₀)] p₀)
    (hCon₀ : fixedConstraint (actualOrthogonalAveraging hc₀).toPeriodicAveraging U₀ = 0)
    (U₁ : fixedVelocity (actualOrthogonalAveraging hc₀).toPeriodicAveraging)
    (P₁ : fixedPressure (actualOrthogonalAveraging hc₀).toPeriodicAveraging)
    (hU₁_fst : ⇑((U₁ : periodicH1Graph hc₀) : PeriodicSobolevJet h₀).fst =ᵐ[volume.restrict (tube h₀)]
      (u₁ ∘ relPeriodic h₁ h₀))
    (hU₁_snd : ∀ᵐ x ∂volume.restrict (fundamentalTube h₀),
      gradientOperator (liftField L ((U₁ : periodicH1Graph hc₀) : PeriodicSobolevJet h₀).snd x) =
        fderivWithin ℝ (liftField L (u₁ ∘ relPeriodic h₁ h₀)) (liftedClosedTube h₀) x)
    (hP₁_ae : ⇑(P₁ : PeriodicSourceLp h₀) =ᵐ[volume.restrict (tube h₀)] (p₁ ∘ relPeriodic h₁ h₀))
    (S₀ : (↥(invariantLoad (actualOrthogonalAveraging hc₀).toPeriodicAveraging) ×
        FixedDatum (actualOrthogonalAveraging hc₀).toPeriodicAveraging) →L[ℝ]
      (↥(fixedVelocity (actualOrthogonalAveraging hc₀).toPeriodicAveraging) ×
        FixedDatum (actualOrthogonalAveraging hc₀).toPeriodicAveraging))
    (hS₀ : ∀ y, IsPeriodicWeakTraction (actualOrthogonalAveraging hc₀).toPeriodicAveraging 1 y.1 y.2 (S₀ y) ∧
      ∀ x, IsPeriodicWeakTraction (actualOrthogonalAveraging hc₀).toPeriodicAveraging 1 y.1 y.2 x → x = S₀ y)
    {C_S0 m₀ M₂ Cw kAsq kJ δ δ_max kWallOp kBulkOp kCon w₀Norm kW_final : ℝ}
    (hC_S0_pos : 0 < C_S0)
    (hS0_bd : ∀ x, ‖S₀ x‖ ≤ C_S0 * ‖x‖)
    (hm₀ : 0 < m₀) (hMin₀ : ∀ z : ℝ, m₀ ≤ liftCircle L h₀ z)
    (hBd2 : ∀ z : ℝ, |deriv (deriv (liftCircle L h₀)) z| ≤ M₂)
    (hCw0 : 0 ≤ Cw) (hkAsq0 : 0 ≤ kAsq) (hkJ0 : 0 ≤ kJ) (hδ0 : 0 ≤ δ) (hδle : δ ≤ δ_max)
    (haPos : ∀ z, 0 < radialRatio h₁ h₀ z) (ha2 : ContDiff ℝ 2 (radialRatio h₁ h₀))
    (haSq_bd : ∀ z, |radialRatio h₁ h₀ z ^ 2 - 1| ≤ kAsq * δ)
    (haSq_ub : ∀ z, radialRatio h₁ h₀ z ^ 2 ≤ 4)
    (hJ_bd : ∀ x ∈ fundamentalTube h₀,
      ‖inverseDifferential 1 (radialRatio h₁ h₀) x‖ ≤ 2 ∧
        ‖inverseDifferential 1 (radialRatio h₁ h₀) x - ContinuousLinearMap.id ℝ Cartesian‖ ≤ kJ * δ)
    (hWallPt : ∀ p : ℝ × ℝ,
      ‖((liftCircle L h₁ p.2 * normalFactor (liftCircle L h₁) p.2) /
          (liftCircle L h₀ p.2 * normalFactor (liftCircle L h₀) p.2)) •
          capillaryLoad 1 h₁ (periodicWallPoint h₁ p) -
          capillaryLoad 1 h₀ (periodicWallPoint h₀ p)‖ ≤ Cw * δ)
    (hkWallOp_eq : Cw * ((periodicWallMeasure h₀).real univ) ^ (1 / 2 : ℝ) *
        ‖(periodicWallTrace hc₀ hh₀1 hp₀).trace‖ = kWallOp)
    (hkBulkOp_eq : kAsq * 4 * 2 * (2 + 4 * 2) + (2 + 4 * 2) * kJ + 4 * kJ = kBulkOp)
    (hkCon_eq : 3 * kJ + kAsq * (((volume.restrict (fundamentalTube h₀)).real univ) ^ (1 / 2 : ℝ)) = kCon)
    (hw₀Norm_eq : ‖((U₀, WithLp.toLp 2 (P₀, (0 : ℝ))) :
        fixedVelocity (actualOrthogonalAveraging hc₀).toPeriodicAveraging ×
          FixedDatum (actualOrthogonalAveraging hc₀).toPeriodicAveraging)‖ = w₀Norm)
    (hkW_eq : 2 * C_S0 * (kWallOp * ‖(actualOrthogonalAveraging hc₀).toPeriodicAveraging.velocity‖ +
        (2 * kBulkOp * ‖(actualOrthogonalAveraging hc₀).toPeriodicAveraging.velocity‖ + kCon) * w₀Norm) =
      kW_final)
    (hkAbsorb_le : C_S0 * (2 * kBulkOp * ‖(actualOrthogonalAveraging hc₀).toPeriodicAveraging.velocity‖ + kCon) * δ ≤ 1 / 2) :
    ‖((U₁ : periodicH1Graph hc₀) : PeriodicSobolevJet h₀).snd‖ ≤ w₀Norm + kW_final * δ_max ∧
      ‖(P₁ : PeriodicSourceLp h₀)‖ ≤ w₀Norm + kW_final * δ_max ∧
      ‖((U₁ : periodicH1Graph hc₀) : PeriodicSobolevJet h₀).snd -
          ((U₀ : periodicH1Graph hc₀) : PeriodicSobolevJet h₀).snd‖ ≤ kW_final * δ ∧
      ‖(P₁ : PeriodicSourceLp h₀) - (P₀ : PeriodicSourceLp h₀)‖ ≤ kW_final * δ := by
  have hh₁1 : ContDiff ℝ 1 (liftCircle L h₁) := hh₁.of_le (by norm_num)
  have ha1 : ContDiff ℝ 1 (radialRatio h₁ h₀) := ha2.of_le (by norm_num)
  let w₀ :
      fixedVelocity (actualOrthogonalAveraging hc₀).toPeriodicAveraging ×
        FixedDatum (actualOrthogonalAveraging hc₀).toPeriodicAveraging :=
    (U₀, WithLp.toLp 2 (P₀, (0 : ℝ)))
  let w₁ :
      fixedVelocity (actualOrthogonalAveraging hc₀).toPeriodicAveraging ×
        FixedDatum (actualOrthogonalAveraging hc₀).toPeriodicAveraging :=
    (U₁, WithLp.toLp 2 (P₁, (0 : ℝ)))
  have hw₀0 : 0 ≤ w₀Norm := by
    calc (0 : ℝ) ≤ ‖w₀‖ := norm_nonneg _
      _ = w₀Norm := hw₀Norm_eq
  have hkWallOp0 : 0 ≤ kWallOp := by rw [← hkWallOp_eq]; positivity
  have hkBulkOp0 : 0 ≤ kBulkOp := by rw [← hkBulkOp_eq]; positivity
  have hkCon0 : 0 ≤ kCon := by rw [← hkCon_eq]; positivity
  have hkW0 : 0 ≤ kW_final := by rw [← hkW_eq]; positivity
  have hWeakOf
      (U : fixedVelocity (actualOrthogonalAveraging hc₀).toPeriodicAveraging)
      (P : fixedPressure (actualOrthogonalAveraging hc₀).toPeriodicAveraging) :
      IsPeriodicWeakTraction (actualOrthogonalAveraging hc₀).toPeriodicAveraging 1
        (invLoadOf (actualOrthogonalAveraging hc₀).toPeriodicAveraging U P)
        (fixedConstraint (actualOrthogonalAveraging hc₀).toPeriodicAveraging U)
        (U, WithLp.toLp 2 (P, (0 : ℝ))) :=
    weakTraction_invLoadOf (actualOrthogonalAveraging hc₀).toPeriodicAveraging
      (periodicViscousForm_actualAveraging hc₀ 1) U P
  have hw₁_eq :
      w₁ = S₀
        (invLoadOf (actualOrthogonalAveraging hc₀).toPeriodicAveraging U₁ P₁,
          fixedConstraint (actualOrthogonalAveraging hc₀).toPeriodicAveraging U₁) :=
    (hS₀ (invLoadOf (actualOrthogonalAveraging hc₀).toPeriodicAveraging U₁ P₁,
        fixedConstraint (actualOrthogonalAveraging hc₀).toPeriodicAveraging U₁)).2
      w₁ (hWeakOf U₁ P₁)
  have hw₀_eq :
      w₀ = S₀ (invLoadOf (actualOrthogonalAveraging hc₀).toPeriodicAveraging U₀ P₀, 0) :=
    weakTraction_zero_of_eq (actualOrthogonalAveraging hc₀).toPeriodicAveraging S₀ hS₀
      (invLoadOf (actualOrthogonalAveraging hc₀).toPeriodicAveraging U₀ P₀) w₀
      (fixedConstraint (actualOrthogonalAveraging hc₀).toPeriodicAveraging U₀)
      hCon₀ (hWeakOf U₀ P₀)
  have hU₁_norm := datum_proj_norm_le (actualOrthogonalAveraging hc₀).toPeriodicAveraging w₁
  have hCon₁_bd :
      ‖fixedConstraint (actualOrthogonalAveraging hc₀).toPeriodicAveraging U₁‖ ≤
        kCon * δ * ‖w₁‖ := by
    rw [← hkCon_eq]
    exact constraint_bound_of_pullback hh₀1 hh₁1 hp₀ hp₁
      (actualOrthogonalAveraging hc₀).toPeriodicAveraging
      hs₁.velocityInterior hs₁.incompressible hs₁.axialNormalization
      hδ0 hkAsq0 hkJ0 (norm_nonneg w₁) haPos ha2 ha1 haSq_bd haSq_ub hJ_bd
      (U₁ : periodicH1Graph hc₀) hU₁_fst hU₁_snd U₁.property hU₁_norm.1 hU₁_norm.2.1
  have hL_bd :
      ‖invLoadOf (actualOrthogonalAveraging hc₀).toPeriodicAveraging U₁ P₁ -
          invLoadOf (actualOrthogonalAveraging hc₀).toPeriodicAveraging U₀ P₀‖ ≤
        kWallOp * ‖(actualOrthogonalAveraging hc₀).toPeriodicAveraging.velocity‖ * δ +
          2 * kBulkOp * ‖(actualOrthogonalAveraging hc₀).toPeriodicAveraging.velocity‖ * δ *
            ‖w₁‖ := by
    rw [← hkWallOp_eq, ← hkBulkOp_eq]
    exact loadDiff_bound_of_pullback hh₀ hh₁ hh₀1 hp₀ hp₁ hs₀ hs₁ hPres₀ hFinTube₀ hFinFT₀
      hFinWall₀ U₀ P₀ hU₀_snd hP₀_ae U₁ P₁ hU₁_snd hP₁_ae hm₀ hMin₀ hBd2 hCw0 hδ0 hkAsq0
      hkJ0 (norm_nonneg w₁) hU₁_norm.2.1 hU₁_norm.2.2 haPos ha1 haSq_bd haSq_ub hJ_bd hWallPt
  have hContr := weakTraction_contraction_step
    (fun p ↦ S₀ p) hC_S0_pos hS0_bd (fun x y ↦ S₀.map_sub x y)
    hkWallOp0 hkBulkOp0 hkCon0
    (ContinuousLinearMap.opNorm_nonneg
      (actualOrthogonalAveraging hc₀).toPeriodicAveraging.velocity)
    hδ0 hδle w₀ w₁
    (invLoadOf (actualOrthogonalAveraging hc₀).toPeriodicAveraging U₀ P₀)
    (invLoadOf (actualOrthogonalAveraging hc₀).toPeriodicAveraging U₁ P₁)
    (fixedConstraint (actualOrthogonalAveraging hc₀).toPeriodicAveraging U₁)
    hw₀_eq hw₁_eq hw₀Norm_eq hkW_eq hkW0
    hkAbsorb_le hCon₁_bd hL_bd
  have hw₁_ub := hContr.1
  have hw_diff_bd := hContr.2
  have hDiff_norms := datum_proj_norm_le (actualOrthogonalAveraging hc₀).toPeriodicAveraging (w₁ - w₀)
  exact ⟨hU₁_norm.2.1.trans hw₁_ub, hU₁_norm.2.2.trans hw₁_ub,
    hDiff_norms.2.1.trans hw_diff_bd, hDiff_norms.2.2.trans hw_diff_bd⟩

private theorem tension_diff_of_bounds {L : ℝ} [Fact (0 < L)]
    {h₀ h₁ : AddCircle L → ℝ} {hc₀ : Continuous h₀}
    (hh₀ : ContDiff ℝ 2 (liftCircle L h₀)) (hh₁ : ContDiff ℝ 2 (liftCircle L h₁))
    (hh₀1 : ContDiff ℝ 1 (liftCircle L h₀)) (hh₁1 : ContDiff ℝ 1 (liftCircle L h₁))
    (hp₀ : ∀ z, 0 < h₀ z) (hp₁ : ∀ z, 0 < h₁ z)
    {u₀ : Velocity L} {p₀ : Pressure L} (hs₀ : ClassicalStokes 1 1 h₀ u₀ p₀)
    {u₁ : Velocity L} {p₁ : Pressure L} (hs₁ : ClassicalStokes 1 1 h₁ u₁ p₁)
    (hPres₀ : MeasurePreserving (periodicProjection L)
      (volume.restrict (fundamentalTube h₀)) (volume.restrict (tube h₀)))
    (hFinFT₀ : IsFiniteMeasure (volume.restrict (fundamentalTube h₀)))
    (U₀_jet U₁_jet : periodicH1Graph hc₀) (P₀_lp P₁_lp : PeriodicSourceLp h₀)
    (hU₀_snd : ∀ᵐ x ∂volume.restrict (fundamentalTube h₀),
      gradientOperator (liftField L (U₀_jet : PeriodicSobolevJet h₀).snd x) =
        fderivWithin ℝ (liftField L u₀) (liftedClosedTube h₀) x)
    (hP₀_ae : ⇑P₀_lp =ᵐ[volume.restrict (tube h₀)] p₀)
    (hU₁_snd : ∀ᵐ x ∂volume.restrict (fundamentalTube h₀),
      gradientOperator (liftField L (U₁_jet : PeriodicSobolevJet h₀).snd x) =
        fderivWithin ℝ (liftField L (u₁ ∘ relPeriodic h₁ h₀)) (liftedClosedTube h₀) x)
    (hP₁_ae : ⇑P₁_lp =ᵐ[volume.restrict (tube h₀)] (p₁ ∘ relPeriodic h₁ h₀))
    (ha2 : ContDiff ℝ 2 (radialRatio h₁ h₀)) (haPos : ∀ z, 0 < radialRatio h₁ h₀ z)
    {M₀ M₁ δ δ_max kAsq kJ w₀Norm kW_final C_tot : ℝ}
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hkAsq0 : 0 ≤ kAsq) (hkJ0 : 0 ≤ kJ)
    (hBd0 : ∀ z : ℝ, |liftCircle L h₀ z| ≤ M₀)
    (hBd1 : ∀ z : ℝ, |deriv (liftCircle L h₀) z| ≤ M₁)
    (hD0 : ∀ z, |liftCircle L h₁ z - liftCircle L h₀ z| ≤ δ)
    (hD1 : ∀ z, |deriv (liftCircle L h₁) z - deriv (liftCircle L h₀) z| ≤ δ)
    (haSq_bd : ∀ z, |radialRatio h₁ h₀ z ^ 2 - 1| ≤ kAsq * δ)
    (haSq_ub : ∀ z, radialRatio h₁ h₀ z ^ 2 ≤ 4)
    (hJ_bd : ∀ x ∈ fundamentalTube h₀,
      ‖inverseDifferential 1 (radialRatio h₁ h₀) x‖ ≤ 2 ∧
        ‖inverseDifferential 1 (radialRatio h₁ h₀) x - ContinuousLinearMap.id ℝ Cartesian‖ ≤ kJ * δ)
    (hU₁_snd_ub : ‖(U₁_jet : PeriodicSobolevJet h₀).snd‖ ≤ w₀Norm + kW_final * δ_max)
    (hP₁_ub : ‖P₁_lp‖ ≤ w₀Norm + kW_final * δ_max)
    (hdU_bd : ‖(U₁_jet : PeriodicSobolevJet h₀).snd - (U₀_jet : PeriodicSobolevJet h₀).snd‖ ≤ kW_final * δ)
    (hdP_bd : ‖P₁_lp - P₀_lp‖ ≤ kW_final * δ)
    (hC_eq : (L * Real.pi)⁻¹ *
        (((5 * kAsq + 2 * kJ) * (((volume.restrict (fundamentalTube h₀)).real univ) ^ (1 / 2 : ℝ)) *
            (w₀Norm + kW_final * δ_max) +
          3 * (((volume.restrict (fundamentalTube h₀)).real univ) ^ (1 / 2 : ℝ)) * kW_final) +
         2 * Real.pi * L * (1 + (M₀ + 1) * (2 * M₁ + 1))) = C_tot) :
    |tension 1 1 (fun _ ↦ h₁) (fun _ ↦ u₁) (fun _ ↦ p₁) 0 -
      tension 1 1 (fun _ ↦ h₀) (fun _ ↦ u₀) (fun _ ↦ p₀) 0| ≤ C_tot * δ := by
  have hL : (0 : ℝ) < L := Fact.out
  have hc₁ : Continuous h₁ := continuous_coinduced_dom.mpr hh₁1.continuous
  let V_FT : ℝ := ((volume.restrict (fundamentalTube h₀)).real univ) ^ (1 / 2 : ℝ)
  let kBulkT : ℝ := (5 * kAsq + 2 * kJ) * V_FT
  let kCapT : ℝ := 1 + (M₀ + 1) * (2 * M₁ + 1)
  have hT₁ := tension_eq_integral_fundamentalTube hh₁1 hp₁ hs₁
    (hasDerivAt_axialForce hc₁ hp₁ hh₁ hs₁)
  have hT₀ := tension_eq_integral_fundamentalTube hh₀1 hp₀ hs₀
    (hasDerivAt_axialForce hc₀ hp₀ hh₀ hs₀)
  have hCapDiff :
      |(∫ z in (0 : ℝ)..L, liftCircle L h₁ z / normalFactor (liftCircle L h₁) z) -
        (∫ z in (0 : ℝ)..L, liftCircle L h₀ z / normalFactor (liftCircle L h₀) z)| ≤
          L * kCapT * δ :=
    capillary_tension_diff_bound hh₀1 hh₁1 hδ0 hδ1 hBd0 hBd1 hD0 hD1
  have hBulkDiff :
      |(∫ y in fundamentalTube h₁, (axialStressColumn 1 h₁ u₁ p₁ y).ofLp 2) -
        (∫ x in fundamentalTube h₀, (axialStressColumn 1 h₀ u₀ p₀ x).ofLp 2)| ≤
          (kBulkT * (w₀Norm + kW_final * δ_max) + 3 * V_FT * kW_final) * δ := by
    have hBulkRaw := bulk_tension_diff_bound hh₀1 hh₁1 hp₀ hp₁ hs₁ hPres₀ hFinFT₀
      U₀_jet U₁_jet P₀_lp P₁_lp hU₀_snd hP₀_ae hU₁_snd hP₁_ae ha2 haPos hδ0 hkAsq0 hkJ0
      haSq_bd haSq_ub hJ_bd hU₁_snd_ub hP₁_ub hdU_bd hdP_bd
    refine hBulkRaw.trans_eq ?_
    dsimp only [kBulkT, V_FT]
    ring
  rw [hT₁, hT₀, ← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr (mul_pos hL Real.pi_pos))]
  have hEqS :
      (∫ y in fundamentalTube h₁, (axialStressColumn 1 h₁ u₁ p₁ y).ofLp 2) +
          2 * Real.pi * (∫ z in (0 : ℝ)..L, liftCircle L h₁ z / normalFactor (liftCircle L h₁) z) -
        ((∫ x in fundamentalTube h₀, (axialStressColumn 1 h₀ u₀ p₀ x).ofLp 2) +
          2 * Real.pi * (∫ z in (0 : ℝ)..L, liftCircle L h₀ z / normalFactor (liftCircle L h₀) z)) =
        ((∫ y in fundamentalTube h₁, (axialStressColumn 1 h₁ u₁ p₁ y).ofLp 2) -
          (∫ x in fundamentalTube h₀, (axialStressColumn 1 h₀ u₀ p₀ x).ofLp 2)) +
        (2 * Real.pi) *
          ((∫ z in (0 : ℝ)..L, liftCircle L h₁ z / normalFactor (liftCircle L h₁) z) -
            (∫ z in (0 : ℝ)..L, liftCircle L h₀ z / normalFactor (liftCircle L h₀) z)) := by ring
  have hAbsPi : |(2 * Real.pi) *
      ((∫ z in (0 : ℝ)..L, liftCircle L h₁ z / normalFactor (liftCircle L h₁) z) -
        (∫ z in (0 : ℝ)..L, liftCircle L h₀ z / normalFactor (liftCircle L h₀) z))| =
      2 * Real.pi * |(∫ z in (0 : ℝ)..L, liftCircle L h₁ z / normalFactor (liftCircle L h₁) z) -
        (∫ z in (0 : ℝ)..L, liftCircle L h₀ z / normalFactor (liftCircle L h₀) z)| := by
    rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
  have hDiffSum :
      |(∫ y in fundamentalTube h₁, (axialStressColumn 1 h₁ u₁ p₁ y).ofLp 2) +
          2 * Real.pi * (∫ z in (0 : ℝ)..L, liftCircle L h₁ z / normalFactor (liftCircle L h₁) z) -
        ((∫ x in fundamentalTube h₀, (axialStressColumn 1 h₀ u₀ p₀ x).ofLp 2) +
          2 * Real.pi * (∫ z in (0 : ℝ)..L, liftCircle L h₀ z / normalFactor (liftCircle L h₀) z))| ≤
        (kBulkT * (w₀Norm + kW_final * δ_max) + 3 * V_FT * kW_final + 2 * Real.pi * L * kCapT) * δ := by
    rw [hEqS]
    calc |((∫ y in fundamentalTube h₁, (axialStressColumn 1 h₁ u₁ p₁ y).ofLp 2) -
            (∫ x in fundamentalTube h₀, (axialStressColumn 1 h₀ u₀ p₀ x).ofLp 2)) +
          (2 * Real.pi) *
            ((∫ z in (0 : ℝ)..L, liftCircle L h₁ z / normalFactor (liftCircle L h₁) z) -
              (∫ z in (0 : ℝ)..L, liftCircle L h₀ z / normalFactor (liftCircle L h₀) z))|
        ≤ |(∫ y in fundamentalTube h₁, (axialStressColumn 1 h₁ u₁ p₁ y).ofLp 2) -
            (∫ x in fundamentalTube h₀, (axialStressColumn 1 h₀ u₀ p₀ x).ofLp 2)| +
          |(2 * Real.pi) *
            ((∫ z in (0 : ℝ)..L, liftCircle L h₁ z / normalFactor (liftCircle L h₁) z) -
              (∫ z in (0 : ℝ)..L, liftCircle L h₀ z / normalFactor (liftCircle L h₀) z))| :=
          abs_add_le _ _
      _ = |(∫ y in fundamentalTube h₁, (axialStressColumn 1 h₁ u₁ p₁ y).ofLp 2) -
            (∫ x in fundamentalTube h₀, (axialStressColumn 1 h₀ u₀ p₀ x).ofLp 2)| +
          2 * Real.pi * |(∫ z in (0 : ℝ)..L, liftCircle L h₁ z / normalFactor (liftCircle L h₁) z) -
            (∫ z in (0 : ℝ)..L, liftCircle L h₀ z / normalFactor (liftCircle L h₀) z)| := by
          rw [hAbsPi]
      _ ≤ (kBulkT * (w₀Norm + kW_final * δ_max) + 3 * V_FT * kW_final) * δ +
            2 * Real.pi * (L * kCapT * δ) := by gcongr
      _ = (kBulkT * (w₀Norm + kW_final * δ_max) + 3 * V_FT * kW_final + 2 * Real.pi * L * kCapT) * δ := by ring
  calc (L * Real.pi)⁻¹ *
        |(∫ y in fundamentalTube h₁, (axialStressColumn 1 h₁ u₁ p₁ y).ofLp 2) +
            2 * Real.pi * (∫ z in (0 : ℝ)..L, liftCircle L h₁ z / normalFactor (liftCircle L h₁) z) -
          ((∫ x in fundamentalTube h₀, (axialStressColumn 1 h₀ u₀ p₀ x).ofLp 2) +
            2 * Real.pi * (∫ z in (0 : ℝ)..L, liftCircle L h₀ z / normalFactor (liftCircle L h₀) z))|
      ≤ (L * Real.pi)⁻¹ *
          ((kBulkT * (w₀Norm + kW_final * δ_max) + 3 * V_FT * kW_final + 2 * Real.pi * L * kCapT) * δ) :=
          mul_le_mul_of_nonneg_left hDiffSum (by positivity)
    _ = C_tot * δ := by rw [← hC_eq]; dsimp only [kBulkT, kCapT, V_FT]; ring

private theorem tension_lip_at_fiber {L : ℝ} [Fact (0 < L)]
    {h₀ : AddCircle L → ℝ} (hh₀ : ContDiff ℝ 2 (liftCircle L h₀)) (hp₀ : ∀ z, 0 < h₀ z)
    {u₀ : Velocity L} {p₀ : Pressure L} (hs₀ : ClassicalStokes 1 1 h₀ u₀ p₀) :
    ∃ C δ_max : ℝ, 0 ≤ C ∧ 0 < δ_max ∧
      ∀ {h₁ : AddCircle L → ℝ} {u₁ : Velocity L} {p₁ : Pressure L},
        ContDiff ℝ 2 (liftCircle L h₁) → (∀ z, 0 < h₁ z) → ClassicalStokes 1 1 h₁ u₁ p₁ →
        ∀ {δ : ℝ}, 0 ≤ δ → δ ≤ δ_max →
          (∀ z, |liftCircle L h₁ z - liftCircle L h₀ z| ≤ δ) →
          (∀ z, |deriv (liftCircle L h₁) z - deriv (liftCircle L h₀) z| ≤ δ) →
          (∀ z, |deriv (deriv (liftCircle L h₁)) z - deriv (deriv (liftCircle L h₀)) z| ≤ δ) →
          |tension 1 1 (fun _ ↦ h₁) (fun _ ↦ u₁) (fun _ ↦ p₁) 0 -
            tension 1 1 (fun _ ↦ h₀) (fun _ ↦ u₀) (fun _ ↦ p₀) 0| ≤ C * δ := by
  have hL : (0 : ℝ) < L := Fact.out
  have hcL₀ : Continuous (liftCircle L h₀) := hh₀.continuous
  have hc₀ : Continuous h₀ := continuous_coinduced_dom.mpr hcL₀
  have hh₀1 : ContDiff ℝ 1 (liftCircle L h₀) := hh₀.of_le (by norm_num)
  have hd1₀ : Continuous (deriv (liftCircle L h₀)) := hh₀1.continuous_deriv_one
  have hd2₀ : Continuous (deriv (deriv (liftCircle L h₀))) :=
    (contDiff_succ_iff_deriv (n := 1)).mp hh₀ |>.2.2.continuous_deriv_one
  obtain ⟨zm, _, hzm⟩ := isCompact_univ.exists_isMinOn univ_nonempty hc₀.continuousOn
  let m₀ : ℝ := h₀ zm
  have hm₀ : 0 < m₀ := hp₀ zm
  have hMin₀ : ∀ z : ℝ, m₀ ≤ liftCircle L h₀ z := fun z ↦ hzm (mem_univ _)
  obtain ⟨z0M, _, hz0M⟩ := isCompact_univ.exists_isMaxOn univ_nonempty hc₀.continuousOn
  obtain ⟨z1M, _, hz1M⟩ := isCompact_Icc.exists_isMaxOn ⟨0, le_rfl, hL.le⟩ hd1₀.abs.continuousOn
  obtain ⟨z2M, _, hz2M⟩ := isCompact_Icc.exists_isMaxOn ⟨0, le_rfl, hL.le⟩ hd2₀.abs.continuousOn
  let M₀ : ℝ := max (h₀ z0M) 0
  let M₁ : ℝ := max |deriv (liftCircle L h₀) z1M| 0
  let M₂ : ℝ := max |deriv (deriv (liftCircle L h₀)) z2M| 0
  have hM0_nn : 0 ≤ M₀ := le_max_right _ _
  have hM1_nn : 0 ≤ M₁ := le_max_right _ _
  have hM2_nn : 0 ≤ M₂ := le_max_right _ _
  have hBd0 : ∀ z : ℝ, |liftCircle L h₀ z| ≤ M₀ := fun z ↦ by
    change |h₀ (z : AddCircle L)| ≤ M₀
    rw [abs_of_pos (hp₀ _)]
    exact (hz0M (mem_univ _)).trans (le_max_left _ _)
  have hBd1 : ∀ z : ℝ, |deriv (liftCircle L h₀) z| ≤ M₁ := fun z ↦ by
    obtain ⟨y, hy, hEq⟩ := periodic_range_eq_Icc hL (periodic_deriv (liftCircle_periodic h₀)) z
    rw [hEq]
    exact (hz1M hy).trans (le_max_left _ _)
  have hBd2 : ∀ z : ℝ, |deriv (deriv (liftCircle L h₀)) z| ≤ M₂ := fun z ↦ by
    obtain ⟨y, hy, hEq⟩ := periodic_range_eq_Icc hL
      (periodic_deriv (periodic_deriv (liftCircle_periodic h₀))) z
    rw [hEq]
    exact (hz2M hy).trans (le_max_left _ _)
  obtain ⟨R₀, hR₀Pos, hFTSub⟩ := fundamentalTube_subset_closedBall hc₀
  let A₀ := (actualOrthogonalAveraging hc₀).toPeriodicAveraging
  let T₀ := periodicWallTrace hc₀ hh₀1 hp₀
  obtain ⟨S₀, hS₀⟩ := exists_periodicWeakTractionInverse A₀ one_pos hp₀ hh₀
    (periodicKorn_of_orthogonalAveraging (actualOrthogonalAveraging hc₀) hp₀ hh₀)
    (periodicViscousForm_actualAveraging hc₀ 1)
  obtain ⟨C_S0, hC_S0_pos, hS0_bd⟩ := exists_periodicInverse_bound A₀ S₀
  have hPres₀ := measurePreserving_periodicProjection_tube hc₀
  have hFinTube₀ : IsFiniteMeasure (volume.restrict (tube h₀)) :=
    isFiniteMeasure_restrict_periodicTube hc₀
  have hFinFT₀ : IsFiniteMeasure (volume.restrict (fundamentalTube h₀)) := ⟨by
    have hFin := hFinTube₀.measure_univ_lt_top
    rwa [← hPres₀.map_eq, Measure.map_apply hPres₀.measurable MeasurableSet.univ,
      Set.preimage_univ] at hFin⟩
  have hFinWall₀ : IsFiniteMeasure (periodicWallMeasure h₀) :=
    isFiniteMeasure_periodicWallMeasure hh₀1 hp₀
  let V_FT : ℝ := ((volume.restrict (fundamentalTube h₀)).real univ) ^ (1 / 2 : ℝ)
  let V_W : ℝ := ((periodicWallMeasure h₀).real univ) ^ (1 / 2 : ℝ)
  have hVFT0 : 0 ≤ V_FT := Real.rpow_nonneg MeasureTheory.measureReal_nonneg _
  have hVW0 : 0 ≤ V_W := Real.rpow_nonneg MeasureTheory.measureReal_nonneg _
  -- Base embedding of `(u₀, p₀)` into `fixedVelocity A₀ × FixedDatum A₀`
  obtain ⟨U₀, P₀, hU₀_fst, hU₀_snd, hP₀_ae⟩ := base_stokes_equivariant hh₀ hp₀ hs₀
  let U₀_jet : periodicH1Graph hc₀ := (U₀ : periodicH1Graph hc₀)
  let P₀_lp : PeriodicSourceLp h₀ := (P₀ : PeriodicSourceLp h₀)
  have hCon₀ : fixedConstraint A₀ U₀ = 0 :=
    fixedConstraint_base_zero hh₀1 hp₀ A₀ hs₀.velocityInterior hs₀.incompressible
      hs₀.axialNormalization U₀_jet hU₀_fst hU₀_snd U₀.property
  let w₀ : fixedVelocity A₀ × FixedDatum A₀ := (U₀, WithLp.toLp 2 (P₀, (0 : ℝ)))
  -- Constants for perturbation estimates
  let kRatio : ℝ := 1 / m₀ + (M₀ + M₁) / m₀ ^ 2
  have hkRatio0 : 0 ≤ kRatio := by positivity
  let kAsq : ℝ := 5 / (2 * m₀)
  have hkAsq0 : 0 ≤ kAsq := by positivity
  let kJ : ℝ := 4 * (1 + R₀) * kRatio
  have hkJ0 : 0 ≤ kJ := by positivity
  obtain ⟨Cw, hCw0, hWallBound⟩ := capillary_wall_perturbation_bound hp₀ hm₀ hM0_nn hM1_nn hM2_nn
    hMin₀ hBd0 hBd1 hBd2
  -- Combine bulk, constraint, and capillary perturbation bounds
  let kBulkOp : ℝ :=
    kAsq * 4 * 2 * (2 + 4 * 2) + (2 + 4 * 2) * kJ + 4 * kJ
  let kWallOp : ℝ := Cw * V_W * ‖T₀.trace‖
  let kCon : ℝ := 3 * kJ + kAsq * V_FT
  let kAbsorb : ℝ := C_S0 * (2 * kBulkOp * ‖A₀.velocity‖ + kCon)
  have hkBulkOp0 : 0 ≤ kBulkOp := by positivity
  have hkCon0 : 0 ≤ kCon := by positivity
  have hkAbsorb0 : 0 ≤ kAbsorb :=
    mul_nonneg hC_S0_pos.le (add_nonneg (mul_nonneg (mul_nonneg zero_le_two hkBulkOp0)
      (ContinuousLinearMap.opNorm_nonneg A₀.velocity)) hkCon0)
  let δ_max : ℝ := min (m₀ / 2) (min 1 (min (1 / (4 * (1 + R₀) * kRatio + 1))
    (1 / (2 * (kAbsorb + 1)))))
  have hδmaxPos : 0 < δ_max :=
    lt_min (half_pos hm₀) (lt_min one_pos (lt_min (by positivity) (div_pos one_pos (by linarith))))
  -- Constant for final tension bound:
  let kW_final : ℝ := 2 * C_S0 * (kWallOp * ‖A₀.velocity‖ + (2 * kBulkOp * ‖A₀.velocity‖ + kCon) * ‖w₀‖)
  let kBulkT : ℝ := (5 * kAsq + 2 * kJ) * V_FT
  let kCapT : ℝ := 1 + (M₀ + 1) * (2 * M₁ + 1)
  let C_tot : ℝ := (L * Real.pi)⁻¹ *
    (kBulkT * (‖w₀‖ + kW_final * δ_max) + 3 * V_FT * kW_final + 2 * Real.pi * L * kCapT)
  have hkWallOp0 : 0 ≤ kWallOp := mul_nonneg (mul_nonneg hCw0 hVW0) (ContinuousLinearMap.opNorm_nonneg T₀.trace)
  have hkW_final0 : 0 ≤ kW_final :=
    mul_nonneg (mul_nonneg zero_le_two hC_S0_pos.le)
      (add_nonneg (mul_nonneg hkWallOp0 (ContinuousLinearMap.opNorm_nonneg A₀.velocity))
        (mul_nonneg (add_nonneg (mul_nonneg (mul_nonneg zero_le_two hkBulkOp0)
          (ContinuousLinearMap.opNorm_nonneg A₀.velocity)) hkCon0) (norm_nonneg w₀)))
  have hCtot0 : 0 ≤ C_tot :=
    mul_nonneg (inv_nonneg.mpr (mul_nonneg hL.le Real.pi_pos.le))
      (add_nonneg
        (add_nonneg (mul_nonneg (mul_nonneg (add_nonneg (mul_nonneg (by norm_num) hkAsq0)
          (mul_nonneg zero_le_two hkJ0)) hVFT0)
          (add_nonneg (norm_nonneg w₀) (mul_nonneg hkW_final0 hδmaxPos.le)))
          (mul_nonneg (mul_nonneg (by norm_num) hVFT0) hkW_final0))
        (mul_nonneg (mul_nonneg (mul_nonneg zero_le_two Real.pi_pos.le) hL.le)
          (add_nonneg zero_le_one (mul_nonneg (by linarith [hM0_nn]) (by linarith [hM1_nn])))))
  refine ⟨C_tot, δ_max, hCtot0, hδmaxPos, ?_⟩
  intro h₁ u₁ p₁ hh₁ hp₁ hs₁ δ hδ0 hδle hD0 hD1 hD2
  have hh₁1 : ContDiff ℝ 1 (liftCircle L h₁) := hh₁.of_le (by norm_num)
  have hδm : δ ≤ min (m₀ / 2) 1 :=
    le_min (hδle.trans (min_le_left _ _)) (hδle.trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hδ_J : 2 * (1 + R₀) * (kRatio * δ) ≤ 1 / 2 := by
    have hLe3 := hδle.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
    have hPos : 0 < 4 * (1 + R₀) * kRatio + 1 := by positivity
    have hMul := mul_le_mul_of_nonneg_left hLe3 hPos.le
    rw [mul_div_cancel₀ _ hPos.ne'] at hMul
    nlinarith
  have hδ_Abs : kAbsorb * δ ≤ 1 / 2 := by
    have hLe4 := hδle.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
    have hPos : 0 < 2 * (kAbsorb + 1) := by linarith
    have hMul := mul_le_mul_of_nonneg_left hLe4 hPos.le
    rw [mul_div_cancel₀ _ hPos.ne'] at hMul
    calc kAbsorb * δ
        ≤ (kAbsorb + 1) * δ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hδ0
      _ = (2 * (kAbsorb + 1) * δ) / 2 := by ring
      _ ≤ 1 / 2 := div_le_div_of_nonneg_right hMul zero_le_two
  let a := radialRatio h₁ h₀
  have haPos : ∀ z, 0 < a z := radialRatio_pos hp₁ hp₀
  have ha2 : ContDiff ℝ 2 a := radialRatio_contDiff hh₁ hh₀ hp₀
  obtain ⟨U₁, P₁, hU₁_fst, hU₁_snd, hP₁_ae⟩ :=
    pullback_stokes_equivariant hh₀ hh₁ hp₀ hp₁ hs₁
  let U₁_jet : periodicH1Graph hc₀ := (U₁ : periodicH1Graph hc₀)
  let P₁_lp : PeriodicSourceLp h₀ := (P₁ : PeriodicSourceLp h₀)
  obtain ⟨haSq_bd, haSq_ub, hJ_bd⟩ :=
    radialRatio_jacobian_bounds hh₀1 hh₁1 hp₀ hp₁ hm₀ hM0_nn hM1_nn hMin₀ hBd0 hBd1
      hR₀Pos hFTSub hδ0 hδm hδ_J hD0 hD1
  have hWallPt : ∀ p : ℝ × ℝ,
      ‖((liftCircle L h₁ p.2 * normalFactor (liftCircle L h₁) p.2) /
          (liftCircle L h₀ p.2 * normalFactor (liftCircle L h₀) p.2)) •
          capillaryLoad 1 h₁ (periodicWallPoint h₁ p) -
          capillaryLoad 1 h₀ (periodicWallPoint h₀ p)‖ ≤ Cw * δ := fun p ↦ by
    have hRat0 : ((liftCircle L h₀ p.2 * normalFactor (liftCircle L h₀) p.2) /
        (liftCircle L h₀ p.2 * normalFactor (liftCircle L h₀) p.2)) = 1 :=
      div_self (mul_pos (hp₀ _) (normalFactor_pos _ _)).ne'
    have hWB := hWallBound hh₁ hp₁ hδ0 hδm hD0 hD1 hD2 p
    simpa only [hRat0, one_smul] using hWB
  obtain ⟨hU₁_snd_ub, hP₁_ub, hdU_bd, hdP_bd⟩ :=
    perturbation_state_diff_bound hh₀ hh₁ hh₀1 hp₀ hp₁ hs₀ hs₁ hPres₀ hFinTube₀ hFinFT₀ hFinWall₀
      U₀ P₀ hU₀_snd hP₀_ae hCon₀ U₁ P₁ hU₁_fst hU₁_snd hP₁_ae S₀ hS₀ hC_S0_pos hS0_bd
      hm₀ hMin₀ hBd2 hCw0 hkAsq0 hkJ0 hδ0 hδle haPos ha2 haSq_bd haSq_ub hJ_bd hWallPt
      rfl rfl rfl rfl rfl hδ_Abs
  exact tension_diff_of_bounds hh₀ hh₁ hh₀1 hh₁1 hp₀ hp₁ hs₀ hs₁ hPres₀ hFinFT₀
    U₀_jet U₁_jet P₀_lp P₁_lp hU₀_snd hP₀_ae hU₁_snd hP₁_ae ha2 haPos
    hδ0 (hδm.trans (min_le_right _ _)) hkAsq0 hkJ0 hBd0 hBd1 hD0 hD1
    haSq_bd haSq_ub hJ_bd hU₁_snd_ub hP₁_ub hdU_bd hdP_bd rfl

end PullbackContinuity

theorem continuousOn_tension {L : ℝ} [Fact (0 < L)]
    {D : Set ℝ} {α : ℝ}
    {h : ℝ → AddCircle L → ℝ} {u : ℝ → Velocity L} {π : ℝ → Pressure L}
    (hReg : HasGraphTimeRegularity D α h)
    (hPos : ∀ t ∈ D, ∀ z, 0 < h t z)
    (hStokes : ∀ t ∈ D, ClassicalStokes 1 1 (h t) (u t) (π t)) :
    ContinuousOn (tension 1 1 h u π) D := by
  obtain ⟨_, values₂, _, _, hCont₂, _, hEq, _⟩ := hReg
  have hv₂ (t : ℝ) (ht : t ∈ D) : ContDiff ℝ 2 (liftCircle L (h t)) := by
    have hFun : (values₂ t).1.val = h t := (hEq t ht).2
    have hCD : ContDiff ℝ 2 (liftCircle L (values₂ t).1.val) :=
      (values₂ t).1.property.1.of_le (by norm_num)
    simpa only [hFun] using hCD
  rw [Metric.continuousOn_iff]
  intro t₀ ht₀ ε hε
  obtain ⟨C, δ_max, hC0, hδmax, hLip⟩ :=
    tension_lip_at_fiber (hv₂ t₀ ht₀) (hPos t₀ ht₀) (hStokes t₀ ht₀)
  let η : ℝ := min δ_max (ε / (2 * (C + 1)))
  have hη : 0 < η := lt_min hδmax (div_pos hε (by positivity))
  obtain ⟨δ₀, hδ₀, hClose⟩ := Metric.continuousOn_iff.mp hCont₂ t₀ ht₀ η hη
  refine ⟨δ₀, hδ₀, fun t ht hDist ↦ ?_⟩
  have hd_lt : dist (values₂ t) (values₂ t₀) < η := hClose t ht hDist
  have hJet (j : ℕ) (hj : j ≤ 2) (z : ℝ) :
      |circleJet L j (h t) z - circleJet L j (h t₀) z| ≤ dist (values₂ t) (values₂ t₀) := by
    have hF1 : (values₂ t).1.val = h t := (hEq t ht).2
    have hF0 : (values₂ t₀).1.val = h t₀ := (hEq t₀ ht₀).2
    have hLe := dist_circleJet_le_dist_holderProfile hj (values₂ t).1 (values₂ t₀).1 z
    rw [hF1, hF0, Real.dist_eq] at hLe
    exact hLe
  have hBound := hLip (hv₂ t ht) (hPos t ht) (hStokes t ht)
    (dist_nonneg : 0 ≤ dist (values₂ t) (values₂ t₀))
    (hd_lt.le.trans (min_le_left _ _))
    (fun z ↦ by simpa [circleJet] using hJet 0 (by norm_num) z)
    (fun z ↦ by simpa [circleJet] using hJet 1 (by norm_num) z)
    (fun z ↦ by simpa [circleJet, iteratedDeriv_succ] using hJet 2 (by norm_num) z)
  have hT_eq (s : ℝ) :
      tension 1 1 h u π s = tension 1 1 (fun _ ↦ h s) (fun _ ↦ u s) (fun _ ↦ π s) 0 := rfl
  rw [Real.dist_eq, hT_eq t, hT_eq t₀]
  calc |tension 1 1 (fun _ ↦ h t) (fun _ ↦ u t) (fun _ ↦ π t) 0 -
          tension 1 1 (fun _ ↦ h t₀) (fun _ ↦ u t₀) (fun _ ↦ π t₀) 0|
      ≤ C * dist (values₂ t) (values₂ t₀) := hBound
    _ ≤ (C + 1) * dist (values₂ t) (values₂ t₀) :=
        mul_le_mul_of_nonneg_right (by linarith) dist_nonneg
    _ < (C + 1) * η := mul_lt_mul_of_pos_left hd_lt (by positivity)
    _ ≤ (C + 1) * (ε / (2 * (C + 1))) :=
        mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
    _ = ε / 2 := by field_simp [(by positivity : C + 1 ≠ 0)]
    _ < ε := half_lt_self hε

end

end DropFormation.Manuscript.AppF.Lemma04TensionContinuity
