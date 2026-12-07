import DropFormation.Manuscript.AppA.Lemma03PhysicalH1
import DropFormation.Manuscript.AppB.Lemma01TensorAverage
import DropFormation.Manuscript.AppB.Lemma01VectorPairing
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

/-!
# Orthogonal pullback of the weak Cartesian derivative

An orthogonal map of the unit slab preserves its restricted volume. Pulling
back a vector field conjugates its weak derivative. Weak derivative
uniqueness identifies that conjugation almost everywhere for equivariant
fields.
-/

namespace DropFormation.Manuscript.AppB.Lemma01WeakDerivativeAction

open Filter MeasureTheory Set
open AppA.Lemma03LocalMollify AppA.Lemma03PhysicalH1
open Lemma01TensorAverage Lemma01VectorAverage Lemma01VectorPairing
open ScreenedPressureSlab (unitSlab)
open scoped ContDiff

noncomputable section

private theorem integral_vectorPull {h : ℝ → ℝ} {a : ℝ}
    (A : Cartesian ≃ₗᵢ[ℝ] Cartesian) (hD : MeasurableSet (unitSlab h a))
    (hA : ∀ x, A x ∈ unitSlab h a ↔ x ∈ unitSlab h a) (f : Cartesian → Cartesian) :
    (∫ x in unitSlab h a, vectorPull A f x) = A.symm (∫ x in unitSlab h a, f x) := by
  have hMeasure := measurePreserving_unitSlab_restrict A hD hA
  calc
    _ = A.symm (∫ x in unitSlab h a, f (A x)) :=
      A.symm.toLinearIsometry.integral_comp_comm _
    _ = _ := congrArg A.symm (hMeasure.integral_comp A.toHomeomorph.measurableEmbedding f)

/-- Pulling back a vector field conjugates its weak derivative on the slab. -/
theorem weakDerivative_vectorPull {h : ℝ → ℝ} {a : ℝ}
    (A : Cartesian ≃ₗᵢ[ℝ] Cartesian) (hD : MeasurableSet (unitSlab h a))
    (hA : ∀ x, A x ∈ unitSlab h a ↔ x ∈ unitSlab h a)
    {u : Cartesian → Cartesian} {D : Cartesian → Tensor}
    (hu : WeakDerivative volume (unitSlab h a) u D) :
    WeakDerivative volume (unitSlab h a) (vectorPull A u)
      (fun x => tensorConjugation A (D (A x))) := by
  intro e φ hφ hφc hφs
  let ψ : Cartesian → ℝ := φ ∘ A.symm
  have hψ : ContDiff ℝ (⊤ : ℕ∞) ψ := hφ.comp A.symm.toContinuousLinearEquiv.contDiff
  have hψc : HasCompactSupport ψ := hφc.comp_homeomorph A.symm.toHomeomorph
  have hψs : tsupport ψ ⊆ unitSlab h a := by
    rw [show ψ = φ ∘ A.symm.toHomeomorph from rfl, tsupport_comp_eq_preimage φ A.symm.toHomeomorph]
    intro y hy
    have hInside := (hA (A.symm y)).2 (hφs hy)
    simpa only [LinearIsometryEquiv.apply_symm_apply] using hInside
  have hψA (x : Cartesian) : ψ (A x) = φ x := congrArg φ (A.symm_apply_apply x)
  have hCompose : ψ ∘ A = φ := funext hψA
  have hChain (x : Cartesian) : fderiv ℝ φ x e = fderiv ℝ ψ (A x) (A e) := by
    have hDeriv := (((hψ.differentiable (by simp) (A x)).hasFDerivAt).comp x
      A.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt)
    change HasFDerivAt (ψ ∘ A) _ x at hDeriv
    rw [hCompose] at hDeriv
    exact congrArg (fun F : Cartesian →L[ℝ] ℝ => F e) hDeriv.fderiv
  calc
    (∫ x in unitSlab h a, fderiv ℝ φ x e • vectorPull A u x) =
        ∫ x in unitSlab h a, vectorPull A (fun y => fderiv ℝ ψ y (A e) • u y) x := by
      apply integral_congr_ae
      apply Eventually.of_forall
      intro x
      simp only [hChain, vectorPull, map_smul]
    _ = A.symm (∫ y in unitSlab h a, fderiv ℝ ψ y (A e) • u y) :=
      integral_vectorPull A hD hA _
    _ = -(A.symm (∫ y in unitSlab h a, ψ y • D y (A e))) := by
      rw [hu (A e) ψ hψ hψc hψs, map_neg]
    _ = -(∫ x in unitSlab h a, vectorPull A (fun y => ψ y • D y (A e)) x) := by
      rw [integral_vectorPull A hD hA _]
    _ = -(∫ x in unitSlab h a, φ x • tensorConjugation A (D (A x)) e) := by
      congr 1
      apply integral_congr_ae
      apply Eventually.of_forall
      intro x
      simp only [vectorPull, hψA, map_smul, tensorConjugation_apply]

private theorem weakDerivative_apply_ae_eq {U : Set Cartesian} (hU : IsOpen U)
    {u : Cartesian → Cartesian} {D E : Cartesian → Tensor}
    (huD : WeakDerivative volume U u D) (huE : WeakDerivative volume U u E)
    (hD : MemLp D 2 (volume.restrict U)) (hE : MemLp E 2 (volume.restrict U))
    (e : Cartesian) : (fun x => D x e) =ᵐ[volume.restrict U] fun x => E x e := by
  let ν := volume.restrict U
  have hDe : MemLp (fun x => D x e) 2 ν := (ContinuousLinearMap.apply ℝ Cartesian e).comp_memLp' hD
  have hEe : MemLp (fun x => E x e) 2 ν := (ContinuousLinearMap.apply ℝ Cartesian e).comp_memLp' hE
  have hLoc : LocallyIntegrableOn (fun x => D x e - E x e) U volume :=
    locallyIntegrableOn_of_locallyIntegrable_restrict ((hDe.sub hEe).locallyIntegrable (by norm_num))
  have hZero : ∀ᵐ x ∂(volume : Measure Cartesian), x ∈ U → D x e - E x e = 0 := by
    apply hU.ae_eq_zero_of_integral_contDiff_smul_eq_zero hLoc
    intro ψ hψ hψc hψs
    have hψ₂ : MemLp ψ 2 ν := hψ.continuous.memLp_of_hasCompactSupport hψc
    have hDi : Integrable (fun x => ψ x • D x e) ν := memLp_one_iff_integrable.mp (hDe.smul hψ₂)
    have hEi : Integrable (fun x => ψ x • E x e) ν := memLp_one_iff_integrable.mp (hEe.smul hψ₂)
    have hOutside (x : Cartesian) (hx : x ∉ U) : ψ x • (D x e - E x e) = 0 := by
      rw [image_eq_zero_of_notMem_tsupport (fun hp => hx (hψs hp)), zero_smul]
    have hPair : (∫ x in U, ψ x • D x e) = ∫ x in U, ψ x • E x e :=
      neg_injective ((huD e ψ hψ hψc hψs).symm.trans (huE e ψ hψ hψc hψs))
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hOutside]
    simp_rw [smul_sub]
    rw [integral_sub hDi hEi, hPair, sub_self]
  apply (ae_restrict_iff' hU.measurableSet).mpr
  filter_upwards [hZero] with x hx hInside
  exact sub_eq_zero.mp (hx hInside)

/-- Two square-integrable weak derivatives of the same field agree almost everywhere. -/
theorem weakDerivative_ae_eq {U : Set Cartesian} (hU : IsOpen U)
    {u : Cartesian → Cartesian} {D E : Cartesian → Tensor}
    (huD : WeakDerivative volume U u D) (huE : WeakDerivative volume U u E)
    (hD : MemLp D 2 (volume.restrict U)) (hE : MemLp E 2 (volume.restrict U)) :
    D =ᵐ[volume.restrict U] E := by
  have hAxis (j : Fin 3) : (fun x => D x (EuclideanSpace.single j 1)) =ᵐ[volume.restrict U]
      fun x => E x (EuclideanSpace.single j 1) :=
    weakDerivative_apply_ae_eq hU huD huE hD hE (EuclideanSpace.single j 1)
  filter_upwards [eventually_all.2 hAxis] with x hx
  apply ContinuousLinearMap.ext
  intro y
  have hy : (∑ j : Fin 3, y j • EuclideanSpace.single j 1) = y := by
    simpa only [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply] using
      (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr y
  rw [← hy, map_sum, map_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [map_smul, map_smul, hx j]

/-- The weak derivative of an almost-everywhere equivariant field is invariant under tensor pullback. -/
theorem tensorPull_ae_eq_of_ae_equivariant {h : ℝ → ℝ} {a : ℝ}
    (A : Cartesian ≃ₗᵢ[ℝ] Cartesian) (hOpen : IsOpen (unitSlab h a))
    (hA : ∀ x, A x ∈ unitSlab h a ↔ x ∈ unitSlab h a)
    {u : Cartesian → Cartesian} {D : Cartesian → Tensor}
    (hu : WeakDerivative volume (unitSlab h a) u D)
    (hD : MemLp D 2 (volume.restrict (unitSlab h a)))
    (hEquivariant : ∀ᵐ x ∂volume.restrict (unitSlab h a), u (A x) = A (u x)) :
    (fun x => tensorConjugation A (D (A x))) =ᵐ[volume.restrict (unitSlab h a)] D := by
  have hValue : vectorPull A u =ᵐ[volume.restrict (unitSlab h a)] u := by
    filter_upwards [hEquivariant] with x hx
    rw [vectorPull, hx, LinearIsometryEquiv.symm_apply_apply]
  have hPull := weakDerivative_vectorPull A hOpen.measurableSet hA hu
  have hWeak := weakDerivative_congr hPull hValue Filter.EventuallyEq.rfl
  have hComp := hD.comp_measurePreserving (measurePreserving_unitSlab_restrict A hOpen.measurableSet hA)
  have hPulledLp : MemLp (fun x => tensorConjugation A (D (A x))) 2
      (volume.restrict (unitSlab h a)) :=
    (tensorConjugation A).toContinuousLinearMap.comp_memLp' hComp
  exact weakDerivative_ae_eq hOpen hWeak hu hPulledLp hD

/-- Pointwise equivariance also makes the weak derivative invariant under pullback. -/
theorem tensorPull_ae_eq_of_equivariant {h : ℝ → ℝ} {a : ℝ}
    (A : Cartesian ≃ₗᵢ[ℝ] Cartesian) (hOpen : IsOpen (unitSlab h a))
    (hA : ∀ x, A x ∈ unitSlab h a ↔ x ∈ unitSlab h a)
    {u : Cartesian → Cartesian} {D : Cartesian → Tensor}
    (hu : WeakDerivative volume (unitSlab h a) u D)
    (hD : MemLp D 2 (volume.restrict (unitSlab h a)))
    (hEquivariant : ∀ x ∈ unitSlab h a, u (A x) = A (u x)) :
    (fun x => tensorConjugation A (D (A x))) =ᵐ[volume.restrict (unitSlab h a)] D :=
  tensorPull_ae_eq_of_ae_equivariant A hOpen hA hu hD
    ((ae_restrict_mem hOpen.measurableSet).mono hEquivariant)

end

end DropFormation.Manuscript.AppB.Lemma01WeakDerivativeAction
