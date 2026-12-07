import DropFormation.Manuscript.AppB.Lemma01PhysicalPressure
import DropFormation.Manuscript.AppB.Lemma01SymmetricRepresentative

/-!
# Averaging the weak traction law of a symmetric solution

The almost-everywhere symmetries of the velocity and pressure suffice.
A symmetric velocity representative preserves the weak derivative, and the
scalar pressure is invariant under reflection on the same slab measure.
-/

namespace DropFormation.Manuscript.AppB.Lemma01SymmetricWeakLaw

open Bornology Filter MeasureTheory Set
open AppA.Lemma02SlabSymmetry AppA.Lemma03LocalMollify AppA.Lemma03PhysicalH1
open Lemma01OrthogonalAction Lemma01PhysicalPressure Lemma01PolarAverage Lemma01PressureClosure
open Lemma01SymmetricRepresentative Lemma01TensorAverage Lemma01VectorAverage Lemma01WeakSymmetry
open ScreenedPressureSlab

set_option maxHeartbeats 900000 in
/-- The symmetric law for a weak jet gives the averaged law on all end-supported tests. -/
theorem weakIdentity_of_slabSymmetric {h : ℝ → ℝ}
    {u F g : Cartesian → Cartesian} {D Φ : Cartesian → Tensor} {p : Cartesian → ℝ}
    (hOpen : IsOpen (unitSlab h 1)) (hBound : IsBounded (unitSlab h 1))
    (hu : WeakDerivative volume (unitSlab h 1) u D) (hU₂ : MemLp u 2 (volume.restrict (unitSlab h 1)))
    (hD : MemLp D 2 (volume.restrict (unitSlab h 1))) (hp : MemLp p 2 (volume.restrict (unitSlab h 1)))
    (hSym : SlabSymmetric h 1 u)
    (hpRot : ∀ θ : Real.Angle, (fun x => p (rotation θ x)) =ᵐ[volume.restrict (unitSlab h 1)] p)
    (hΦ : ContinuousOn Φ (unitSlab h 1)) (hΦ₂ : MemLp Φ 2 (volume.restrict (unitSlab h 1)))
    (hF₂ : MemLp F 2 (volume.restrict (unitSlab h 1)))
    (hg : ∀ z ∈ Ioo (-1 : ℝ) 1, Continuous (fun θ => g (wallPoint h θ z)))
    (hLaw : ∀ v : Cartesian → Cartesian, ContDiff ℝ 1 v → AxiallySupportedTest v →
      CartesianAxisymmetricOn (unitSlab h 1) v →
      (∀ x ∈ unitSlab h 1, -x 1 * v x 0 + x 0 * v x 1 = 0) →
      SlabWeakIdentity h 1 (fun x => stress 1 (p x) (D x)) Φ F (fun θ z => g (wallPoint h θ z)) v) :
    ∀ v : Cartesian → Cartesian, ContDiff ℝ 1 v → AxiallySupportedTest v →
      SlabWeakIdentity h 1 (fun x => stress 1 (p x) (D x)) (orthogonalTensorAverage Φ)
        (orthogonalAverage F) (wallOrbitMean h g) v := by
  have hEq := orthogonalAverage_ae_eq_of_slabSymmetric hOpen.measurableSet hU₂ hSym
  have hWeak : WeakDerivative volume (unitSlab h 1) (orthogonalAverage u) D :=
    weakDerivative_congr hu hEq.symm Filter.EventuallyEq.rfl
  have hpRef := reflection_ae_eq_of_scalar_axisymmetric hOpen.measurableSet hp hpRot
  exact weakIdentity_for_all_axiallySupportedTests hOpen hBound hWeak hD hp
    (orthogonalAverage_axisymmetric u _) (fun x _ => orthogonalAverage_swirlFree u x) hpRot hpRef
    hΦ hΦ₂ hF₂ hg hLaw

end DropFormation.Manuscript.AppB.Lemma01SymmetricWeakLaw
