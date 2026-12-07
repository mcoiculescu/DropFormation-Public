import DropFormation.Manuscript.AppA.Lemma05NormalMomentumAlgebra
import DropFormation.Manuscript.AppA.Lemma05NormalMomentumOperators
import DropFormation.Manuscript.AppA.Lemma05NormalMomentumPhysical
import DropFormation.Manuscript.AppA.Lemma05NormalRepresentatives

/-!
# The normal equations for the weakly charted Stokes system

The graph shear supplies the test derivatives, the graph normal and the
lower terms in the two normal equations. Solving the same equations after
further normal differentiation gives the corresponding weak representatives.
-/

namespace DropFormation.Manuscript.AppA.Lemma05NormalMomentum

open Filter TopologicalSpace MeasureTheory
open Lemma03LocalMollify AppC.Lemma02Stress
open Lemma05NormalShear Lemma05NormalWeak Lemma05NormalMomentumAlgebra
open Lemma05NormalMomentumOperators Lemma05NormalMomentumPhysical Lemma05NormalRepresentatives
open scoped ContDiff Distributions InnerProductSpace

variable {W : Opens Cartesian} {a : Transverse → ℝ}

noncomputable def chartMomentumData (ha : ContDiff ℝ ∞ a) (η : ℝ)
    (U force : Fin 3 → TestFunctional W) (P d : TestFunctional W)
    (flux : Fin 3 → Fin 3 → TestFunctional W) (j : Fin 3) : TestFunctional W :=
  normalMomentumData η (physicalTestDerivative ha) horizontalTestDerivative
    (lowerLaplacianTest ha) U force P d flux j

theorem normal_system_of_chart_weak_stress (ha : ContDiff ℝ ∞ a) {η : ℝ}
    {U force : Fin 3 → TestFunctional W} {P d : TestFunctional W}
    {V flux : Fin 3 → Fin 3 → TestFunctional W}
    (hVelocity : ∀ j i φ, V j i φ = physicalDerivative (physicalTestDerivative ha i) (U j) φ)
    (hDiv : ∀ φ, ∑ i, V i i φ = d φ)
    (hStress : ∀ j φ, (∑ i, (η * (V j i (physicalTestDerivative ha i φ) +
      V i j (physicalTestDerivative ha i φ)) -
      (if i = j then P (physicalTestDerivative ha i φ) else 0) +
      flux j i (physicalTestDerivative ha i φ))) = force j φ) :
    (∀ φ, ∑ i, normalDerivative (normalDerivative (U i))
      ((graphNormalField ha).coordTest i φ) = normalDivergenceData horizontalTestDerivative U d φ) ∧
    (∀ j φ, (-η) * normalDerivative (normalDerivative (U j)) ((graphNormalField ha).normSqTest φ) +
      normalDerivative P ((graphNormalField ha).coordTest j φ) =
      chartMomentumData ha η U force P d flux j φ) :=
  normal_system_of_weak_stress (N := graphNormalField ha) (graphNormalField_verticalDerivative ha)
    (physicalTestDerivative_commute ha) (physicalTestDerivative_eq_horizontal_add_normal ha)
    (sum_physicalTestDerivative_sq ha) hVelocity hDiv hStress

/-- Each normal derivative of the two lower-order data gives the corresponding
pressure and velocity representatives on the graph patch. -/
theorem recover_chart_weak_stress_representatives (ha : ContDiff ℝ ∞ a)
    {η : ℝ} (hη : η ≠ 0) {U force : Fin 3 → TestFunctional W} {P d : TestFunctional W}
    {V flux : Fin 3 → Fin 3 → TestFunctional W}
    (hVelocity : ∀ j i φ, V j i φ = physicalDerivative (physicalTestDerivative ha i) (U j) φ)
    (hDiv : ∀ φ, ∑ i, V i i φ = d φ)
    (hStress : ∀ j φ, (∑ i, (η * (V j i (physicalTestDerivative ha i φ) +
      V i j (physicalTestDerivative ha i φ)) -
      (if i = j then P (physicalTestDerivative ha i φ) else 0) +
      flux j i (physicalTestDerivative ha i φ))) = force j φ)
    (n : ℕ) {s : Cartesian → ℝ} {G : Cartesian → Cartesian}
    (hs : MemLp s 2 (volume.restrict (W : Set Cartesian)))
    (hG : MemLp G 2 (volume.restrict (W : Set Cartesian)))
    (hdRep : ∀ φ, normalDerivative^[n] (normalDivergenceData horizontalTestDerivative U d) φ =
      ∫ x in (W : Set Cartesian), φ x * s x)
    (hKRep : ∀ i φ, normalDerivative^[n] (chartMomentumData ha η U force P d flux i) φ =
      ∫ x in (W : Set Cartesian), φ x * G x i) :
    MemLp (recoveredPressure η (graphNormalField ha) s G) 2 (volume.restrict (W : Set Cartesian)) ∧
    MemLp (recoveredVelocity η (graphNormalField ha) s G) 2 (volume.restrict (W : Set Cartesian)) ∧
    (∀ φ, normalDerivative^[n] (normalDerivative P) φ =
      ∫ x in (W : Set Cartesian), φ x * recoveredPressure η (graphNormalField ha) s G x) ∧
    (∀ i φ, normalDerivative^[n] (normalDerivative (normalDerivative (U i))) φ =
      ∫ x in (W : Set Cartesian), φ x * recoveredVelocity η (graphNormalField ha) s G x i) := by
  obtain ⟨hNormalDiv, hNormalMom⟩ := normal_system_of_chart_weak_stress ha hVelocity hDiv hStress
  exact recover_iterated_representatives hη n (graphNormalField_verticalDerivative ha)
    hs hG hdRep hKRep hNormalDiv hNormalMom

/-- The normal equations on the flattened patch follow from the weak
Cartesian stress identity and divergence equation on the physical patch. -/
theorem normal_system_of_physical_weak_stress (ha : ContDiff ℝ ∞ a) {Ω : Opens Cartesian}
    {η : ℝ} {u f : Cartesian → Cartesian} {p d : Cartesian → ℝ}
    {D Φ : Cartesian → Cartesian →L[ℝ] Cartesian}
    (hu : MemLp u 2 (volume.restrict (Ω : Set Cartesian)))
    (hD : MemLp D 2 (volume.restrict (Ω : Set Cartesian)))
    (hp : MemLp p 2 (volume.restrict (Ω : Set Cartesian)))
    (hd : MemLp d 2 (volume.restrict (Ω : Set Cartesian)))
    (hf : MemLp f 2 (volume.restrict (Ω : Set Cartesian)))
    (hΦ : MemLp Φ 2 (volume.restrict (Ω : Set Cartesian)))
    (hWeak : WeakDerivative volume (Ω : Set Cartesian) u D)
    (hdiv : ∀ᵐ y ∂(volume.restrict (Ω : Set Cartesian)), divergenceOf (D y) = d y)
    (hMomentum : ∀ ψ : Cartesian → Cartesian, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      tsupport ψ ⊆ (Ω : Set Cartesian) →
      (∫ y in (Ω : Set Cartesian),
        frobeniusPairing (stress η (p y) (D y) + Φ y) (fderiv ℝ ψ y)) =
        ∫ y in (Ω : Set Cartesian), ⟪f y, ψ y⟫_ℝ) :
    let U (j : Fin 3) := chartRegular ha Ω (fun x => u x j)
    let P := chartRegular ha Ω p
    let dFun := chartRegular ha Ω d
    let force (j : Fin 3) := chartRegular ha Ω (fun x => f x j)
    let flux (j i : Fin 3) := chartRegular ha Ω (fieldEntry Φ j i)
    (∀ φ, ∑ i, normalDerivative (normalDerivative (U i)) ((graphNormalField ha).coordTest i φ) =
      normalDivergenceData horizontalTestDerivative U dFun φ) ∧
    (∀ j φ, (-η) * normalDerivative (normalDerivative (U j)) ((graphNormalField ha).normSqTest φ) +
      normalDerivative P ((graphNormalField ha).coordTest j φ) =
      chartMomentumData ha η U force P dFun flux j φ) := by
  obtain ⟨hVelocity, hDiv, hStress⟩ := chart_weak_stress ha (Ω := Ω)
    (L := physicalTestDerivative ha)
    (physicalTestDerivative_unshear ha) hu hD hp hd hf hΦ hWeak hdiv hMomentum
  exact normal_system_of_chart_weak_stress ha hVelocity hDiv hStress

/-- Square-integrable representatives of the lower-order data give the
pressure and velocity normal derivatives of the physical weak solution. -/
theorem recover_physical_weak_stress_representatives (ha : ContDiff ℝ ∞ a) {Ω : Opens Cartesian}
    {η : ℝ} (hη : η ≠ 0) {u f : Cartesian → Cartesian} {p d : Cartesian → ℝ}
    {D Φ : Cartesian → Cartesian →L[ℝ] Cartesian}
    (hu : MemLp u 2 (volume.restrict (Ω : Set Cartesian)))
    (hD : MemLp D 2 (volume.restrict (Ω : Set Cartesian)))
    (hp : MemLp p 2 (volume.restrict (Ω : Set Cartesian)))
    (hd : MemLp d 2 (volume.restrict (Ω : Set Cartesian)))
    (hf : MemLp f 2 (volume.restrict (Ω : Set Cartesian)))
    (hΦ : MemLp Φ 2 (volume.restrict (Ω : Set Cartesian)))
    (hWeak : WeakDerivative volume (Ω : Set Cartesian) u D)
    (hdiv : ∀ᵐ y ∂(volume.restrict (Ω : Set Cartesian)), divergenceOf (D y) = d y)
    (hMomentum : ∀ ψ : Cartesian → Cartesian, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      tsupport ψ ⊆ (Ω : Set Cartesian) →
      (∫ y in (Ω : Set Cartesian),
        frobeniusPairing (stress η (p y) (D y) + Φ y) (fderiv ℝ ψ y)) =
        ∫ y in (Ω : Set Cartesian), ⟪f y, ψ y⟫_ℝ)
    (n : ℕ) {s : Cartesian → ℝ} {G : Cartesian → Cartesian} :
    let W := flatOpen ha Ω
    let U (j : Fin 3) := chartRegular ha Ω (fun x => u x j)
    let P := chartRegular ha Ω p
    let dFun := chartRegular ha Ω d
    let force (j : Fin 3) := chartRegular ha Ω (fun x => f x j)
    let flux (j i : Fin 3) := chartRegular ha Ω (fieldEntry Φ j i)
    MemLp s 2 (volume.restrict (W : Set Cartesian)) →
    MemLp G 2 (volume.restrict (W : Set Cartesian)) →
    (∀ φ, normalDerivative^[n] (normalDivergenceData horizontalTestDerivative U dFun) φ =
      ∫ x in (W : Set Cartesian), φ x * s x) →
    (∀ j φ, normalDerivative^[n] (chartMomentumData ha η U force P dFun flux j) φ =
      ∫ x in (W : Set Cartesian), φ x * G x j) →
    MemLp (recoveredPressure η (graphNormalField ha) s G) 2 (volume.restrict (W : Set Cartesian)) ∧
    MemLp (recoveredVelocity η (graphNormalField ha) s G) 2 (volume.restrict (W : Set Cartesian)) ∧
    (∀ φ, normalDerivative^[n] (normalDerivative P) φ =
      ∫ x in (W : Set Cartesian), φ x * recoveredPressure η (graphNormalField ha) s G x) ∧
    (∀ j φ, normalDerivative^[n] (normalDerivative (normalDerivative (U j))) φ =
      ∫ x in (W : Set Cartesian), φ x * recoveredVelocity η (graphNormalField ha) s G x j) := by
  intro W U P dFun force flux hs hG hdRep hKRep
  obtain ⟨hNormalDiv, hNormalMom⟩ :=
    normal_system_of_physical_weak_stress ha (Ω := Ω) hu hD hp hd hf hΦ hWeak hdiv hMomentum
  exact recover_iterated_representatives hη n (graphNormalField_verticalDerivative ha)
    hs hG hdRep hKRep hNormalDiv hNormalMom

end DropFormation.Manuscript.AppA.Lemma05NormalMomentum
