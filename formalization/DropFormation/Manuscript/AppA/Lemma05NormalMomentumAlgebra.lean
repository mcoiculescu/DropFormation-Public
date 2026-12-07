import DropFormation.Manuscript.AppA.Lemma05NormalWeak

/-!
# From weak Stokes stress to the normal recovery system

The distributional derivatives use the negative transpose of the physical
test derivatives. Their commutation converts the transposed velocity term
in the stress to the derivative of the divergence. The second-order test
expansion isolates the two highest normal derivatives.
-/

namespace DropFormation.Manuscript.AppA.Lemma05NormalMomentumAlgebra

open TopologicalSpace Lemma05NormalWeak
open scoped Distributions

abbrev ScalarTest (Ω : Opens Cartesian) := 𝓓(Ω, ℝ)
abbrev TestOperator (Ω : Opens Cartesian) := ScalarTest Ω →ₗ[ℝ] ScalarTest Ω
abbrev TestFunctional (Ω : Opens Cartesian) := ScalarTest Ω →ₗ[ℝ] ℝ

variable {Ω : Opens Cartesian}

/-- The distributional derivative adjoint to the physical test derivative `L`. -/
noncomputable def physicalDerivative (L : TestOperator Ω) (F : TestFunctional Ω) : TestFunctional Ω :=
  -(F.comp L)

@[simp] theorem physicalDerivative_apply (L : TestOperator Ω) (F : TestFunctional Ω) (φ : ScalarTest Ω) :
    physicalDerivative L F φ = -F (L φ) := rfl

/-- The body force with the divergence and added stress differentiated once. -/
noncomputable def momentumForcing (η : ℝ) (L : Fin 3 → TestOperator Ω)
    (force : Fin 3 → TestFunctional Ω) (d : TestFunctional Ω)
    (flux : Fin 3 → Fin 3 → TestFunctional Ω) (j : Fin 3) : TestFunctional Ω :=
  force j + η • physicalDerivative (L j) d + ∑ i, physicalDerivative (L i) (flux j i)

/-- Rewrite the stress pairing as viscosity times the velocity Laplacian and the pressure gradient. -/
theorem momentum_of_weak_stress {η : ℝ} {L : Fin 3 → TestOperator Ω}
    {U force : Fin 3 → TestFunctional Ω} {P d : TestFunctional Ω}
    {V flux : Fin 3 → Fin 3 → TestFunctional Ω}
    (hComm : ∀ i j φ, L i (L j φ) = L j (L i φ))
    (hVelocity : ∀ j i φ, V j i φ = physicalDerivative (L i) (U j) φ)
    (hDiv : ∀ φ, ∑ i, V i i φ = d φ)
    (hStress : ∀ j φ, (∑ i, (η * (V j i (L i φ) + V i j (L i φ)) -
      (if i = j then P (L i φ) else 0) + flux j i (L i φ))) = force j φ) :
    ∀ j φ, (-η) * (∑ i, U j (L i (L i φ))) + physicalDerivative (L j) P φ =
      momentumForcing η L force d flux j φ := by
  intro j φ
  have hDirect : (∑ i, V j i (L i φ)) = -(∑ i, U j (L i (L i φ))) := by
    simp only [hVelocity, physicalDerivative_apply, Finset.sum_neg_distrib]
  have hCross : (∑ i, V i j (L i φ)) = d (L j φ) := by
    rw [← hDiv]
    apply Finset.sum_congr rfl
    intro i _
    simp only [hVelocity, physicalDerivative_apply, hComm j i φ]
  have hPress : (∑ i : Fin 3, if i = j then P (L i φ) else 0) = P (L j φ) := by
    simp
  have h := hStress j φ
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum] at h
  rw [hDirect, hCross, hPress] at h
  simp only [momentumForcing, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.sum_apply,
    smul_eq_mul, physicalDerivative_apply, Finset.sum_neg_distrib]
  linarith only [h]

/-- The differentiated divergence data with the normal velocity derivative removed. -/
noncomputable def normalDivergenceData (tangent : Fin 3 → TestOperator Ω)
    (U : Fin 3 → TestFunctional Ω) (d : TestFunctional Ω) : TestFunctional Ω :=
  normalDerivative (d + ∑ i, (U i).comp (tangent i))

/-- The momentum data with only velocity derivatives of lower normal order and horizontal pressure terms. -/
noncomputable def normalMomentumData (η : ℝ) (L tangent : Fin 3 → TestOperator Ω)
    (lowerLaplacian : TestOperator Ω) (U force : Fin 3 → TestFunctional Ω)
    (P d : TestFunctional Ω) (flux : Fin 3 → Fin 3 → TestFunctional Ω) (j : Fin 3) : TestFunctional Ω :=
  momentumForcing η L force d flux j + η • (U j).comp lowerLaplacian + P.comp (tangent j)

/-- Isolate the highest normal derivatives in the weak divergence and momentum equations. -/
theorem normal_system_of_weak_stress {η : ℝ} {N : NormalField}
    {L tangent : Fin 3 → TestOperator Ω} {lowerLaplacian : TestOperator Ω}
    {U force : Fin 3 → TestFunctional Ω} {P d : TestFunctional Ω}
    {V flux : Fin 3 → Fin 3 → TestFunctional Ω}
    (hCoeff : ∀ i x, fderiv ℝ (N.coord i) x (EuclideanSpace.single (2 : Fin 3) 1) = 0)
    (hComm : ∀ i j φ, L i (L j φ) = L j (L i φ))
    (hFirst : ∀ i φ, L i φ = tangent i φ + normalTestDerivative (N.coordTest i φ))
    (hSecond : ∀ φ, (∑ i, L i (L i φ)) =
      N.normSqTest (normalTestDerivative (normalTestDerivative φ)) + lowerLaplacian φ)
    (hVelocity : ∀ j i φ, V j i φ = physicalDerivative (L i) (U j) φ)
    (hDiv : ∀ φ, ∑ i, V i i φ = d φ)
    (hStress : ∀ j φ, (∑ i, (η * (V j i (L i φ) + V i j (L i φ)) -
      (if i = j then P (L i φ) else 0) + flux j i (L i φ))) = force j φ) :
    (∀ φ, ∑ i, normalDerivative (normalDerivative (U i)) (N.coordTest i φ) =
      normalDivergenceData tangent U d φ) ∧
    (∀ j φ, (-η) * normalDerivative (normalDerivative (U j)) (N.normSqTest φ) +
      normalDerivative P (N.coordTest j φ) = normalMomentumData η L tangent lowerLaplacian U force P d flux j φ) := by
  obtain ⟨hCoord, hSq, _⟩ := N.normalTestDerivative_commutes (Ω := Ω) hCoeff
  have hFirstDiv (φ : ScalarTest Ω) :
      (∑ i, normalDerivative (U i) (N.coordTest i φ)) =
        (d + ∑ i, (U i).comp (tangent i)) φ := by
    have hEach (i : Fin 3) : normalDerivative (U i) (N.coordTest i φ) = V i i φ + U i (tangent i φ) := by
      rw [hVelocity, physicalDerivative_apply, hFirst, map_add, normalDerivative_apply]
      ring
    simp only [hEach, Finset.sum_add_distrib, hDiv, LinearMap.add_apply, LinearMap.sum_apply, LinearMap.comp_apply]
  refine ⟨?_, ?_⟩
  · intro φ
    simpa only [normalDivergenceData, normalDerivative_apply, hCoord, Finset.sum_neg_distrib] using
      congrArg Neg.neg (hFirstDiv (normalTestDerivative φ))
  · intro j φ
    have h := momentum_of_weak_stress hComm hVelocity hDiv hStress j φ
    rw [← map_sum, hSecond, physicalDerivative_apply, hFirst] at h
    simp only [map_add] at h
    simp only [normalMomentumData, normalDerivative_apply, hSq,
      LinearMap.add_apply, LinearMap.smul_apply, LinearMap.comp_apply, smul_eq_mul, neg_neg]
    linarith only [h]

end DropFormation.Manuscript.AppA.Lemma05NormalMomentumAlgebra
