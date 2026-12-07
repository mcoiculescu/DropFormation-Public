import DropFormation.Definitions.Geometry
import Mathlib.Analysis.Distribution.TestFunction
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Normal derivative recovery against smooth tests

Distributional solutions need not have known representatives for the two
normal derivatives. Multiplying the test function by the inverse squared
normal length and the normal coordinates eliminates the unknown velocity
terms in the pressure equation. Testing the momentum equations again with
the inverse squared normal length then determines the velocity derivatives.
-/

namespace DropFormation.Manuscript.AppA.Lemma05NormalWeak

open Set TopologicalSpace
open scoped Distributions

variable {Ω : Opens Cartesian}

private noncomputable def mulTest (g : Cartesian → ℝ) (hg : ContDiff ℝ (⊤ : ℕ∞) g)
    (φ : 𝓓(Ω, ℝ)) : 𝓓(Ω, ℝ) where
  toFun := fun x => g x * φ x
  contDiff' := hg.mul φ.contDiff
  hasCompactSupport' := φ.hasCompactSupport.mul_left
  tsupport_subset' := tsupport_mul_subset_right.trans φ.tsupport_subset

@[simp]
private theorem mulTest_apply (g : Cartesian → ℝ) (hg : ContDiff ℝ (⊤ : ℕ∞) g)
    (φ : 𝓓(Ω, ℝ)) (x : Cartesian) : mulTest g hg φ x = g x * φ x := rfl

/-- The coefficients multiplying the normal derivatives in the graph coordinates. -/
structure NormalField where
  coeff : Cartesian → Cartesian
  smooth : ContDiff ℝ (⊤ : ℕ∞) coeff
  vertical : ∀ x, coeff x 2 = 1

namespace NormalField

def coord (N : NormalField) (i : Fin 3) : Cartesian → ℝ := fun x => N.coeff x i

theorem smooth_coord (N : NormalField) (i : Fin 3) : ContDiff ℝ (⊤ : ℕ∞) (N.coord i) := by
  let projection : Cartesian →L[ℝ] ℝ := EuclideanSpace.proj i
  exact projection.contDiff.comp N.smooth

noncomputable def normSq (N : NormalField) (x : Cartesian) : ℝ := ∑ i, (N.coord i x) ^ 2

theorem normSq_eq (N : NormalField) (x : Cartesian) : N.normSq x = ‖N.coeff x‖ ^ 2 := by
  simpa only [normSq, coord] using (EuclideanSpace.real_norm_sq_eq (N.coeff x)).symm

theorem one_le_normSq (N : NormalField) (x : Cartesian) : 1 ≤ N.normSq x := by
  simp only [normSq, Fin.sum_univ_three, coord, N.vertical, one_pow]
  exact le_add_of_nonneg_left (add_nonneg (sq_nonneg _) (sq_nonneg _))

private theorem normSq_expansion (N : NormalField) :
    N.normSq = fun x => (N.coord 0 x) ^ 2 + (N.coord 1 x) ^ 2 + (N.coord 2 x) ^ 2 := by
  funext x
  simp only [normSq, Fin.sum_univ_three]

theorem smooth_normSq (N : NormalField) : ContDiff ℝ (⊤ : ℕ∞) N.normSq := by
  rw [N.normSq_expansion]
  exact (((N.smooth_coord 0).pow 2).add ((N.smooth_coord 1).pow 2)).add ((N.smooth_coord 2).pow 2)

noncomputable def invNormSq (N : NormalField) (x : Cartesian) : ℝ := (N.normSq x)⁻¹

theorem smooth_invNormSq (N : NormalField) : ContDiff ℝ (⊤ : ℕ∞) N.invNormSq :=
  N.smooth_normSq.inv fun x => (zero_lt_one.trans_le (N.one_le_normSq x)).ne'

/-- Multiplication of a test by one coordinate of the graph normal. -/
noncomputable def coordTest (N : NormalField) (i : Fin 3) (φ : 𝓓(Ω, ℝ)) : 𝓓(Ω, ℝ) :=
  mulTest (N.coord i) (N.smooth_coord i) φ

/-- Multiplication of a test by the squared length of the graph normal. -/
noncomputable def normSqTest (N : NormalField) (φ : 𝓓(Ω, ℝ)) : 𝓓(Ω, ℝ) :=
  mulTest N.normSq N.smooth_normSq φ

/-- Multiplication of a test by the reciprocal of the squared normal length. -/
noncomputable def invNormSqTest (N : NormalField) (φ : 𝓓(Ω, ℝ)) : 𝓓(Ω, ℝ) :=
  mulTest N.invNormSq N.smooth_invNormSq φ

@[simp]
theorem coordTest_apply (N : NormalField) (i : Fin 3) (φ : 𝓓(Ω, ℝ)) (x : Cartesian) :
    N.coordTest i φ x = N.coord i x * φ x := rfl

@[simp]
theorem invNormSqTest_apply (N : NormalField) (φ : 𝓓(Ω, ℝ)) (x : Cartesian) :
    N.invNormSqTest φ x = N.invNormSq x * φ x := rfl

theorem normSqTest_invNormSqTest (N : NormalField) (φ : 𝓓(Ω, ℝ)) :
    N.normSqTest (N.invNormSqTest φ) = φ := by
  ext x
  simp only [normSqTest, invNormSqTest, mulTest_apply, invNormSq,
    ← mul_assoc, mul_inv_cancel₀ (zero_lt_one.trans_le (N.one_le_normSq x)).ne', one_mul]

theorem coordTest_invNormSqTest (N : NormalField) (i : Fin 3) (φ : 𝓓(Ω, ℝ)) :
    N.coordTest i (N.invNormSqTest φ) = N.invNormSqTest (N.coordTest i φ) := by
  ext x
  simp only [coordTest, invNormSqTest, mulTest_apply]
  ring

theorem sum_coordTest_invNormSqTest_coordTest (N : NormalField) (φ : 𝓓(Ω, ℝ)) :
    (∑ i, N.coordTest i (N.invNormSqTest (N.coordTest i φ))) = φ := by
  ext x
  simp only [Fin.sum_univ_three, add_apply, coordTest, invNormSqTest, mulTest_apply]
  have he : N.invNormSq x * N.normSq x = 1 :=
    inv_mul_cancel₀ (zero_lt_one.trans_le (N.one_le_normSq x)).ne'
  calc
    _ = (N.invNormSq x * N.normSq x) * φ x := by
      simp only [normSq, Fin.sum_univ_three]
      ring
    _ = _ := by rw [he, one_mul]

end NormalField

/-- Solve the normal linear system on the space of tests.

The functionals `A i` and `p` can in particular be weak derivatives of the
known first normal velocity derivatives and the pressure, respectively.
The equalities identify these functionals entirely through `d` and `K`. -/
theorem solve_on_tests {η : ℝ} (hη : η ≠ 0) {N : NormalField}
    {A K : Fin 3 → (𝓓(Ω, ℝ) →ₗ[ℝ] ℝ)} {p d : 𝓓(Ω, ℝ) →ₗ[ℝ] ℝ}
    (hDiv : ∀ φ, ∑ i, A i (N.coordTest i φ) = d φ)
    (hMom : ∀ i φ, (-η) * A i (N.normSqTest φ) + p (N.coordTest i φ) = K i φ) :
    (∀ φ, p φ = (∑ i, K i (N.invNormSqTest (N.coordTest i φ))) + η * d φ) ∧
    (∀ i φ, A i φ = η⁻¹ *
      (p (N.invNormSqTest (N.coordTest i φ)) - K i (N.invNormSqTest φ))) := by
  constructor
  · intro φ
    have hEach (i : Fin 3) : (-η) * A i (N.coordTest i φ) +
        p (N.coordTest i (N.invNormSqTest (N.coordTest i φ))) =
        K i (N.invNormSqTest (N.coordTest i φ)) := by
      simpa only [N.normSqTest_invNormSqTest] using hMom i (N.invNormSqTest (N.coordTest i φ))
    have hSumPressure : (∑ i, p (N.coordTest i (N.invNormSqTest (N.coordTest i φ)))) = p φ := by
      rw [← map_sum, N.sum_coordTest_invNormSqTest_coordTest]
    have hSum := Finset.sum_congr (s₁ := (Finset.univ : Finset (Fin 3))) rfl (fun i _ => hEach i)
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, hSumPressure, hDiv φ] at hSum
    linarith only [hSum]
  · intro i φ
    have he := hMom i (N.invNormSqTest φ)
    rw [N.normSqTest_invNormSqTest, N.coordTest_invNormSqTest] at he
    have he' : η * A i φ = p (N.invNormSqTest (N.coordTest i φ)) - K i (N.invNormSqTest φ) := by
      linarith only [he]
    rw [← he', ← mul_assoc, inv_mul_cancel₀ hη, one_mul]

/-- One normal test derivative. -/
noncomputable def normalTestDerivative :
    𝓓(Ω, ℝ) →L[ℝ] 𝓓(Ω, ℝ) :=
  TestFunction.lineDerivCLM ℝ (EuclideanSpace.single (2 : Fin 3) 1)

private theorem testDerivative_apply_fderiv (e : Cartesian) (φ : 𝓓(Ω, ℝ)) (x : Cartesian) :
    (TestFunction.lineDerivCLM ℝ e φ : 𝓓(Ω, ℝ)) x = fderiv ℝ φ x e := by
  rw [TestFunction.lineDerivCLM_apply, ite_eq_left (by simp)]
  exact ((φ.contDiff.differentiable (by simp)) x).lineDeriv_eq_fderiv

theorem normalTestDerivative_apply (φ : 𝓓(Ω, ℝ)) (x : Cartesian) :
    normalTestDerivative φ x = fderiv ℝ φ x (EuclideanSpace.single (2 : Fin 3) 1) :=
  testDerivative_apply_fderiv _ φ x

/-- The directional derivatives of a smooth test commute. -/
theorem testDerivatives_commute (e₁ e₂ : Cartesian) (φ : 𝓓(Ω, ℝ)) :
    TestFunction.lineDerivCLM ℝ e₁ (TestFunction.lineDerivCLM ℝ e₂ φ : 𝓓(Ω, ℝ)) =
      (TestFunction.lineDerivCLM ℝ e₂ (TestFunction.lineDerivCLM ℝ e₁ φ : 𝓓(Ω, ℝ)) :
        𝓓(Ω, ℝ)) := by
  ext x
  have hD : DifferentiableAt ℝ (fderiv ℝ φ) x :=
    ((φ.contDiff.fderiv_right (m := 1) (by simp)).differentiable (by simp) x)
  have hMixed (a b : Cartesian) :
      (TestFunction.lineDerivCLM ℝ a (TestFunction.lineDerivCLM ℝ b φ : 𝓓(Ω, ℝ)) : 𝓓(Ω, ℝ)) x =
        fderiv ℝ (fderiv ℝ φ) x a b := by
    rw [testDerivative_apply_fderiv, funext (testDerivative_apply_fderiv b φ)]
    let evalB := ContinuousLinearMap.apply ℝ ℝ b
    exact congrArg (fun L : Cartesian →L[ℝ] ℝ => L a) (evalB.hasFDerivAt.comp x hD.hasFDerivAt).fderiv
  rw [hMixed e₁ e₂, hMixed e₂ e₁]
  exact (φ.contDiff.contDiffAt.isSymmSndFDerivAt (by simp)).eq _ _

private theorem normalTestDerivative_mulTest (g : Cartesian → ℝ)
    (hg : ContDiff ℝ (⊤ : ℕ∞) g)
    (hConst : ∀ x, fderiv ℝ g x (EuclideanSpace.single (2 : Fin 3) 1) = 0)
    (φ : 𝓓(Ω, ℝ)) :
    normalTestDerivative (mulTest g hg φ) = mulTest g hg (normalTestDerivative φ) := by
  ext x
  rw [normalTestDerivative_apply, mulTest_apply, normalTestDerivative_apply]
  change fderiv ℝ (fun y => g y * φ y) x (EuclideanSpace.single (2 : Fin 3) 1) = _
  rw [fderiv_fun_mul ((hg.differentiable (by simp)) x) ((φ.contDiff.differentiable (by simp)) x)]
  simp only [add_apply, smul_apply, smul_eq_mul,
    hConst, mul_zero, add_zero]

theorem NormalField.zero_normal_deriv_normSq_and_inv (N : NormalField)
    (hCoord : ∀ i x, fderiv ℝ (N.coord i) x (EuclideanSpace.single (2 : Fin 3) 1) = 0)
    (x : Cartesian) :
    fderiv ℝ N.normSq x (EuclideanSpace.single (2 : Fin 3) 1) = 0 ∧
    fderiv ℝ N.invNormSq x (EuclideanSpace.single (2 : Fin 3) 1) = 0 := by
  let D (i : Fin 3) : Cartesian →L[ℝ] ℝ :=
    ((2 : ℕ) • (N.coord i x) ^ (2 - 1 : ℕ)) • fderiv ℝ (N.coord i) x
  have hTerm (i : Fin 3) : HasFDerivAt (fun y => (N.coord i y) ^ 2) (D i) x :=
    (((N.smooth_coord i).differentiable (by simp)) x).hasFDerivAt.pow 2
  have hD : HasFDerivAt N.normSq (D 0 + D 1 + D 2) x := by
    rw [N.normSq_expansion]
    exact ((hTerm 0).add (hTerm 1)).add (hTerm 2)
  have hQ : fderiv ℝ N.normSq x (EuclideanSpace.single (2 : Fin 3) 1) = 0 := by
    rw [hD.fderiv]
    simp only [D, add_apply, smul_apply, smul_eq_mul,
      hCoord, mul_zero, add_zero]
  refine ⟨hQ, ?_⟩
  have hQne : N.normSq x ≠ 0 := (zero_lt_one.trans_le (N.one_le_normSq x)).ne'
  have hInv := (hasFDerivAt_inv hQne).comp x
    (((N.smooth_normSq.differentiable (by simp)) x).hasFDerivAt)
  change fderiv ℝ ((fun a : ℝ => a⁻¹) ∘ N.normSq) x (EuclideanSpace.single (2 : Fin 3) 1) = 0
  rw [hInv.fderiv, ContinuousLinearMap.comp_apply, hQ, map_zero]

theorem NormalField.normalTestDerivative_commutes (N : NormalField)
    (hCoord : ∀ i x, fderiv ℝ (N.coord i) x (EuclideanSpace.single (2 : Fin 3) 1) = 0) :
    (∀ i (φ : 𝓓(Ω, ℝ)),
      normalTestDerivative (N.coordTest i φ) = N.coordTest i (normalTestDerivative φ)) ∧
    (∀ φ : 𝓓(Ω, ℝ), normalTestDerivative (N.normSqTest φ) = N.normSqTest (normalTestDerivative φ)) ∧
    (∀ φ : 𝓓(Ω, ℝ), normalTestDerivative (N.invNormSqTest φ) = N.invNormSqTest (normalTestDerivative φ)) := by
  have h := N.zero_normal_deriv_normSq_and_inv hCoord
  exact ⟨fun i φ => normalTestDerivative_mulTest _ _ (hCoord i) φ,
    fun φ => normalTestDerivative_mulTest _ _ (fun x => (h x).1) φ,
    fun φ => normalTestDerivative_mulTest _ _ (fun x => (h x).2) φ⟩

/-- The distributional derivative in the vertical direction. -/
noncomputable def normalDerivative (F : 𝓓(Ω, ℝ) →ₗ[ℝ] ℝ) : 𝓓(Ω, ℝ) →ₗ[ℝ] ℝ :=
  -(F.comp normalTestDerivative.toLinearMap)

@[simp]
theorem normalDerivative_apply (F : 𝓓(Ω, ℝ) →ₗ[ℝ] ℝ) (φ : 𝓓(Ω, ℝ)) :
    normalDerivative F φ = -F (normalTestDerivative φ) := rfl

/-- Differentiate the weak normal system once along the normal coordinate.
The test multipliers commute with the normal derivative when their coefficients are constant along
vertical coordinate lines. -/
theorem differentiate_normal_system {η : ℝ} {N : NormalField}
    {A K : Fin 3 → (𝓓(Ω, ℝ) →ₗ[ℝ] ℝ)} {p d : 𝓓(Ω, ℝ) →ₗ[ℝ] ℝ}
    (hCoord : ∀ i x, fderiv ℝ (N.coord i) x (EuclideanSpace.single (2 : Fin 3) 1) = 0)
    (hDiv : ∀ φ, ∑ i, A i (N.coordTest i φ) = d φ)
    (hMom : ∀ i φ, (-η) * A i (N.normSqTest φ) + p (N.coordTest i φ) = K i φ) :
    (∀ φ, ∑ i, normalDerivative (A i) (N.coordTest i φ) = normalDerivative d φ) ∧
    (∀ i φ, (-η) * normalDerivative (A i) (N.normSqTest φ) +
      normalDerivative p (N.coordTest i φ) = normalDerivative (K i) φ) := by
  obtain ⟨hCoordComm, hQComm, _⟩ := N.normalTestDerivative_commutes (Ω := Ω) hCoord
  refine ⟨fun φ => ?_, fun i φ => ?_⟩
  · simpa only [normalDerivative_apply, hCoordComm, Finset.sum_neg_distrib] using
      congrArg Neg.neg (hDiv (normalTestDerivative φ))
  · simpa only [normalDerivative_apply, hQComm, hCoordComm, mul_neg, ← neg_add] using
      congrArg Neg.neg (hMom i (normalTestDerivative φ))

/-- Iterating the vertical distributional derivative preserves both equations of the normal system. -/
theorem iterated_normal_system {η : ℝ} {N : NormalField}
    {A K : Fin 3 → (𝓓(Ω, ℝ) →ₗ[ℝ] ℝ)} {p d : 𝓓(Ω, ℝ) →ₗ[ℝ] ℝ}
    (hCoord : ∀ i x, fderiv ℝ (N.coord i) x (EuclideanSpace.single (2 : Fin 3) 1) = 0)
    (hDiv : ∀ φ, ∑ i, A i (N.coordTest i φ) = d φ)
    (hMom : ∀ i φ, (-η) * A i (N.normSqTest φ) + p (N.coordTest i φ) = K i φ) (n : ℕ) :
    (∀ φ, ∑ i, normalDerivative^[n] (A i) (N.coordTest i φ) = normalDerivative^[n] d φ) ∧
    (∀ i φ, (-η) * normalDerivative^[n] (A i) (N.normSqTest φ) +
      normalDerivative^[n] p (N.coordTest i φ) = normalDerivative^[n] (K i) φ) := by
  induction n with
  | zero => simpa only [Function.iterate_zero, id_eq] using And.intro hDiv hMom
  | succ n ih =>
    have h := differentiate_normal_system (A := fun i => normalDerivative^[n] (A i))
      (K := fun i => normalDerivative^[n] (K i)) (p := normalDerivative^[n] p)
      (d := normalDerivative^[n] d) hCoord ih.1 ih.2
    simpa only [Function.iterate_succ_apply'] using h

/-- Recover the normal derivatives after any number of vertical differentiations. -/
theorem solve_iterated_normal_system {η : ℝ} (hη : η ≠ 0) {N : NormalField}
    {A K : Fin 3 → (𝓓(Ω, ℝ) →ₗ[ℝ] ℝ)} {p d : 𝓓(Ω, ℝ) →ₗ[ℝ] ℝ}
    (hCoord : ∀ i x, fderiv ℝ (N.coord i) x (EuclideanSpace.single (2 : Fin 3) 1) = 0)
    (hDiv : ∀ φ, ∑ i, A i (N.coordTest i φ) = d φ)
    (hMom : ∀ i φ, (-η) * A i (N.normSqTest φ) + p (N.coordTest i φ) = K i φ) (n : ℕ) :
    (∀ φ, normalDerivative^[n] p φ =
      (∑ i, normalDerivative^[n] (K i) (N.invNormSqTest (N.coordTest i φ))) +
        η * normalDerivative^[n] d φ) ∧
    (∀ i φ, normalDerivative^[n] (A i) φ = η⁻¹ *
      (normalDerivative^[n] p (N.invNormSqTest (N.coordTest i φ)) -
        normalDerivative^[n] (K i) (N.invNormSqTest φ))) := by
  obtain ⟨hDiv', hMom'⟩ := iterated_normal_system hCoord hDiv hMom n
  exact solve_on_tests hη hDiv' hMom'

end DropFormation.Manuscript.AppA.Lemma05NormalWeak
