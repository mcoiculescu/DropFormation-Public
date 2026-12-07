import DropFormation.Manuscript.AppA.Lemma05NormalChartField

/-!
# Test derivatives in the graph chart

The pullback of a Cartesian test derivative is the corresponding flat
tangential derivative plus multiplication of the flat normal derivative by
a coordinate of the graph normal.
-/

namespace DropFormation.Manuscript.AppA.Lemma05NormalMomentumOperators

open TopologicalSpace Lemma05NormalShear Lemma05NormalWeak
open scoped ContDiff Distributions

variable {Ω : Opens Cartesian} {a : Transverse → ℝ}

noncomputable def testDerivative (i : Fin 3) : 𝓓(Ω, ℝ) →ₗ[ℝ] 𝓓(Ω, ℝ) :=
  (TestFunction.lineDerivCLM ℝ (axis i) : 𝓓(Ω, ℝ) →L[ℝ] 𝓓(Ω, ℝ)).toLinearMap

theorem testDerivative_apply (i : Fin 3) (φ : 𝓓(Ω, ℝ)) (x : Cartesian) :
    testDerivative i φ x = fderiv ℝ φ x (axis i) := by
  change (TestFunction.lineDerivCLM ℝ (axis i) φ : 𝓓(Ω, ℝ)) x = _
  rw [TestFunction.lineDerivCLM_apply, ite_eq_left (by simp)]
  exact ((φ.contDiff.differentiable (by simp)) x).lineDeriv_eq_fderiv

theorem testDerivative_commute (i j : Fin 3) (φ : 𝓓(Ω, ℝ)) :
    testDerivative i (testDerivative j φ) = testDerivative j (testDerivative i φ) :=
  testDerivatives_commute (axis i) (axis j) φ

@[simp] theorem testDerivative_two (φ : 𝓓(Ω, ℝ)) :
    testDerivative 2 φ = normalTestDerivative φ := rfl

noncomputable def horizontalTestDerivative (i : Fin 3) : 𝓓(Ω, ℝ) →ₗ[ℝ] 𝓓(Ω, ℝ) :=
  if i = 2 then 0 else testDerivative i

private noncomputable def q (a : Transverse → ℝ) (i : Fin 3) (x : Cartesian) : ℝ :=
  -slope a i x

private theorem q_two (x : Cartesian) : q a 2 x = 0 := by simp [q]

private theorem coord_eq_q (ha : ContDiff ℝ (⊤ : ℕ∞) a)
    {i : Fin 3} (hi : i ≠ 2) (x : Cartesian) : (graphNormalField ha).coord i x = q a i x := by
  fin_cases i
  · exact (normal_coordinates a x).1
  · exact (normal_coordinates a x).2.1
  · exact (hi rfl).elim

private theorem q_smooth (ha : ContDiff ℝ (⊤ : ℕ∞) a) (i : Fin 3) :
    ContDiff ℝ (⊤ : ℕ∞) (q a i) :=
  (((ha.fderiv_right (by simp)).clm_apply (contDiff_const (c := horizontal (axis i)))).comp
    horizontal.contDiff).neg

private theorem q_fderiv (ha : ContDiff ℝ (⊤ : ℕ∞) a) (i j : Fin 3) (x : Cartesian) :
    fderiv ℝ (q a j) x (axis i) =
      -fderiv ℝ (fderiv ℝ a) (horizontal x) (horizontal (axis i)) (horizontal (axis j)) := by
  have hD : DifferentiableAt ℝ (fderiv ℝ a) (horizontal x) :=
    (ha.fderiv_right (m := 1) (by simp)).differentiable (by simp) (horizontal x)
  let P := ContinuousLinearMap.apply ℝ ℝ (horizontal (axis j))
  have h := (P.hasFDerivAt.comp x (hD.hasFDerivAt.comp x horizontal.hasFDerivAt)).neg
  exact congrArg (fun D : Cartesian →L[ℝ] ℝ => D (axis i)) h.fderiv

private theorem q_fderiv_symmetric (ha : ContDiff ℝ (⊤ : ℕ∞) a) (i j : Fin 3)
    (x : Cartesian) :
    fderiv ℝ (q a j) x (axis i) = fderiv ℝ (q a i) x (axis j) := by
  rw [q_fderiv ha, q_fderiv ha]
  congr 1
  exact ((ha.contDiffAt (x := horizontal x)).isSymmSndFDerivAt (by simp)).eq _ _

private theorem q_fderiv_vertical (ha : ContDiff ℝ (⊤ : ℕ∞) a) (j : Fin 3)
    (x : Cartesian) : fderiv ℝ (q a j) x (axis 2) = 0 := by
  rw [q_fderiv ha, horizontal_axis_two, map_zero, zero_apply, neg_zero]

/-- Multiplication by the negative graph slope, with zero coefficient in the vertical direction. -/
noncomputable def graphSlopeMultiplier (ha : ContDiff ℝ (⊤ : ℕ∞) a) (i : Fin 3) :
    𝓓(Ω, ℝ) →ₗ[ℝ] 𝓓(Ω, ℝ) where
  toFun φ := if i = 2 then 0 else (graphNormalField ha).coordTest i φ
  map_add' φ ψ := by
    by_cases hi : i = 2
    · simp [hi]
    · simp only [ite_eq_right hi]
      ext x
      change (graphNormalField ha).coord i x * (φ x + ψ x) =
        (graphNormalField ha).coord i x * φ x + (graphNormalField ha).coord i x * ψ x
      exact mul_add _ _ _
  map_smul' c φ := by
    by_cases hi : i = 2
    · simp [hi]
    · simp only [ite_eq_right hi]
      ext x
      change (graphNormalField ha).coord i x * (c * φ x) =
        c * ((graphNormalField ha).coord i x * φ x)
      ring

private theorem graphSlopeMultiplier_apply (ha : ContDiff ℝ (⊤ : ℕ∞) a)
    (i : Fin 3) (φ : 𝓓(Ω, ℝ)) (x : Cartesian) :
    graphSlopeMultiplier ha i φ x = q a i x * φ x := by
  change (if i = 2 then (0 : 𝓓(Ω, ℝ)) else (graphNormalField ha).coordTest i φ) x = _
  rcases eq_or_ne i 2 with rfl | hi
  · simp [q_two]
  · rw [ite_eq_right hi, NormalField.coordTest_apply, coord_eq_q ha hi]

/-- The Cartesian test derivative transported by the inverse graph chart. -/
noncomputable def physicalTestDerivative (ha : ContDiff ℝ (⊤ : ℕ∞) a) (i : Fin 3) :
    𝓓(Ω, ℝ) →ₗ[ℝ] 𝓓(Ω, ℝ) :=
  testDerivative i + (graphSlopeMultiplier ha i).comp (testDerivative 2)

theorem physicalTestDerivative_apply (ha : ContDiff ℝ (⊤ : ℕ∞) a)
    (i : Fin 3) (φ : 𝓓(Ω, ℝ)) (x : Cartesian) :
    physicalTestDerivative ha i φ x = testDerivative i φ x - slope a i x * testDerivative 2 φ x := by
  change testDerivative i φ x + graphSlopeMultiplier ha i (testDerivative 2 φ) x = _
  rw [graphSlopeMultiplier_apply]
  simp [q, sub_eq_add_neg]

theorem physicalTestDerivative_eq_horizontal_add_normal (ha : ContDiff ℝ (⊤ : ℕ∞) a)
    (i : Fin 3) (φ : 𝓓(Ω, ℝ)) :
    physicalTestDerivative ha i φ =
      horizontalTestDerivative i φ + normalTestDerivative ((graphNormalField ha).coordTest i φ) := by
  have hComm := ((graphNormalField ha).normalTestDerivative_commutes (Ω := Ω)
    (graphNormalField_verticalDerivative ha)).1
  rw [hComm]
  ext x
  change physicalTestDerivative ha i φ x =
    horizontalTestDerivative i φ x + (graphNormalField ha).coordTest i (normalTestDerivative φ) x
  rw [physicalTestDerivative_apply, NormalField.coordTest_apply]
  rcases eq_or_ne i 2 with rfl | hi
  · rw [slope_two, zero_mul, sub_zero, testDerivative_two]
    rw [horizontalTestDerivative, ite_eq_left rfl]
    change normalTestDerivative φ x = 0 + (graphNormalField ha).coeff x 2 * normalTestDerivative φ x
    rw [(graphNormalField ha).vertical, one_mul, zero_add]
  · rw [horizontalTestDerivative, ite_eq_right hi, coord_eq_q ha hi, testDerivative_two]
    simp [q, sub_eq_add_neg]

theorem physicalTestDerivative_unshear (ha : ContDiff ℝ (⊤ : ℕ∞) a)
    (i : Fin 3) (φ : 𝓓(Ω, ℝ)) (x : Cartesian) :
    physicalTestDerivative ha i φ x =
      fderiv ℝ φ x (fderiv ℝ (unshear a) (shear a x) (axis i)) := by
  rw [physicalTestDerivative_apply, testDerivative_apply, testDerivative_apply,
    fderiv_unshear_axis ((ha.differentiable (by simp)) _), slope_shear, map_sub, map_smul]
  rfl

/-- Multiplication by the flat derivative of a graph slope coefficient. -/
noncomputable def slopeDerivativeMultiplier (ha : ContDiff ℝ (⊤ : ℕ∞) a) (i j : Fin 3) :
    𝓓(Ω, ℝ) →ₗ[ℝ] 𝓓(Ω, ℝ) :=
  (testDerivative i).comp (graphSlopeMultiplier ha j) -
    (graphSlopeMultiplier ha j).comp (testDerivative i)

private theorem testDerivative_graphSlopeMultiplier (ha : ContDiff ℝ (⊤ : ℕ∞) a)
    (i j : Fin 3) (φ : 𝓓(Ω, ℝ)) (x : Cartesian) :
    testDerivative i (graphSlopeMultiplier ha j φ) x =
      q a j x * testDerivative i φ x + fderiv ℝ (q a j) x (axis i) * φ x := by
  rw [testDerivative_apply, funext (graphSlopeMultiplier_apply ha j φ), testDerivative_apply]
  rw [fderiv_fun_mul (((q_smooth ha j).differentiable (by simp)) x)
    ((φ.contDiff.differentiable (by simp)) x)]
  simp only [add_apply, smul_apply, smul_eq_mul]
  ring

private theorem slopeDerivativeMultiplier_apply (ha : ContDiff ℝ (⊤ : ℕ∞) a)
    (i j : Fin 3) (φ : 𝓓(Ω, ℝ)) (x : Cartesian) :
    slopeDerivativeMultiplier ha i j φ x = fderiv ℝ (q a j) x (axis i) * φ x := by
  change testDerivative i (graphSlopeMultiplier ha j φ) x -
    graphSlopeMultiplier ha j (testDerivative i φ) x = _
  rw [testDerivative_graphSlopeMultiplier, graphSlopeMultiplier_apply]
  ring

private theorem testDerivative_physicalTestDerivative (ha : ContDiff ℝ (⊤ : ℕ∞) a)
    (i j : Fin 3) (φ : 𝓓(Ω, ℝ)) (x : Cartesian) :
    testDerivative i (physicalTestDerivative ha j φ) x =
      testDerivative i (testDerivative j φ) x +
        q a j x * testDerivative i (testDerivative 2 φ) x +
        fderiv ℝ (q a j) x (axis i) * testDerivative 2 φ x := by
  change testDerivative i (testDerivative j φ + graphSlopeMultiplier ha j (testDerivative 2 φ)) x = _
  rw [map_add]
  change testDerivative i (testDerivative j φ) x +
    testDerivative i (graphSlopeMultiplier ha j (testDerivative 2 φ)) x = _
  rw [testDerivative_graphSlopeMultiplier]
  ring

private theorem physicalTestDerivative_pair (ha : ContDiff ℝ (⊤ : ℕ∞) a)
    (i j : Fin 3) (φ : 𝓓(Ω, ℝ)) (x : Cartesian) :
    physicalTestDerivative ha i (physicalTestDerivative ha j φ) x =
      testDerivative i (testDerivative j φ) x +
        q a j x * testDerivative i (testDerivative 2 φ) x +
        fderiv ℝ (q a j) x (axis i) * testDerivative 2 φ x +
        q a i x * testDerivative 2 (testDerivative j φ) x +
        q a i x * q a j x * testDerivative 2 (testDerivative 2 φ) x := by
  change testDerivative i (physicalTestDerivative ha j φ) x +
    graphSlopeMultiplier ha i (testDerivative 2 (physicalTestDerivative ha j φ)) x = _
  rw [graphSlopeMultiplier_apply, testDerivative_physicalTestDerivative ha i j,
    testDerivative_physicalTestDerivative ha 2 j, q_fderiv_vertical ha, zero_mul, add_zero]
  ring

/-- The pulled-back Cartesian derivatives commute on smooth tests. -/
theorem physicalTestDerivative_commute (ha : ContDiff ℝ (⊤ : ℕ∞) a)
    (i j : Fin 3) (φ : 𝓓(Ω, ℝ)) :
    physicalTestDerivative ha i (physicalTestDerivative ha j φ) =
      physicalTestDerivative ha j (physicalTestDerivative ha i φ) := by
  ext x
  rw [physicalTestDerivative_pair, physicalTestDerivative_pair, testDerivative_commute i j φ,
    testDerivative_commute 2 i φ, testDerivative_commute 2 j φ, q_fderiv_symmetric ha i j x]
  ring

/-- The exact square of each pulled-back Cartesian test derivative. -/
theorem physicalTestDerivative_sq (ha : ContDiff ℝ (⊤ : ℕ∞) a)
    (i : Fin 3) (φ : 𝓓(Ω, ℝ)) :
    physicalTestDerivative ha i (physicalTestDerivative ha i φ) =
      testDerivative i (testDerivative i φ) +
      (2 : ℝ) • graphSlopeMultiplier ha i (testDerivative i (testDerivative 2 φ)) +
      slopeDerivativeMultiplier ha i i (testDerivative 2 φ) +
      graphSlopeMultiplier ha i (graphSlopeMultiplier ha i (testDerivative 2 (testDerivative 2 φ))) := by
  ext x
  change physicalTestDerivative ha i (physicalTestDerivative ha i φ) x =
    testDerivative i (testDerivative i φ) x +
    2 * graphSlopeMultiplier ha i (testDerivative i (testDerivative 2 φ)) x +
    slopeDerivativeMultiplier ha i i (testDerivative 2 φ) x +
    graphSlopeMultiplier ha i (graphSlopeMultiplier ha i (testDerivative 2 (testDerivative 2 φ))) x
  simp only [physicalTestDerivative_pair, testDerivative_commute 2 i φ,
    graphSlopeMultiplier_apply, slopeDerivativeMultiplier_apply]
  ring

/-- Terms of the charted Laplacian containing at most one flat normal derivative. -/
noncomputable def lowerLaplacianTest (ha : ContDiff ℝ (⊤ : ℕ∞) a) :
    𝓓(Ω, ℝ) →ₗ[ℝ] 𝓓(Ω, ℝ) :=
  (testDerivative 0).comp (testDerivative 0) + (testDerivative 1).comp (testDerivative 1) +
    (2 : ℝ) • (graphSlopeMultiplier ha 0).comp ((testDerivative 0).comp (testDerivative 2)) +
    (2 : ℝ) • (graphSlopeMultiplier ha 1).comp ((testDerivative 1).comp (testDerivative 2)) +
    (slopeDerivativeMultiplier ha 0 0).comp (testDerivative 2) +
    (slopeDerivativeMultiplier ha 1 1).comp (testDerivative 2)

theorem sum_physicalTestDerivative_sq (ha : ContDiff ℝ (⊤ : ℕ∞) a) (φ : 𝓓(Ω, ℝ)) :
    ∑ i, physicalTestDerivative ha i (physicalTestDerivative ha i φ) =
      (graphNormalField ha).normSqTest (normalTestDerivative (normalTestDerivative φ)) +
        lowerLaplacianTest ha φ := by
  rw [Fin.sum_univ_three]
  ext x
  change physicalTestDerivative ha 0 (physicalTestDerivative ha 0 φ) x +
    physicalTestDerivative ha 1 (physicalTestDerivative ha 1 φ) x +
    physicalTestDerivative ha 2 (physicalTestDerivative ha 2 φ) x =
      (graphNormalField ha).normSq x * testDerivative 2 (testDerivative 2 φ) x +
      (testDerivative 0 (testDerivative 0 φ) x + testDerivative 1 (testDerivative 1 φ) x +
        2 * graphSlopeMultiplier ha 0 (testDerivative 0 (testDerivative 2 φ)) x +
        2 * graphSlopeMultiplier ha 1 (testDerivative 1 (testDerivative 2 φ)) x +
        slopeDerivativeMultiplier ha 0 0 (testDerivative 2 φ) x +
        slopeDerivativeMultiplier ha 1 1 (testDerivative 2 φ) x)
  have hNorm : (graphNormalField ha).normSq x = 1 + q a 0 x ^ 2 + q a 1 x ^ 2 := by
    rw [NormalField.normSq_eq]
    change ‖normal a x‖ ^ 2 = _
    rw [normal_norm_sq]
    simp [q]
  simp only [physicalTestDerivative_pair, testDerivative_commute 2 (0 : Fin 3) φ,
    testDerivative_commute 2 (1 : Fin 3) φ, hNorm, q_two, q_fderiv_vertical ha, zero_mul,
    mul_zero, add_zero, graphSlopeMultiplier_apply, slopeDerivativeMultiplier_apply]
  ring

end DropFormation.Manuscript.AppA.Lemma05NormalMomentumOperators
