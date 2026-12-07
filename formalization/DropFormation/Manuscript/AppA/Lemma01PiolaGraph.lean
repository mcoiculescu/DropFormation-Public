import DropFormation.Manuscript.AppA.Lemma01Piola
import DropFormation.Manuscript.AppA.Lemma01ZeroTraceGraph
import Mathlib.Analysis.Normed.Operator.Extend

/-!
# Piola transport of the zero-trace graph in Appendix A.1

The smooth Piola estimate is stated with operator norms. Cartesian
Cauchy–Schwarz compares these with the Frobenius norm in the derivative
graph. The resulting bounded map on compactly supported test jets extends
to the closed graph and agrees there with the classical transport on tests.
-/

namespace DropFormation.Manuscript.AppA.Lemma01PiolaGraph

open MeasureTheory Set Function
open DropFormation.Manuscript.AppA.Lemma01Piola
open DropFormation.Manuscript.AppA.Lemma01ZeroTraceGraph

noncomputable section

private def unitVector (j : Fin 3) : Cartesian := EuclideanSpace.single j 1

private theorem norm_unitVector (j : Fin 3) : ‖unitVector j‖ = 1 := by
  change ‖(PiLp.single 2 j (1 : ℝ) : Cartesian)‖ = 1
  rw [PiLp.norm_single, norm_one]

private theorem cartesian_expansion (x : Cartesian) : (∑ j, x j • unitVector j) = x := by
  simpa only [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply, unitVector] using
    (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr x

private theorem apply_coordinate_expansion (A : Cartesian →L[ℝ] Cartesian) (v : Cartesian)
    (i : Fin 3) : A v i = ∑ j, A (unitVector j) i * v j := by
  have hA : A v = ∑ j, v j • A (unitVector j) := by
    calc
      A v = A (∑ j, v j • unitVector j) := by rw [cartesian_expansion]
      _ = _ := by simp only [map_sum, map_smul]
  change EuclideanSpace.proj i (A v) = _
  rw [hA, map_sum]
  simp only [map_smul, smul_eq_mul, mul_comm]
  rfl

/-- The squared operator norm is no larger than the squared Frobenius norm. -/
theorem opNorm_fderiv_sq_le_gradientEntries_sq (w : Cartesian → Cartesian) (x : Cartesian) :
    ‖fderiv ℝ w x‖ ^ 2 ≤ ‖gradientEntries w x‖ ^ 2 := by
  let A := fderiv ℝ w x
  have hA : ‖A‖ ≤ ‖gradientEntries w x‖ := by
    refine ContinuousLinearMap.opNorm_le_bound A (norm_nonneg _) (fun v ↦ ?_)
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).1
    rw [mul_pow, EuclideanSpace.real_norm_sq_eq (A v), norm_gradientEntries_sq,
      EuclideanSpace.real_norm_sq_eq v, Fintype.sum_prod_type]
    change (∑ i : Fin 3, (A v i) ^ 2) ≤
      (∑ i : Fin 3, ∑ j : Fin 3, (A (unitVector j) i) ^ 2) * (∑ j : Fin 3, (v j) ^ 2)
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro i _
    rw [apply_coordinate_expansion]
    exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _
  exact pow_le_pow_left₀ (norm_nonneg _) hA 2

/-- In three dimensions the squared Frobenius norm is bounded by three
times the squared operator norm, by testing on the three unit vectors. -/
theorem gradientEntries_sq_le_three_opNorm_fderiv_sq (w : Cartesian → Cartesian) (x : Cartesian) :
    ‖gradientEntries w x‖ ^ 2 ≤ 3 * ‖fderiv ℝ w x‖ ^ 2 := by
  let A := fderiv ℝ w x
  rw [norm_gradientEntries_sq, Fintype.sum_prod_type, Finset.sum_comm]
  change (∑ j : Fin 3, ∑ i : Fin 3, (A (unitVector j) i) ^ 2) ≤ 3 * ‖A‖ ^ 2
  calc
    _ = ∑ j : Fin 3, ‖A (unitVector j)‖ ^ 2 := by
      apply Finset.sum_congr rfl
      intro j _
      exact (EuclideanSpace.real_norm_sq_eq (A (unitVector j))).symm
    _ ≤ ∑ _ : Fin 3, ‖A‖ ^ 2 := by
      apply Finset.sum_le_sum
      intro j _
      apply pow_le_pow_left₀ (norm_nonneg _) _ 2
      simpa only [norm_unitVector, mul_one] using A.le_opNorm (unitVector j)
    _ = _ := by simp [Finset.sum_const, nsmul_eq_mul]

private theorem integral_norm_sq_eq_on {E : Type*} [NormedAddCommGroup E]
    {U : Set Cartesian} {u : Cartesian → E} (hU : tsupport u ⊆ U) :
    (∫ x in U, ‖u x‖ ^ 2) = ∫ x : Cartesian, ‖u x‖ ^ 2 := by
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro x hx
  have hx' : x ∉ Function.support u := fun hx' ↦ hx (hU (subset_tsupport u hx'))
  rw [notMem_support.mp hx', norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)]

private theorem integrable_sq_norm {E : Type*} [NormedAddCommGroup E]
    {μ : Measure Cartesian} {u : Cartesian → E} (hu : MemLp u 2 μ) :
    Integrable (fun x ↦ ‖u x‖ ^ 2) μ :=
  (memLp_two_iff_integrable_sq_norm hu.aestronglyMeasurable).mp hu

private theorem testJet_norm_sq_on {U : Set Cartesian} {u : Cartesian → Cartesian}
    (hu : ContDiff ℝ 1 u) (huK : HasCompactSupport u) (huU : tsupport u ⊆ U) :
    ‖testJet u hu huK‖ ^ 2 = (∫ x in U, ‖u x‖ ^ 2) + ∫ x in U, ‖gradientEntries u x‖ ^ 2 := by
  rw [testJet_norm_sq, integral_add (integrable_sq_norm (memLp_testField hu huK))
    (integrable_sq_norm (memLp_testGradient hu huK)), integral_norm_sq_eq_on huU,
    integral_norm_sq_eq_on ((tsupport_gradientEntries_subset u).trans huU)]

/-- The linear test-jet embedding into its completion. -/
def testEmbedding (U : Set Cartesian) : zeroTraceTestFields U →ₗ[ℝ] zeroTraceGraph U :=
  (testJetLinear U).codRestrict (zeroTraceGraph U) fun u ↦
    testJet_mem_zeroTraceGraph u.property.1 u.property.2.1 u.property.2.2

@[simp] theorem testEmbedding_apply (U : Set Cartesian) (u : zeroTraceTestFields U) :
    testEmbedding U u = compactFieldJet u u.property.1 u.property.2.1 u.property.2.2 := rfl

theorem testEmbedding_dense (U : Set Cartesian) : DenseRange (testEmbedding U) := by
  let R := (LinearMap.range (testJetLinear U) : Set SobolevJet)
  change DenseRange (Set.inclusion (subset_closure : R ⊆ closure R) ∘
    Set.rangeFactorization (testJetLinear U))
  exact ((denseRange_inclusion_iff subset_closure).2 subset_rfl).comp
    rangeFactorization_surjective.denseRange (continuous_inclusion subset_closure)

private def pushTestField (F : Cartesian ≃ₜ Cartesian)
    (hF : ContDiff ℝ 2 F) (hI : ContDiff ℝ 1 F.symm) (U : Set Cartesian) :
    zeroTraceTestFields U →ₗ[ℝ] zeroTraceTestFields (F '' U) where
  toFun u := ⟨pushVelocity F u, contDiff_pushVelocity F hF hI u.property.1,
    hasCompactSupport_pushVelocity F u.property.2.1,
    (tsupport_pushVelocity_subset F u).trans (image_mono u.property.2.2)⟩
  map_add' u v := by
    apply Subtype.ext
    funext x
    change pushVelocity F ((u : Cartesian → Cartesian) + (v : Cartesian → Cartesian)) x =
      pushVelocity F u x + pushVelocity F v x
    simp only [pushVelocity, Pi.add_apply, map_add, smul_add]
  map_smul' c u := by
    apply Subtype.ext
    funext x
    change pushVelocity F (c • (u : Cartesian → Cartesian)) x = c • pushVelocity F u x
    simp only [pushVelocity, Pi.smul_apply, map_smul]
    exact smul_comm _ _ _

private def pushTestJet (F : Cartesian ≃ₜ Cartesian)
    (hF : ContDiff ℝ 2 F) (hI : ContDiff ℝ 1 F.symm) (U : Set Cartesian) :
    zeroTraceTestFields U →ₗ[ℝ] zeroTraceGraph (F '' U) :=
  (testEmbedding (F '' U)).comp (pushTestField F hF hI U)

private theorem exists_pushTestJet_sq_bound (F : Cartesian ≃ₜ Cartesian)
    (hF : ContDiff ℝ 2 F) (hI : ContDiff ℝ 1 F.symm) {U : Set Cartesian}
    (hU : MeasurableSet U) (hK : IsCompact (closure U)) (hne : U.Nonempty) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : zeroTraceTestFields U,
      ‖pushTestJet F hF hI U u‖ ^ 2 ≤ (3 * C) * ‖testEmbedding U u‖ ^ 2 := by
  obtain ⟨C, hC, hH1⟩ := pushVelocity_C2_H1 F hF hI hU hK hne
  refine ⟨C, hC, fun u ↦ ?_⟩
  let w : Cartesian → Cartesian := u
  let v : Cartesian → Cartesian := pushVelocity F w
  have hw : ContDiff ℝ 1 w := u.property.1
  have hwK : HasCompactSupport w := u.property.2.1
  have hwU : tsupport w ⊆ U := u.property.2.2
  have hv : ContDiff ℝ 1 v := contDiff_pushVelocity F hF hI hw
  have hvK : HasCompactSupport v := hasCompactSupport_pushVelocity F hwK
  have hvU : tsupport v ⊆ F '' U := (tsupport_pushVelocity_subset F w).trans (image_mono hwU)
  have hDw₂ : MemLp (fderiv ℝ w) 2 (volume.restrict U) :=
    ((hw.continuous_fderiv one_ne_zero).memLp_of_hasCompactSupport (hwK.fderiv ℝ)).restrict U
  obtain ⟨_, hDv₂, hBound⟩ := hH1 w hw ((memLp_testField hw hwK).restrict U) hDw₂
  have hSource : (∫ x in U, ‖fderiv ℝ w x‖ ^ 2) ≤ ∫ x in U, ‖gradientEntries w x‖ ^ 2 :=
    integral_mono (integrable_sq_norm hDw₂) (integrable_sq_norm ((memLp_testGradient hw hwK).restrict U))
      (opNorm_fderiv_sq_le_gradientEntries_sq w)
  have hSourceSum : ((∫ x in U, ‖w x‖ ^ 2) + ∫ x in U, ‖fderiv ℝ w x‖ ^ 2) ≤
      ((∫ x in U, ‖w x‖ ^ 2) + ∫ x in U, ‖gradientEntries w x‖ ^ 2) := add_le_add le_rfl hSource
  have hTarget : (∫ y in F '' U, ‖gradientEntries v y‖ ^ 2) ≤ 3 * ∫ y in F '' U, ‖fderiv ℝ v y‖ ^ 2 := by
    rw [← integral_const_mul]
    exact integral_mono (integrable_sq_norm ((memLp_testGradient hv hvK).restrict (F '' U)))
      ((integrable_sq_norm hDv₂).const_mul 3) (gradientEntries_sq_le_three_opNorm_fderiv_sq v)
  have hVel : 0 ≤ ∫ y in F '' U, ‖v y‖ ^ 2 := integral_nonneg fun _ ↦ sq_nonneg _
  change ‖testJet v hv hvK‖ ^ 2 ≤ (3 * C) * ‖testJet w hw hwK‖ ^ 2
  rw [testJet_norm_sq_on hv hvK hvU, testJet_norm_sq_on hw hwK hwU]
  calc
    _ ≤ 3 * ((∫ y in F '' U, ‖v y‖ ^ 2) + ∫ y in F '' U, ‖fderiv ℝ v y‖ ^ 2) := by
      linarith only [hTarget, hVel]
    _ ≤ 3 * (C * ((∫ x in U, ‖w x‖ ^ 2) + ∫ x in U, ‖fderiv ℝ w x‖ ^ 2)) :=
      mul_le_mul_of_nonneg_left hBound (by norm_num)
    _ ≤ _ := by
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hSourceSum
        (mul_nonneg (by norm_num : (0 : ℝ) ≤ 3) hC)

private theorem pushTestJet_norm_bound {F : Cartesian ≃ₜ Cartesian}
    {hF : ContDiff ℝ 2 F} {hI : ContDiff ℝ 1 F.symm} {U : Set Cartesian}
    {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ u : zeroTraceTestFields U, ‖pushTestJet F hF hI U u‖ ^ 2 ≤ (3 * C) * ‖testEmbedding U u‖ ^ 2)
    (u : zeroTraceTestFields U) :
    ‖pushTestJet F hF hI U u‖ ≤ Real.sqrt (3 * C) * ‖testEmbedding U u‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).1
  rw [mul_pow, Real.sq_sqrt (mul_nonneg (by norm_num) hC)]
  exact h u

/-- The bounded extension of Piola transport to the zero-trace graph. -/
def pushVelocityGraph (F : Cartesian ≃ₜ Cartesian) (hF : ContDiff ℝ 2 F)
    (hI : ContDiff ℝ 1 F.symm) (U : Set Cartesian) : zeroTraceGraph U →L[ℝ] zeroTraceGraph (F '' U) := by
  letI : CompleteSpace (zeroTraceGraph (F '' U)) := (isClosed_zeroTraceGraph (F '' U)).completeSpace_coe
  exact (pushTestJet F hF hI U).extendOfNorm (testEmbedding U)

/-- A smooth operator-norm Sobolev bound with squared constant `C`
produces an operator bound of `√(3*C)` on the closed Frobenius graph. -/
theorem exists_pushVelocityGraph_bound (F : Cartesian ≃ₜ Cartesian) (hF : ContDiff ℝ 2 F)
    (hI : ContDiff ℝ 1 F.symm) {U : Set Cartesian} (hU : MeasurableSet U)
    (hK : IsCompact (closure U)) (hne : U.Nonempty) :
    ∃ C : ℝ, 0 ≤ C ∧ ‖pushVelocityGraph F hF hI U‖ ≤ Real.sqrt (3 * C) := by
  let : CompleteSpace (zeroTraceGraph (F '' U)) := (isClosed_zeroTraceGraph (F '' U)).completeSpace_coe
  obtain ⟨C, hC, hBound⟩ := exists_pushTestJet_sq_bound F hF hI hU hK hne
  refine ⟨C, hC, ?_⟩
  exact LinearMap.opNorm_extendOfNorm_le (testEmbedding_dense U) (Real.sqrt_nonneg _) (pushTestJet_norm_bound hC hBound)

/-- On the canonical jet of a compactly supported test field the extended
map is the jet of the classical Piola transport. -/
theorem pushVelocityGraph_testJet (F : Cartesian ≃ₜ Cartesian) (hF : ContDiff ℝ 2 F)
    (hI : ContDiff ℝ 1 F.symm) {U : Set Cartesian} (hU : MeasurableSet U)
    (hK : IsCompact (closure U)) (hne : U.Nonempty) (u : Cartesian → Cartesian)
    (hu : ContDiff ℝ 1 u) (huK : HasCompactSupport u) (huU : tsupport u ⊆ U) :
    pushVelocityGraph F hF hI U (compactFieldJet u hu huK huU) =
      compactFieldJet (pushVelocity F u) (contDiff_pushVelocity F hF hI hu)
        (hasCompactSupport_pushVelocity F huK)
        ((tsupport_pushVelocity_subset F u).trans (image_mono huU)) := by
  let : CompleteSpace (zeroTraceGraph (F '' U)) := (isClosed_zeroTraceGraph (F '' U)).completeSpace_coe
  let w : zeroTraceTestFields U := ⟨u, hu, huK, huU⟩
  obtain ⟨C, hC, hBound⟩ := exists_pushTestJet_sq_bound F hF hI hU hK hne
  change (pushTestJet F hF hI U).extendOfNorm (testEmbedding U) (testEmbedding U w) =
    pushTestJet F hF hI U w
  exact LinearMap.extendOfNorm_eq (testEmbedding_dense U) ⟨_, pushTestJet_norm_bound hC hBound⟩ w

end

end DropFormation.Manuscript.AppA.Lemma01PiolaGraph
