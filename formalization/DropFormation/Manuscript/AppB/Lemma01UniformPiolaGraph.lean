import DropFormation.Manuscript.AppA.Lemma01PiolaCommute

/-!
# Uniform Piola bounds on the completed graph

A common smooth velocity bound gives a bound on the completed zero-trace
graph by density. The scalar pullback bound and the commuting divergence
identity then control the transported mean-zero inverse.
-/

namespace DropFormation.Manuscript.AppB.Lemma01UniformPiolaGraph

open Bornology MeasureTheory Set
open AppA.Lemma01MeanZeroInverse AppA.Lemma01Piola AppA.Lemma01PiolaCommute
open AppA.Lemma01PiolaDensity AppA.Lemma01PiolaGraph AppA.Lemma01ZeroTraceGraph

noncomputable section

private theorem integrable_norm_sq {E : Type*} [NormedAddCommGroup E]
    {ν : Measure Cartesian} {w : Cartesian → E} (hw : MemLp w 2 ν) :
    Integrable (fun x => ‖w x‖ ^ 2) ν :=
  (memLp_two_iff_integrable_sq_norm hw.aestronglyMeasurable).mp hw

private theorem compactFieldJet_norm_sq_on {U : Set Cartesian} {w : Cartesian → Cartesian}
    (hw : ContDiff ℝ 1 w) (hwK : HasCompactSupport w) (hwU : tsupport w ⊆ U) :
    ‖compactFieldJet w hw hwK hwU‖ ^ 2 =
      (∫ x in U, ‖w x‖ ^ 2) + ∫ x in U, ‖gradientEntries w x‖ ^ 2 := by
  calc
    _ = ∫ x : Cartesian, ‖w x‖ ^ 2 + ‖gradientEntries w x‖ ^ 2 := testJet_norm_sq w hw hwK
    _ = ∫ x in U, ‖w x‖ ^ 2 + ‖gradientEntries w x‖ ^ 2 := by
      symm
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro x hx
      have hwZero : w x = 0 := image_eq_zero_of_notMem_tsupport fun h => hx (hwU h)
      have hDZero : gradientEntries w x = 0 := image_eq_zero_of_notMem_tsupport fun h =>
        hx ((tsupport_gradientEntries_subset w).trans hwU h)
      simp only [hwZero, hDZero, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), add_zero]
    _ = _ := integral_add (integrable_norm_sq ((memLp_testField hw hwK).restrict U))
      (integrable_norm_sq ((memLp_testGradient hw hwK).restrict U))

/-- The norm of the completed graph map is controlled by the common smooth bound. -/
theorem norm_pushVelocityGraph_le_of_smooth_bound (F : Cartesian ≃ₜ Cartesian)
    (hF : ContDiff ℝ 2 F) (hI : ContDiff ℝ 1 F.symm) {U : Set Cartesian}
    (hU : MeasurableSet U) (hK : IsCompact (closure U)) (hne : U.Nonempty) {C : ℝ} (hC : 0 ≤ C)
    (hH1 : ∀ w : Cartesian → Cartesian, ContDiff ℝ 1 w →
      MemLp w 2 (volume.restrict U) → MemLp (fderiv ℝ w) 2 (volume.restrict U) →
      MemLp (pushVelocity F w) 2 (volume.restrict (F '' U)) ∧
      MemLp (fderiv ℝ (pushVelocity F w)) 2 (volume.restrict (F '' U)) ∧
      ((∫ y in F '' U, ‖pushVelocity F w y‖ ^ 2) +
        (∫ y in F '' U, ‖fderiv ℝ (pushVelocity F w) y‖ ^ 2)) ≤
        C * ((∫ x in U, ‖w x‖ ^ 2) + (∫ x in U, ‖fderiv ℝ w x‖ ^ 2))) :
    ‖pushVelocityGraph F hF hI U‖ ≤ Real.sqrt (3 * C) := by
  let T := pushVelocityGraph F hF hI U
  have hC₃ : 0 ≤ 3 * C := mul_nonneg (by norm_num) hC
  have hClosed : IsClosed {w : zeroTraceGraph U | ‖T w‖ ≤ Real.sqrt (3 * C) * ‖w‖} :=
    isClosed_le T.continuous.norm (continuous_const.mul continuous_norm)
  refine ContinuousLinearMap.opNorm_le_bound T (Real.sqrt_nonneg _) fun w => ?_
  refine (testEmbedding_dense U).induction_on w hClosed ?_
  intro u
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
  obtain ⟨_, hDv₂, hSmooth⟩ := hH1 w hw ((memLp_testField hw hwK).restrict U) hDw₂
  have hSource : (∫ x in U, ‖fderiv ℝ w x‖ ^ 2) ≤ ∫ x in U, ‖gradientEntries w x‖ ^ 2 :=
    integral_mono (integrable_norm_sq hDw₂) (integrable_norm_sq ((memLp_testGradient hw hwK).restrict U))
      (opNorm_fderiv_sq_le_gradientEntries_sq w)
  have hSourceSum : ((∫ x in U, ‖w x‖ ^ 2) + ∫ x in U, ‖fderiv ℝ w x‖ ^ 2) ≤
      ((∫ x in U, ‖w x‖ ^ 2) + ∫ x in U, ‖gradientEntries w x‖ ^ 2) := add_le_add le_rfl hSource
  have hTarget : (∫ y in F '' U, ‖gradientEntries v y‖ ^ 2) ≤
      3 * ∫ y in F '' U, ‖fderiv ℝ v y‖ ^ 2 := by
    rw [← integral_const_mul]
    exact integral_mono (integrable_norm_sq ((memLp_testGradient hv hvK).restrict (F '' U)))
      ((integrable_norm_sq hDv₂).const_mul 3) (gradientEntries_sq_le_three_opNorm_fderiv_sq v)
  have hVel : 0 ≤ ∫ y in F '' U, ‖v y‖ ^ 2 := integral_nonneg fun _ => sq_nonneg _
  have hNorm : ‖compactFieldJet v hv hvK hvU‖ ≤
      Real.sqrt (3 * C) * ‖compactFieldJet w hw hwK hwU‖ := by
    apply (sq_le_sq₀ (norm_nonneg (compactFieldJet v hv hvK hvU))
      (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg (compactFieldJet w hw hwK hwU)))).mp
    rw [mul_pow, Real.sq_sqrt hC₃, compactFieldJet_norm_sq_on hv hvK hvU,
      compactFieldJet_norm_sq_on hw hwK hwU]
    calc
      _ ≤ 3 * ((∫ y in F '' U, ‖v y‖ ^ 2) + ∫ y in F '' U, ‖fderiv ℝ v y‖ ^ 2) := by
        linarith only [hTarget, hVel]
      _ ≤ 3 * (C * ((∫ x in U, ‖w x‖ ^ 2) + ∫ x in U, ‖fderiv ℝ w x‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left hSmooth (by norm_num)
      _ ≤ _ := by
        simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hSourceSum hC₃
  change ‖pushVelocityGraph F hF hI U (testEmbedding U u)‖ ≤
    Real.sqrt (3 * C) * ‖testEmbedding U u‖
  rw [testEmbedding_apply, pushVelocityGraph_testJet F hF hI hU hK hne]
  exact hNorm

/-- The physical mean-zero inverse has the product of the three operator bounds. -/
theorem exists_cutDomain_meanZeroDivergenceLift_bound (F : Cartesian ≃ₜ Cartesian)
    (hF : ContDiff ℝ 2 F) (hI : ContDiff ℝ 1 F.symm) {U : Set Cartesian}
    (hU : IsOpen U) (hUb : IsBounded U) (hK : IsCompact (closure U)) (hne : U.Nonempty)
    (hVb : IsBounded (F '' U)) {M L : ℝ} (hM : 0 ≤ M)
    (hUpper : ∀ x ∈ U, jacobian F x ≤ M) (hPush : ‖pushVelocityGraph F hF hI U‖ ≤ L)
    (B : meanZeroL2 U hUb →L[ℝ] zeroTraceGraph U)
    (hB : ∀ q, restrictedDivergence U (B q) = (q : Lp ℝ 2 (volume.restrict U))) :
    ∃ B' : meanZeroL2 (F '' U) hVb →L[ℝ] zeroTraceGraph (F '' U),
      (∀ q, restrictedDivergence (F '' U) (B' q) = (q : Lp ℝ 2 (volume.restrict (F '' U)))) ∧
      ‖B'‖ ≤ L * (‖B‖ * Real.sqrt M) := by
  let hF₁ : ContDiff ℝ 1 F := hF.of_le (by norm_num)
  let P := pullDensityLp F hF₁ hI hU.measurableSet hM hUpper
  let Q : meanZeroL2 (F '' U) hVb →L[ℝ] meanZeroL2 U hUb :=
    (P.comp (meanZeroL2 (F '' U) hVb).subtypeL).codRestrict (meanZeroL2 U hUb) fun q =>
      (mem_meanZeroL2_iff hUb (P q)).mpr
        ((integral_pullDensityLp F hF₁ hI hU.measurableSet hM hUpper q).trans
          ((mem_meanZeroL2_iff hVb (q : Lp ℝ 2 (volume.restrict (F '' U)))).mp q.property))
  let T := pushVelocityGraph F hF hI U
  have hL : 0 ≤ L := (norm_nonneg T).trans hPush
  have hQ : ‖Q‖ ≤ Real.sqrt M :=
    ContinuousLinearMap.opNorm_le_bound Q (Real.sqrt_nonneg _) fun q =>
      norm_pullDensityLp_le F hF₁ hI hU.measurableSet hM hUpper q
  refine ⟨T.comp (B.comp Q), ?_, ?_⟩
  · intro q
    apply injective_pullDensityLp F hF₁ hI hU.measurableSet hM hUpper
    change P (restrictedDivergence (F '' U) (T (B (Q q)))) = P q
    calc
      _ = restrictedDivergence U (B (Q q)) :=
        pullDensityLp_restrictedDivergence_pushVelocityGraph F hF hI hU hK hne hM hUpper (B (Q q))
      _ = (Q q : Lp ℝ 2 (volume.restrict U)) := hB (Q q)
      _ = P q := rfl
  · calc
      ‖T.comp (B.comp Q)‖ ≤ ‖T‖ * ‖B.comp Q‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ ‖T‖ * (‖B‖ * ‖Q‖) :=
        mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le B Q) (norm_nonneg T)
      _ ≤ L * (‖B‖ * Real.sqrt M) :=
        mul_le_mul hPush (mul_le_mul_of_nonneg_left hQ (norm_nonneg B))
          (mul_nonneg (norm_nonneg B) (norm_nonneg Q)) hL

end

end DropFormation.Manuscript.AppB.Lemma01UniformPiolaGraph
