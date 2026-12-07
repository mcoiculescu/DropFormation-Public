import DropFormation.Manuscript.AppA.Lemma02C1Test
import DropFormation.Manuscript.AppA.Lemma02TestDensity
import DropFormation.Manuscript.AppA.Lemma02WeakKorn

/-!
# Korn estimates with the transported test

Transport of the test of integral one preserves its normalization and
interior support. The `C¹` weak test extension makes this density admissible.
Uniform volume and pointwise bounds on the test and its derivative give
uniform constants in the quantitative Korn estimate.
-/

open ContinuousLinearMap Filter MeasureTheory Set
open scoped ContDiff ENNReal InnerProductSpace

namespace DropFormation.Manuscript.AppA.Lemma02ChartKorn

open Lemma01Piola Lemma02C1Test Lemma02KornNorm Lemma02TestDensity
  Lemma02WeakIdentity Lemma02WeakKorn Lemma02ZeroTrace Lemma03LocalMollify

private theorem memLp_testPartial_of_c1 {Ω : Set Cartesian} {ψ : Cartesian → ℝ}
    (hψ : ContDiff ℝ 1 ψ) (hψc : HasCompactSupport ψ) (j : Fin 3) :
    MemLp (testPartial j ψ) 2 (volume.restrict Ω) := by
  have hC : Continuous (testPartial j ψ) :=
    (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j 1)).continuous.comp
      (hψ.continuous_fderiv (by norm_num))
  exact hC.memLp_of_hasCompactSupport (hasCompactSupport_partial hψc j)

private theorem norm_toLp_le_const_mul_one {Ω : Set Cartesian} [IsFiniteMeasure (volume.restrict Ω)]
    (hΩ : MeasurableSet Ω) {ψ : Cartesian → ℝ} (hψ : MemLp ψ 2 (volume.restrict Ω))
    {M : ℝ} (hM : 0 ≤ M) (hBound : ∀ x ∈ Ω, ‖ψ x‖ ≤ M) : ‖hψ.toLp ψ‖ ≤ M * ‖oneLp Ω‖ := by
  have h : ‖hψ.toLp ψ‖ ≤ ‖M • oneLp Ω‖ := by
    apply Lp.norm_le_norm_of_ae_le
    have hOne : oneLp Ω =ᵐ[volume.restrict Ω] fun _ => (1 : ℝ) :=
      (memLp_const (1 : ℝ)).coeFn_toLp
    filter_upwards [Lp.coeFn_smul M (oneLp Ω), hOne, hψ.coeFn_toLp, ae_restrict_mem hΩ]
      with x hx h₁ h₂ h₃
    rw [hx, Pi.smul_apply, h₁, smul_eq_mul, mul_one, h₂, Real.norm_of_nonneg hM]
    exact hBound x h₃
  simpa only [norm_smul, Real.norm_of_nonneg hM] using h

theorem norm_oneLp_sq_eq_volume (Ω : Set Cartesian) [IsFiniteMeasure (volume.restrict Ω)] :
    ‖oneLp Ω‖ ^ 2 = (volume : Measure Cartesian).real Ω := by
  have hOne : oneLp Ω =ᵐ[volume.restrict Ω] fun _ => (1 : ℝ) := (memLp_const (1 : ℝ)).coeFn_toLp
  rw [← real_inner_self_eq_norm_sq, inner_eq_integral_reversed hOne hOne]
  simp only [mul_one, setIntegral_const, smul_eq_mul]

set_option maxHeartbeats 1000000 in
private theorem weakDerivative_coordinate_c1 {Ω : Set Cartesian} (hΩ : IsOpen Ω)
    {v : Cartesian → Cartesian} {A : Cartesian → Cartesian →L[ℝ] Cartesian}
    (hWeak : WeakDerivative volume Ω v A) (hv : MemLp v 2 (volume.restrict Ω))
    (hA : MemLp A 2 (volume.restrict Ω)) {ψ : Cartesian → ℝ}
    (hψ : ContDiff ℝ 1 ψ) (hψc : HasCompactSupport ψ) (hψΩ : tsupport ψ ⊆ Ω) (i j : Fin 3) :
    (∫ x in Ω, testPartial j ψ x * v x i) = -(∫ x in Ω, ψ x * A x (EuclideanSpace.single j 1) i) := by
  let P : Cartesian →L[ℝ] ℝ := EuclideanSpace.proj i
  have hVi : MemLp (fun x => v x i) 2 (volume.restrict Ω) := P.comp_memLp' hv
  have hAij : MemLp (fun x => A x (EuclideanSpace.single j 1) i) 2 (volume.restrict Ω) :=
    (gradientEntry i j).comp_memLp' hA
  exact weakScalarPairing_c1 hΩ hVi hAij (EuclideanSpace.single j 1)
    (fun _ hφ hφc hφΩ => weakDerivative_coordinate hWeak hv hA hφ hφc hφΩ i j) hψ hψc hψΩ

set_option maxHeartbeats 1600000 in
/-- The first Korn estimate with a normalized compactly supported `C¹` test. -/
theorem weak_korn_of_bounded_c1_test {Ω : Set Cartesian} [IsFiniteMeasure (volume.restrict Ω)]
    (hΩ : IsOpen Ω) {B M N V : ℝ} (hB : 0 ≤ B) (hM : 0 ≤ M) (hN : 0 ≤ N) (hV : 0 ≤ V)
    (hLift : HasZeroTraceDivergenceLift Ω B) {ψ : Cartesian → ℝ}
    (hψ : ContDiff ℝ 1 ψ) (hψc : HasCompactSupport ψ) (hψΩ : tsupport ψ ⊆ Ω)
    (hNorm : (∫ x in Ω, ψ x) = 1) (hVolume : ‖oneLp Ω‖ ^ 2 ≤ V)
    (hValue : ∀ x ∈ Ω, ‖ψ x‖ ≤ M) (hDerivative : ∀ x ∈ Ω, ‖fderiv ℝ ψ x‖ ≤ N)
    {v : Cartesian → Cartesian} {A : Cartesian → Cartesian →L[ℝ] Cartesian}
    (hWeak : WeakDerivative volume Ω v A) (hv : MemLp v 2 (volume.restrict Ω))
    (hA : MemLp A 2 (volume.restrict Ω)) :
    ‖hv.toLp v‖ + ‖hA.toLp A‖ ≤
      (1 + 81 * B * (1 + M * V) + 9 * (N * V)) * (‖strainLp Ω (hA.toLp A)‖ + ‖hv.toLp v‖) := by
  let hψLp := hψ.continuous.memLp_of_hasCompactSupport (p := 2) (μ := volume.restrict Ω) hψc
  let hD (j : Fin 3) := memLp_testPartial_of_c1 (Ω := Ω) hψ hψc j
  have hUnit (j : Fin 3) : ‖(EuclideanSpace.single j (1 : ℝ) : Cartesian)‖ = 1 := by
    change ‖(PiLp.single 2 j (1 : ℝ) : Cartesian)‖ = 1
    rw [PiLp.norm_single, norm_one]
  have hGrad (j : Fin 3) (x : Cartesian) (hx : x ∈ Ω) : ‖testPartial j ψ x‖ ≤ N := by
    change ‖fderiv ℝ ψ x (EuclideanSpace.single j 1)‖ ≤ N
    refine ((fderiv ℝ ψ x).le_opNorm _).trans ?_
    simpa only [hUnit, mul_one] using hDerivative x hx
  have hProd {k : ℝ} (hk : 0 ≤ k) {L : ℝ} (hL : L ≤ k * ‖oneLp Ω‖) :
      ‖oneLp Ω‖ * L ≤ k * V := by
    calc
      _ ≤ ‖oneLp Ω‖ * (k * ‖oneLp Ω‖) := mul_le_mul_of_nonneg_left hL (norm_nonneg _)
      _ = k * ‖oneLp Ω‖ ^ 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hVolume hk
  exact weak_korn_of_scalar_test hB (mul_nonneg hM hV) (mul_nonneg hN hV) hLift hNorm hψLp hD
    (hProd hM (norm_toLp_le_const_mul_one hΩ.measurableSet hψLp hM hValue))
    (fun j => hProd hN (norm_toLp_le_const_mul_one hΩ.measurableSet (hD j) hN (hGrad j)))
    hWeak hv hA (weakDerivative_coordinate_c1 hΩ hWeak hv hA hψ hψc hψΩ)

set_option maxHeartbeats 1600000 in
/-- The cut-domain estimate with a scalar test transported by the inverse Jacobian. -/
theorem weak_korn_of_transported_test (F : Cartesian ≃ₜ Cartesian)
    (hI : ContDiff ℝ 1 F.symm) (hJ : ContDiff ℝ 1 (jacobian F.symm))
    {U : Set Cartesian} (hU : IsOpen U) [IsFiniteMeasure (volume.restrict (F '' U))]
    {B M N V : ℝ} (hB : 0 ≤ B) (hM : 0 ≤ M) (hN : 0 ≤ N) (hV : 0 ≤ V)
    (hLift : HasZeroTraceDivergenceLift (F '' U) B) {ψ : Cartesian → ℝ}
    (hψ : ContDiff ℝ 1 ψ) (hψc : HasCompactSupport ψ) (hψU : tsupport ψ ⊆ U)
    (hNorm : (∫ x in U, ψ x) = 1) (hVolume : (volume : Measure Cartesian).real (F '' U) ≤ V)
    (hValue : ∀ x ∈ F '' U, ‖pushTestDensity F ψ x‖ ≤ M)
    (hDerivative : ∀ x ∈ F '' U, ‖fderiv ℝ (pushTestDensity F ψ) x‖ ≤ N)
    {v : Cartesian → Cartesian} {A : Cartesian → Cartesian →L[ℝ] Cartesian}
    (hWeak : WeakDerivative volume (F '' U) v A) (hv : MemLp v 2 (volume.restrict (F '' U)))
    (hA : MemLp A 2 (volume.restrict (F '' U))) :
    ‖hv.toLp v‖ + ‖hA.toLp A‖ ≤ (1 + 81 * B * (1 + M * V) + 9 * (N * V)) *
      (‖strainLp (F '' U) (hA.toLp A)‖ + ‖hv.toLp v‖) :=
  weak_korn_of_bounded_c1_test (F.isOpenMap U hU) hB hM hN hV hLift
    (contDiff_pushTestDensity_of_jacobian F hI hJ hψ) (hasCompactSupport_pushTestDensity F hψc)
    ((tsupport_pushTestDensity_subset F ψ).trans (image_mono hψU))
    ((integral_pushTestDensity F hI hU ψ).trans hNorm)
    ((norm_oneLp_sq_eq_volume (F '' U)).trans_le hVolume) hValue hDerivative hWeak hv hA

end DropFormation.Manuscript.AppA.Lemma02ChartKorn
