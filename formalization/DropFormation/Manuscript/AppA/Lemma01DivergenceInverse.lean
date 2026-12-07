import DropFormation.Manuscript.AppA.Lemma01DilationData
import DropFormation.Manuscript.AppA.Lemma01DilationDivergence
import DropFormation.Manuscript.AppA.Lemma01DilationGeometry
import DropFormation.Manuscript.AppA.Lemma01MeanZeroInverse

/-!
# The divergence inverse on a star-shaped domain

Normalize the star centers to the unit ball, solve there, and rescale
the zero-trace velocity. The powers of the dilation in the source and
gradient norms cancel, leaving the ratio of diameter to ball radius.
-/

namespace DropFormation.Manuscript.AppA.Lemma01DivergenceInverse

open Bornology MeasureTheory Metric Set
open DropFormation.Manuscript.AppA.Lemma01Dilation
open DropFormation.Manuscript.AppA.Lemma01DilationGraph
open DropFormation.Manuscript.AppA.Lemma01LiftExtension
open DropFormation.Manuscript.AppA.Lemma01LpRestriction
open DropFormation.Manuscript.AppA.Lemma01MeanZeroInverse
open DropFormation.Manuscript.AppA.Lemma01ZeroTraceGraph

noncomputable section

set_option maxHeartbeats 900000 in
/-- The star-shaped domain inverse with the squared gradient constant
`C * (diam U / ρ)^5`. -/
theorem exists_meanZeroDivergenceLift :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {U : Set Cartesian} (hU : IsOpen U) (hUb : IsBounded U),
      U.Nonempty → ∀ (c : Cartesian) {ρ : ℝ}, 0 < ρ →
        (∀ x ∈ ball c ρ, StarConvex ℝ x U) →
        ∃ B : meanZeroL2 U hUb →L[ℝ] zeroTraceGraph U,
          (∀ q, divergenceClass U (B q) = zeroExtendLp U hU.measurableSet q) ∧
          (∀ q, restrictionLp U (divergenceClass U (B q)) = (q : Lp ℝ 2 (volume.restrict U))) ∧
          ∀ q, ‖gradientComponent U (B q)‖ ≤ Real.sqrt (C * (diam U / ρ) ^ 5) * ‖q‖ := by
  obtain ⟨C, hC, hNormalized⟩ := exists_normalized_meanZeroDivergenceLift_diam
  refine ⟨C, hC, ?_⟩
  intro U hU hUb hNE c ρ hρ hStar
  let V := normalizedDomain c ρ hρ.ne' U
  let hV : IsOpen V := isOpen_normalizedDomain c hρ hU
  let hVb : IsBounded V := isBounded_normalizedDomain c hρ hUb
  obtain ⟨B, hDivGlobal, _, hGrad⟩ := hNormalized hV hVb
    (nonempty_normalizedDomain c hρ hNE)
    (fun _ hx ↦ starConvex_normalizedDomain_of_mem_ball c hρ hStar hx)
  let Q : meanZeroL2 U hUb →L[ℝ] meanZeroL2 V hVb :=
    ((normalizeDatum c hρ hU.measurableSet).comp (meanZeroL2 U hUb).subtypeL).codRestrict
      (meanZeroL2 V hVb) fun q ↦ (mem_meanZeroL2_iff hVb _).2 (by
        change (∫ y in V, normalizeDatum c hρ hU.measurableSet q y) = 0
        rw [integral_normalizeDatum, (mem_meanZeroL2_iff hUb _).1 q.property, mul_zero])
  let T := rescaleZeroTraceGraph c hρ U
  have hDiv (q : meanZeroL2 U hUb) :
      divergenceClass U (T (B (Q q))) = zeroExtendLp U hU.measurableSet q := by
    rw [divergenceClass_rescaleZeroTraceGraph c hρ U, hDivGlobal]
    change lpDilation c hρ (zeroExtendLp V hV.measurableSet
      (normalizeDatum c hρ hU.measurableSet q)) = _
    rw [zeroExtendLp_normalizeDatum, lpDilation_lpNormalize]
  refine ⟨T.comp (B.comp Q), hDiv, ?_, ?_⟩
  · intro q
    change restrictionLp U (divergenceClass U (T (B (Q q)))) = _
    rw [hDiv, restrictionLp_zeroExtendLp]
  · intro q
    change ‖gradientComponent U (T (B (Q q)))‖ ≤ _
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).1
    have hNormSq := (sq_le_sq₀ (norm_nonneg _)
      (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).2 (hGrad (Q q))
    rw [gradientComponent_rescaleZeroTraceGraph c hρ U, norm_lpDilation_sq]
    calc
      _ ≤ ρ ^ 3 * (Real.sqrt (C * diam V ^ 5) * ‖Q q‖) ^ 2 :=
        mul_le_mul_of_nonneg_left hNormSq (pow_nonneg hρ.le _)
      _ = _ := by
        have hQ : ‖Q q‖ ^ 2 = (ρ ^ 3)⁻¹ * ‖q‖ ^ 2 := norm_normalizeDatum_sq c hρ hU.measurableSet q
        have hd : diam V = diam U / ρ := diam_normalizedDomain c hρ U
        rw [mul_pow, mul_pow, hQ, hd]
        set a := (Real.sqrt (C * (diam U / ρ) ^ 5)) ^ 2
        calc
          _ = a * (ρ ^ 3 * (ρ ^ 3)⁻¹) * ‖q‖ ^ 2 := by ring
          _ = _ := by rw [mul_inv_cancel₀ (pow_ne_zero _ hρ.ne'), mul_one]

/-- The gradient bound in the (C(d/ρ)^{5/2}) form of Lemma A.1. -/
theorem exists_meanZeroDivergenceLift_gradient_bound :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {U : Set Cartesian}, IsOpen U → ∀ (hUb : IsBounded U),
      U.Nonempty → ∀ (c : Cartesian) {ρ : ℝ}, 0 < ρ →
        (∀ x ∈ ball c ρ, StarConvex ℝ x U) →
        ∃ B : meanZeroL2 U hUb →L[ℝ] zeroTraceGraph U,
          (∀ q, restrictionLp U (divergenceClass U (B q)) = (q : Lp ℝ 2 (volume.restrict U))) ∧
          ∀ q, ‖gradientComponent U (B q)‖ ≤ K * (diam U / ρ) ^ (5 / 2 : ℝ) * ‖q‖ := by
  obtain ⟨C, hC, hLift⟩ := exists_meanZeroDivergenceLift
  refine ⟨Real.sqrt C, Real.sqrt_nonneg _, ?_⟩
  intro U hU hUb hNE c ρ hρ hStar
  obtain ⟨B, _, hRight, hGrad⟩ := hLift hU hUb hNE c hρ hStar
  refine ⟨B, hRight, fun q ↦ (hGrad q).trans_eq ?_⟩
  have hRatio : 0 ≤ diam U / ρ := div_nonneg diam_nonneg hρ.le
  rw [Real.sqrt_mul hC, Real.sqrt_eq_rpow ((diam U / ρ) ^ 5),
    ← Real.rpow_natCast_mul hRatio 5]
  norm_num

/-- In particular, a bounded open convex reference cylinder has a
bounded zero-trace inverse on its mean-zero data. -/
theorem exists_convex_meanZeroDivergenceLift {U : Set Cartesian}
    (hU : IsOpen U) (hUb : IsBounded U) (hNE : U.Nonempty) (hConv : Convex ℝ U) :
    ∃ B : meanZeroL2 U hUb →L[ℝ] zeroTraceGraph U,
      ∀ q, restrictionLp U (divergenceClass U (B q)) = (q : Lp ℝ 2 (volume.restrict U)) := by
  obtain ⟨c, hc⟩ := hNE
  obtain ⟨ρ, hρ, hBall⟩ := Metric.isOpen_iff.mp hU c hc
  obtain ⟨_, _, hLift⟩ := exists_meanZeroDivergenceLift_gradient_bound
  obtain ⟨B, hRight, _⟩ := hLift hU hUb ⟨c, hc⟩ c hρ
    (fun x hx ↦ hConv.starConvex (hBall hx))
  exact ⟨B, hRight⟩

end

end DropFormation.Manuscript.AppA.Lemma01DivergenceInverse
