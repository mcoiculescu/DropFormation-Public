import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.Analysis.Normed.Operator.CompleteCodomain
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Bounded operator perturbations for Proposition C.1

The inverse of the cylinder operator has norm at most \(C(1+M)^{3/2}\) in
Appendix C.5. The first results below derive the Neumann radius and the
analyticity and resolvent bounds of the perturbed inverse from that estimate.
The spaces and the coefficient perturbation are parameters of these results.
-/

set_option autoImplicit false

open scoped BigOperators

noncomputable section

namespace DropFormation.Manuscript.AppC.Prop01Perturbation

/-- The perturbation radius in Proposition C.1. -/
def perturbationRadius (c₀ M : ℝ) : ℝ :=
  c₀ * (1 + M) ^ (-(3 / 2) : ℝ)

/-- The radius compensates for the cost of the cylinder inverse. -/
theorem scale_mul_perturbationRadius {c₀ M : ℝ} (hM : 1 ≤ M) :
    (1 + M) ^ (3 / 2 : ℝ) * perturbationRadius c₀ M = c₀ := by
  have hp : 0 < 1 + M := by linarith
  rw [perturbationRadius, ← mul_left_comm, ← Real.rpow_add hp, add_neg_cancel,
    Real.rpow_zero, mul_one]

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace X]

/-- The Neumann parameter obtained by applying the cylinder inverse to the
coefficient perturbation. -/
def neumannParameter (A : X ≃L[ℝ] Y) (B : X →L[ℝ] Y) : X →L[ℝ] X :=
  (A.symm : Y →L[ℝ] X).comp B

/-- The inverse given by the Neumann formula on the small perturbation ball. -/
def perturbedInverse (A : X ≃L[ℝ] Y) (B : X →L[ℝ] Y) : Y →L[ℝ] X :=
  (Ring.inverse (1 + neumannParameter A B)).comp (A.symm : Y →L[ℝ] X)

theorem isUnit_one_add_neumannParameter (A : X ≃L[ℝ] Y) (B : X →L[ℝ] Y)
    (h : ‖neumannParameter A B‖ < 1) :
    IsUnit (1 + neumannParameter A B) := by
  have hneg : ‖-neumannParameter A B‖ < 1 := by simpa only [norm_neg] using h
  simpa only [sub_neg_eq_add, Units.val_oneSub] using (Units.oneSub _ hneg).isUnit

/-- A Neumann parameter of norm at most one half gives an inverse
of \(1+B\) with operator norm at most two. -/
theorem norm_ringInverse_one_add_le_two (B : X →L[ℝ] X) (h : ‖B‖ ≤ (1 / 2 : ℝ)) :
    ‖Ring.inverse (1 + B)‖ ≤ 2 := by
  have hneg : ‖-B‖ < 1 := by rw [norm_neg]; linarith
  rw [← sub_neg_eq_add, ← geom_series_eq_inverse (-B) hneg]
  apply tsum_of_norm_bounded (g := fun n : ℕ => (1 / 2 : ℝ) ^ n)
  · convert hasSum_geometric_of_lt_one (show (0 : ℝ) ≤ 1 / 2 by norm_num)
        (show (1 / 2 : ℝ) < 1 by norm_num) using 1
    norm_num
  · intro n
    cases n with
    | zero =>
        simp only [pow_zero]
        exact ContinuousLinearMap.norm_id_le
    | succ n =>
        exact (norm_pow_le' _ (Nat.succ_pos n)).trans
          (pow_le_pow_left₀ (norm_nonneg _) (by simpa using h) _)

/-- Both inverse identities on the perturbation ball. -/
theorem perturbedInverse_isInverse (A : X ≃L[ℝ] Y) (B : X →L[ℝ] Y)
    (h : ‖neumannParameter A B‖ < 1) :
    (perturbedInverse A B).comp ((A : X →L[ℝ] Y) + B) = 1 ∧
    ((A : X →L[ℝ] Y) + B).comp (perturbedInverse A B) = 1 := by
  let T := 1 + neumannParameter A B
  obtain ⟨u, hu⟩ := isUnit_one_add_neumannParameter A B h
  have hrw : (A : X →L[ℝ] Y) + B = (A : X →L[ℝ] Y).comp T := by
    ext x
    simp [T, neumannParameter]
  have huT : (u : X →L[ℝ] X) = T := hu
  have hleft : (Ring.inverse T) * T = 1 := by rw [← huT, Ring.inverse_unit]; simp
  have hright : T * (Ring.inverse T) = 1 := by rw [← huT, Ring.inverse_unit]; simp
  have hleft_apply (x : X) : Ring.inverse T (T x) = x :=
    congrArg (fun f : X →L[ℝ] X => f x) hleft
  have hright_apply (x : X) : T (Ring.inverse T x) = x :=
    congrArg (fun f : X →L[ℝ] X => f x) hright
  constructor <;> rw [hrw]
  · ext x
    change Ring.inverse T (A.symm (A (T x))) = x
    rw [A.symm_apply_apply, hleft_apply]
  · ext y
    change A (T (Ring.inverse T (A.symm y))) = y
    rw [hright_apply, A.apply_symm_apply]

/-- The operator norm of the perturbed inverse is at most twice the
cylinder inverse norm. -/
theorem norm_perturbedInverse_le (A : X ≃L[ℝ] Y) (B : X →L[ℝ] Y)
    (h : ‖neumannParameter A B‖ ≤ (1 / 2 : ℝ)) :
    ‖perturbedInverse A B‖ ≤ 2 * ‖(A.symm : Y →L[ℝ] X)‖ :=
  (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_mul_of_nonneg_right (norm_ringInverse_one_add_le_two _ h) (norm_nonneg _))

/-- Exact resolvent identity for two coefficient perturbations. -/
theorem perturbedInverse_sub (A : X ≃L[ℝ] Y) (B D : X →L[ℝ] Y)
    (hB : ‖neumannParameter A B‖ < 1) (hD : ‖neumannParameter A D‖ < 1) :
    perturbedInverse A B - perturbedInverse A D =
      (perturbedInverse A B).comp ((D - B).comp (perturbedInverse A D)) := by
  have hleft := (perturbedInverse_isInverse A B hB).1
  have hright := (perturbedInverse_isInverse A D hD).2
  ext y
  have hleft_apply (x : X) : perturbedInverse A B (A x + B x) = x :=
    congrArg (fun f : X →L[ℝ] X => f x) hleft
  have hright_apply : A (perturbedInverse A D y) + D (perturbedInverse A D y) = y :=
    congrArg (fun f : Y →L[ℝ] Y => f y) hright
  change perturbedInverse A B y - perturbedInverse A D y =
    perturbedInverse A B (D (perturbedInverse A D y) - B (perturbedInverse A D y))
  let x := perturbedInverse A D y
  calc
    perturbedInverse A B y - x =
        perturbedInverse A B (A x + D x) - perturbedInverse A B (A x + B x) := by
      rw [hright_apply, hleft_apply]
    _ = perturbedInverse A B (D x - B x) := by
      rw [← map_sub]
      congr 1
      abel

/-- A uniform inverse bound controls the resolvent difference. -/
theorem norm_perturbedInverse_sub_le (A : X ≃L[ℝ] Y) (B D : X →L[ℝ] Y)
    (hB : ‖neumannParameter A B‖ < 1) (hD : ‖neumannParameter A D‖ < 1) :
    ‖perturbedInverse A B - perturbedInverse A D‖ ≤
      ‖perturbedInverse A B‖ * (‖D - B‖ * ‖perturbedInverse A D‖) := by
  rw [perturbedInverse_sub A B D hB hD]
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _))

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

omit [CompleteSpace X] [NormedSpace ℝ P] in
/-- The base inverse bound and the coefficient increment bound give
the small Neumann parameter on the manuscript's precise ball. -/
theorem neumannParameter_norm_le_half (A : X ≃L[ℝ] Y) (B : P → X →L[ℝ] Y)
    {C K c₀ M : ℝ} (hM : 1 ≤ M) (hC : 0 ≤ C) (hK : 0 ≤ K)
    (hc : C * K * c₀ ≤ 1 / 2)
    (hA : ‖(A.symm : Y →L[ℝ] X)‖ ≤ C * (1 + M) ^ (3 / 2 : ℝ))
    (hB : ∀ v, ‖v‖ < perturbationRadius c₀ M → ‖B v‖ ≤ K * ‖v‖)
    (v : P) (hv : ‖v‖ < perturbationRadius c₀ M) :
    ‖neumannParameter A (B v)‖ ≤ (1 / 2 : ℝ) := by
  have hbase : 0 ≤ (1 + M) ^ (3 / 2 : ℝ) := Real.rpow_nonneg (by linarith) _
  calc
    ‖neumannParameter A (B v)‖ ≤ ‖(A.symm : Y →L[ℝ] X)‖ * ‖B v‖ :=
      ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ (C * (1 + M) ^ (3 / 2 : ℝ)) * (K * ‖v‖) :=
      mul_le_mul hA (hB v hv) (norm_nonneg _) (mul_nonneg hC hbase)
    _ ≤ (C * (1 + M) ^ (3 / 2 : ℝ)) * (K * perturbationRadius c₀ M) := by
      gcongr
    _ = C * K * c₀ := by
      rw [show C * (1 + M) ^ (3 / 2 : ℝ) * (K * perturbationRadius c₀ M)
          = C * K * ((1 + M) ^ (3 / 2 : ℝ) * perturbationRadius c₀ M) by ring,
        scale_mul_perturbationRadius hM]
    _ ≤ 1 / 2 := hc

omit [NormedSpace ℝ P] in
/-- The smallness of the graph increment gives the two-sided inverse
with the precise radius and inverse norm bound of Appendix C.5. -/
theorem perturbedInverse_on_perturbationBall (A : X ≃L[ℝ] Y) (B : P → X →L[ℝ] Y)
    {C K c₀ M : ℝ} (hM : 1 ≤ M) (hC : 0 ≤ C) (hK : 0 ≤ K)
    (hc : C * K * c₀ ≤ 1 / 2)
    (hA : ‖(A.symm : Y →L[ℝ] X)‖ ≤ C * (1 + M) ^ (3 / 2 : ℝ))
    (hB : ∀ v, ‖v‖ < perturbationRadius c₀ M → ‖B v‖ ≤ K * ‖v‖)
    (v : P) (hv : ‖v‖ < perturbationRadius c₀ M) :
    (perturbedInverse A (B v)).comp ((A : X →L[ℝ] Y) + B v) = 1 ∧
    ((A : X →L[ℝ] Y) + B v).comp (perturbedInverse A (B v)) = 1 ∧
    ‖perturbedInverse A (B v)‖ ≤ 2 * C * (1 + M) ^ (3 / 2 : ℝ) := by
  have h := neumannParameter_norm_le_half A B hM hC hK hc hA hB v hv
  obtain ⟨hl, hr⟩ := perturbedInverse_isInverse A (B v) (by linarith)
  refine ⟨hl, hr, (norm_perturbedInverse_le A (B v) h).trans ?_⟩
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hA (by norm_num : (0 : ℝ) ≤ 2)

/-- Analytic dependence of the inverse when the coefficient perturbation is
analytic and its Neumann parameter has norm less than one. -/
theorem analyticAt_perturbedInverse (A : X ≃L[ℝ] Y) (B : P → X →L[ℝ] Y)
    (v : P) (hB : AnalyticAt ℝ B v) (h : ‖neumannParameter A (B v)‖ < 1) :
    AnalyticAt ℝ (fun w => perturbedInverse A (B w)) v := by
  let pre : (X →L[ℝ] Y) →L[ℝ] (X →L[ℝ] X) :=
    ContinuousLinearMap.compL ℝ X Y X (A.symm : Y →L[ℝ] X)
  let post : (X →L[ℝ] X) →L[ℝ] (Y →L[ℝ] X) :=
    (ContinuousLinearMap.compL ℝ Y X X).flip (A.symm : Y →L[ℝ] X)
  have hparam : AnalyticAt ℝ (fun w => (1 : X →L[ℝ] X) + pre (B w)) v :=
    analyticAt_const.add ((pre.analyticAt (B v)).comp hB)
  have hinv : AnalyticAt ℝ (Ring.inverse : (X →L[ℝ] X) → (X →L[ℝ] X))
      (1 + pre (B v)) :=
    analyticOnNhd_inverse (𝕜 := ℝ) (A := X →L[ℝ] X) _
      (isUnit_one_add_neumannParameter A (B v) h)
  have hcompose : AnalyticAt ℝ
      (fun w => Ring.inverse (1 + pre (B w))) v :=
    AnalyticAt.comp (f := fun w => 1 + pre (B w)) hinv hparam
  exact (post.analyticAt _).comp (f := fun w => Ring.inverse (1 + pre (B w))) hcompose

/-- Integrating the second derivative on the segment from the cylinder
to the graph bounds the first derivative difference applied to a direction.
This is the initial derivative estimate in part (b). -/
theorem norm_fderiv_sub_apply_le {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    (F : P → Q) (w direction : P) (C : ℝ)
    (hdiff : ∀ z ∈ segment ℝ 0 w, DifferentiableAt ℝ (fderiv ℝ F) z)
    (hBound : ∀ z ∈ segment ℝ 0 w, ‖fderiv ℝ (fderiv ℝ F) z‖ ≤ C) :
    ‖(fderiv ℝ F w - fderiv ℝ F 0) direction‖ ≤ C * ‖w‖ * ‖direction‖ := by
  have h := Convex.norm_image_sub_le_of_norm_fderiv_le hdiff hBound
    (convex_segment (𝕜 := ℝ) (0 : P) w) (left_mem_segment ℝ (0 : P) w) (right_mem_segment ℝ (0 : P) w)
  rw [sub_zero] at h
  exact (ContinuousLinearMap.le_opNorm _ _).trans
    (mul_le_mul_of_nonneg_right h (norm_nonneg _))

/-- The step in the remote-direction finite difference in Appendix C.5. -/
def remoteStep (r c d : ℝ) (m : ℕ) : ℝ :=
  r / (4 * (m : ℝ)) * Real.exp (-c * d / ((m : ℝ) + 1))

/-- All vertices and faces of the finite-difference parameter cube lie
in the half ball on which the Cauchy derivative bounds are available. -/
theorem norm_add_sum_smul_remoteStep_le_half
    {r c d : ℝ} {m : ℕ} (hr : 0 < r) (hc : 0 ≤ c) (hd : 0 ≤ d) (hm : 0 < m)
    (base : P) (directions : Fin m → P) (coords : Fin m → ℝ)
    (hbase : ‖base‖ ≤ r / 4) (hdirections : ∀ i, ‖directions i‖ ≤ 1)
    (hcoords : ∀ i, 0 ≤ coords i ∧ coords i ≤ remoteStep r c d m) :
    ‖base + ∑ i, coords i • directions i‖ ≤ r / 2 := by
  let t := remoteStep r c d m
  have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
  have ht : t ≤ r / (4 * (m : ℝ)) := by
    have hce : Real.exp (-c * d / ((m : ℝ) + 1)) ≤ 1 := by
      apply Real.exp_le_one_iff.mpr
      exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc) hd)
        (by positivity)
    exact mul_le_of_le_one_right (by positivity) hce
  calc
    ‖base + ∑ i, coords i • directions i‖ ≤ ‖base‖ + ‖∑ i, coords i • directions i‖ :=
      norm_add_le _ _
    _ ≤ r / 4 + ∑ _i : Fin m, t := by
      apply add_le_add hbase
      exact (norm_sum_le _ _).trans <| Finset.sum_le_sum fun i _ => by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hcoords i).1]
        exact (mul_le_of_le_one_right (hcoords i).1 (hdirections i)).trans (hcoords i).2
    _ ≤ r / 4 + (m : ℝ) * (r / (4 * (m : ℝ))) := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left ht hm'.le)
    _ = r / 2 := by
      field_simp [ne_of_gt hm']
      ring

/-- The factor in the divided vertex sum has the same exponential
decay as the Taylor error, with an explicit power of the inverse radius. -/
theorem remoteStep_pow_inv_mul_exp
    {r c d : ℝ} {m : ℕ} (hr : 0 < r) (hm : 0 < m) :
    (remoteStep r c d m)⁻¹ ^ m * Real.exp (-c * d) =
      (4 * (m : ℝ) / r) ^ m * Real.exp (-c * d / ((m : ℝ) + 1)) := by
  have hexp : (m : ℝ) * -(-c * d / ((m : ℝ) + 1)) + -c * d =
      -c * d / ((m : ℝ) + 1) := by
    have hden : (m : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hden]
    ring
  have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
  have hstep : (remoteStep r c d m)⁻¹ =
      (4 * (m : ℝ) / r) * (Real.exp (-c * d / ((m : ℝ) + 1)))⁻¹ := by
    rw [remoteStep]
    field_simp [ne_of_gt hr, ne_of_gt hm', Real.exp_ne_zero]
  rw [hstep, mul_pow, ← Real.exp_neg, ← Real.exp_nat_mul,
    mul_assoc, ← Real.exp_add, hexp]

end DropFormation.Manuscript.AppC.Prop01Perturbation
