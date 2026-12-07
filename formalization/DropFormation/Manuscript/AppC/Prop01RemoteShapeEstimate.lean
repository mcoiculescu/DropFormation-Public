import DropFormation.Manuscript.AppC.Prop01ForwardDifferenceError
import DropFormation.Manuscript.AppC.Prop01Perturbation

/-!
# The finite-difference estimate for a remote shape derivative

The two faces of the forward-difference cube differ by an increment in
one prescribed submodule. A bound on the corresponding profile comparison
and the next Fréchet derivative gives the localization exponent in
Proposition C.1(c).
-/

set_option autoImplicit false

namespace DropFormation.Manuscript.AppC.Prop01RemoteShapeEstimate

open Metric Set
open scoped BigOperators ContDiff
open Prop01ForwardDifference Prop01ForwardDifferenceError Prop01Perturbation

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

private theorem remoteStep_pos {r c d : ℝ} {m : ℕ} (hr : 0 < r) (hm : 0 < m) :
    0 < remoteStep r c d m := by
  have hm₀ : 0 < (m : ℝ) := by exact_mod_cast hm
  exact mul_pos (div_pos hr (mul_pos (by norm_num) hm₀)) (Real.exp_pos _)

private theorem mul_remoteStep {r c d : ℝ} {m : ℕ} (hm : 0 < m) :
    (m : ℝ) * remoteStep r c d m =
      (r / 4) * Real.exp (-c * d / ((m : ℝ) + 1)) := by
  have hm₀ : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  unfold remoteStep
  rw [← mul_assoc, ← mul_div_assoc, mul_comm (4 : ℝ) (m : ℝ), mul_div_mul_left r 4 hm₀]

/-- The coefficient before the exponential in the exact cube estimate. -/
noncomputable def remoteShapeConstant (r B D : ℝ) (m : ℕ) : ℝ :=
  (2 : ℝ) ^ m * B * (4 * (m : ℝ) / r) ^ m + D * (r / 4)

private theorem norm_iteratedFDeriv_remote_of_unit [CompleteSpace F]
    {m : ℕ} (hm : 0 < m) {f : E → F} {r c d B D : ℝ}
    (hr : 0 < r) (hc : 0 ≤ c) (hd : 0 ≤ d) (hB : 0 ≤ B)
    (hf : ContDiffOn ℝ (m + 1 : ℕ) f (ball 0 r))
    (hderiv : ∀ y ∈ closedBall 0 (r / 2), ‖iteratedFDeriv ℝ (m + 1) f y‖ ≤ D)
    (Z : Submodule ℝ E)
    (hcompare : ∀ p ∈ closedBall 0 (r / 2), ∀ q ∈ closedBall 0 (r / 2), q - p ∈ Z →
      ‖f q - f p‖ ≤ B * Real.exp (-c * d))
    {x : E} (hx : ‖x‖ ≤ r / 4) (v : Fin m → E) (hv : ∀ i, ‖v i‖ ≤ 1)
    (i : Fin m) (hi : v i ∈ Z) :
    ‖iteratedFDeriv ℝ m f x v‖ ≤
      remoteShapeConstant r B D m * Real.exp (-c * d / ((m : ℝ) + 1)) := by
  let t := remoteStep r c d m
  let q := Real.exp (-c * d / ((m : ℝ) + 1))
  have ht : 0 < t := remoteStep_pos hr hm
  have hq₁ : q ≤ 1 := by
    apply Real.exp_le_one_iff.mpr
    exact div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc) hd) (by positivity)
  have hmul : (m : ℝ) * t = (r / 4) * q := mul_remoteStep hm
  have hsize : ‖x‖ + (m : ℝ) * t ≤ r / 2 := by
    rw [hmul]
    calc
      _ ≤ r / 4 + r / 4 := add_le_add hx (mul_le_of_le_one_right (by positivity) hq₁)
      _ = _ := by ring
  have hvertex (ε : Fin m → Bool) : forwardDifferenceVertex t v x ε ∈ closedBall 0 (r / 2) := by
    rw [mem_closedBall, dist_zero_right]
    have hsum : (∑ j, (if ε j then t else 0) • v j) =
        ∑ j, if ε j then t • v j else 0 := by
      apply Finset.sum_congr rfl
      intro j _
      cases ε j <;> simp
    rw [forwardDifferenceVertex, ← hsum]
    apply norm_add_sum_smul_remoteStep_le_half hr hc hd hm x v _ hx hv
    intro j
    change 0 ≤ (if ε j then t else 0) ∧ (if ε j then t else 0) ≤ t
    cases ε j <;> simp [ht.le]
  have hpair (ε : Fin m → Bool) (hε : ε i = false) :
      ‖f (forwardDifferenceVertex t v x ε + t • v i) - f (forwardDifferenceVertex t v x ε)‖ ≤
        B * Real.exp (-c * d) := by
    apply hcompare _ (hvertex ε)
    · rw [forwardDifferenceVertex_add_direction t v x ε i hε]
      exact hvertex (Function.update ε i true)
    · rw [add_sub_cancel_left]
      exact Z.smul_mem t hi
  have hnorm := norm_forwardDifference_le_of_vertex_pairs t f v x i
    (mul_nonneg hB (Real.exp_nonneg _)) hpair
  have hterm : ‖((t ^ m)⁻¹ : ℝ) • forwardDifference t f v x‖ ≤
      ((2 : ℝ) ^ m * B * (4 * (m : ℝ) / r) ^ m) * q := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (pow_nonneg ht.le _)), ← inv_pow]
    calc
      _ ≤ t⁻¹ ^ m * ((2 : ℝ) ^ m * (B * Real.exp (-c * d))) :=
        mul_le_mul_of_nonneg_left hnorm (pow_nonneg (inv_nonneg.mpr ht.le) _)
      _ = ((2 : ℝ) ^ m * B) * (t⁻¹ ^ m * Real.exp (-c * d)) := by ring
      _ = _ := by
        dsimp only [t]
        rw [remoteStep_pow_inv_mul_exp hr hm]
        exact (mul_assoc ((2 : ℝ) ^ m * B) ((4 * (m : ℝ) / r) ^ m) q).symm
  have herr := norm_normalizedForwardDifference_sub_iteratedFDeriv_le
    (by linarith : r / 2 < r) ht hf hderiv v hv hsize
  rw [hmul] at herr
  calc
    ‖iteratedFDeriv ℝ m f x v‖ ≤
        ‖((t ^ m)⁻¹ : ℝ) • forwardDifference t f v x‖ +
          ‖((t ^ m)⁻¹ : ℝ) • forwardDifference t f v x - iteratedFDeriv ℝ m f x v‖ :=
      norm_le_norm_add_norm_sub _ _
    _ ≤ _ := by
      refine (add_le_add hterm herr).trans_eq ?_
      unfold remoteShapeConstant
      ring

/-- The actual mixed Fréchet derivative has the remote comparison exponent
with all direction norms restored by multilinearity. -/
theorem norm_iteratedFDeriv_remote [CompleteSpace F]
    {m : ℕ} (hm : 0 < m) {f : E → F} {r c d B D : ℝ}
    (hr : 0 < r) (hc : 0 ≤ c) (hd : 0 ≤ d) (hB : 0 ≤ B)
    (hf : ContDiffOn ℝ (m + 1 : ℕ) f (ball 0 r))
    (hderiv : ∀ y ∈ closedBall 0 (r / 2), ‖iteratedFDeriv ℝ (m + 1) f y‖ ≤ D)
    (Z : Submodule ℝ E)
    (hcompare : ∀ p ∈ closedBall 0 (r / 2), ∀ q ∈ closedBall 0 (r / 2), q - p ∈ Z →
      ‖f q - f p‖ ≤ B * Real.exp (-c * d))
    {x : E} (hx : ‖x‖ ≤ r / 4) (v : Fin m → E) (i : Fin m) (hi : v i ∈ Z) :
    ‖iteratedFDeriv ℝ m f x v‖ ≤
      remoteShapeConstant r B D m * Real.exp (-c * d / ((m : ℝ) + 1)) * ∏ j, ‖v j‖ := by
  classical
  by_cases hzero : ∃ j, v j = 0
  · obtain ⟨j, hj⟩ := hzero
    rw [(iteratedFDeriv ℝ m f x).map_coord_zero j hj, norm_zero,
      Finset.prod_eq_zero (Finset.mem_univ j) (by rw [hj, norm_zero]), mul_zero]
  · let w : Fin m → E := fun j => ‖v j‖⁻¹ • v j
    have hpos (j : Fin m) : 0 < ‖v j‖ := norm_pos_iff.mpr (fun h => hzero ⟨j, h⟩)
    have hw (j : Fin m) : ‖w j‖ ≤ 1 := by
      change ‖‖v j‖⁻¹ • v j‖ ≤ 1
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (hpos j)), inv_mul_cancel₀ (hpos j).ne']
    have hwi : w i ∈ Z := Z.smul_mem _ hi
    have hunit := norm_iteratedFDeriv_remote_of_unit hm hr hc hd hB hf hderiv Z hcompare hx w hw i hwi
    have hdir : (fun j => ‖v j‖ • w j) = v := by
      funext j
      dsimp only [w]
      rw [smul_smul, mul_inv_cancel₀ (hpos j).ne', one_smul]
    have hmult := (iteratedFDeriv ℝ m f x).map_smul_univ (fun j => ‖v j‖) w
    rw [hdir] at hmult
    rw [hmult, norm_smul, Real.norm_eq_abs, abs_of_nonneg (Finset.prod_nonneg fun _ _ => norm_nonneg _),
      mul_comm (∏ j, ‖v j‖)]
    exact mul_le_mul_of_nonneg_right hunit (Finset.prod_nonneg fun _ _ => norm_nonneg _)

end DropFormation.Manuscript.AppC.Prop01RemoteShapeEstimate
