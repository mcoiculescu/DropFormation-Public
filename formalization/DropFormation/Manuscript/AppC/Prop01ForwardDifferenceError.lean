import DropFormation.Manuscript.AppC.Prop01ForwardDifferenceCube
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Error of the normalized forward difference in Proposition C.1

The cube average of the mixed derivative differs from its value at the
base profile by the bound on the next Fréchet derivative times the
maximal displacement in the cube.
-/

set_option autoImplicit false

namespace DropFormation.Manuscript.AppC.Prop01ForwardDifferenceError

open MeasureTheory Set Metric
open scoped BigOperators ContDiff
open Prop01ForwardDifference Prop01ForwardDifferenceCube

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- All the displacements in a cube of unit directions are bounded by `m*t`. -/
theorem norm_cubePoint_sub_le {m : ℕ} {t : ℝ} (ht : 0 ≤ t) (x : E) (v : Fin m → E)
    (hv : ∀ i, ‖v i‖ ≤ 1) (u : Cube m) :
    ‖cubePoint t x v u - x‖ ≤ (m : ℝ) * t := by
  unfold cubePoint
  rw [add_sub_cancel_left]
  calc
    _ ≤ ∑ i : Fin m, ‖(t * (u i : ℝ)) • v i‖ := norm_sum_le _ _
    _ ≤ ∑ _ : Fin m, t := by
      apply Finset.sum_le_sum
      intro i _
      have hu₀ : 0 ≤ (u i : ℝ) := (u i).property.1
      have hu₁ : (u i : ℝ) ≤ 1 := (u i).property.2
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg ht hu₀)]
      calc
        _ ≤ (t * (u i : ℝ)) * 1 :=
          mul_le_mul_of_nonneg_left (hv i) (mul_nonneg ht hu₀)
        _ ≤ t := by simpa only [mul_one] using mul_le_mul_of_nonneg_left hu₁ ht
    _ = _ := by simp

theorem mem_closedBall_cubePoint {m : ℕ} {r t : ℝ} (ht : 0 ≤ t)
    {x : E} (v : Fin m → E) (hv : ∀ i, ‖v i‖ ≤ 1)
    (hsize : ‖x‖ + (m : ℝ) * t ≤ r) (u : Cube m) :
    cubePoint t x v u ∈ closedBall 0 r := by
  rw [mem_closedBall, dist_zero_right]
  calc
    _ = ‖(cubePoint t x v u - x) + x‖ := by rw [sub_add_cancel]
    _ ≤ ‖cubePoint t x v u - x‖ + ‖x‖ := norm_add_le _ _
    _ = ‖x‖ + ‖cubePoint t x v u - x‖ := add_comm _ _
    _ ≤ ‖x‖ + (m : ℝ) * t := add_le_add le_rfl (norm_cubePoint_sub_le ht x v hv u)
    _ ≤ _ := hsize

/-- The true mixed derivative differs from the normalized difference by at
most the next derivative bound times `m*t`. The cube may touch the closed
inner ball, which is contained in the open differentiability domain. -/
theorem norm_normalizedForwardDifference_sub_iteratedFDeriv_le [CompleteSpace F]
    {m : ℕ} {f : E → F} {r ρ t L : ℝ} {x : E} (hρr : ρ < r) (ht : 0 < t)
    (hf : ContDiffOn ℝ (m + 1 : ℕ) f (ball 0 r))
    (hbound : ∀ y ∈ closedBall 0 ρ, ‖iteratedFDeriv ℝ (m + 1) f y‖ ≤ L)
    (v : Fin m → E) (hv : ∀ i, ‖v i‖ ≤ 1) (hsize : ‖x‖ + (m : ℝ) * t ≤ ρ) :
    ‖((t ^ m)⁻¹ : ℝ) • forwardDifference t f v x - iteratedFDeriv ℝ m f x v‖ ≤
      L * ((m : ℝ) * t) := by
  have hinner : closedBall (0 : E) ρ ⊆ ball 0 r := fun _ h =>
    mem_ball.mpr ((mem_closedBall.mp h).trans_lt hρr)
  have hx : x ∈ closedBall (0 : E) ρ := by
    rw [mem_closedBall, dist_zero_right]
    exact (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) ht.le)).trans hsize
  have hL : 0 ≤ L := (norm_nonneg _).trans (hbound x hx)
  have hcube₀ : ∀ u : Cube m, cubePoint t x v u ∈ closedBall 0 ρ :=
    mem_closedBall_cubePoint ht.le v hv hsize
  have hcube (u : Cube m) : cubePoint t x v u ∈ ball 0 r := hinner (hcube₀ u)
  have hscale : (m : ℕ∞ω) < ((m + 1 : ℕ) : ℕ∞ω) := by exact_mod_cast Nat.lt_succ_self m
  have hjets (y : E) (hy : y ∈ closedBall 0 ρ) :
      ‖iteratedFDeriv ℝ m f y - iteratedFDeriv ℝ m f x‖ ≤ L * ‖y - x‖ := by
    refine Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
      (f := iteratedFDeriv ℝ m f) ?_ ?_ (convex_closedBall (0 : E) ρ) hx hy
    · intro z hz
      exact (hf.contDiffAt (isOpen_ball.mem_nhds (hinner hz))).differentiableAt_iteratedFDeriv hscale
    · intro z hz
      rw [norm_fderiv_iteratedFDeriv]
      exact hbound z hz
  let g : Cube m → F := fun u => iteratedFDeriv ℝ m f (cubePoint t x v u) v
  let v₀ : F := iteratedFDeriv ℝ m f x v
  have hdiff (u : Cube m) : ‖g u - v₀‖ ≤ L * ((m : ℝ) * t) := by
    let D := iteratedFDeriv ℝ m f (cubePoint t x v u) - iteratedFDeriv ℝ m f x
    have hprod : ∏ i : Fin m, ‖v i‖ ≤ 1 :=
      Finset.prod_le_one (fun _ _ => norm_nonneg _) (fun i _ => hv i)
    change ‖D v‖ ≤ _
    calc
      _ ≤ ‖D‖ * ∏ i : Fin m, ‖v i‖ := D.le_opNorm v
      _ ≤ ‖D‖ := mul_le_of_le_one_right (norm_nonneg _) hprod
      _ ≤ L * ‖cubePoint t x v u - x‖ := hjets _ (hcube₀ u)
      _ ≤ _ := mul_le_mul_of_nonneg_left (norm_cubePoint_sub_le ht.le x v hv u) hL
  have hfₘ : ContDiffOn ℝ m f (ball 0 r) := hf.of_le hscale.le
  have hI : Integrable g (cubeMeasure m) :=
    integrable_iteratedFDeriv_on_cube isOpen_ball hfₘ t x v hcube
  have hdiffI : ‖∫ u : Cube m, (g u - v₀) ∂cubeMeasure m‖ ≤ L * ((m : ℝ) * t) := by
    simpa only [probReal_univ, mul_one] using
      (norm_integral_le_of_norm_le_const (μ := cubeMeasure m)
        (Filter.Eventually.of_forall hdiff))
  rw [integral_sub hI (integrable_const v₀), integral_const, probReal_univ, one_smul] at hdiffI
  rw [normalized_forwardDifference_eq_integral_iteratedFDeriv isOpen_ball hfₘ ht.ne' x v hcube]
  exact hdiffI

end DropFormation.Manuscript.AppC.Prop01ForwardDifferenceError
