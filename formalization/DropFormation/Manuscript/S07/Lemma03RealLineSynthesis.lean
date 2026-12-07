import DropFormation.Manuscript.S07.Lemma03DyadicSynthesis
import Mathlib.Analysis.Calculus.SmoothSeries

/-!
# Hölder synthesis for Banach-valued functions on the line

Summable bounds on the iterated derivatives give termwise differentiation.
A bound on the next derivative of each block gives the two-scale estimate
for the increment of its highest reconstructed derivative.
-/

open scoped ENNReal ContDiff Topology

namespace DropFormation.Manuscript.S07.Lemma03RealLineSynthesis

open Lemma03DyadicSynthesis

/-- Uniform summable majorants give termwise derivatives on the real line. -/
theorem contDiff_tsum_iteratedDeriv {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {k : ℕ} {f : ℕ → ℝ → E}
    (hf : ∀ n, ContDiff ℝ k (f n)) {W : ℕ → ℕ → ℝ}
    (hW : ∀ j ≤ k, Summable (W j))
    (hjet : ∀ j ≤ k, ∀ n x, ‖iteratedDeriv j (f n) x‖ ≤ W j n) :
    ContDiff ℝ k (fun x => ∑' n, f n x) ∧
      ∀ j ≤ k, iteratedDeriv j (fun x => ∑' n, f n x) =
        fun x => ∑' n, iteratedDeriv j (f n) x := by
  have hWs (j : ℕ) (hj : (j : ℕ∞) ≤ (k : ℕ∞)) : Summable (W j) :=
    hW j (by exact_mod_cast hj)
  have hF (j n : ℕ) (x : ℝ) (hj : (j : ℕ∞) ≤ (k : ℕ∞)) :
      ‖iteratedFDeriv ℝ j (f n) x‖ ≤ W j n := by
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv]
    exact hjet j (by exact_mod_cast hj) n x
  refine ⟨contDiff_tsum hf hWs hF, ?_⟩
  intro j hj
  funext x
  have hj' : (j : ℕ∞) ≤ (k : ℕ∞) := by exact_mod_cast hj
  rw [iteratedDeriv_eq_equiv_comp, Function.comp_apply, iteratedFDeriv_tsum_apply hf hWs hF hj']
  simp_rw [iteratedDeriv_eq_equiv_comp, Function.comp_apply]
  exact (ContinuousMultilinearMap.piFieldEquiv ℝ (Fin j) E).symm.toContinuousLinearEquiv.map_tsum

/-- Dyadic derivative and increment bounds give the bounded Hölder class of the sum. -/
theorem holder_tsum_of_dyadic_jets {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {α B : ℝ} {k : ℕ}
    (hα : 0 < α) (hα₁ : α < 1) (hB : 0 ≤ B) (u : ℕ → ℝ → E)
    (hu : ∀ n, ContDiff ℝ k (u n))
    (hjet : ∀ j ≤ k, ∀ n x, ‖iteratedDeriv j (u n) x‖ ≤ B * ((2 : ℝ) ^ (-α)) ^ n)
    (hinc : ∀ n x y, ‖iteratedDeriv k (u n) x - iteratedDeriv k (u n) y‖ ≤
      B * (((2 : ℝ) ^ (-α)) ^ n * min 1 ((2 : ℝ) ^ n * |x - y|))) :
    ContDiff ℝ k (fun x => ∑' n, u n x) ∧
      (∀ j ≤ k, ∀ x : ℝ, ‖iteratedDeriv j (fun y => ∑' n, u n y) x‖ ≤
        B * (1 - (2 : ℝ) ^ (-α))⁻¹) ∧
      ∀ x y : ℝ, ‖iteratedDeriv k (fun z => ∑' n, u n z) x -
          iteratedDeriv k (fun z => ∑' n, u n z) y‖ ≤
        B * (((2 : ℝ) ^ (1 - α)) / ((2 : ℝ) ^ (1 - α) - 1) +
          (1 - (2 : ℝ) ^ (-α))⁻¹) * |x - y| ^ α := by
  let q : ℝ := (2 : ℝ) ^ (-α)
  have hq₀ : 0 ≤ q := Real.rpow_nonneg (by norm_num) _
  have hq₁ : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_neg_of_pos hα)
  have hgeom : Summable (fun n : ℕ => B * q ^ n) :=
    (summable_geometric_of_lt_one hq₀ hq₁).mul_left B
  have hnorm (j : ℕ) (hj : j ≤ k) (x : ℝ) : Summable (fun n => ‖iteratedDeriv j (u n) x‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => hjet j hj n x) hgeom
  obtain ⟨hcont, hs⟩ := contDiff_tsum_iteratedDeriv hu
    (W := fun _ n => B * q ^ n) (fun _ _ => hgeom) hjet
  refine ⟨hcont, ?_, ?_⟩
  · intro j hj x
    rw [hs j hj]
    calc
      _ ≤ ∑' n, ‖iteratedDeriv j (u n) x‖ := norm_tsum_le_tsum_norm (hnorm j hj x)
      _ ≤ ∑' n, B * q ^ n := (hnorm j hj x).tsum_le_tsum (fun n => hjet j hj n x) hgeom
      _ = _ := by rw [tsum_mul_left, tsum_geometric_of_lt_one hq₀ hq₁]
  · intro x y
    rw [hs k le_rfl]
    exact norm_tsum_sub_le_of_dyadic_increment hα hα₁ (abs_nonneg _) hB
      (hnorm k le_rfl x) (hnorm k le_rfl y) (fun n => hinc n x y)

/-- The mean value bound on each dyadic piece supplies the scaled increment estimate. -/
theorem norm_sub_le_dyadic_of_jet_and_slope {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {a N : ℝ} (ha : 0 ≤ a) (hN : 0 ≤ N) {g : ℝ → E}
    (hg : Differentiable ℝ g) (hbound : ∀ x, ‖g x‖ ≤ a)
    (hslope : ∀ x, ‖deriv g x‖ ≤ a * N) (x y : ℝ) :
    ‖g x - g y‖ ≤ (2 * a) * min 1 (N * |x - y|) := by
  have hpoint : ‖g x - g y‖ ≤ a + a :=
    (norm_sub_le _ _).trans (add_le_add (hbound x) (hbound y))
  have hmv : ‖g x - g y‖ ≤ (a * N) * |x - y| := by
    simpa only [Real.norm_eq_abs] using
      Convex.norm_image_sub_le_of_norm_deriv_le (s := Set.univ) (f := g)
        (fun z _ => hg z) (fun z _ => hslope z) convex_univ (Set.mem_univ y) (Set.mem_univ x)
  rw [mul_min_of_nonneg _ _ (by positivity)]
  apply le_min
  · rw [mul_one]
    linarith
  · refine hmv.trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg hN (abs_nonneg _))

end DropFormation.Manuscript.S07.Lemma03RealLineSynthesis
