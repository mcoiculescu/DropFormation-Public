import Mathlib.Analysis.Normed.Module.Multilinear.Basic

/-!
# Inner and exterior directions in a partition term of Lemma D.2

The product of the inner direction norms gains the sum of the block sizes.
Every term involving an exterior direction instead uses the exponential
localization estimate from C.1(c).
-/

namespace DropFormation.Manuscript.AppD.Lemma02PartitionEstimates

open scoped BigOperators

theorem norm_innerPartitionTerm_le {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {m j : ℕ}
    (D : ContinuousMultilinearMap ℝ (fun _ : Fin m => X) Y) (f : Fin m → X)
    (weight : Fin m → ℕ) {u C P : ℝ}
    (hP : ‖D‖ ≤ P) (hWeight : ∑ i, weight i = j)
    (hf : ∀ i, ‖f i‖ ≤ C * u ^ weight i) :
    ‖D f‖ ≤ P * C ^ m * u ^ j := by
  calc
    _ ≤ ‖D‖ * ∏ i, ‖f i‖ := D.le_opNorm f
    _ ≤ P * ∏ i, (C * u ^ weight i) := mul_le_mul hP
      (Finset.prod_le_prod (fun _ _ => norm_nonneg _) (fun i _ => hf i))
      (Finset.prod_nonneg fun _ _ => norm_nonneg _) ((norm_nonneg D).trans hP)
    _ = _ := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        Finset.prod_pow_eq_pow_sum, hWeight, mul_assoc]

/-- Expanding a partition term over the inner and exterior parts bounds the total with the
original order `j`. The localized exterior estimate supplies ten powers before summation. -/
theorem norm_partitionTerm_le_of_exterior {X Y : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] {m j : ℕ}
    (D : ContinuousMultilinearMap ℝ (fun _ : Fin m => X) Y) (inner outer : Fin m → X)
    (weight : Fin m → ℕ) {u C P : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) (hC : 1 ≤ C)
    (hP : ‖D‖ ≤ P) (hj : j ≤ 5) (hWeight : ∑ i, weight i = j)
    (hInner : ∀ i, ‖inner i‖ ≤ C * u ^ weight i)
    (hNorm : ∀ i, ‖inner i‖ ≤ 1 ∧ ‖outer i‖ ≤ 1)
    (hExterior : ∀ S : Finset (Fin m), S ≠ Finset.univ →
      ‖D (S.piecewise inner outer)‖ ≤ P * u ^ (10 : ℕ) * ∏ i, ‖S.piecewise inner outer i‖) :
    ‖D (inner + outer)‖ ≤ (2 : ℝ) ^ m * (P * C ^ m * u ^ j) := by
  classical
  have hP₀ : 0 ≤ P := (norm_nonneg D).trans hP
  have hTerm (S : Finset (Fin m)) : ‖D (S.piecewise inner outer)‖ ≤ P * C ^ m * u ^ j := by
    rcases eq_or_ne S Finset.univ with rfl | hS
    · simpa only [Finset.piecewise_univ] using
        norm_innerPartitionTerm_le D inner weight hP hWeight hInner
    · have hProd : ∏ i, ‖S.piecewise inner outer i‖ ≤ 1 := by
        refine Finset.prod_le_one (fun _ _ => norm_nonneg _) fun i _ => ?_
        by_cases hi : i ∈ S
        · simpa only [Finset.piecewise_eq_of_mem _ _ _ hi] using (hNorm i).1
        · simpa only [Finset.piecewise_eq_of_notMem _ _ _ hi] using (hNorm i).2
      calc
        _ ≤ P * u ^ (10 : ℕ) * ∏ i, ‖S.piecewise inner outer i‖ := hExterior S hS
        _ ≤ P * u ^ (10 : ℕ) := mul_le_of_le_one_right (by positivity) hProd
        _ ≤ P * u ^ j := mul_le_mul_of_nonneg_left
          (pow_le_pow_of_le_one hu.1 hu.2 (hj.trans (by norm_num))) hP₀
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hP₀ (one_le_pow₀ hC))
          (pow_nonneg hu.1 _)
  have hExpand : D (inner + outer) = ∑ S : Finset (Fin m), D (S.piecewise inner outer) :=
    D.toMultilinearMap.map_add_univ inner outer
  rw [hExpand]
  calc
    _ ≤ ∑ S : Finset (Fin m), ‖D (S.piecewise inner outer)‖ := norm_sum_le _ _
    _ ≤ ∑ _ : Finset (Fin m), P * C ^ m * u ^ j := Finset.sum_le_sum fun S _ => hTerm S
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_finset,
        Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]

end DropFormation.Manuscript.AppD.Lemma02PartitionEstimates
