import DropFormation.Manuscript.S08.HolderJetInterpolation
import Mathlib.Tactic.Linarith

/-!
# Hölder estimates for the exterior drift product

These estimates separate the uniform jet bounds from the quotient-circle Hölder increment.
-/

namespace DropFormation.Manuscript.AppG.ExteriorDriftProductNorm

open scoped BigOperators ContDiff ENNReal

variable {L α M N : ℝ} {k j : ℕ} {f : AddCircle L → ℝ}

/-- The norm bound for the uniform parts of the jets and the top increment. -/
theorem holderEDist_zero_le_of_circleJet_bounds
    (hM : 0 ≤ M) (hN : 0 ≤ N)
    (hJet : ∀ j ≤ k, ∀ x, |circleJet L j f x| ≤ M)
    (hIncrement : ∀ x y : ℝ, |circleJet L k f x - circleJet L k f y| ≤
      N * dist (x : AddCircle L) (y : AddCircle L) ^ α) :
    holderEDist L k α f 0 ≤ ENNReal.ofReal (((k : ℝ) + 1) * M + N) := by
  classical
  have hUniform : holderJetEDist L k f 0 ≤ ENNReal.ofReal (((k : ℝ) + 1) * M) := by
    unfold holderJetEDist
    calc
      _ ≤ ∑ _j ∈ Finset.range (k + 1), ENNReal.ofReal M := by
        apply Finset.sum_le_sum
        intro j hj
        apply iSup_le
        intro x
        rw [edist_dist, Real.dist_eq, circleJet_zero, sub_zero]
        exact ENNReal.ofReal_le_ofReal (hJet j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)) x)
      _ = _ := by
        rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => hM)]
        simp [nsmul_eq_mul]
  have hSeminorm : holderIncrementEDist L k α f 0 ≤ ENNReal.ofReal N := by
    unfold holderIncrementEDist
    apply iSup_le
    intro x
    apply iSup_le
    intro y
    split_ifs with hxy
    · exact zero_le
    let d := dist (x : AddCircle L) (y : AddCircle L)
    have hd : 0 < d := dist_pos.mpr hxy
    have hPow : 0 < d ^ α := Real.rpow_pos_of_pos hd _
    change edist (circleJet L k f x - circleJet L k f y)
      (circleJet L k 0 x - circleJet L k 0 y) / ENNReal.ofReal (d ^ α) ≤ ENNReal.ofReal N
    simp only [circleJet_zero, sub_self]
    rw [edist_dist, Real.dist_eq, sub_zero, ← ENNReal.ofReal_div_of_pos hPow]
    exact ENNReal.ofReal_le_ofReal ((div_le_iff₀ hPow).2 (hIncrement x y))
  calc
    _ ≤ ENNReal.ofReal (((k : ℝ) + 1) * M) + ENNReal.ofReal N := add_le_add hUniform hSeminorm
    _ = _ := by rw [← ENNReal.ofReal_add (mul_nonneg (by positivity) hM) hN]

/-- A bound on each jet and the top Hölder increment bounds the little Hölder norm. -/
theorem littleHolder_norm_le_of_circleJet_bounds (p : LittleHolder L k α)
    (hM : 0 ≤ M) (hN : 0 ≤ N)
    (hJet : ∀ j ≤ k, ∀ x, |circleJet L j p.val.val x| ≤ M)
    (hIncrement : ∀ x y : ℝ, |circleJet L k p.val.val x - circleJet L k p.val.val y| ≤
      N * dist (x : AddCircle L) (y : AddCircle L) ^ α) :
    ‖p‖ ≤ ((k : ℝ) + 1) * M + N := by
  rw [littleHolder_norm]
  exact ENNReal.toReal_le_of_le_ofReal (add_nonneg (mul_nonneg (by positivity) hM) hN)
    (holderEDist_zero_le_of_circleJet_bounds hM hN hJet hIncrement)

/-- Every lower jet has a Hölder increment bound using its own supremum and the next jet. -/
theorem abs_lower_circleJet_sub_le_of_circleJet_bounds
    (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) (hM : 0 ≤ M)
    (hf : ContDiff ℝ k (liftCircle L f)) (hj : j < k)
    (hJet : ∀ i ≤ k, ∀ z, |circleJet L i f z| ≤ M) (x y : ℝ) :
    |circleJet L j f x - circleJet L j f y| ≤
      2 * M * dist (x : AddCircle L) (y : AddCircle L) ^ α := by
  have hDiff : Differentiable ℝ (circleJet L j f) :=
    hf.differentiable_iteratedDeriv j (by exact_mod_cast hj)
  have hSlope (z : ℝ) : ‖deriv (circleJet L j f) z‖ ≤ M := by
    change ‖deriv (iteratedDeriv j (liftCircle L f)) z‖ ≤ M
    rw [← iteratedDeriv_succ, Real.norm_eq_abs]
    exact hJet (j + 1) (Nat.succ_le_of_lt hj) z
  let d := dist (x : AddCircle L) (y : AddCircle L)
  have hLip : |circleJet L j f x - circleJet L j f y| ≤ M * d := by
    simpa only [Real.norm_eq_abs] using
      S08.HolderJetInterpolation.periodic_norm_sub_le_mul_dist
        (circleJet_periodic L j f) hDiff hSlope x y
  change _ ≤ 2 * M * d ^ α
  by_cases hPositive : 0 < d
  · by_cases hSmall : d ≤ 1
    · have hPow : d ≤ d ^ α := by
        simpa only [Real.rpow_one] using
          Real.rpow_le_rpow_of_exponent_ge hPositive hSmall hα₁
      exact hLip.trans ((mul_le_mul_of_nonneg_left hPow hM).trans
        (mul_le_mul_of_nonneg_right (by linarith only [hM]) (Real.rpow_nonneg hPositive.le _)))
    · have hPow : 1 ≤ d ^ α := Real.one_le_rpow (le_of_lt (lt_of_not_ge hSmall)) hα₀
      calc
        _ ≤ |circleJet L j f x| + |circleJet L j f y| := abs_sub _ _
        _ ≤ M + M := add_le_add (hJet j hj.le x) (hJet j hj.le y)
        _ = (2 * M) * 1 := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hPow (by positivity)
  · have hd : d = 0 := le_antisymm (le_of_not_gt hPositive) dist_nonneg
    apply hLip.trans
    rw [hd, mul_zero]
    exact mul_nonneg (by positivity) (Real.rpow_nonneg (le_refl (0 : ℝ)) _)

end DropFormation.Manuscript.AppG.ExteriorDriftProductNorm
