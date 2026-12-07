import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Ring

/-!
# Time integration of the exterior jet bounds

At a fixed exterior label the material time is the scalar time in Appendix E.
The height lower bound controls the time derivative of each jet, and the
stage restriction bounds the change from the initial value.
-/

namespace DropFormation.Manuscript.AppE.Lemma01ExteriorJetIntegral

open Set

/-- The pointwise improvement `far:outer-threshold` on a fixed exterior label.
Here `t` is physical time divided by six and `aTime` differentiates `a` in
that scalar time. -/
theorem exterior_jets_le {H : ℝ → ℝ} {a aTime q : ℕ → ℝ → ℝ}
    {t c₀ m₀ χ η₀ Pout Bd ε : ℝ} (ht : 0 ≤ t) (hc₀ : 0 < c₀)
    (hGap : 0 < χ - η₀) (hPout : 0 ≤ Pout) (hε : 0 ≤ ε)
    (hTime : t ≤ m₀ / (χ - η₀)) (hThreshold : m₀ * Pout ≤ c₀ * (χ - η₀))
    (hHeight : ∀ u ∈ Icc 0 t, c₀ ≤ H u)
    (hInitial : ∀ j : ℕ, 1 ≤ j → j ≤ 4 → |a j 0| ≤ Bd * ε ^ j)
    (hDeriv : ∀ j : ℕ, 1 ≤ j → j ≤ 4 → ∀ u ∈ Icc 0 t,
      HasDerivWithinAt (a j) (aTime j u) (Icc 0 t) u)
    (hMaterial : ∀ j : ℕ, 1 ≤ j → j ≤ 4 → ∀ u ∈ Icc 0 t, q j u = H u * aTime j u)
    (hQ : ∀ j : ℕ, 1 ≤ j → j ≤ 4 → ∀ u ∈ Icc 0 t, |q j u| ≤ Pout * ε ^ j) :
    ∀ j : ℕ, 1 ≤ j → j ≤ 4 → |a j t| ≤ (Bd + 1) * ε ^ j := by
  have hStage : t * Pout ≤ c₀ := by
    calc
      t * Pout ≤ (m₀ / (χ - η₀)) * Pout := mul_le_mul_of_nonneg_right hTime hPout
      _ = m₀ * Pout / (χ - η₀) := by ring
      _ ≤ c₀ := (div_le_iff₀ hGap).2 hThreshold
  intro j hj hj₄
  have hRate (u : ℝ) (hu : u ∈ Icc 0 t) : ‖aTime j u‖ ≤ (Pout * ε ^ j) / c₀ := by
    have hProduct := hQ j hj hj₄ u hu
    rw [hMaterial j hj hj₄ u hu, abs_mul, abs_of_pos (hc₀.trans_le (hHeight u hu))] at hProduct
    have hScaled := (mul_le_mul_of_nonneg_right (hHeight u hu) (abs_nonneg (aTime j u))).trans hProduct
    rw [Real.norm_eq_abs, le_div_iff₀ hc₀, mul_comm (|aTime j u|) c₀]
    exact hScaled
  have hDiff : |a j t - a j 0| ≤ ((Pout * ε ^ j) / c₀) * t := by
    have hEstimate := (convex_Icc (0 : ℝ) t).norm_image_sub_le_of_norm_hasDerivWithin_le
      (hDeriv j hj hj₄) hRate (left_mem_Icc.mpr ht) (right_mem_Icc.mpr ht)
    simpa only [Real.norm_eq_abs, sub_zero, abs_of_nonneg ht] using hEstimate
  have hUnit : (t * Pout) / c₀ ≤ 1 := (div_le_iff₀ hc₀).2 (by simpa only [one_mul] using hStage)
  have hDrift : ((Pout * ε ^ j) / c₀) * t ≤ ε ^ j := by
    calc
      _ = ((t * Pout) / c₀) * ε ^ j := by ring
      _ ≤ 1 * ε ^ j := mul_le_mul_of_nonneg_right hUnit (pow_nonneg hε _)
      _ = _ := one_mul _
  calc
    |a j t| = |(a j t - a j 0) + a j 0| := by rw [sub_add_cancel]
    _ ≤ |a j t - a j 0| + |a j 0| := abs_add_le _ _
    _ ≤ ε ^ j + Bd * ε ^ j := add_le_add (hDiff.trans hDrift) (hInitial j hj hj₄)
    _ = (Bd + 1) * ε ^ j := by ring

end DropFormation.Manuscript.AppE.Lemma01ExteriorJetIntegral
