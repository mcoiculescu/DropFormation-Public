import DropFormation.Manuscript.AppE.Lemma01PairArcBounds
import DropFormation.Manuscript.AppE.Lemma01FirstContactRate

/-!
# Geometric constraints on the first-contact pair in Lemma E.1
-/

namespace DropFormation.Manuscript.AppE.Lemma01FirstContactSeparation

open Set Lemma01PairQuotient Lemma01PairArc Lemma01PairArcBounds

/-- A positive contact level above the long-arc bound has a shortest lift
on which the radius, separation and pair weight have the stated scales. -/
theorem shortLift_at_contact {S ε δ α m c U₁ U₄ L : ℝ}
    {H a₁ a₄ : AddCircle S → ℝ} {x y : AddCircle S}
    (hε : 0 < ε) (hδ : δ ∈ Icc (1 : ℝ) 3) (hα : 0 ≤ α) (hc : 0 < c)
    (hU₁ : 0 ≤ U₁) (hU₄ : 0 ≤ U₄) (hThreshold : δ * U₁ * c ≤ 1 / 250)
    (hq : 4 * (3 - δ) - δ * α ∈ Icc (0 : ℝ) 3)
    (hH : ∀ u, 0 < H u) (hm : m ≤ H x)
    (hDeriv : ∀ u : ℝ, HasDerivAt (fun z : ℝ => H (z : AddCircle S))
      (a₁ (u : AddCircle S) / H (u : AddCircle S) ^ (2 : ℕ)) u)
    (hA₁ : ∀ u, |a₁ u| ≤ U₁ * (ε * H u ^ (3 - δ)))
    (hA₄ : ∀ u, |a₄ u| ≤ U₄ * (ε * H u ^ (3 - δ)) ^ (4 : ℝ))
    (hL : 0 < L) (hLongLevel : 2 * U₄ * (2 : ℝ) ^ (4 * (3 - δ)) / c ^ α < L)
    (hContact : pairModulus ε (4 + α) (4 * (3 - δ) - δ * α) α m H a₄ x y = L) :
    let ell := dist x y
    let b := ε * H x ^ (3 - δ)
    let d := ell / H x ^ (3 : ℕ)
    let N := pairScale ε (4 + α) (4 * (3 - δ) - δ * α) α (H x) (H y) ell
    0 < d ∧ b * d ≤ 2 * c ∧ b ^ (4 + α) * d ^ α / 2 ≤ N ∧
      N ≤ 2 * (b ^ (4 + α) * d ^ α) ∧
      ∃ u v : ℝ, (u : AddCircle S) = x ∧ (v : AddCircle S) = y ∧ |v - u| = ell ∧
        ∀ z ∈ uIcc u v, |H (z : AddCircle S) / H x - 1| ≤ 0.01 := by
  intro ell b d N
  have hxy : x ≠ y := by
    intro hEq
    subst y
    rw [pairModulus_diagonal] at hContact
    exact hL.ne' hContact.symm
  have hell : 0 < ell := dist_pos.mpr hxy
  have hShort : ε * ell < c * ((H x + H y) / 2) ^ δ := by
    by_contra! hLong
    have hBound := pairModulus_le_on_longArc hε hc hα hδ.2 hU₄ (hH x) (hH y) hm
      (hA₄ x) (hA₄ y) hLong
    exact (not_le_of_gt hLongLevel) (hContact ▸ hBound)
  obtain ⟨u, hu⟩ := QuotientAddGroup.mk_surjective x
  obtain ⟨v, hv, huv⟩ := exists_shortestLift u y
  have hLength : |v - u| = ell := by
    simpa only [hu, dist_comm] using huv
  have hA : ∀ z ∈ uIcc u v, |H (z : AddCircle S) / H x - 1| ≤ 0.01 := by
    have hShortLift : ε * |v - u| ≤ c * ((H (u : AddCircle S) + H (v : AddCircle S)) / 2) ^ δ := by
      rw [hLength, hu, hv]
      exact hShort.le
    intro z hz
    rw [← hu]
    exact relativeHeight_of_homogeneousSlope (H := fun w : ℝ => H (w : AddCircle S))
      (a₁ := fun w : ℝ => a₁ (w : AddCircle S)) hδ.1 hU₁ hε hc hThreshold
      (fun w _ => hH _) (fun w _ => hDeriv w) (fun w _ => hA₁ _) hShortLift z hz
  have hPairRatio : |H y / H x - 1| ≤ 0.01 := by
    rw [← hv]
    exact hA v right_mem_uIcc
  have hCap : b * d ≤ 2 * c := radiusScale_mul_length_le ⟨zero_le_one.trans hδ.1, hδ.2⟩
    (hH x) (hH y) hc hPairRatio hShort.le
  have hScale : b ^ (4 + α) * d ^ α / 2 ≤ N ∧ N ≤ 2 * (b ^ (4 + α) * d ^ α) :=
    pairScale_comparable hε (hH x) (hH y) hell.le hPairRatio hq
  exact ⟨div_pos hell (pow_pos (hH x) 3), hCap, hScale.1, hScale.2,
    u, v, hu, hv, hLength, hA⟩

/-- The leading closure rate excludes large rescaled separations and the
fifth-jet estimate excludes a vanishing rescaled separation. -/
theorem separation_mem_Icc_at_contact {b d α N W Δ L A C low high : ℝ}
    (hb : 0 < b) (hd : 0 < d) (hα : 0 < α) (hα' : α < 1)
    (hA : 0 < A) (hC : 0 ≤ C) (hL : 0 < L) (hW : W ≤ 1)
    (hScale : b ^ (4 + α) * d ^ α / 2 ≤ N)
    (hJet : |Δ| ≤ A * b ^ (4 + α) * d) (hContact : W * |Δ| / N = L)
    (hLevel : L ≤ (low + high) / N) {C₀ : ℝ}
    (hLow : low / N ≤ C₀) (hHigh : high / N ≤ 10 * C / d ^ α) (hMargin : C₀ + 1 < L) :
    d ∈ Icc ((L / (2 * A)) ^ (1 / (1 - α) : ℝ)) ((10 * C + 1) ^ (1 / α : ℝ)) := by
  refine ⟨separation_lower_of_contact hα' hA hb hd hL hW hScale hJet hContact, ?_⟩
  by_contra! hFar
  have hSmall := closureDifference_lt_one_threshold hC hα hFar
  rw [add_div] at hLevel
  linarith only [hLevel, hLow, hHigh, hSmall, hMargin]

/-- The absence of weighted first contact yields the unweighted pair modulus
with the constant `exp(32) * L`, including coincident labels. -/
theorem increment_bound_of_weighted_bound {X : Type*} [MetricSpace X]
    {H a₄ : X → ℝ} {ε κ q α m L : ℝ} (hε : 0 < ε) (hα : 0 < α)
    (hm : 0 ≤ m) (hH : ∀ x, 0 < H x)
    (hBound : ∀ x y, pairModulus ε κ q α m H a₄ x y ≤ L) (x y : X) :
    |a₄ x - a₄ y| ≤ Real.exp 32 * L * pairScale ε κ q α (H x) (H y) (dist x y) := by
  by_cases hxy : x = y
  · subst y
    simp only [sub_self, abs_zero, dist_self, Real.zero_rpow hα.ne', pairScale, mul_zero, le_refl]
  have hN : 0 < pairScale ε κ q α (H x) (H y) (dist x y) :=
    mul_pos (mul_pos (Real.rpow_pos_of_pos hε κ)
      (Real.rpow_pos_of_pos (half_pos (add_pos (hH x) (hH y))) q))
      (Real.rpow_pos_of_pos (dist_pos.mpr hxy) α)
  have hW : Real.exp (-32) ≤ firstLabelWeight m (H x) := by
    apply Real.exp_le_exp.mpr
    have hRatio := div_nonneg hm (hH x).le
    linarith only [hRatio]
  have hPoint := (div_le_iff₀ hN).mp (hBound x y)
  have hLow := mul_le_mul_of_nonneg_right hW (abs_nonneg (a₄ x - a₄ y))
  have hMult := mul_le_mul_of_nonneg_left (hLow.trans hPoint) (Real.exp_nonneg 32)
  calc
    _ = Real.exp 32 * (Real.exp (-32) * |a₄ x - a₄ y|) := by
      rw [← mul_assoc, ← Real.exp_add]
      norm_num
    _ ≤ Real.exp 32 * (L * pairScale ε κ q α (H x) (H y) (dist x y)) := hMult
    _ = _ := by ring

end DropFormation.Manuscript.AppE.Lemma01FirstContactSeparation
