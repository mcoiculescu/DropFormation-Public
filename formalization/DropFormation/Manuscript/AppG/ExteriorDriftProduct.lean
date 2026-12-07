import DropFormation.Manuscript.AppG.ExteriorDriftInterpolation
import DropFormation.Manuscript.AppG.ExteriorDriftProductNorm
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Product estimate for exterior advection

The term with two derivatives on the advected factor retains the uniform
bound of its coefficient. Lower terms use the uniform jets of the advected
factor and the full Hölder norm of the coefficient.
-/

namespace DropFormation.Manuscript.AppG.ExteriorDriftProduct

open ExteriorDriftInterpolation ExteriorDriftProductNorm
open S07.Prop01AxialDerivative
open scoped BigOperators ContDiff

private theorem abs_mul_sub_bound {a b c d A B U V r : ℝ}
    (ha : |a| ≤ A) (hd : |d| ≤ B) (hab : |a - b| ≤ U * r) (hcd : |c - d| ≤ V * r) :
    |a * c - b * d| ≤ (A * V + B * U) * r := by
  rw [show a * c - b * d = a * (c - d) + d * (a - b) by ring]
  calc
    _ ≤ |a * (c - d)| + |d * (a - b)| := abs_add_le _ _
    _ ≤ A * (V * r) + B * (U * r) := by
      rw [abs_mul, abs_mul]
      exact add_le_add (mul_le_mul ha hcd (abs_nonneg _) ((abs_nonneg _).trans ha))
        (mul_le_mul hd hab (abs_nonneg _) ((abs_nonneg _).trans hd))
    _ = _ := by ring

private theorem abs_add_two_mul_add_le (a b c : ℝ) : |a + 2 * b + c| ≤ |a| + 2 * |b| + |c| := by
  calc
    _ ≤ |a + 2 * b| + |c| := abs_add_le _ _
    _ ≤ |a| + |2 * b| + |c| := add_le_add (abs_add_le _ _) le_rfl
    _ = _ := by norm_num [abs_mul]

private theorem product_jet {L α : ℝ} {F v p : LittleHolder L 2 α}
    (hMul : ∀ z : AddCircle L, p z = F z * v z) {j : ℕ} (hj : j ≤ 2) (z : ℝ) :
    circleJet L j p.val.val z = ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) *
      circleJet L i F.val.val z * circleJet L (j - i) v.val.val z := by
  have hLift : liftCircle L p = fun x => liftCircle L F x * liftCircle L v x :=
    funext fun x => hMul (x : AddCircle L)
  have hF : ContDiff ℝ (j : ℕ∞ω) (liftCircle L F) := F.val.property.1.of_le (by exact_mod_cast hj)
  have hv : ContDiff ℝ (j : ℕ∞ω) (liftCircle L v) := v.val.property.1.of_le (by exact_mod_cast hj)
  unfold circleJet
  change iteratedDeriv j (liftCircle L p) z = _
  rw [hLift]
  exact iteratedDeriv_fun_mul hF.contDiffAt hv.contDiffAt

/-- A product in the order-two little Hölder space has a tame bound controlled
by the uniform size of the coefficient and the uniform jets of the other factor. -/
theorem norm_mul_orderTwo_le {L α U N : ℝ} {F v p : LittleHolder L 2 α}
    (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) (hU : 0 ≤ U) (hN : 0 ≤ N)
    (hF : ∀ z : ℝ, |circleJet L 0 F.val.val z| ≤ U)
    (hv : ∀ j ≤ 2, ∀ z : ℝ, |circleJet L j v.val.val z| ≤ N)
    (hMul : ∀ z : AddCircle L, p z = F z * v z) :
    ‖p‖ ≤ 4 * U * ‖v‖ + 22 * ‖F‖ * N := by
  let f (j : ℕ) := circleJet L j F.val.val
  let g (j : ℕ) := circleJet L j v.val.val
  let A := ‖F‖
  let B := ‖v‖
  have hA : 0 ≤ A := norm_nonneg _
  have hB : 0 ≤ B := norm_nonneg _
  have hFbound (i : ℕ) (hi : i ≤ 2) (x : ℝ) : |f i x| ≤ A :=
    abs_circleJet_le_littleHolder_norm F hi x
  have hVbound (i : ℕ) (hi : i ≤ 2) (x : ℝ) : |g i x| ≤ B :=
    abs_circleJet_le_littleHolder_norm v hi x
  have hJ0 (x : ℝ) : circleJet L 0 p.val.val x = f 0 x * g 0 x := by
    rw [product_jet (F := F) (v := v) (p := p) hMul (by decide : 0 ≤ 2) x]
    simp [f, g]
  have hJ1 (x : ℝ) : circleJet L 1 p.val.val x = f 0 x * g 1 x + f 1 x * g 0 x := by
    rw [product_jet (F := F) (v := v) (p := p) hMul (by decide : 1 ≤ 2) x]
    simp [Finset.sum_range_succ, f, g]
  have hJ2 (x : ℝ) : circleJet L 2 p.val.val x =
      f 0 x * g 2 x + 2 * (f 1 x * g 1 x) + f 2 x * g 0 x := by
    rw [product_jet (F := F) (v := v) (p := p) hMul (by decide : 2 ≤ 2) x]
    norm_num [Finset.sum_range_succ, f, g, Nat.choose]; ring
  have hLead (j : ℕ) (hj : j ≤ 2) (x : ℝ) : |f 0 x * g j x| ≤ U * B := by
    rw [abs_mul]
    exact mul_le_mul (hF x) (hVbound j hj x) (abs_nonneg _) hU
  have hTerm (i j : ℕ) (hi : i ≤ 2) (hj : j ≤ 2) (x : ℝ) : |f i x * g j x| ≤ A * N := by
    rw [abs_mul]
    exact mul_le_mul (hFbound i hi x) (hv j hj x) (abs_nonneg _) hA
  have hSup (j : ℕ) (hj : j ≤ 2) (x : ℝ) : |circleJet L j p.val.val x| ≤ U * B + 3 * A * N := by
    interval_cases j
    · rw [hJ0]
      exact (hLead 0 (by decide) x).trans (le_add_of_nonneg_right (by positivity))
    · rw [hJ1]
      exact ((abs_add_le _ _).trans (add_le_add (hLead 1 (by decide) x) (hTerm 1 0 (by decide)
        (by decide) x))).trans (by linarith only [mul_nonneg hA hN])
    · rw [hJ2]
      calc
        _ ≤ |f 0 x * g 2 x| + 2 * |f 1 x * g 1 x| + |f 2 x * g 0 x| := abs_add_two_mul_add_le _ _ _
        _ ≤ U * B + 2 * (A * N) + A * N :=
          add_le_add (add_le_add (hLead 2 le_rfl x)
            (mul_le_mul_of_nonneg_left (hTerm 1 1 (by decide) (by decide) x) (by norm_num)))
            (hTerm 2 0 le_rfl (by decide) x)
        _ = _ := by ring
  have hInc (x y : ℝ) : |circleJet L 2 p.val.val x - circleJet L 2 p.val.val y| ≤
      (U * B + 13 * A * N) * dist (x : AddCircle L) (y : AddCircle L) ^ α := by
    let r := dist (x : AddCircle L) (y : AddCircle L) ^ α
    have hF0 : |f 0 x - f 0 y| ≤ (2 * A) * r :=
      abs_lower_circleJet_sub_le_of_circleJet_bounds hα₀ hα₁ hA F.val.property.1
        (by decide : 0 < 2) hFbound x y
    have hF1 : |f 1 x - f 1 y| ≤ (2 * A) * r :=
      abs_lower_circleJet_sub_le_of_circleJet_bounds hα₀ hα₁ hA F.val.property.1
        (by decide : 1 < 2) hFbound x y
    have hF2 : |f 2 x - f 2 y| ≤ A * r := abs_top_circleJet_sub_le F x y
    have hV0 : |g 0 x - g 0 y| ≤ (2 * N) * r :=
      abs_lower_circleJet_sub_le_of_circleJet_bounds hα₀ hα₁ hN v.val.property.1
        (by decide : 0 < 2) hv x y
    have hV1 : |g 1 x - g 1 y| ≤ (2 * N) * r :=
      abs_lower_circleJet_sub_le_of_circleJet_bounds hα₀ hα₁ hN v.val.property.1
        (by decide : 1 < 2) hv x y
    have hV2 : |g 2 x - g 2 y| ≤ B * r := abs_top_circleJet_sub_le v x y
    have h0 := abs_mul_sub_bound (hF x) (hv 2 le_rfl y) hF0 hV2
    have h1 := abs_mul_sub_bound (hFbound 1 (by decide) x) (hv 1 (by decide) y) hF1 hV1
    have h2 := abs_mul_sub_bound (hFbound 2 le_rfl x) (hv 0 (by decide) y) hF2 hV0
    rw [hJ2 x, hJ2 y]
    rw [show f 0 x * g 2 x + 2 * (f 1 x * g 1 x) + f 2 x * g 0 x -
        (f 0 y * g 2 y + 2 * (f 1 y * g 1 y) + f 2 y * g 0 y) =
      (f 0 x * g 2 x - f 0 y * g 2 y) + 2 * (f 1 x * g 1 x - f 1 y * g 1 y) +
        (f 2 x * g 0 x - f 2 y * g 0 y) by ring]
    calc
      _ ≤ _ := (abs_add_two_mul_add_le _ _ _).trans
        (add_le_add (add_le_add h0 (mul_le_mul_of_nonneg_left h1 (by norm_num))) h2)
      _ = _ := by change _ = (U * B + 13 * A * N) * r; ring
  have hNorm := littleHolder_norm_le_of_circleJet_bounds p
    (M := U * B + 3 * A * N) (N := U * B + 13 * A * N)
    (by positivity) (by positivity) hSup hInc
  calc
    ‖p‖ ≤ ((2 : ℝ) + 1) * (U * B + 3 * A * N) + (U * B + 13 * A * N) := hNorm
    _ = _ := by change _ = 4 * U * B + 22 * A * N; ring

/-- With the derivative as the advected factor the small part controls the
order-three norm, and the interpolation remainder controls only the lower norm. -/
theorem exists_advection_interpolation_constant {L α : ℝ}
    (hL : 0 < L) (hα : 0 < α) (hα₁ : α ≤ 1) {ν : ℝ} (hν : 0 < ν) :
    ∃ Cν > 0, ∀ {U : ℝ}, 0 ≤ U → ∀ (F p : LittleHolder L 2 α) (Y : LittleHolder L 3 α),
      (∀ x : ℝ, |circleJet L 0 F.val.val x| ≤ U) →
      (∀ z : AddCircle L, p z = F z * axialDerivative Y z) →
      ‖p‖ ≤ (4 * U + ν * ‖F‖) * ‖Y‖ +
        (Cν * ‖F‖) * ‖lowerAxialOrder hL hα.le hα₁ Y‖ := by
  obtain ⟨K, hK, hjets⟩ := exists_exterior_C3_interpolation_constant hL hα hα₁
    (show 0 < ν / 22 by positivity)
  refine ⟨22 * K, by positivity, ?_⟩
  intro U hU F p Y hF hMul
  let N := (ν / 22) * ‖Y‖ + K * ‖lowerAxialOrder hL hα.le hα₁ Y‖
  have hN : 0 ≤ N := by dsimp only [N]; positivity
  have hV (j : ℕ) (hj : j ≤ 2) (x : ℝ) : |circleJet L j (axialDerivative Y).val.val x| ≤ N := by
    change |iteratedDeriv j (liftCircle L (axialDerivative Y).val.val) x| ≤ N
    have hD : liftCircle L (axialDerivative Y).val.val = deriv (liftCircle L Y) :=
      liftCircle_axialDerivative Y
    rw [hD, ← iteratedDeriv_succ']
    exact hjets Y (j + 1) (by omega) x
  calc
    ‖p‖ ≤ 4 * U * ‖axialDerivative Y‖ + 22 * ‖F‖ * N :=
      norm_mul_orderTwo_le hα.le hα₁ hU hN hF hV hMul
    _ ≤ 4 * U * ‖Y‖ + 22 * ‖F‖ * N := add_le_add
      (mul_le_mul_of_nonneg_left (norm_axialDerivative_apply_le Y) (by positivity)) le_rfl
    _ = _ := by dsimp only [N]; ring

end DropFormation.Manuscript.AppG.ExteriorDriftProduct
