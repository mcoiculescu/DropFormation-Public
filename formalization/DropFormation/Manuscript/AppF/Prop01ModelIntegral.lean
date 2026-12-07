import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Proposition F.1, uniform period of the initial model

The model term \(G^{-2}\) is bounded above by a constant times
\(|x|^{-2/δ}\) away from the origin. The condition \(2<δ\) gives an
integrable majorant on the unit period. The upper height bound gives
a positive lower bound on the integral.
-/

noncomputable section

namespace DropFormation.Manuscript.AppF

open MeasureTheory Set

/-- A uniform positive lower bound for the integral of the inverse square. -/
def inverseSquareLower (δ C : ℝ) : ℝ :=
  (C * (3 / 2)) ^ (-2 / δ)

/-- A uniform upper bound for the integral of the inverse square. -/
def inverseSquareUpper (δ c : ℝ) : ℝ :=
  c ^ (-2 / δ) * (2 * (1 / 2 : ℝ) ^ (1 - 2 / δ) / (1 - 2 / δ))

theorem inverseSquareLower_pos {δ C : ℝ} (hC : 0 < C) :
    0 < inverseSquareLower δ C :=
  Real.rpow_pos_of_pos (by positivity) _

theorem inverseSquareUpper_pos {δ c : ℝ} (hδ : 2 < δ) (hc : 0 < c) :
    0 < inverseSquareUpper δ c := by
  have hδ₀ : 0 < δ := by linarith
  have hp : 0 < 1 - 2 / δ := sub_pos.mpr ((div_lt_iff₀ hδ₀).mpr (by linarith))
  unfold inverseSquareUpper
  positivity

private theorem rpow_profile_inv_sq {δ G : ℝ} (hδ : 0 < δ) (hG : 0 < G) :
    (G ^ δ) ^ (-2 / δ) = (G ^ 2)⁻¹ := by
  rw [← Real.rpow_mul hG.le]
  have h : δ * (-2 / δ) = -2 := by
    rw [← mul_div_assoc, mul_div_cancel_left₀ _ hδ.ne']
  rw [h, Real.rpow_neg hG.le, Real.rpow_ofNat]

/-- The integral of \(|x|^p\) on the unit period when \(p>-1\). -/
private theorem integral_abs_rpow_unit (p : ℝ) (hp : -1 < p) :
    IntervalIntegrable (fun x : ℝ => |x| ^ p) volume (-(1 / 2)) (1 / 2) ∧
    (∫ x in (-(1 / 2 : ℝ))..(1 / 2), |x| ^ p) =
      2 * (1 / 2 : ℝ) ^ (1 + p) / (1 + p) := by
  have hi : IntervalIntegrable (fun x : ℝ => x ^ p) volume 0 (1 / 2) :=
    intervalIntegral.intervalIntegrable_rpow' hp
  have hiAbs : IntervalIntegrable (fun x : ℝ => |x| ^ p) volume 0 (1 / 2) := by
    refine hi.congr ?_
    intro x hx
    rw [uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)] at hx
    change x ^ p = |x| ^ p
    rw [abs_of_nonneg hx.1.le]
  have hiNeg : IntervalIntegrable (fun x : ℝ => |x| ^ p) volume (-(1 / 2)) 0 := by
    rw [IntervalIntegrable.iff_comp_neg, neg_zero, neg_neg]
    simpa only [abs_neg] using hiAbs.symm
  have hPos : (∫ x in (0 : ℝ)..(1 / 2), |x| ^ p) =
      (1 / 2 : ℝ) ^ (p + 1) / (p + 1) := by
    have hAbsEq : (∫ x in (0 : ℝ)..(1 / 2), |x| ^ p) =
        ∫ x in (0 : ℝ)..(1 / 2), x ^ p := by
      refine intervalIntegral.integral_congr ?_
      intro x hx
      rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)] at hx
      change |x| ^ p = x ^ p
      rw [abs_of_nonneg hx.1]
    rw [hAbsEq, integral_rpow (Or.inl hp),
      Real.zero_rpow (by linarith : p + 1 ≠ 0), sub_zero]
  have hNeg :
      (∫ x in (-(1 / 2 : ℝ))..0, |x| ^ p) = ∫ x in (0 : ℝ)..(1 / 2), |x| ^ p := by
    simpa only [neg_zero, abs_neg] using
      (intervalIntegral.integral_comp_neg (a := 0) (b := (1 / 2 : ℝ))
        (f := fun x : ℝ => |x| ^ p)).symm
  refine ⟨hiNeg.trans hiAbs, ?_⟩
  rw [← intervalIntegral.integral_add_adjacent_intervals hiNeg hiAbs, hNeg, hPos, add_comm 1 p]
  ring

/-- Height comparisons for the model give uniform bounds on its inverse-square integral. -/
theorem integral_inv_sq_model_bounds {δ c C m : ℝ} {G : ℝ → ℝ}
    (hδ : 2 < δ) (hc : 0 < c) (hC : 0 < C) (hm : 0 < m) (hm₁ : m ≤ 1)
    (hcont : ContinuousOn G (Icc (-(1 / 2)) (1 / 2)))
    (hpos : ∀ x ∈ Icc (-(1 / 2)) (1 / 2), 0 < G x)
    (hlower : ∀ x ∈ Icc (-(1 / 2)) (1 / 2), c * (m ^ δ + |x|) ≤ G x ^ δ)
    (hupper : ∀ x ∈ Icc (-(1 / 2)) (1 / 2), G x ^ δ ≤ C * (m ^ δ + |x|)) :
    let I := ∫ x in (-(1 / 2 : ℝ))..(1 / 2), (G x ^ 2)⁻¹
    inverseSquareLower δ C ≤ I ∧ I ≤ inverseSquareUpper δ c := by
  dsimp only
  have hδ₀ : 0 < δ := by linarith
  have hp₀ : -2 / δ ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by norm_num) hδ₀.le
  have horder : (-(1 / 2) : ℝ) ≤ 1 / 2 := by norm_num
  let g : ℝ → ℝ := fun x => (G x ^ 2)⁻¹
  have hgCont : ContinuousOn g (Icc (-(1 / 2)) (1 / 2)) :=
    (hcont.pow 2).inv₀ (fun x hx => pow_ne_zero _ (hpos x hx).ne')
  have hg : IntervalIntegrable g volume (-(1 / 2)) (1 / 2) :=
    hgCont.intervalIntegrable_of_Icc horder
  constructor
  · calc
      inverseSquareLower δ C =
          ∫ _x in (-(1 / 2 : ℝ))..(1 / 2), inverseSquareLower δ C := by
        rw [intervalIntegral.integral_const, smul_eq_mul]
        ring
      _ ≤ _ := by
        refine intervalIntegral.integral_mono_on horder
          (continuous_const.intervalIntegrable _ _) hg ?_
        intro x hx
        have hx' : |x| ≤ (1 / 2 : ℝ) := abs_le.mpr hx
        have hm' : m ^ δ ≤ 1 := Real.rpow_le_one hm.le hm₁ hδ₀.le
        have hG : G x ^ δ ≤ C * (3 / 2) :=
          (hupper x hx).trans (mul_le_mul_of_nonneg_left (by linarith) hC.le)
        change inverseSquareLower δ C ≤ (G x ^ 2)⁻¹
        rw [← rpow_profile_inv_sq hδ₀ (hpos x hx)]
        exact Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos (hpos x hx) _) hG hp₀
  · let p := -2 / δ
    have hp : -1 < p := (lt_div_iff₀ hδ₀).mpr (by linarith)
    obtain ⟨hi, hVal⟩ := integral_abs_rpow_unit p hp
    calc
      _ ≤ ∫ x in (-(1 / 2 : ℝ))..(1 / 2), c ^ p * |x| ^ p := by
        refine intervalIntegral.integral_mono_ae_restrict horder hg (hi.const_mul _) ?_
        have hne : ∀ᵐ x ∂volume.restrict (Icc (-(1 / 2 : ℝ)) (1 / 2)), x ≠ 0 :=
          ae_restrict_of_ae (volume.ae_ne 0)
        filter_upwards [ae_restrict_mem measurableSet_Icc, hne] with x hx hx₀
        have hG : c * |x| ≤ G x ^ δ :=
          (mul_le_mul_of_nonneg_left
            (le_add_of_nonneg_left (Real.rpow_nonneg hm.le _)) hc.le).trans (hlower x hx)
        change (G x ^ 2)⁻¹ ≤ c ^ p * |x| ^ p
        rw [← rpow_profile_inv_sq hδ₀ (hpos x hx), ← Real.mul_rpow hc.le (abs_nonneg x)]
        exact Real.rpow_le_rpow_of_nonpos (mul_pos hc (abs_pos.mpr hx₀)) hG hp₀
      _ = inverseSquareUpper δ c := by
        rw [intervalIntegral.integral_const_mul, hVal]
        simp only [inverseSquareUpper, sub_eq_add_neg, neg_div, p]

/-- Strict bounds for the reciprocal volume period, uniform in both small parameters. -/
theorem model_inverse_scale_bounds {δ c C L₁ : ℝ}
    (hδ : 2 < δ) (hc : 0 < c) (hC : 0 < C) (hL₁ : 0 < L₁) :
    ∃ lowerScale upperScale : ℝ, 0 < lowerScale ∧ 0 < upperScale ∧
      ∀ {m ε : ℝ} {G : ℝ → ℝ}, 0 < m → m ≤ 1 → 0 < ε →
        ContinuousOn G (Icc (-(1 / 2)) (1 / 2)) →
        (∀ x ∈ Icc (-(1 / 2)) (1 / 2), 0 < G x) →
        (∀ x ∈ Icc (-(1 / 2)) (1 / 2), c * (m ^ δ + |x|) ≤ G x ^ δ) →
        (∀ x ∈ Icc (-(1 / 2)) (1 / 2), G x ^ δ ≤ C * (m ^ δ + |x|)) →
        let S := L₁ / (ε * ∫ x in (-(1 / 2 : ℝ))..(1 / 2), (G x ^ 2)⁻¹)
        lowerScale * ε < S⁻¹ ∧ S⁻¹ < upperScale * ε := by
  let A := inverseSquareLower δ C / L₁
  let B := inverseSquareUpper δ c / L₁
  have hA : 0 < A := div_pos (inverseSquareLower_pos hC) hL₁
  have hB : 0 < B := div_pos (inverseSquareUpper_pos hδ hc) hL₁
  refine ⟨A / 2, 2 * B, by positivity, by positivity, ?_⟩
  intro m ε G hm hm₁ hε hcont hpos hlower hupper
  obtain ⟨hLower, hUpper⟩ := integral_inv_sq_model_bounds hδ hc hC hm hm₁
    hcont hpos hlower hupper
  let I := ∫ x in (-(1 / 2 : ℝ))..(1 / 2), (G x ^ 2)⁻¹
  change A / 2 * ε < (L₁ / (ε * I))⁻¹ ∧ (L₁ / (ε * I))⁻¹ < 2 * B * ε
  have hScale : (L₁ / (ε * I))⁻¹ = (I / L₁) * ε := by
    rw [inv_div]
    ring
  rw [hScale]
  exact ⟨mul_lt_mul_of_pos_right
      ((half_lt_self hA).trans_le (div_le_div_of_nonneg_right hLower hL₁.le)) hε,
    mul_lt_mul_of_pos_right
      ((div_le_div_of_nonneg_right hUpper hL₁.le).trans_lt (by linarith)) hε⟩

/-- Scaling the similarity profile preserves the height comparison on the unit period. -/
theorem scaled_profile_rpow_bounds {δ c C m x u : ℝ} {f : ℝ → ℝ}
    (hm : 0 < m) (hc : 0 ≤ c) (hC : 0 ≤ C)
    (huLower : |x| / 4 ≤ u) (huUpper : u ≤ |x|)
    (hf : 0 ≤ f (u / m ^ δ))
    (hfLower : c * (1 + |u / m ^ δ|) ≤ f (u / m ^ δ) ^ δ)
    (hfUpper : f (u / m ^ δ) ^ δ ≤ C * (1 + |u / m ^ δ|)) :
    (c / 4) * (m ^ δ + |x|) ≤ (m * f (u / m ^ δ)) ^ δ ∧
      (m * f (u / m ^ δ)) ^ δ ≤ C * (m ^ δ + |x|) := by
  let p := m ^ δ
  have hp : 0 < p := Real.rpow_pos_of_pos hm _
  have hu : 0 ≤ u := (div_nonneg (abs_nonneg x) (by norm_num)).trans huLower
  have hScale : p * (1 + |u / p|) = p + u := by
    rw [abs_of_nonneg (div_nonneg hu hp.le), mul_add, mul_one,
      ← mul_div_assoc, mul_div_cancel_left₀ _ hp.ne']
  change c / 4 * (p + |x|) ≤ (m * f (u / p)) ^ δ ∧
    (m * f (u / p)) ^ δ ≤ C * (p + |x|)
  rw [Real.mul_rpow hm.le hf]
  change c / 4 * (p + |x|) ≤ p * f (u / p) ^ δ ∧
    p * f (u / p) ^ δ ≤ C * (p + |x|)
  constructor
  · calc
      _ = c * ((p + |x|) / 4) := by ring
      _ ≤ c * (p + u) := mul_le_mul_of_nonneg_left (by linarith [hp.le, huLower]) hc
      _ = p * (c * (1 + |u / p|)) := by rw [← hScale]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hfLower hp.le
  · calc
      _ ≤ p * (C * (1 + |u / p|)) := mul_le_mul_of_nonneg_left hfUpper hp.le
      _ = C * (p + u) := by rw [← hScale]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith only [huUpper]) hC

end DropFormation.Manuscript.AppF
