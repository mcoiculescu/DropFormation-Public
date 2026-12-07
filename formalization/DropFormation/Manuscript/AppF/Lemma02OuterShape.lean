import DropFormation.Manuscript.AppF.Prop01ProfileJets
import DropFormation.Manuscript.AppF.Lemma02ShapeComp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

namespace DropFormation.Manuscript.AppF.Lemma02OuterShape

open Set Filter Similarity
open scoped Interval Topology

/-- The upper inverse slope controls the normalized label relative to the
signed profile coordinate. -/
theorem inverse_slope_label_bound {S : ℝ → ℝ} {y : ℝ}
    (h0 : S 0 = 0) (hc : ContinuousOn S [[0,y]])
    (hd : ∀ z ∈ [[0,y]], DifferentiableAt ℝ S z ∧ 0 ≤ deriv S z ∧ deriv S z ≤ 4) :
    |S y| ≤ 4 * |y| := by
  rcases lt_trichotomy y 0 with hy | rfl | hy
  · have hc' : ContinuousOn S (Icc y 0) := by simpa [uIcc_of_ge hy.le] using hc
    have hdiff : DifferentiableOn ℝ S (Ioo y 0) := by
      intro z hz
      have hz' : z ∈ [[(0 : ℝ),y]] := by simpa [uIcc_of_ge hy.le] using Ioo_subset_Icc_self hz
      exact (hd z hz').1.differentiableWithinAt
    obtain ⟨r, hr, hrEq⟩ := exists_deriv_eq_slope S hy hc' hdiff
    have hr' : r ∈ [[(0 : ℝ),y]] := by simpa [uIcc_of_ge hy.le] using Ioo_subset_Icc_self hr
    have hSlope := (hd r hr').2
    rw [hrEq, h0] at hSlope
    have hDen : 0 < 0-y := by linarith
    have hLow := (le_div_iff₀ hDen).1 hSlope.1
    have hHigh := (div_le_iff₀ hDen).1 hSlope.2
    have hSign : S y ≤ 0 := by linarith
    rw [abs_of_nonpos hSign, abs_of_neg hy]
    linarith
  · simp [h0]
  · have hc' : ContinuousOn S (Icc 0 y) := by simpa [uIcc_of_le hy.le] using hc
    have hdiff : DifferentiableOn ℝ S (Ioo 0 y) := by
      intro z hz
      have hz' : z ∈ [[(0 : ℝ),y]] := by simpa [uIcc_of_le hy.le] using Ioo_subset_Icc_self hz
      exact (hd z hz').1.differentiableWithinAt
    obtain ⟨r, hr, hrEq⟩ := exists_deriv_eq_slope S hy hc' hdiff
    have hr' : r ∈ [[(0 : ℝ),y]] := by simpa [uIcc_of_le hy.le] using Ioo_subset_Icc_self hr
    have hSlope := (hd r hr').2
    rw [hrEq, h0, sub_zero, sub_zero] at hSlope
    have hLow := (le_div_iff₀ hy).1 hSlope.1
    have hHigh := (div_le_iff₀ hy).1 hSlope.2
    have hSign : 0 ≤ S y := by linarith
    rw [abs_of_nonneg hSign, abs_of_pos hy]
    linarith

private theorem common_profile_bound (δ : ℝ) (hδ : 2 < δ) :
    ∃ D > (0 : ℝ), ∀ j : ℕ, 1 ≤ j → j ≤ 4 → ∀ y : ℝ,
      |iteratedDeriv j (profile δ hδ) y| ≤
        D * profile δ hδ y / (Real.sqrt (1+y^2))^j := by
  choose M hM hJ using fun j : ℕ => profile_iteratedDeriv_bound δ hδ j
  let D := 1 + ∑ j ∈ Finset.Icc (1 : ℕ) 4, M j
  have hD : 0 < D := by
    have h := Finset.sum_nonneg (s := Finset.Icc (1 : ℕ) 4) (fun j _ => (hM j).le)
    dsimp [D]
    linarith
  refine ⟨D, hD, ?_⟩
  intro j hj hj₄ y
  let W := Real.sqrt (1+y^2)
  have hW : 0 < W := Real.sqrt_pos.mpr (by positivity)
  have hF : 0 ≤ profile δ hδ y := zero_le_one.trans (one_le_profile δ hδ y)
  have hWle : W ≤ 1+|y| := by
    calc
      W ≤ Real.sqrt ((1+|y|)^2) := Real.sqrt_le_sqrt (by
        nlinarith [sq_abs y, abs_nonneg y])
      _ = _ := Real.sqrt_sq (by positivity)
  have hMle : M j ≤ D := by
    have h := Finset.single_le_sum (s := Finset.Icc (1 : ℕ) 4) (f := M)
      (fun k _ => (hM k).le) (Finset.mem_Icc.mpr ⟨hj, hj₄⟩)
    dsimp [D]
    linarith
  calc
    _ ≤ M j * profile δ hδ y / (1+|y|)^j := hJ j y
    _ ≤ D * profile δ hδ y / (1+|y|)^j :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hMle hF) (by positivity)
    _ ≤ _ := div_le_div_of_nonneg_left (mul_nonneg hD.le hF) (pow_pos hW j)
      (pow_le_pow_left₀ hW.le hWle j)

/-- The far signed branch estimate from the ordinary profile jet bounds
and the four inverse-chart derivative bounds. -/
theorem outer_shape_of_signed_bounds (δ : ℝ) (hδ : 2 < δ) (V : ℝ) (hV : 0 ≤ V) :
    ∃ C > (0 : ℝ), ∀ {Y S : ℝ → ℝ} {y : ℝ},
      ContDiffAt ℝ 4 Y (S y) → ContDiffAt ℝ 4 S y →
      (Y ∘ S) =ᶠ[𝓝 y] profile δ hδ →
      (1/4 : ℝ) ≤ deriv S y → deriv S y ≤ 4 → |S y| ≤ 4*|y| →
      (∀ j : ℕ, 2 ≤ j → j ≤ 4 →
        |iteratedDeriv j S y| ≤ 2*V / (Real.sqrt (1+y^2))^(j-1)) →
      ∀ j : ℕ, 1 ≤ j → j ≤ 4 →
        |iteratedDeriv j Y (S y)| ≤ C * Y (S y) / (Real.sqrt (1+(S y)^2))^j := by
  obtain ⟨D, hD, hProfile⟩ := common_profile_bound δ hδ
  let R := 4+2*V
  have hR : 0 ≤ R := by dsimp [R]; linarith
  obtain ⟨N, hN, hInv⟩ := Lemma02ShapeComp.weighted_shape_at_point D R hD.le hR
  refine ⟨256*N, mul_pos (by norm_num) (by linarith), ?_⟩
  intro Y S y hY hS hEq hSlope hSlopeUp hCross hShape j hj hj₄
  let W := Real.sqrt (1+y^2)
  let U := Real.sqrt (1+(S y)^2)
  have hW : 0 < W := Real.sqrt_pos.mpr (by positivity)
  have hU : 0 < U := Real.sqrt_pos.mpr (by positivity)
  have hHeight : Y (S y) = profile δ hδ y := hEq.eq_of_nhds
  have hPos : 0 < Y (S y) := hHeight.symm ▸ zero_lt_one.trans_le (one_le_profile δ hδ y)
  have hF (j : ℕ) (hj : 1 ≤ j) (hj₄ : j ≤ 4) :
      |iteratedDeriv j (Y ∘ S) y| ≤ D * Y (S y) / W^j := by
    rw [hEq.iteratedDeriv_eq j, hHeight]
    exact hProfile j hj hj₄ y
  have hSbd (j : ℕ) (hj : 1 ≤ j) (hj₄ : j ≤ 4) :
      |iteratedDeriv j S y| ≤ R / W^(j-1) := by
    rcases eq_or_lt_of_le hj with rfl | hgt
    · simp only [iteratedDeriv_one, Nat.sub_self, pow_zero, div_one]
      rw [abs_of_nonneg (show 0 ≤ deriv S y by linarith)]
      dsimp [R]
      linarith
    · exact (hShape j (by omega) hj₄).trans
        (div_le_div_of_nonneg_right (by dsimp [R]; linarith) (pow_nonneg hW.le _))
  have hYBound := hInv hY hS hW hPos hSlope hF hSbd j hj hj₄
  have hCross₂ : (S y)^2 ≤ 16*y^2 := by
    have h := pow_le_pow_left₀ (abs_nonneg _) hCross 2
    simpa only [sq_abs, mul_pow, show (4:ℝ)^2=16 by norm_num] using h
  have hCross' : U ≤ 4 * W := by
    calc
      _ ≤ Real.sqrt (16*(1+y^2)) := Real.sqrt_le_sqrt (by linarith)
      _ = _ := by
        rw [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 16),
          show (16 : ℝ) = 4^2 by norm_num, Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 4)]
  have hjPow : (4:ℝ)^j ≤ 256 := (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 4) hj₄).trans_eq (by norm_num)
  have hNPos : 0 ≤ N := zero_le_one.trans hN
  have hY0 := mul_nonneg hNPos hPos.le
  apply (le_div_iff₀ (pow_pos hU _)).2
  calc
    _ ≤ (N * Y (S y) / W^j) * (4*W)^j :=
      mul_le_mul hYBound (pow_le_pow_left₀ hU.le hCross' j) (pow_nonneg hU.le _)
        (div_nonneg hY0 (pow_nonneg hW.le _))
    _ = (4:ℝ)^j * (N * Y (S y)) := by
      rw [mul_pow, mul_comm ((4:ℝ)^j) (W^j), ← mul_assoc, div_mul_cancel₀ _ (pow_ne_zero _ hW.ne')]
      ring
    _ ≤ _ := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_right hjPow hY0

end DropFormation.Manuscript.AppF.Lemma02OuterShape
