import DropFormation.Manuscript.S03.ProfileRegularity
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Tactic.Positivity

/-!
# The local forcing estimates in Proposition 6.1

The residual's second derivative is controlled by interpolation between its
pointwise bound and the third derivative bound. The chart modulation subtracts
its value and the slope measured in the chart coordinate.
-/

namespace DropFormation.Manuscript.S06.Prop01Local

open Set
open scoped Interval

/-- The second-order Stokes closure in the volume label. -/
noncomputable def secondOrderClosure (H Hs Hss T : ℝ) : ℝ :=
  ((3 * H + T) * H ^ 5 * Hss + (7 * H - T) * H ^ 4 * Hs ^ 2) / 4

/-- In the \(\zeta=(s-s_c)/l\) coordinate, the normalized second-order closure
    has the exact common factor \((m^3/l)^2\). -/
theorem secondOrderClosure_normalized {m l : ℝ} (hm : m ≠ 0) (hl : l ≠ 0)
    (X X' X'' T : ℝ) :
    secondOrderClosure (m * X) (m / l * X') (m / l ^ 2 * X'') T / m =
      (m ^ 3 / l) ^ 2 *
        (((3 * X + T / m) * X ^ 5 * X'' + (7 * X - T / m) * X ^ 4 * X' ^ 2) / 4) := by
  unfold secondOrderClosure
  field_simp [hm, hl]

private theorem min_increment_le {v d α : ℝ} (hv : 0 ≤ v) (hd : 0 ≤ d)
    (hα : 0 ≤ α) (hα₁ : α ≤ 1) :
    min (v ^ (2 + α)) (v ^ (1 + α) * d) ≤ v ^ 2 * d ^ α := by
  by_cases hdv : d ≤ v
  · have hsplit : d = d ^ α * d ^ (1 - α) := by
      rw [← Real.rpow_add_of_nonneg hd hα (sub_nonneg.mpr hα₁),
        show α + (1 - α) = 1 by ring, Real.rpow_one]
    have hvsplit : v ^ (1 + α) * v ^ (1 - α) = v ^ 2 := by
      rw [← Real.rpow_add_of_nonneg hv (by positivity) (sub_nonneg.mpr hα₁),
        show 1 + α + (1 - α) = 2 by ring]
      exact Real.rpow_two v
    calc
      _ ≤ v ^ (1 + α) * d := min_le_right _ _
      _ = (v ^ (1 + α) * d ^ (1 - α)) * d ^ α := by
        calc
          _ = v ^ (1 + α) * (d ^ α * d ^ (1 - α)) :=
            congrArg (v ^ (1 + α) * ·) hsplit
          _ = _ := by ring
      _ ≤ (v ^ (1 + α) * v ^ (1 - α)) * d ^ α :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hd hdv (sub_nonneg.mpr hα₁))
            (Real.rpow_nonneg hv _)) (Real.rpow_nonneg hd _)
      _ = _ := by rw [hvsplit]
  · calc
      _ ≤ v ^ (2 + α) := min_le_left _ _
      _ = v ^ 2 * v ^ α := by
        rw [Real.rpow_add_of_nonneg hv (by norm_num) hα, Real.rpow_two]
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hv (le_of_not_ge hdv) hα) (sq_nonneg v)

/-- The local residual increment spends the second and third derivative bounds on the same arc. -/
theorem residual_second_derivative_increment {K : Set ℝ} {r : ℝ → ℝ} {B v α : ℝ}
    (hK : Convex ℝ K) (hB : 0 ≤ B) (hv : 0 ≤ v) (hα : 0 ≤ α) (hα₁ : α ≤ 1)
    (hr : ∀ x ∈ K, HasDerivWithinAt (iteratedDeriv 2 r) (iteratedDeriv 3 r x) K x)
    (h₂ : ∀ x ∈ K, |iteratedDeriv 2 r x| ≤ B * v ^ (2 + α))
    (h₃ : ∀ x ∈ K, |iteratedDeriv 3 r x| ≤ B * v ^ (1 + α))
    {x y : ℝ} (hx : x ∈ K) (hy : y ∈ K) :
    |iteratedDeriv 2 r y - iteratedDeriv 2 r x| ≤ 2 * B * v ^ 2 * |y - x| ^ α := by
  have hDiff : |iteratedDeriv 2 r y - iteratedDeriv 2 r x| ≤ B * v ^ (1 + α) * |y - x| := by
    simpa only [Real.norm_eq_abs] using
      (hK.norm_image_sub_le_of_norm_hasDerivWithin_le hr
        (fun z hz => by simpa only [Real.norm_eq_abs] using h₃ z hz) hx hy)
  have hSup : |iteratedDeriv 2 r y - iteratedDeriv 2 r x| ≤ (2 * B) * v ^ (2 + α) := by
    calc
      _ ≤ |iteratedDeriv 2 r y| + |iteratedDeriv 2 r x| := by
        simpa only [sub_eq_add_neg, abs_neg] using
          abs_add_le (iteratedDeriv 2 r y) (-iteratedDeriv 2 r x)
      _ ≤ B * v ^ (2 + α) + B * v ^ (2 + α) := add_le_add (h₂ y hy) (h₂ x hx)
      _ = _ := by ring
  have hScale : |iteratedDeriv 2 r y - iteratedDeriv 2 r x| ≤
      (2 * B) * (v ^ (1 + α) * |y - x|) := by
    rw [← mul_assoc]
    exact hDiff.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg hv _)) (abs_nonneg _))
  have hmin : |iteratedDeriv 2 r y - iteratedDeriv 2 r x| ≤
      (2 * B) * min (v ^ (2 + α)) (v ^ (1 + α) * |y - x|) := by
    rw [mul_min_of_nonneg _ _ (by positivity)]
    exact le_min hSup hScale
  calc
    _ ≤ (2 * B) * min (v ^ (2 + α)) (v ^ (1 + α) * |y - x|) := hmin
    _ ≤ (2 * B) * (v ^ 2 * |y - x| ^ α) :=
      mul_le_mul_of_nonneg_left (min_increment_le hv (abs_nonneg _) hα hα₁) (by positivity)
    _ = _ := by ring

/-- Set `v = min 1 ε` and use the stated residual bounds to control the
    second derivative's Hölder increment by `2 * B * ε ^ 2`. -/
theorem residual_second_derivative_increment_of_slenderness {K : Set ℝ}
    {r : ℝ → ℝ} {B ε α : ℝ}
    (hK : Convex ℝ K) (hB : 0 ≤ B) (hε : 0 ≤ ε) (hα : 0 < α) (hα₁ : α < 1)
    (hr : ∀ x ∈ K, HasDerivWithinAt (iteratedDeriv 2 r) (iteratedDeriv 3 r x) K x)
    (hResidual : ∀ j : ℕ, j ≤ 3 → ∀ x ∈ K,
      |iteratedDeriv j r x| ≤ B * min 1 ε ^ min 4 (4 + α - (j : ℝ)))
    {x y : ℝ} (hx : x ∈ K) (hy : y ∈ K) :
    |iteratedDeriv 2 r y - iteratedDeriv 2 r x| ≤ 2 * B * ε ^ 2 * |y - x| ^ α := by
  have hv : 0 ≤ min 1 ε := le_min zero_le_one hε
  have h₂ : ∀ z ∈ K, |iteratedDeriv 2 r z| ≤ B * min 1 ε ^ (2 + α) := by
    intro z hz
    have he : min (4 : ℝ) (4 + α - 2) = 2 + α := by
      rw [min_eq_right (by linarith)]
      ring
    simpa only [Nat.cast_ofNat, he] using hResidual 2 (by omega) z hz
  have h₃ : ∀ z ∈ K, |iteratedDeriv 3 r z| ≤ B * min 1 ε ^ (1 + α) := by
    intro z hz
    have he : min (4 : ℝ) (4 + α - 3) = 1 + α := by
      rw [min_eq_right (by linarith)]
      ring
    simpa only [Nat.cast_ofNat, he] using hResidual 3 le_rfl z hz
  refine (residual_second_derivative_increment hK hB hv hα.le hα₁.le hr h₂ h₃ hx hy).trans ?_
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hv (min_le_right _ _) 2) (by positivity))
    (Real.rpow_nonneg (abs_nonneg _) _)

/-- Each residual derivative through order two has the same quadratic bound. -/
theorem residual_lower_derivative_le {r : ℝ → ℝ} {B ε α x : ℝ} {j : ℕ}
    (hB : 0 ≤ B) (hε : 0 ≤ ε) (hα : 0 ≤ α) (hj : j ≤ 2)
    (hResidual : |iteratedDeriv j r x| ≤ B * min 1 ε ^ min 4 (4 + α - (j : ℝ))) :
    |iteratedDeriv j r x| ≤ B * ε ^ 2 := by
  let v := min 1 ε
  let p := min 4 (4 + α - (j : ℝ))
  have hv : 0 ≤ v := le_min zero_le_one hε
  have hv₁ : v ≤ 1 := min_le_left _ _
  have hvε : v ≤ ε := min_le_right _ _
  have hp : 2 ≤ p := by
    have hj' : (j : ℝ) ≤ 2 := by exact_mod_cast hj
    exact le_min (by norm_num) (by linarith)
  have hpower : v ^ p ≤ v ^ 2 := by
    rw [← Real.rpow_two]
    exact Real.rpow_le_rpow_of_exponent_ge' hv hv₁ (by norm_num) hp
  exact hResidual.trans (mul_le_mul_of_nonneg_left
    (hpower.trans (pow_le_pow_left₀ hv hvε 2)) hB)

/-- The signed Taylor remainder after subtracting the value and the derivative
    in the chart coordinate. Here `f` is the forcing multiplied by the chart derivative and `s` is the chart. -/
theorem modulation_remainder_le {f f' s s' : ℝ → ℝ} {x α Bf Bs : ℝ}
    (hα : 0 ≤ α) (hBf : 0 ≤ Bf) (hBs : 0 ≤ Bs) (hs₀ : s 0 = 0) (hs'₀ : s' 0 ≠ 0)
    (hf : ∀ z ∈ uIcc 0 x, HasDerivWithinAt f (f' z) (uIcc 0 x) z)
    (hs : ∀ z ∈ uIcc 0 x, HasDerivWithinAt s (s' z) (uIcc 0 x) z)
    (hf' : ∀ z ∈ uIcc 0 x, |f' z - f' 0| ≤ Bf * |z| ^ α)
    (hs' : ∀ z ∈ uIcc 0 x, |s' z - s' 0| ≤ Bs * |z| ^ α) :
    |f x - f 0 - (f' 0 / s' 0) * s x| ≤ (Bf + |f' 0 / s' 0| * Bs) * |x| ^ (1 + α) := by
  let m := f' 0 / s' 0
  let W := fun z => f z - m * s z
  have hm : m * s' 0 = f' 0 := div_mul_cancel₀ _ hs'₀
  have hd (z : ℝ) (hz : z ∈ uIcc 0 x) :
      HasDerivWithinAt W (f' z - m * s' z) (uIcc 0 x) z :=
    (hf z hz).sub ((hs z hz).const_mul m)
  have hcoef : 0 ≤ Bf + |m| * Bs := add_nonneg hBf (mul_nonneg (abs_nonneg _) hBs)
  have hBound (z : ℝ) (hz : z ∈ uIcc 0 x) :
      ‖f' z - m * s' z‖ ≤ (Bf + |m| * Bs) * |x| ^ α := by
    have hzabs : |z| ≤ |x| := by simpa only [sub_zero] using abs_sub_left_of_mem_uIcc hz
    have hlinear : f' z - m * s' z = (f' z - f' 0) - m * (s' z - s' 0) := by
      calc
        _ = (f' z - m * s' 0) - m * (s' z - s' 0) := by ring
        _ = _ := by rw [hm]
    rw [Real.norm_eq_abs, hlinear]
    calc
      _ ≤ |f' z - f' 0| + |m * (s' z - s' 0)| := by
        simpa only [sub_eq_add_neg, abs_neg] using
          abs_add_le (f' z - f' 0) (-(m * (s' z - s' 0)))
      _ ≤ Bf * |z| ^ α + |m| * (Bs * |z| ^ α) := by
        rw [abs_mul]
        exact add_le_add (hf' z hz) (mul_le_mul_of_nonneg_left (hs' z hz) (abs_nonneg _))
      _ = (Bf + |m| * Bs) * |z| ^ α := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (abs_nonneg _) hzabs hα) hcoef
  have hh := (convex_uIcc (0 : ℝ) x).norm_image_sub_le_of_norm_hasDerivWithin_le
    hd hBound left_mem_uIcc right_mem_uIcc
  simp only [Real.norm_eq_abs, sub_zero] at hh
  change |f x - f 0 - m * s x| ≤ (Bf + |m| * Bs) * |x| ^ (1 + α)
  calc
    _ = |W x - W 0| := by
      dsimp only [W]
      rw [hs₀]
      congr 1
      ring
    _ ≤ _ := hh
    _ = _ := by
      rw [Real.rpow_add_of_nonneg (abs_nonneg _) zero_le_one hα, Real.rpow_one]
      ring

/-- The signed divided difference in Proposition 6.1 is the average of the derivative. -/
theorem signed_dividedDifference_eq_average {U U' : ℝ → ℝ} {x : ℝ} (hx : x ≠ 0)
    (hD : ∀ t ∈ uIcc 0 x, HasDerivAt U (U' t) t)
    (hc : ContinuousOn U' (uIcc 0 x)) :
    (U x - U 0) / x = ∫ t in 0..1, U' (x * t) := by
  rw [intervalIntegral.integral_comp_mul_left (f := U') hx]
  simp only [mul_zero, mul_one, smul_eq_mul]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hD hc.intervalIntegrable, div_eq_mul_inv, mul_comm]

/-- The exact profile prefactor in the signed extension of the forcing quotient. -/
theorem profile_dividedDifference_prefactor (δ : ℝ) (hδ : 2 < δ) {y : ℝ} (hy : y ≠ 0) :
    let f := Similarity.profile δ hδ
    let c := 2 * δ - 1
    y / (f y * deriv f y) = δ * (f y + c) ^ (c - 1) := by
  let f := Similarity.profile δ hδ
  let c := 2 * δ - 1
  let x := f y
  change y / (x * deriv f y) = δ * (x + c) ^ (c - 1)
  have hx : 1 ≤ x := Similarity.one_le_profile δ hδ y
  have hxc : 0 < x + c := by dsimp only [c]; linarith
  have hδ₀ : 0 < δ := by linarith
  have hcoord : Similarity.heightCoordinate δ x = |y| :=
    Similarity.heightCoordinate_profile δ hδ y
  have hx₁ : 1 < x := by
    refine lt_of_le_of_ne hx ?_
    intro he
    rw [← he, Similarity.heightCoordinate_one] at hcoord
    exact hy (abs_eq_zero.mp hcoord.symm)
  have hy₂ : y ^ 2 = (x - 1) * (x + c) ^ c := by
    have hh := congrArg (· ^ (2 : ℕ)) hcoord.symm
    change |y| ^ 2 = (Real.sqrt (x - 1) * (x + c) ^ (c / 2)) ^ 2 at hh
    have hPower : ((x + c) ^ (c / 2)) ^ (2 : ℕ) = (x + c) ^ c := by
      calc
        _ = ((x + c) ^ (c / 2)) ^ (2 : ℝ) := (Real.rpow_two _).symm
        _ = (x + c) ^ (c / 2 * 2) := (Real.rpow_mul hxc.le _ _).symm
        _ = _ := by rw [show c / 2 * 2 = c by ring]
    rw [sq_abs, mul_pow, Real.sq_sqrt (sub_nonneg.mpr hx), hPower] at hh
    exact hh
  have hd : y * deriv f y = (x - 1) * (x + c) / (δ * x) :=
    Similarity.profile_deriv_mul_label δ hδ y
  have hprod : y * (x * deriv f y) = (x - 1) * (x + c) / δ := by
    calc
      _ = x * (y * deriv f y) := by ring
      _ = _ := by
        rw [hd]
        field_simp [hδ₀.ne', (zero_lt_one.trans_le hx).ne']
  have hden : x * deriv f y ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hprod
    exact (div_pos (mul_pos (sub_pos.mpr hx₁) hxc) hδ₀).ne' hprod.symm
  have hpow : (x + c) ^ (c - 1) * (x + c) = (x + c) ^ c := by
    rw [← Real.rpow_add_one hxc.ne', sub_add_cancel]
  apply (div_eq_iff hden).2
  apply mul_left_cancel₀ hy
  calc
    _ = (x - 1) * (x + c) ^ c := by rw [← pow_two, hy₂]
    _ = (δ * (x + c) ^ (c - 1)) * ((x - 1) * (x + c) / δ) := by
      rw [← hpow]
      field_simp [hδ₀.ne']
    _ = _ := by rw [← hprod]; ring

/-- The quadratic factor in the signed chart is the weighted average of the second derivative. -/
theorem quadratic_factor_eq_average {g g' g'' : ℝ → ℝ} {x : ℝ} (hx : x ≠ 0)
    (hg₀ : g 0 = 0) (hg'₀ : g' 0 = 0)
    (hD : ∀ t ∈ uIcc 0 x, HasDerivAt g (g' t) t)
    (hD' : ∀ t ∈ uIcc 0 x, HasDerivAt g' (g'' t) t)
    (hc : ContinuousOn g'' (uIcc 0 x)) :
    g x / x ^ 2 = ∫ t in 0..1, (1 - t) * g'' (t * x) := by
  have hcg' : ContinuousOn g' (uIcc 0 x) := HasDerivAt.continuousOn hD'
  have hPart := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (a := 0) (b := x) (u := fun t => x - t) (u' := fun _ => -1)
    (v := g') (v' := g'') (continuous_const.sub continuous_id).continuousOn hcg'
    (fun t _ => (hasDerivAt_id t).const_sub x)
    (fun t ht => hD' t (Ioo_subset_Icc_self ht))
    (continuous_const.intervalIntegrable _ _) hc.intervalIntegrable
  simp only [sub_self, zero_mul, hg'₀, mul_zero, sub_zero, neg_one_mul,
    intervalIntegral.integral_neg, zero_sub, neg_neg] at hPart
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hD hcg'.intervalIntegrable, hg₀,
    sub_zero] at hPart
  have hScale := intervalIntegral.smul_integral_comp_mul_left
    (a := 0) (b := 1) (fun t => (x - t) * g'' t) x
  simp only [smul_eq_mul, mul_zero, mul_one] at hScale
  rw [hPart] at hScale
  have hIntegrand (t : ℝ) : (x - x * t) * g'' (x * t) = x * ((1 - t) * g'' (t * x)) := by
    rw [mul_comm t x]
    ring
  simp_rw [hIntegrand, intervalIntegral.integral_const_mul] at hScale
  apply (div_eq_iff (pow_ne_zero 2 hx)).2
  rw [← hScale]
  ring

/-- For a nonzero chart value, the upper slope bound gives the manuscript's
    positive lower bound on the quadratic factor. -/
theorem quadratic_factor_lower_bound {s s' : ℝ → ℝ} {Λ A : ℝ} (hA : 0 < A)
    (hs₀ : s 0 = 0) (hΛ : s Λ ≠ 0)
    (hD : ∀ z ∈ uIcc 0 Λ, HasDerivWithinAt s (s' z) (uIcc 0 Λ) z)
    (hSlope : ∀ z ∈ uIcc 0 Λ, |s' z| ≤ A) :
    (A ^ 2)⁻¹ ≤ Λ ^ 2 / (s Λ) ^ 2 := by
  have hslope := (convex_uIcc (0 : ℝ) Λ).norm_image_sub_le_of_norm_hasDerivWithin_le
    hD (fun z hz => by simpa only [Real.norm_eq_abs] using hSlope z hz)
    left_mem_uIcc right_mem_uIcc
  simp only [hs₀, sub_zero, Real.norm_eq_abs] at hslope
  have hsq : (s Λ) ^ 2 ≤ A ^ 2 * Λ ^ 2 := by
    have hh := pow_le_pow_left₀ (abs_nonneg _) hslope 2
    simpa only [sq_abs, mul_pow] using hh
  apply (le_div_iff₀ (sq_pos_of_ne_zero hΛ)).2
  calc
    _ ≤ (A ^ 2)⁻¹ * (A ^ 2 * Λ ^ 2) :=
      mul_le_mul_of_nonneg_left hsq (inv_nonneg.mpr (sq_nonneg A))
    _ = _ := by rw [← mul_assoc, inv_mul_cancel₀ (pow_ne_zero 2 hA.ne'), one_mul]

end DropFormation.Manuscript.S06.Prop01Local
