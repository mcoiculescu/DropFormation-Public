import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Topology.Order.Compact

/-!
# Exponential terms in the moving-window forcing

An exponential rate absorbs any fixed polynomial in the window width.
The logarithmic lower bound on that width then supplies six powers of
the centre scale in the cutoff equation.
-/

namespace DropFormation.Manuscript.S05.WindowForcingDecay

open Filter Set
open scoped Topology

theorem replacement_factor_le {M p c c₁ ε : ℝ} (hM : 0 ≤ M) (hp : (7 / 2 : ℝ) ≤ p)
    (hc : c ≤ c₁) (hε₁ : ε ≤ 1) :
    M ^ (7 / 2 : ℝ) * Real.exp (-c₁ * M) * ε ≤
      (1 + M) ^ p * Real.exp (-c * M) := by
  have hBase : (1 : ℝ) ≤ 1 + M := by linarith only [hM]
  have hPow : M ^ (7 / 2 : ℝ) ≤ (1 + M) ^ p :=
    (Real.rpow_le_rpow hM (by linarith) (by norm_num : (0 : ℝ) ≤ 7 / 2)).trans
      (Real.rpow_le_rpow_of_exponent_le hBase hp)
  have hExp : Real.exp (-c₁ * M) ≤ Real.exp (-c * M) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hc) hM)
  calc
    _ ≤ M ^ (7 / 2 : ℝ) * Real.exp (-c₁ * M) :=
      mul_le_of_le_one_right (by positivity) hε₁
    _ ≤ _ := mul_le_mul hPow hExp (Real.exp_nonneg _) (Real.rpow_nonneg (by positivity) _)

private theorem exists_poly_half_exp_bound (p : ℝ) {c : ℝ} (hc : 0 < c) :
    ∃ C > (0 : ℝ), ∀ M ≥ 0, (1 + M) ^ p * Real.exp (-(c / 2) * M) ≤ C := by
  let f (x : ℝ) := x ^ p * Real.exp (-(c / 2) * x)
  have hLim : Tendsto f atTop (𝓝 0) := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero p (c / 2)
    (half_pos hc)
  obtain ⟨T, hT⟩ := eventually_atTop.mp (hLim.eventually (eventually_lt_nhds zero_lt_one))
  let T' := max T 1
  have hCont : ContinuousOn f (Icc 1 T') := by
    intro x hx
    have hPow : ContinuousAt (fun y : ℝ => y ^ p) x :=
      Real.continuousAt_rpow_const x p (Or.inl (zero_lt_one.trans_le hx.1).ne')
    have hExp : Continuous (fun y : ℝ => Real.exp (-(c / 2) * y)) := by fun_prop
    exact (hPow.mul hExp.continuousAt).continuousWithinAt
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hCont
  have hGlobal (x : ℝ) (hx : 1 ≤ x) : f x ≤ max B 1 := by
    by_cases hxT : x ≤ T'
    · exact (Real.le_norm_self (f x)).trans ((hB x ⟨hx, hxT⟩).trans (le_max_left _ _))
    · have hx' := lt_of_not_ge hxT
      exact (hT x ((le_max_left T (1 : ℝ)).trans hx'.le)).le.trans (le_max_right _ _)
  refine ⟨max B 1 * Real.exp (c / 2), mul_pos (zero_lt_one.trans_le (le_max_right _ _))
    (Real.exp_pos _), fun M hM => ?_⟩
  have hShift : f (1 + M) * Real.exp (c / 2) = (1 + M) ^ p * Real.exp (-(c / 2) * M) := by
    dsimp only [f]
    rw [mul_assoc, ← Real.exp_add, show -(c / 2) * (1 + M) + c / 2 = -(c / 2) * M by ring]
  rw [← hShift]
  exact mul_le_mul_of_nonneg_right (hGlobal (1 + M) (by linarith only [hM])) (Real.exp_nonneg _)

/-- The logarithmic window width converts the screened exponential,
including its polynomial loss, to six powers of the centre scale. -/
theorem exists_log_window_decay_le_sixth_pow (p : ℝ) {c : ℝ} (hc : 0 < c) :
    ∃ C > (0 : ℝ), ∀ {ε M : ℝ}, 0 < ε → 0 ≤ M → (12 / c) * Real.log (1 / ε) ≤ M →
      (1 + M) ^ p * Real.exp (-c * M) ≤ C * ε ^ (6 : ℕ) := by
  obtain ⟨C, hC, hBound⟩ := exists_poly_half_exp_bound p hc
  refine ⟨C, hC, fun {ε M} hε hM hWidth => ?_⟩
  have hCoef : (c / 2) * (12 / c) = 6 := by
    field_simp [hc.ne']
    norm_num
  have hLog := mul_le_mul_of_nonneg_left hWidth (half_pos hc).le
  rw [← mul_assoc, hCoef, one_div ε, Real.log_inv] at hLog
  have hDecay : Real.exp (-(c / 2) * M) ≤ ε ^ (6 : ℕ) := by
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos hε]
    exact Real.exp_le_exp.mpr (by norm_num; linarith only [hLog])
  calc
    _ = ((1 + M) ^ p * Real.exp (-(c / 2) * M)) * Real.exp (-(c / 2) * M) := by
      rw [mul_assoc, ← Real.exp_add, show -(c / 2) * M + -(c / 2) * M = -c * M by ring]
    _ ≤ _ := mul_le_mul (hBound M hM) hDecay (Real.exp_nonneg _) hC.le

/-- A fixed forcing coefficient can be absorbed by the small centre scale
when the window width also has the logarithmic upper bound. -/
theorem exists_log_window_smallness {p W G : ℝ} (hp : 0 ≤ p) (hW : 0 ≤ W)
    (hG : 0 ≤ G) :
    ∃ δ > (0 : ℝ), δ ≤ 1 ∧ ∀ {ε M : ℝ}, 0 < ε → ε ≤ δ → 0 ≤ M →
      M ≤ W * Real.log (1 / ε) → G * (1 + M) ^ p * ε ≤ 1 := by
  obtain ⟨C, hC, hPoly⟩ := exists_poly_half_exp_bound p (show (0 : ℝ) < 1 by norm_num)
  let S := G * (1 + W) ^ p * C
  have hS : 0 ≤ S := by dsimp only [S]; positivity
  have hS₁ : 1 ≤ 1 + S := by linarith only [hS]
  have hSpos : 0 < 1 + S := zero_lt_one.trans_le hS₁
  let δ := Real.exp (-(2 * Real.log (1 + S)))
  have hδpos : 0 < δ := Real.exp_pos _
  have hδ₁ : δ ≤ 1 := Real.exp_le_one_iff.mpr
    (neg_nonpos.mpr (mul_nonneg (by norm_num) (Real.log_nonneg hS₁)))
  refine ⟨δ, hδpos, hδ₁, fun {ε M} hε hεδ hM hWidth => ?_⟩
  let x := Real.log (1 / ε)
  have hε₁ : ε ≤ 1 := hεδ.trans hδ₁
  have hx : 0 ≤ x := Real.log_nonneg ((one_le_div hε).2 hε₁)
  have hxEq : x = -Real.log ε := by dsimp only [x]; rw [one_div, Real.log_inv]
  have hExp : Real.exp (-x) = ε := by rw [hxEq, neg_neg, Real.exp_log hε]
  have hHalf : Real.exp (-(1 / 2) * x) = ε ^ (1 / 2 : ℝ) := by
    rw [hxEq, Real.rpow_def_of_pos hε]
    congr 1
    ring
  have hMlog : 1 + M ≤ (1 + W) * (1 + x) := by
    exact (add_le_add le_rfl hWidth).trans (by nlinarith only [hW, hx])
  have hMon : (1 + M) ^ p ≤ (1 + W) ^ p * (1 + x) ^ p := by
    rw [← Real.mul_rpow (by positivity) (by positivity)]
    exact Real.rpow_le_rpow (by positivity) hMlog hp
  have hPoly' : (1 + x) ^ p * Real.exp (-(1 / 2) * x) ≤ C := hPoly x hx
  have hBound : G * (1 + M) ^ p * ε ≤ S * ε ^ (1 / 2 : ℝ) := by
    calc
      _ ≤ G * ((1 + W) ^ p * (1 + x) ^ p) * ε :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hMon hG) hε.le
      _ = G * (1 + W) ^ p * ((1 + x) ^ p * Real.exp (-(1 / 2) * x)) * ε ^ (1 / 2 : ℝ) := by
        rw [← hHalf, ← hExp]
        have hSplit : Real.exp (-x) = Real.exp (-(1 / 2) * x) * Real.exp (-(1 / 2) * x) := by
          rw [← Real.exp_add, show -(1 / 2 : ℝ) * x + -(1 / 2) * x = -x by ring]
        rw [hSplit]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hPoly' (by positivity))
        (Real.rpow_nonneg hε.le _)
  have hLog := Real.log_le_log hε hεδ
  change Real.log ε ≤ Real.log (Real.exp (-(2 * Real.log (1 + S)))) at hLog
  rw [Real.log_exp] at hLog
  have hHalfCap : ε ^ (1 / 2 : ℝ) ≤ (1 + S)⁻¹ := by
    rw [Real.rpow_def_of_pos hε, ← Real.exp_log hSpos, ← Real.exp_neg]
    exact Real.exp_le_exp.mpr (by linarith only [hLog])
  refine hBound.trans ((mul_le_mul_of_nonneg_left hHalfCap hS).trans ?_)
  rw [← div_eq_mul_inv, div_le_one hSpos]
  linarith only [hS]

theorem exists_central_error_absorption {p W G κ : ℝ} (hp : 0 ≤ p) (hW : 0 ≤ W)
    (hG : 0 ≤ G) (hκ : κ ≤ 5) :
    ∃ δ > (0 : ℝ), δ ≤ 1 ∧ ∀ {ε M : ℝ}, 0 < ε → ε ≤ δ → 0 ≤ M →
      M ≤ W * Real.log (1 / ε) →
      G * (1 + M) ^ p * (ε ^ (κ + 1) + ε ^ (6 : ℕ)) ≤ ε ^ κ := by
  obtain ⟨δ, hδ, hδ₁, hSmall⟩ := exists_log_window_smallness hp hW (show 0 ≤ 2 * G by positivity)
  refine ⟨δ, hδ, hδ₁, fun {ε M} hε hεδ hM hWidth => ?_⟩
  have hExponent : ε ^ (6 : ℕ) ≤ ε ^ (κ + 1) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_ge hε (hεδ.trans hδ₁) (by norm_num; linarith only [hκ])
  calc
    _ ≤ G * (1 + M) ^ p * (ε ^ (κ + 1) + ε ^ (κ + 1)) :=
      mul_le_mul_of_nonneg_left (add_le_add le_rfl hExponent) (by positivity)
    _ = ((2 * G) * (1 + M) ^ p * ε) * ε ^ κ := by
      rw [Real.rpow_add hε, Real.rpow_one]
      ring
    _ ≤ _ := (mul_le_mul_of_nonneg_right (hSmall hε hεδ hM hWidth) (Real.rpow_nonneg hε.le _)).trans_eq
      (one_mul _)

end DropFormation.Manuscript.S05.WindowForcingDecay
