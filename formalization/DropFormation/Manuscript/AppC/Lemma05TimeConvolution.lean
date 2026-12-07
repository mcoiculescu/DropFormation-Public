import DropFormation.Manuscript.S07.Lemma03AnnularTime
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Time integration of the annular propagator in Lemma C.5

The first frequency derivative of the propagator introduces the factor
\((1+N(s-r))\). Its time integral still gains one inverse power of the
annular frequency \(N\).
-/

namespace DropFormation.Manuscript.AppC.Lemma05TimeConvolution

open MeasureTheory Set

noncomputable section

/-- The annular time envelope, including the first frequency derivative. -/
def annularTimeWeight (c N u : ℝ) : ℝ :=
  (1 + N * u) * Real.exp (-(c * N * u))

/-- The integral of the full annular envelope on a backward interval. -/
theorem integral_annularTimeWeight {c N s t : ℝ} (hc : c ≠ 0) (hN : N ≠ 0) :
    (∫ r in s..t, annularTimeWeight c N (t - r)) =
      (1 / (c * N) + N / (c * N) ^ 2) -
        ((1 + N * (t - s)) / (c * N) + N / (c * N) ^ 2) *
          Real.exp (-(c * N * (t - s))) := by
  let a := c * N
  have ha : a ≠ 0 := mul_ne_zero hc hN
  let B (r : ℝ) := (1 + N * (t - r)) / a + N / a ^ 2
  let D (r : ℝ) := a * (r - t)
  have hDformula (r : ℝ) : D r = -(a * (t - r)) := by
    dsimp only [D]
    ring
  have hD (r : ℝ) : HasDerivAt D a r := by
    simpa only [D, id_eq, mul_one] using
      ((hasDerivAt_id r).sub_const t).const_mul a
  have hB (r : ℝ) : HasDerivAt B (-N / a) r := by
    simpa only [B, id_eq, mul_neg, mul_one] using
      ((((hasDerivAt_id r).const_sub t).const_mul N).const_add 1).div_const a
        |>.add_const (N / a ^ 2)
  have hPrimitive (r : ℝ) :
      HasDerivAt (fun u => B u * Real.exp (D u)) (annularTimeWeight c N (t - r)) r := by
    refine ((hB r).fun_mul (hD r).exp).congr_deriv ?_
    change (-N / a) * Real.exp (D r) + B r * (Real.exp (D r) * a) =
      (1 + N * (t - r)) * Real.exp (-(a * (t - r)))
    rw [← hDformula r]
    unfold B
    field_simp [ha]
    ring
  have hWC : Continuous (fun r : ℝ => annularTimeWeight c N (t - r)) := by
    unfold annularTimeWeight
    fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => hPrimitive r)
    (hWC.intervalIntegrable s t)]
  simp only [B, hDformula, a, sub_self, mul_zero, add_zero, neg_zero, Real.exp_zero, mul_one]

/-- The full envelope has a uniform time integral of order \(N^{-1}\). -/
theorem integral_annularTimeWeight_le {c N s t : ℝ} (hc : 0 < c) (hN : 0 < N) (hst : s ≤ t) :
    (∫ r in s..t, annularTimeWeight c N (t - r)) ≤ (1 / c + 1 / c ^ 2) / N := by
  rw [integral_annularTimeWeight hc.ne' hN.ne']
  have hU : 0 ≤ t - s := sub_nonneg.mpr hst
  have hTerm : 0 ≤ ((1 + N * (t - s)) / (c * N) + N / (c * N) ^ 2) *
      Real.exp (-(c * N * (t - s))) := by positivity
  exact (sub_le_self _ hTerm).trans_eq (by field_simp [hc.ne', hN.ne'])

/-- The inhomogeneous term gains one derivative on any translated time window. -/
theorem norm_integral_le_annularTimeWeight {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E]
    {F : ℝ → E} {c N A s t : ℝ} (hc : 0 < c) (hN : 0 < N) (hA : 0 ≤ A) (hst : s ≤ t)
    (hF : ∀ᵐ r ∂volume, r ∈ Ioc s t → ‖F r‖ ≤ A * annularTimeWeight c N (t - r)) :
    ‖∫ r in s..t, F r‖ ≤ A * ((1 / c + 1 / c ^ 2) / N) := by
  have hW : Continuous (fun r : ℝ => A * annularTimeWeight c N (t - r)) := by
    unfold annularTimeWeight
    fun_prop
  calc
    _ ≤ ∫ r in s..t, A * annularTimeWeight c N (t - r) :=
      intervalIntegral.norm_integral_le_of_norm_le hst hF (hW.intervalIntegrable s t)
    _ = A * ∫ r in s..t, annularTimeWeight c N (t - r) :=
      intervalIntegral.integral_const_mul _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left (integral_annularTimeWeight_le hc hN hst) hA

/-- In the annular Hölder weights the integrated forcing gains one order. -/
theorem weighted_annularTimeConvolution_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E]
    {F : ℝ → E} {c N A σ s t : ℝ} (hc : 0 < c) (hN : 0 < N) (hA : 0 ≤ A) (hst : s ≤ t)
    (hF : ∀ᵐ r ∂volume, r ∈ Ioc s t → N ^ σ * ‖F r‖ ≤ A * annularTimeWeight c N (t - r)) :
    N ^ (σ + 1) * ‖∫ r in s..t, F r‖ ≤ A * (1 / c + 1 / c ^ 2) := by
  have hW : 0 < N ^ σ := Real.rpow_pos_of_pos hN _
  have hF' : ∀ᵐ r ∂volume, r ∈ Ioc s t → ‖F r‖ ≤
      (A / N ^ σ) * annularTimeWeight c N (t - r) := by
    filter_upwards [hF] with r hr hmem
    rw [div_mul_eq_mul_div, le_div_iff₀ hW, mul_comm (‖F r‖)]
    exact hr hmem
  calc
    _ ≤ N ^ (σ + 1) * ((A / N ^ σ) * ((1 / c + 1 / c ^ 2) / N)) :=
      mul_le_mul_of_nonneg_left
        (norm_integral_le_annularTimeWeight hc hN (div_nonneg hA hW.le) hst hF')
        (Real.rpow_nonneg hN.le _)
    _ = _ := by
      rw [Real.rpow_add hN, Real.rpow_one]
      field_simp [hW.ne', hN.ne']

end

end DropFormation.Manuscript.AppC.Lemma05TimeConvolution
