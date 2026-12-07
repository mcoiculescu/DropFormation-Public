import DropFormation.Manuscript.AppB.ScreenedPeriodization
import DropFormation.Manuscript.AppB.ScreenedWeightIntegral
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Calculus.SmoothSeries

/-!
# Derivative of the periodized screening weight

The geometric majorant permits termwise differentiation between successive
translates of the centre. The exceptional orbit is null for the weak pairing.
-/

namespace DropFormation.Manuscript.AppB.ScreenedPeriodizedDerivative

open Filter MeasureTheory Set ScreenedPeriodization ScreenedWeight

noncomputable section

private theorem exists_Ioo_avoiding_centres {L z₀ z : ℝ} (hL : 0 < L)
    (hz : ∀ n : ℤ, z + (n : ℝ) * L ≠ z₀) :
    ∃ a b : ℝ, z ∈ Ioo a b ∧ ∀ y ∈ Ioo a b, ∀ n : ℤ, y + (n : ℝ) * L ≠ z₀ := by
  let N := Int.floor ((z₀ - z) / L)
  have hLow : (N : ℝ) * L ≤ z₀ - z := (le_div_iff₀ hL).mp (Int.floor_le _)
  have hHigh : z₀ - z < ((N : ℝ) + 1) * L := (div_lt_iff₀ hL).mp (Int.lt_floor_add_one _)
  have hLow' : (N : ℝ) * L < z₀ - z :=
    lt_of_le_of_ne hLow (fun he => hz N (by linarith only [he]))
  refine ⟨z₀ - ((N : ℝ) + 1) * L, z₀ - (N : ℝ) * L,
    ⟨by linarith only [hHigh], by linarith only [hLow']⟩, ?_⟩
  intro y hy n
  rcases le_total n N with hn | hn
  · have hnR : (n : ℝ) ≤ (N : ℝ) := by exact_mod_cast hn
    have hshift := mul_le_mul_of_nonneg_right hnR hL.le
    exact ne_of_lt (by linarith only [hshift, hy.2])
  · by_cases hEq : n = N
    · subst n
      exact ne_of_lt (by linarith only [hy.2])
    · have hn' : N + 1 ≤ n := by omega
      have hnR : (N : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hn'
      have hshift := mul_le_mul_of_nonneg_right hnR hL.le
      exact ne_of_gt (by linarith only [hshift, hy.1])

theorem hasDerivAt_periodizedScreeningWeight {h : ℝ → ℝ} {m M L μ z₀ z : ℝ}
    (hh : Continuous h) (hm : 0 < m) (hmin : ∀ x, m ≤ h x) (hM : 0 < M)
    (hmax : ∀ x, h x ≤ M) (hL : 0 < L) (hμ : 0 < μ)
    (hz : ∀ n : ℤ, z + (n : ℝ) * L ≠ z₀) :
    HasDerivAt (periodizedScreeningWeight h μ z₀ L)
      (∑' n : ℤ, deriv (screeningWeight h μ z₀) (z + (n : ℝ) * L)) z := by
  have hpos (x : ℝ) : 0 < h x := hm.trans_le (hmin x)
  obtain ⟨a, b, hzI, hAvoid⟩ := exists_Ioo_avoiding_centres hL hz
  let R := max |a - z₀| |b - z₀|
  let r := Real.exp (-μ * L / M)
  have hr : r < 1 :=
    Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (neg_neg_of_pos hμ) hL) hM)
  have hSum : Summable (fun n : ℤ => r ^ n.natAbs) := by
    have hGeom := summable_geometric_of_lt_one (Real.exp_pos (-μ * L / M)).le hr
    exact summable_int_iff_summable_nat_and_neg.mpr
      ⟨by simpa only [Int.natAbs_natCast] using hGeom,
       by simpa only [Int.natAbs_neg, Int.natAbs_natCast] using hGeom⟩
  let K := μ / m * Real.exp (μ * R / M)
  let g (n : ℤ) (x : ℝ) := screeningWeight h μ z₀ (x + (n : ℝ) * L)
  let g' (n : ℤ) (x : ℝ) := deriv (screeningWeight h μ z₀) (x + (n : ℝ) * L)
  have hDer (n : ℤ) (y : ℝ) (hy : y ∈ Ioo a b) : HasDerivAt (g n) (g' n y) y := by
    have he := abs_deriv_screeningWeight hh hpos hμ.le (hAvoid y hy n)
    have hn : deriv (screeningWeight h μ z₀) (y + (n : ℝ) * L) ≠ 0 := by
      intro hf
      rw [hf, abs_zero, mul_zero] at he
      exact (mul_pos hμ (Real.exp_pos _)).ne' he.symm
    have hD := (differentiableAt_of_deriv_ne_zero hn).hasDerivAt
    simpa only [g, g', Function.comp_def, id_eq, mul_one] using
      hD.comp y ((hasDerivAt_id y).add_const ((n : ℝ) * L))
  have hBound (n : ℤ) (y : ℝ) (hy : y ∈ Ioo a b) : ‖g' n y‖ ≤ K * r ^ n.natAbs := by
    have hw := abs_deriv_screeningWeight hh hpos hμ.le (hAvoid y hy n)
    have hLo : -R ≤ a - z₀ := (neg_le_neg (le_max_left _ _)).trans (neg_abs_le _)
    have hHi : b - z₀ ≤ R := (le_abs_self _).trans (le_max_right _ _)
    have hyR : |y - z₀| ≤ R := abs_le.mpr ⟨by linarith only [hLo, hy.1], by linarith only [hHi, hy.2]⟩
    have hW := screeningWeight_le_geometric hh hpos hM hmax hL hμ.le hyR n
    have hN : |g' n y| ≤ μ / m * g n y := by
      rw [div_mul_eq_mul_div]
      apply (le_div_iff₀ hm).mpr
      calc
        _ ≤ h (y + (n : ℝ) * L) * |g' n y| := by
          rw [mul_comm _ m]
          exact mul_le_mul_of_nonneg_right (hmin _) (abs_nonneg _)
        _ = _ := hw
    rw [Real.norm_eq_abs]
    calc
      _ ≤ μ / m * g n y := hN
      _ ≤ μ / m * (Real.exp (μ * R / M) * r ^ n.natAbs) :=
        mul_le_mul_of_nonneg_left hW (div_nonneg hμ.le hm.le)
      _ = K * r ^ n.natAbs := by
        change _ = (μ / m * Real.exp (μ * R / M)) * r ^ n.natAbs
        rw [mul_assoc]
  exact hasDerivAt_tsum_of_isPreconnected (hSum.mul_left K) isOpen_Ioo isPreconnected_Ioo
    hDer hBound hzI (summable_screeningWeight_translates hh hpos hM hmax hL hμ) hzI

theorem integrable_deriv_screeningWeight {h : ℝ → ℝ} {M μ z₀ : ℝ}
    (hh : Continuous h) (hpos : ∀ z, 0 < h z) (hM : 0 < M) (hmax : ∀ z, h z ≤ M)
    (hμ : 0 < μ) : Integrable (deriv (screeningWeight h μ z₀)) := by
  have hI := (integrable_screeningWeight_inv_radius hh hpos hM hmax (z₀ := z₀) hμ).1.const_mul μ
  apply hI.mono' (measurable_deriv _).aestronglyMeasurable
  filter_upwards [(volume : Measure ℝ).ae_ne z₀] with x hx
  rw [Real.norm_eq_abs]
  have hDerivative := abs_deriv_screeningWeight hh hpos hμ.le hx
  apply le_of_eq
  calc
    _ = (μ * screeningWeight h μ z₀ x) / h x :=
      (eq_div_iff (hpos x).ne').mpr (by rw [mul_comm]; exact hDerivative)
    _ = _ := by rw [div_eq_mul_inv, mul_assoc]

/-- The periodic derivative pairing is the corresponding weighted integral on the line. -/
theorem integral_deriv_periodizedScreeningWeight_mul_eq {h q : ℝ → ℝ} {L μ z₀ : ℝ}
    (hh : Continuous h) (hpos : ∀ x, 0 < h x) (hL : 0 < L) (hμ : 0 < μ)
    (hPeriod : Function.Periodic h L) (hq : Function.Periodic q L)
    (hInt : Integrable (fun x => deriv (screeningWeight h μ z₀) x * q x)) :
    (∫ x in (0 : ℝ)..L, deriv (periodizedScreeningWeight h μ z₀ L) x * q x) =
      ∫ x, deriv (screeningWeight h μ z₀) x * q x := by
  have hK := hPeriod.compact_of_continuous hL.ne' hh
  obtain ⟨m, hm, hLeast⟩ := hK.exists_isLeast (show (range h).Nonempty from ⟨h 0, mem_range_self 0⟩)
  obtain ⟨M, hM⟩ := hK.bddAbove
  obtain ⟨y, hy⟩ := hm
  have hm₀ : 0 < m := hy ▸ hpos y
  have hM₀ : 0 < M := (hpos 0).trans_le (hM (mem_range_self 0))
  have hExcept := (countable_range (fun n : ℤ => z₀ - (n : ℝ) * L)).ae_notMem (volume : Measure ℝ)
  calc
    _ = (∫ x in (0 : ℝ)..L, (∑' n : ℤ, deriv (screeningWeight h μ z₀) (x + (n : ℝ) * L)) * q x) := by
      apply intervalIntegral.integral_congr_ae
      refine hExcept.mono (fun x hx _ => ?_)
      have hx' (n : ℤ) : x + (n : ℝ) * L ≠ z₀ := fun he => hx ⟨n, by linarith only [he]⟩
      rw [(hasDerivAt_periodizedScreeningWeight hh hm₀ (fun p => hLeast (mem_range_self p)) hM₀
        (fun p => hM (mem_range_self p)) hL hμ hx').deriv]
    _ = _ := integral_periodized_mul_eq hL hq hInt

end

end DropFormation.Manuscript.AppB.ScreenedPeriodizedDerivative
