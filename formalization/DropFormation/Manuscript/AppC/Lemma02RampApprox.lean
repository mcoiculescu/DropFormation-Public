import DropFormation.Manuscript.AppC.Lemma02Ramp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Smooth approximation of the linear cutoff in Lemma C.2
-/

open Filter Set
open scoped Topology

namespace DropFormation.Manuscript.AppC.Lemma02RampApprox

open Lemma02Ramp

private noncomputable def posApprox (ε x : ℝ) : ℝ := (x + Real.sqrt (x ^ 2 + ε ^ 2)) / 2

private noncomputable def posApproxSlope (ε x : ℝ) : ℝ :=
  (1 + x / Real.sqrt (x ^ 2 + ε ^ 2)) / 2

private noncomputable def posSlope (x : ℝ) : ℝ := if 0 < x then 1 else 0

noncomputable def cutoffApprox (ε u v z : ℝ) : ℝ :=
  posApprox ε (z - u) - posApprox ε (z - (u + 1)) -
    posApprox ε (z - (v - 1)) + posApprox ε (z - v)

noncomputable def cutoffApproxSlope (ε u v z : ℝ) : ℝ :=
  posApproxSlope ε (z - u) - posApproxSlope ε (z - (u + 1)) -
    posApproxSlope ε (z - (v - 1)) + posApproxSlope ε (z - v)

private theorem max_zero_eq (x : ℝ) : max 0 x = (x + |x|) / 2 := by
  rcases le_total 0 x with hx | hx
  · rw [max_eq_right hx, abs_of_nonneg hx]; ring
  · rw [max_eq_left hx, abs_of_nonpos hx]; ring

private theorem cutoff_eq_sum_posParts {u v : ℝ} (h : u + 2 ≤ v) (z : ℝ) :
    cutoff u v z = max 0 (z - u) - max 0 (z - (u + 1)) -
      max 0 (z - (v - 1)) + max 0 (z - v) := by
  have hUV : u + 1 ≤ v - 1 := by linarith only [h]
  rcases le_or_gt z u with hz | hz
  · rw [cutoff_eq_zero_of_le hz, max_eq_left (by linarith : z - u ≤ 0),
      max_eq_left (by linarith : z - (u + 1) ≤ 0),
      max_eq_left (by linarith : z - (v - 1) ≤ 0), max_eq_left (by linarith : z - v ≤ 0)]
    ring
  rcases le_or_gt z (u + 1) with hz₁ | hz₁
  · rw [cutoff_eq_leftRamp h hz.le hz₁, max_eq_right (by linarith : 0 ≤ z - u),
      max_eq_left (by linarith : z - (u + 1) ≤ 0),
      max_eq_left (by linarith : z - (v - 1) ≤ 0), max_eq_left (by linarith : z - v ≤ 0)]
    ring
  rcases le_or_gt z (v - 1) with hz₂ | hz₂
  · rw [cutoff_eq_one hz₁.le hz₂, max_eq_right (by linarith : 0 ≤ z - u),
      max_eq_right (by linarith : 0 ≤ z - (u + 1)),
      max_eq_left (by linarith : z - (v - 1) ≤ 0), max_eq_left (by linarith : z - v ≤ 0)]
    ring
  rcases le_or_gt z v with hz₃ | hz₃
  · rw [cutoff_eq_rightRamp h hz₂.le hz₃, max_eq_right (by linarith : 0 ≤ z - u),
      max_eq_right (by linarith : 0 ≤ z - (u + 1)),
      max_eq_right (by linarith : 0 ≤ z - (v - 1)), max_eq_left (by linarith : z - v ≤ 0)]
    ring
  · rw [cutoff_eq_zero_of_ge hz₃.le, max_eq_right (by linarith : 0 ≤ z - u),
      max_eq_right (by linarith : 0 ≤ z - (u + 1)),
      max_eq_right (by linarith : 0 ≤ z - (v - 1)), max_eq_right (by linarith : 0 ≤ z - v)]
    ring

private theorem hasDerivAt_posApprox {ε : ℝ} (hε : 0 < ε) (x : ℝ) :
    HasDerivAt (posApprox ε) (posApproxSlope ε x) x := by
  have hPos : 0 < x ^ 2 + ε ^ 2 := by positivity
  have hsq : HasDerivAt (fun z : ℝ => z ^ 2 + ε ^ 2) (2 * x) x := by
    simpa only [Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_one, id_eq] using
      ((hasDerivAt_id x).fun_pow 2).add_const (ε ^ 2)
  have hsqrt := hsq.sqrt hPos.ne'
  refine (((hasDerivAt_id x).add hsqrt).div_const 2).congr_deriv ?_
  unfold posApproxSlope
  field_simp [(Real.sqrt_pos.mpr hPos).ne']

private theorem contDiff_posApprox {ε : ℝ} (hε : 0 < ε) :
    ContDiff ℝ (⊤ : ℕ∞) (posApprox ε) := by
  have h : ContDiff ℝ (⊤ : ℕ∞) (fun x : ℝ => x ^ 2 + ε ^ 2) :=
    (contDiff_id.pow 2).add contDiff_const
  exact (contDiff_id.add (h.sqrt fun z => (show 0 < z ^ 2 + ε ^ 2 by positivity).ne')).div_const _

theorem contDiff_cutoffApprox {ε : ℝ} (hε : 0 < ε) (u v : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (cutoffApprox ε u v) := by
  have h (a : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (fun z => posApprox ε (z - a)) :=
    (contDiff_posApprox hε).comp (contDiff_id.sub contDiff_const)
  exact (((h u).sub (h (u + 1))).sub (h (v - 1))).add (h v)

theorem hasDerivAt_cutoffApprox {ε : ℝ} (hε : 0 < ε) (u v z : ℝ) :
    HasDerivAt (cutoffApprox ε u v) (cutoffApproxSlope ε u v z) z := by
  have h (a : ℝ) : HasDerivAt (fun z => posApprox ε (z - a)) (posApproxSlope ε (z - a)) z := by
    have hShift : HasDerivAt (fun x : ℝ => x - a) 1 z := (hasDerivAt_id z).sub_const a
    exact ((hasDerivAt_posApprox hε (z - a)).comp z hShift).congr_deriv (mul_one _)
  exact (((h u).sub (h (u + 1))).sub (h (v - 1))).add (h v)

private theorem posApprox_error {ε : ℝ} (hε : 0 ≤ ε) (x : ℝ) :
    0 ≤ posApprox ε x - max 0 x ∧ posApprox ε x - max 0 x ≤ ε / 2 := by
  have hLower : |x| ≤ Real.sqrt (x ^ 2 + ε ^ 2) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg ε))
  have hUpper : Real.sqrt (x ^ 2 + ε ^ 2) ≤ |x| + ε :=
    Real.sqrt_le_iff.mpr ⟨by positivity,
      by nlinarith only [sq_abs x, mul_nonneg (abs_nonneg x) hε]⟩
  rw [posApprox, max_zero_eq]
  constructor <;> linarith only [hLower, hUpper]

theorem abs_cutoffApprox_le_two {ε u v : ℝ} (hε : 0 ≤ ε) (hε₁ : ε ≤ 1)
    (h : u + 2 ≤ v) (z : ℝ) : |cutoffApprox ε u v z| ≤ 2 := by
  have h₁ := posApprox_error hε (z - u)
  have h₂ := posApprox_error hε (z - (u + 1))
  have h₃ := posApprox_error hε (z - (v - 1))
  have h₄ := posApprox_error hε (z - v)
  have h₀ := cutoff_nonneg u v z
  have h₅ := cutoff_le_one u v z
  rw [cutoff_eq_sum_posParts h z] at h₀ h₅
  rw [abs_le, cutoffApprox]
  constructor <;> linarith only [h₁.1, h₁.2, h₂.1, h₂.2, h₃.1, h₃.2, h₄.1, h₄.2, h₀, h₅, hε₁]

private theorem posApproxSlope_bounds {ε : ℝ} (hε : 0 < ε) (x : ℝ) :
    0 ≤ posApproxSlope ε x ∧ posApproxSlope ε x ≤ 1 := by
  have hPos : 0 < Real.sqrt (x ^ 2 + ε ^ 2) := Real.sqrt_pos.2 (by positivity)
  have hAbs : |x| ≤ Real.sqrt (x ^ 2 + ε ^ 2) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg ε))
  have h := (abs_le.mp (show |x / Real.sqrt (x ^ 2 + ε ^ 2)| ≤ 1 by
    rw [abs_div, abs_of_pos hPos, div_le_one hPos]
    exact hAbs))
  unfold posApproxSlope
  constructor <;> linarith only [h.1, h.2]

theorem abs_cutoffApproxSlope_le_two {ε : ℝ} (hε : 0 < ε) (u v z : ℝ) :
    |cutoffApproxSlope ε u v z| ≤ 2 := by
  have h₁ := posApproxSlope_bounds hε (z - u)
  have h₂ := posApproxSlope_bounds hε (z - (u + 1))
  have h₃ := posApproxSlope_bounds hε (z - (v - 1))
  have h₄ := posApproxSlope_bounds hε (z - v)
  rw [abs_le, cutoffApproxSlope]
  constructor <;> linarith only [h₁.1, h₁.2, h₂.1, h₂.2, h₃.1, h₃.2, h₄.1, h₄.2]

private theorem tendsto_posApprox (x : ℝ) :
    Tendsto (fun ε : ℝ => posApprox ε x) (𝓝[>] 0) (𝓝 (max 0 x)) := by
  have h : Continuous (fun ε : ℝ => posApprox ε x) := by
    unfold posApprox
    exact (continuous_const.add (Real.continuous_sqrt.comp
      (continuous_const.add (continuous_id.pow 2)))).div_const _
  have hZero : posApprox 0 x = max 0 x := by
    rw [posApprox, zero_pow (by norm_num), add_zero, Real.sqrt_sq_eq_abs, max_zero_eq]
  rw [← hZero]
  exact h.continuousAt.tendsto.mono_left nhdsWithin_le_nhds

private theorem tendsto_posApproxSlope {x : ℝ} (hx : x ≠ 0) :
    Tendsto (fun ε : ℝ => posApproxSlope ε x) (𝓝[>] 0) (𝓝 (posSlope x)) := by
  have hSqrt : Continuous (fun ε : ℝ => Real.sqrt (x ^ 2 + ε ^ 2)) :=
    Real.continuous_sqrt.comp (continuous_const.add (continuous_id.pow 2))
  have hBase : Real.sqrt (x ^ 2 + (0 : ℝ) ^ 2) = |x| := by
    rw [zero_pow (by norm_num), add_zero, Real.sqrt_sq_eq_abs]
  have hc : ContinuousAt (fun ε : ℝ => posApproxSlope ε x) 0 := by
    exact (continuousAt_const.add (continuousAt_const.div hSqrt.continuousAt
      (by rw [hBase]; exact (abs_pos.mpr hx).ne'))).div_const _
  have hValue : posApproxSlope 0 x = posSlope x := by
    unfold posApproxSlope posSlope
    rw [hBase]
    rcases lt_or_gt_of_ne hx with hneg | hpos
    · rw [ite_eq_right (not_lt.mpr hneg.le), abs_of_neg hneg, div_neg, div_self hx]
      norm_num
    · rw [ite_eq_left hpos, abs_of_pos hpos, div_self hx]
      norm_num
  rw [← hValue]
  exact hc.tendsto.mono_left nhdsWithin_le_nhds

private theorem hasDerivAt_posPart_sub {a z : ℝ} (hne : z ≠ a) :
    HasDerivAt (fun x : ℝ => max 0 (x - a)) (posSlope (z - a)) z := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · rw [posSlope, ite_eq_right (not_lt.mpr (sub_nonpos.mpr hlt.le))]
    have hNear : ∀ᶠ x in 𝓝 z, x ∈ Iio a := Iio_mem_nhds hlt
    exact (hasDerivAt_const z (0 : ℝ)).congr_of_eventuallyEq <|
      hNear.mono fun _ hx => max_eq_left (sub_nonpos.mpr (le_of_lt hx))
  · rw [posSlope, ite_eq_left (sub_pos.mpr hgt)]
    have hNear : ∀ᶠ x in 𝓝 z, x ∈ Ioi a := Ioi_mem_nhds hgt
    exact ((hasDerivAt_id z).sub_const a).congr_of_eventuallyEq <|
      hNear.mono fun _ hx => max_eq_right (sub_nonneg.mpr (le_of_lt hx))

theorem tendsto_cutoffApprox {u v : ℝ} (h : u + 2 ≤ v) (z : ℝ) :
    Tendsto (fun ε : ℝ => cutoffApprox ε u v z) (𝓝[>] 0) (𝓝 (cutoff u v z)) := by
  rw [cutoff_eq_sum_posParts h z]
  exact ((((tendsto_posApprox (z - u)).sub (tendsto_posApprox (z - (u + 1)))).sub
    (tendsto_posApprox (z - (v - 1)))).add (tendsto_posApprox (z - v)))

theorem tendsto_cutoffApproxSlope {u v z : ℝ} (h : u + 2 ≤ v)
    (hu : z ≠ u) (hu₁ : z ≠ u + 1) (hv₁ : z ≠ v - 1) (hv : z ≠ v) :
    Tendsto (fun ε : ℝ => cutoffApproxSlope ε u v z) (𝓝[>] 0) (𝓝 (cutoffSlope u v z)) := by
  have hd := (((hasDerivAt_posPart_sub hu).sub (hasDerivAt_posPart_sub hu₁)).sub
    (hasDerivAt_posPart_sub hv₁)).add (hasDerivAt_posPart_sub hv)
  have hd' : HasDerivAt (cutoff u v)
      (posSlope (z - u) - posSlope (z - (u + 1)) - posSlope (z - (v - 1)) + posSlope (z - v)) z := by
    have heq : cutoff u v = fun x => max 0 (x - u) - max 0 (x - (u + 1)) -
        max 0 (x - (v - 1)) + max 0 (x - v) := funext (cutoff_eq_sum_posParts h)
    rw [heq]
    exact hd
  rw [← hd'.unique (hasDerivAt_cutoff h hu hu₁ hv₁ hv)]
  exact ((((tendsto_posApproxSlope (sub_ne_zero.mpr hu)).sub
    (tendsto_posApproxSlope (sub_ne_zero.mpr hu₁))).sub
    (tendsto_posApproxSlope (sub_ne_zero.mpr hv₁))).add (tendsto_posApproxSlope (sub_ne_zero.mpr hv)))

end DropFormation.Manuscript.AppC.Lemma02RampApprox
