import DropFormation.Manuscript.AppF.Prop01SignedChartFactor
import Mathlib.Analysis.Calculus.Deriv.Shift

/-!
# The signed chart in the unscaled label coordinate

Translating the normalized chart factor to the minimizing label gives the
same exact Taylor formula on the physical label lift. The curvature scale
sets the factor at the minimum to the inverse square of that length.
-/

namespace DropFormation.Manuscript.AppF.Lemma05ChartQuotient

open Similarity
open scoped ContDiff
open Lemma06ChartLimit (signedChart)
open Lemma06Taylor (weightedQuadraticFactor weightedQuadraticFactor_same)
open Prop01SignedChartFactor (normalizedChartSquare normalizedChartSquareTaylorFactor
  normalizedChartSquareTaylorFactor_eq_heightTaylorFactor
  signedChart_eq_mul_sqrt_normalizedChartSquareTaylorFactor
  contDiff_normalizedChartSquare)

/-- The squared height coordinate `P = (X - 1)(X + c)^c` on the original lift. -/
noncomputable abbrev chartSquare (δ : ℝ) (X : ℝ → ℝ) : ℝ → ℝ :=
  normalizedChartSquare δ X

theorem contDiff_chartSquare {δ : ℝ} {X : ℝ → ℝ} {n : ℕ∞ω} (hδ : 2 < δ)
    (hX : ContDiff ℝ n X) (hHeight : ∀ s, 1 ≤ X s) : ContDiff ℝ n (chartSquare δ X) :=
  contDiff_normalizedChartSquare hδ hX hHeight

/-- The integral Taylor factor of the squared height coordinate. -/
noncomputable def chartSquareTaylorFactor (δ : ℝ) (X : ℝ → ℝ) (center s : ℝ) : ℝ :=
  weightedQuadraticFactor (deriv (deriv (chartSquare δ X))) center s

private theorem chartSquareTaylorFactor_eq_translate (δ : ℝ) (X : ℝ → ℝ) (center s : ℝ) :
    chartSquareTaylorFactor δ X center s =
      normalizedChartSquareTaylorFactor δ (fun r => X (r + center)) (s - center) := by
  let P := chartSquare δ X
  let P₀ := normalizedChartSquare δ (fun r => X (r + center))
  have hFirst : deriv P₀ = fun r => deriv P (r + center) :=
    funext fun r => deriv_comp_add_const P center r
  have hSecond (r : ℝ) : deriv (deriv P₀) r = deriv (deriv P) (r + center) := by
    rw [hFirst, deriv_comp_add_const]
  change weightedQuadraticFactor (deriv (deriv P)) center s =
    weightedQuadraticFactor (deriv (deriv P₀)) 0 (s - center)
  unfold weightedQuadraticFactor
  refine intervalIntegral.integral_congr fun v _ => ?_
  rw [zero_add, sub_zero, hSecond, add_comm center]

private theorem translate_criticalProfile {X : ℝ → ℝ} {center : ℝ}
    (hX : ContDiff ℝ 2 X) (hHeight : ∀ s, 1 ≤ X s) (hMin : X center = 1)
    (hCritical : deriv X center = 0) :
    ContDiff ℝ 2 (fun r => X (r + center)) ∧
      (∀ r, 1 ≤ X (r + center)) ∧ X (0 + center) = 1 ∧
        deriv (fun r => X (r + center)) 0 = 0 := by
  exact ⟨hX.comp (contDiff_id.add contDiff_const), fun r => hHeight (r + center),
    by simpa only [zero_add] using hMin, by rw [deriv_comp_add_const, zero_add, hCritical]⟩

/-- Exact factorization into the Taylor integral of the normalized height
and the positive power from the height coordinate. -/
theorem chartSquareTaylorFactor_eq_heightTaylorFactor {δ center : ℝ} {X : ℝ → ℝ}
    (hδ : 2 < δ) (hX : ContDiff ℝ 2 X) (hHeight : ∀ s, 1 ≤ X s)
    (hMin : X center = 1) (hCritical : deriv X center = 0) (s : ℝ) :
    chartSquareTaylorFactor δ X center s = weightedQuadraticFactor (deriv (deriv X)) center s *
      (X s + (2 * δ - 1)) ^ (2 * δ - 1) := by
  obtain ⟨hY, hYHeight, hYMin, hYCritical⟩ := translate_criticalProfile hX hHeight hMin hCritical
  rw [chartSquareTaylorFactor_eq_translate, normalizedChartSquareTaylorFactor_eq_heightTaylorFactor
    hδ hY hYHeight hYMin hYCritical]
  have hFirst : deriv (fun r => X (r + center)) = fun r => deriv X (r + center) :=
    funext fun r => deriv_comp_add_const X center r
  have hSecond (r : ℝ) : deriv (deriv (fun r => X (r + center))) r =
      deriv (deriv X) (r + center) := by rw [hFirst, deriv_comp_add_const]
  simp only [sub_add_cancel]
  congr 1
  unfold weightedQuadraticFactor
  refine intervalIntegral.integral_congr fun v _ => ?_
  rw [zero_add, sub_zero, hSecond, add_comm center]

/-- The exact signed-chart formula in Lemma F.5, in the unscaled label coordinate. -/
theorem signedChart_eq_displacement_mul_sqrt_chartSquareTaylorFactor
    {δ center : ℝ} {X : ℝ → ℝ} (hδ : 2 < δ) (hX : ContDiff ℝ 2 X)
    (hHeight : ∀ s, 1 ≤ X s) (hMin : X center = 1) (hCritical : deriv X center = 0) (s : ℝ) :
    signedChart δ center (X s) s = (s - center) * Real.sqrt (chartSquareTaylorFactor δ X center s) := by
  obtain ⟨hY, hYHeight, hYMin, hYCritical⟩ := translate_criticalProfile hX hHeight hMin hCritical
  have hChart := signedChart_eq_mul_sqrt_normalizedChartSquareTaylorFactor
    hδ hY hYHeight hYMin hYCritical (s - center)
  rw [chartSquareTaylorFactor_eq_translate]
  have hBranch : s - center < 0 ↔ s < center := sub_neg
  simpa only [signedChart, hBranch, sub_add_cancel] using hChart

/-- The normalization by the profile curvature sets the centre value to `l⁻²`. -/
theorem chartSquareTaylorFactor_at_minimum {δ center l : ℝ} {X : ℝ → ℝ} (hδ : 2 < δ)
    (hX : ContDiff ℝ 2 X) (hHeight : ∀ s, 1 ≤ X s) (hMin : X center = 1)
    (hCritical : deriv X center = 0)
    (hCurvature : deriv (deriv X) center = deriv (deriv (profile δ hδ)) 0 / l ^ 2) :
    chartSquareTaylorFactor δ X center center = (l ^ 2)⁻¹ := by
  let c := 2 * δ - 1
  let b := 1 + c
  have hb : 0 < b := by dsimp only [b, c]; linarith
  rw [chartSquareTaylorFactor_eq_heightTaylorFactor hδ hX hHeight hMin hCritical,
    weightedQuadraticFactor_same, hMin, hCurvature, profile_curvature]
  change (2 * b ^ (-c) / l ^ 2 / 2) * b ^ c = (l ^ 2)⁻¹
  calc
    _ = (l ^ 2)⁻¹ * (b ^ (-c) * b ^ c) := by ring
    _ = _ := by rw [← Real.rpow_add hb, neg_add_cancel, Real.rpow_zero, mul_one]

/-- The chart factor is positive on the neck under the strict height gap and
the nondegenerate curvature at the minimum. -/
theorem chartSquareTaylorFactor_pos_on {δ center : ℝ} {X : ℝ → ℝ} {K : Set ℝ}
    (hδ : 2 < δ) (hX : ContDiff ℝ 2 X) (hHeight : ∀ s, 1 ≤ X s) (hMin : X center = 1)
    (hCritical : deriv X center = 0) (hCurvature : 0 < deriv (deriv X) center)
    (hGap : ∀ s ∈ K, s ≠ center → 1 < X s) :
    ∀ s ∈ K, 0 < chartSquareTaylorFactor δ X center s := by
  intro s hs
  by_cases he : s = center
  · subst s
    rw [chartSquareTaylorFactor_eq_heightTaylorFactor hδ hX hHeight hMin hCritical,
      weightedQuadraticFactor_same, hMin]
    exact mul_pos (half_pos hCurvature) (Real.rpow_pos_of_pos (by linarith) _)
  · have hFactor : X s - 1 = (s - center) ^ 2 *
        weightedQuadraticFactor (deriv (deriv X)) center s := by
      simpa only [hMin] using Lemma06Taylor.sub_eq_sq_mul_weightedQuadraticFactor hX hCritical s
    have hsPos : 0 < X s - 1 := sub_pos.mpr (hGap s hs he)
    rw [hFactor] at hsPos
    have hQ := pos_of_mul_pos_right hsPos (sq_nonneg (s - center))
    have hb : 0 < X s + (2 * δ - 1) := by linarith only [hδ, hHeight s]
    rw [chartSquareTaylorFactor_eq_heightTaylorFactor hδ hX hHeight hMin hCritical]
    exact mul_pos hQ (Real.rpow_pos_of_pos hb _)

/-- The centre value for the manuscript's physical identity
`l² = m f''(0) / H''(s_c)` and normalized height `X = H / m`. -/
theorem chartSquareTaylorFactor_at_minimum_of_height {δ center l m : ℝ} {H : ℝ → ℝ}
    (hδ : 2 < δ) (hH : ContDiff ℝ 2 H) (hm : 0 < m) (hl : 0 < l)
    (hHeight : ∀ s, m ≤ H s) (hMin : H center = m) (hCritical : deriv H center = 0)
    (hCurvature : 0 < deriv (deriv H) center)
    (hLength : l ^ 2 = m * deriv (deriv (profile δ hδ)) 0 / deriv (deriv H) center) :
    chartSquareTaylorFactor δ (fun s => H s / m) center center = (l ^ 2)⁻¹ := by
  have hX : ContDiff ℝ 2 (fun s => H s / m) := hH.div_const m
  have hD : deriv (fun s => H s / m) = fun s => deriv H s / m :=
    funext fun _ => deriv_div_const m
  have hMinX : H center / m = 1 := by rw [hMin, div_self hm.ne']
  have hCriticalX : deriv (fun s => H s / m) center = 0 := by simp only [hD, hCritical, zero_div]
  have hCurvX : deriv (deriv (fun s => H s / m)) center =
      deriv (deriv (profile δ hδ)) 0 / l ^ 2 := by
    rw [hD, deriv_div_const]
    apply (div_eq_div_iff hm.ne' (pow_pos hl 2).ne').mpr
    calc
      deriv (deriv H) center * l ^ 2 = l ^ 2 * deriv (deriv H) center := mul_comm _ _
      _ = m * deriv (deriv (profile δ hδ)) 0 := (eq_div_iff hCurvature.ne').mp hLength
      _ = deriv (deriv (profile δ hδ)) 0 * m := mul_comm _ _
  exact chartSquareTaylorFactor_at_minimum hδ hX
    (fun s => (one_le_div hm).mpr (hHeight s)) hMinX hCriticalX hCurvX

end DropFormation.Manuscript.AppF.Lemma05ChartQuotient
