import DropFormation.Manuscript.AppF.Lemma05Minimizer
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# The minimizing label at the initial time

The spatial secant tends to `H_{ss}` even as both time and the critical
label vary. On a right time interval the slope formula therefore gives
the one-sided derivative from the same critical-point equation.
-/

namespace DropFormation.Manuscript.AppF.Lemma05Minimizer

open Filter Set
open scoped Topology

theorem hasDerivWithinAt_criticalLabel {H : ℝ → ℝ → ℝ} {S : Set ℝ}
    {s : ℝ → ℝ} {t₀ d : ℝ}
    (hs : ContinuousWithinAt s S t₀)
    (hRoots : ∀ᶠ t in 𝓝[S] t₀, labelSlope H t (s t) = 0)
    (hRoot₀ : labelSlope H t₀ (s t₀) = 0)
    (hTime : HasDerivWithinAt (fun t => labelSlope H t (s t₀)) d S t₀)
    (hSpace : ∀ᶠ t in 𝓝[S] t₀, Differentiable ℝ (labelSlope H t))
    (hJoint : ContinuousWithinAt (fun p : ℝ × ℝ => labelCurvature H p.1 p.2)
      (S ×ˢ univ) (t₀, s t₀))
    (hCurv : 0 < labelCurvature H t₀ (s t₀)) :
    HasDerivWithinAt s (-(d / labelCurvature H t₀ (s t₀))) S t₀ := by
  let s₀ := s t₀
  let b := labelCurvature H t₀ s₀
  let q (t : ℝ) := if s t = s₀ then labelCurvature H t s₀ else slope (labelSlope H t) s₀ (s t)
  have hQ : Tendsto q (𝓝[S] t₀) (𝓝 b) := by
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    have hGap : 0 < ε / 2 := by linarith
    have hClose : {p : ℝ × ℝ | dist (labelCurvature H p.1 p.2) b < ε / 2} ∈
        𝓝[S ×ˢ univ] (t₀, s₀) := Metric.tendsto_nhds.mp hJoint _ hGap
    obtain ⟨U, hU, V, hV, hNear⟩ := mem_nhdsWithin_prod_iff.mp hClose
    rw [nhdsWithin_univ] at hV
    obtain ⟨a, c, hBounds, hContains⟩ := mem_nhds_iff_exists_Ioo_subset.mp hV
    have hNearLabel : ∀ᶠ t in 𝓝[S] t₀, s t ∈ Ioo a c := hs (Ioo_mem_nhds hBounds.1 hBounds.2)
    filter_upwards [hU, hNearLabel, hSpace] with t htU htS hF
    have hBound (x : ℝ) (hx : x ∈ Ioo a c) : ‖labelCurvature H t x - b‖ < ε / 2 := by
      have hxClose := hNear (show (t, x) ∈ U ×ˢ V from ⟨htU, hContains hx⟩)
      simpa only [mem_ofPred_eq, Real.dist_eq, Real.norm_eq_abs] using hxClose
    by_cases htEq : s t = s₀
    · simp only [q, htEq, ite_true]
      exact (hBound s₀ hBounds).trans (by linarith)
    have hDeriv (x : ℝ) (_ : x ∈ Ioo a c) :
        HasDerivWithinAt (fun y => labelSlope H t y - b * y)
          (labelCurvature H t x - b) (Ioo a c) x := by
      exact (((hF x).hasDerivAt).sub (by simpa using (hasDerivAt_id x).const_mul b)).hasDerivWithinAt
    have hMv := (convex_Ioo a c).norm_image_sub_le_of_norm_hasDerivWithin_le hDeriv
      (fun x hx => (hBound x hx).le) hBounds htS
    have hn : 0 < |s t - s₀| := abs_pos.mpr (sub_ne_zero.mpr htEq)
    have hRatio : |q t - b| =
        |(labelSlope H t (s t) - b * s t) - (labelSlope H t s₀ - b * s₀)| / |s t - s₀| := by
      simp only [q, htEq, ite_false, slope_def_field, ← abs_div]
      congr 1
      field_simp [sub_ne_zero.mpr htEq]
      ring
    change |q t - b| < ε
    rw [hRatio]
    apply (div_lt_iff₀ hn).mpr
    simp only [Real.norm_eq_abs] at hMv
    exact hMv.trans_lt (mul_lt_mul_of_pos_right (by linarith) hn)
  have hMono : 𝓝[S \ {t₀}] t₀ ≤ 𝓝[S] t₀ := nhdsWithin_mono _ sdiff_subset
  have hQ' : Tendsto q (𝓝[S \ {t₀}] t₀) (𝓝 b) := hQ.mono_left hMono
  have hQpos : ∀ᶠ t in 𝓝[S \ {t₀}] t₀, 0 < q t := hQ'.eventually (Ioi_mem_nhds hCurv)
  have hTime' := hasDerivWithinAt_iff_tendsto_slope.mp hTime
  apply hasDerivWithinAt_iff_tendsto_slope.mpr
  refine ((hTime'.div hQ' hCurv.ne').neg).congr' ?_
  filter_upwards [hRoots.filter_mono hMono, hQpos, self_mem_nhdsWithin] with t hZero hPos ht
  have ht₀ : t ≠ t₀ := fun h => ht.2 (mem_singleton_iff.mpr h)
  have hProd : labelSlope H t s₀ = -(q t * (s t - s₀)) := by
    by_cases htEq : s t = s₀
    · rw [htEq] at hZero
      simp [htEq, hZero]
    · simp only [q, htEq, ite_false, slope_def_field, hZero]
      field_simp [sub_ne_zero.mpr htEq]
      ring
  change -(slope (fun τ => labelSlope H τ s₀) t₀ t / q t) = slope s t₀ t
  simp only [slope_def_field, hProd, hRoot₀, sub_zero, s₀]
  field_simp [sub_ne_zero.mpr ht₀, hPos.ne']

end DropFormation.Manuscript.AppF.Lemma05Minimizer
