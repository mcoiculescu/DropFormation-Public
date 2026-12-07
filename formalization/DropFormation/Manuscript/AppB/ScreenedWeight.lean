import DropFormation.Manuscript.AppF.Lemma03WindowEnergyForm
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Intrinsic weights on the slabs in Appendix B

The natural coordinate is the signed integral of the reciprocal radius.
It controls both the weight ratio on a doubled tile and the integral of
the exponentially screened residual on the whole lift.
-/

namespace DropFormation.Manuscript.AppB.ScreenedWeight

open MeasureTheory Set
open DropFormation.Manuscript.AppF.Lemma03WindowEnergyForm (naturalDistance)

noncomputable section

def naturalCoordinate (h : ℝ → ℝ) (z₀ z : ℝ) : ℝ := ∫ x in z₀..z, (h x)⁻¹

theorem naturalDistance_eq_abs_naturalCoordinate (h : ℝ → ℝ) (z₀ z : ℝ) :
    naturalDistance h z₀ z = |naturalCoordinate h z₀ z| := rfl

def screeningWeight (h : ℝ → ℝ) (μ z₀ z : ℝ) : ℝ :=
  Real.exp (-μ * naturalDistance h z₀ z)

theorem naturalDistance_eq_abs_sub {h : ℝ → ℝ} (hh : Continuous h) (hpos : ∀ x, 0 < h x)
    (z₀ x y : ℝ) : naturalDistance h x y = |naturalCoordinate h z₀ y - naturalCoordinate h z₀ x| := by
  have hcont : Continuous (fun z => (h z)⁻¹) := hh.inv₀ fun z => (hpos z).ne'
  have hadd := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hcont.intervalIntegrable z₀ x) (hcont.intervalIntegrable x y)
  unfold naturalDistance naturalCoordinate
  rw [← hadd, add_sub_cancel_left]

theorem abs_sub_naturalDistance_le {h : ℝ → ℝ} (hh : Continuous h) (hpos : ∀ x, 0 < h x)
    (z₀ x y : ℝ) : |naturalDistance h z₀ x - naturalDistance h z₀ y| ≤ naturalDistance h x y := by
  rw [naturalDistance_eq_abs_sub hh hpos z₀ x y, abs_sub_comm]
  exact abs_abs_sub_abs_le_abs_sub _ _

theorem naturalDistance_le_on_doubledTile {h : ℝ → ℝ} {δ c x y : ℝ}
    (hpos : ∀ z, 0 < h z) (hδ₀ : 0 ≤ δ) (hδ₁ : δ < 1)
    (hLip : ∀ u v, |h u - h v| ≤ δ * |u - v|)
    (hx : |x - c| ≤ h c) (hy : |y - c| ≤ h c) :
    naturalDistance h x y ≤ ((1 - δ) * h c)⁻¹ * |y - x| := by
  have hmin : 0 < (1 - δ) * h c := mul_pos (sub_pos.mpr hδ₁) (hpos c)
  rw [naturalDistance, ← Real.norm_eq_abs]
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  intro z hz
  have hzIcc : z ∈ uIcc x y := uIoc_subset_uIcc hz
  have hzNear : |z - c| ≤ h c := by
    obtain ⟨hxL, hxU⟩ := abs_le.mp hx
    obtain ⟨hyL, hyU⟩ := abs_le.mp hy
    have hLeft : c - h c ≤ min x y := le_min (by linarith) (by linarith)
    have hRight : max x y ≤ c + h c := max_le (by linarith) (by linarith)
    exact abs_le.mpr ⟨by linarith [hLeft.trans hzIcc.1], by linarith [hzIcc.2.trans hRight]⟩
  have hSlope := (hLip z c).trans (mul_le_mul_of_nonneg_left hzNear hδ₀)
  have hLow : (1 - δ) * h c ≤ h z := by
    linarith only [(abs_le.mp hSlope).1]
  rw [Real.norm_of_nonneg (inv_nonneg.mpr (hpos z).le)]
  exact inv_anti₀ hmin hLow

theorem naturalDistance_le_two_div {h : ℝ → ℝ} {δ c x y : ℝ}
    (hpos : ∀ z, 0 < h z) (hδ₀ : 0 ≤ δ) (hδ₁ : δ < 1)
    (hLip : ∀ u v, |h u - h v| ≤ δ * |u - v|)
    (hx : |x - c| ≤ h c) (hy : |y - c| ≤ h c) : naturalDistance h x y ≤ 2 / (1 - δ) := by
  have hxy : |y - x| ≤ 2 * h c := by
    calc
      _ = |(y - c) - (x - c)| := by ring_nf
      _ ≤ |y - c| + |x - c| := abs_sub _ _
      _ ≤ _ := by linarith only [hx, hy]
  calc
    _ ≤ ((1 - δ) * h c)⁻¹ * |y - x| := naturalDistance_le_on_doubledTile hpos hδ₀ hδ₁ hLip hx hy
    _ ≤ ((1 - δ) * h c)⁻¹ * (2 * h c) :=
      mul_le_mul_of_nonneg_left hxy (inv_nonneg.mpr (mul_nonneg (sub_nonneg.mpr hδ₁.le) (hpos c).le))
    _ = _ := by field_simp [(sub_pos.mpr hδ₁).ne', (hpos c).ne']

/-- The maximum-to-minimum weight bound on a doubled tile. -/
theorem screeningWeight_le_on_doubledTile {h : ℝ → ℝ} {δ μ z₀ c x y : ℝ}
    (hh : Continuous h) (hpos : ∀ z, 0 < h z) (hδ₀ : 0 ≤ δ) (hδ₁ : δ < 1) (hμ : 0 ≤ μ)
    (hLip : ∀ u v, |h u - h v| ≤ δ * |u - v|)
    (hx : |x - c| ≤ h c) (hy : |y - c| ≤ h c) :
    screeningWeight h μ z₀ x ≤ Real.exp (2 * μ / (1 - δ)) * screeningWeight h μ z₀ y := by
  have hd := naturalDistance_le_two_div hpos hδ₀ hδ₁ hLip hx hy
  have hdiff := (abs_sub_naturalDistance_le hh hpos z₀ x y).trans hd
  have hUpper := mul_le_mul_of_nonneg_left (neg_le_of_abs_le hdiff) hμ
  unfold screeningWeight
  rw [← Real.exp_add, Real.exp_le_exp]
  linarith only [hUpper, show 2 * μ / (1 - δ) = μ * (2 / (1 - δ)) by ring]

/-- The screening weight is bounded below throughout the slab at its centre. -/
theorem screeningWeight_ge_on_centralTile {h : ℝ → ℝ} {δ μ c x : ℝ}
    (hpos : ∀ z, 0 < h z) (hδ₀ : 0 ≤ δ) (hδ₁ : δ < 1) (hμ : 0 ≤ μ)
    (hLip : ∀ u v, |h u - h v| ≤ δ * |u - v|) (hx : |x - c| ≤ h c) :
    Real.exp (-μ / (1 - δ)) ≤ screeningWeight h μ c x := by
  have hc : |c - c| ≤ h c := by simpa only [sub_self, abs_zero] using (hpos c).le
  have hd : naturalDistance h c x ≤ (1 - δ)⁻¹ := by
    calc
      _ ≤ ((1 - δ) * h c)⁻¹ * |x - c| := naturalDistance_le_on_doubledTile hpos hδ₀ hδ₁ hLip hc hx
      _ ≤ ((1 - δ) * h c)⁻¹ * h c :=
        mul_le_mul_of_nonneg_left hx (inv_nonneg.mpr (mul_nonneg (sub_nonneg.mpr hδ₁.le) (hpos c).le))
      _ = _ := by rw [mul_inv_rev, mul_comm (h c)⁻¹, mul_assoc, inv_mul_cancel₀ (hpos c).ne', mul_one]
  unfold screeningWeight
  rw [Real.exp_le_exp, div_eq_mul_inv]
  exact mul_le_mul_of_nonpos_left hd (neg_nonpos.mpr hμ)

theorem hasDerivAt_naturalCoordinate {h : ℝ → ℝ} (hh : Continuous h) (hpos : ∀ z, 0 < h z)
    (z₀ z : ℝ) : HasDerivAt (naturalCoordinate h z₀) (h z)⁻¹ z := by
  have hcont : Continuous (fun x => (h x)⁻¹) := hh.inv₀ fun x => (hpos x).ne'
  exact intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable z₀ z)
    hcont.stronglyMeasurable.stronglyMeasurableAtFilter hcont.continuousAt

theorem abs_deriv_screeningWeight {h : ℝ → ℝ} {μ z₀ z : ℝ} (hh : Continuous h)
    (hpos : ∀ x, 0 < h x) (hμ : 0 ≤ μ) (hz : z ≠ z₀) :
    h z * |deriv (screeningWeight h μ z₀) z| = μ * screeningWeight h μ z₀ z := by
  have hNat := hasDerivAt_naturalCoordinate hh hpos z₀ z
  have hMono : StrictMono (naturalCoordinate h z₀) := strictMono_of_deriv_pos fun x => by
    rw [(hasDerivAt_naturalCoordinate hh hpos z₀ x).deriv]
    exact inv_pos.mpr (hpos x)
  have hzNonzero : naturalCoordinate h z₀ z ≠ 0 := by
    rw [show (0 : ℝ) = naturalCoordinate h z₀ z₀ by simp [naturalCoordinate]]
    exact fun h => hz (hMono.injective h)
  by_cases hPositive : 0 < naturalCoordinate h z₀ z
  · have hEq : screeningWeight h μ z₀ =ᶠ[nhds z] fun x =>
        Real.exp (-μ * naturalCoordinate h z₀ x) :=
      (hNat.continuousAt.eventually (lt_mem_nhds hPositive)).mono fun x hx => by
        simp only [screeningWeight, naturalDistance_eq_abs_naturalCoordinate, abs_of_pos hx]
    rw [hEq.deriv_eq, (hNat.const_mul (-μ)).exp.deriv,
      abs_mul, abs_mul, abs_neg, abs_of_nonneg hμ, abs_of_pos (Real.exp_pos _),
      abs_of_pos (inv_pos.mpr (hpos z))]
    simp only [screeningWeight, naturalDistance_eq_abs_naturalCoordinate, abs_of_pos hPositive]
    field_simp [(hpos z).ne']
  · have hn : naturalCoordinate h z₀ z < 0 := lt_of_le_of_ne (le_of_not_gt hPositive) hzNonzero
    have hEq : screeningWeight h μ z₀ =ᶠ[nhds z] fun x =>
        Real.exp (μ * naturalCoordinate h z₀ x) :=
      (hNat.continuousAt.eventually (gt_mem_nhds hn)).mono fun x hx => by
        simp only [screeningWeight, naturalDistance_eq_abs_naturalCoordinate, abs_of_neg hx, neg_mul_neg]
    rw [hEq.deriv_eq, (hNat.const_mul μ).exp.deriv,
      abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_nonneg hμ,
      abs_of_pos (inv_pos.mpr (hpos z))]
    simp only [screeningWeight, naturalDistance_eq_abs_naturalCoordinate, abs_of_neg hn, neg_mul_neg]
    field_simp [(hpos z).ne']

/-- Integrating the logarithmic derivative gives the radius distortion. -/
theorem radiusRatio_le_exp_naturalDistance {h : ℝ → ℝ} {δ x y : ℝ}
    (hh : ContDiff ℝ 1 h) (hpos : ∀ z, 0 < h z) (hslope : ∀ z, |deriv h z| ≤ δ) :
    h y / h x ≤ Real.exp (δ * naturalDistance h x y) := by
  have habs : |Real.log (h y) - Real.log (h x)| ≤ δ * naturalDistance h x y := by
    rw [abs_sub_comm]
    exact AppF.FrameWeight.log_difference_le hh hpos hslope x y
  rw [← Real.exp_log (div_pos (hpos y) (hpos x)), Real.log_div (hpos y).ne' (hpos x).ne', Real.exp_le_exp]
  exact (le_abs_self _).trans habs

end

end DropFormation.Manuscript.AppB.ScreenedWeight
