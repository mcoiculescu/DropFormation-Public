import DropFormation.Manuscript.S02.Prop01Slab
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Radial integration in the wall trace

On the fixed disc the axial trace minus its disc mean is a weighted
integral of the radial derivative. The radial velocity itself is the
unweighted integral of its radial derivative, since it vanishes on axis.
-/

namespace DropFormation.Manuscript.AppC.Prop01RadialTrace

open MeasureTheory Set
open scoped Interval

noncomputable section

/-- The disc average of an axisymmetric component. -/
def radialMean (R : ℝ) (f : ℝ → ℝ) : ℝ := (2 / R ^ 2) * ∫ r in 0..R, r * f r

theorem radialMean_eq_discMean {R : ℝ} (hR : 0 < R) (f : ℝ → ℝ) :
    radialMean R f = (∫ p in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R, f ‖p‖) / (Real.pi * R ^ 2) := by
  rw [S02.Prop01Slab.integral_radialEuclideanDisc f hR.le, radialMean]
  field_simp [Real.pi_ne_zero, hR.ne']

theorem wall_sub_radialMean {R : ℝ} (hR : 0 < R) {f df : ℝ → ℝ}
    (hf : ContinuousOn f (Icc 0 R)) (hdf : ContinuousOn df (Icc 0 R))
    (hDeriv : ∀ r ∈ Ioo 0 R, HasDerivAt f (df r) r) :
    f R - radialMean R f = ∫ r in 0..R, (r / R) ^ 2 * df r := by
  have hI := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (u := fun r : ℝ => (r / R) ^ 2) (v := f) (u' := fun r => (2 / R ^ 2) * r) (v' := df)
    ((continuous_id.div_const R).pow 2).continuousOn (by rwa [uIcc_of_le hR.le])
    (fun r _ => by
      have hd : HasDerivAt (fun s : ℝ => s / R) (1 / R) r := (hasDerivAt_id r).div_const R
      refine (hd.fun_pow 2).congr_deriv ?_
      norm_num only [Nat.cast_ofNat, Nat.reduceSub, pow_one, div_eq_mul_inv, ← inv_pow]
      ring)
    (by simpa only [min_eq_left hR.le, max_eq_right hR.le] using hDeriv)
    ((continuous_const.mul continuous_id).intervalIntegrable _ _)
    (hdf.intervalIntegrable_of_Icc hR.le)
  rw [hI, div_self hR.ne', one_pow, one_mul, zero_div, zero_pow (by norm_num : 2 ≠ 0), zero_mul, sub_zero]
  simp only [radialMean, mul_assoc, intervalIntegral.integral_const_mul]

theorem wall_radial_of_axis_zero {R : ℝ} (hR : 0 ≤ R) {f df : ℝ → ℝ}
    (hf : ContinuousOn f (Icc 0 R)) (hdf : ContinuousOn df (Icc 0 R))
    (hDeriv : ∀ r ∈ Ioo 0 R, HasDerivAt f (df r) r) (hAxis : f 0 = 0) :
    f R = ∫ r in 0..R, df r := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hR hf hDeriv
    (hdf.intervalIntegrable_of_Icc hR), hAxis, sub_zero]

/-- A fixed radial integral with a bounded weight preserves quantitative
axial Hölder differences. -/
theorem weightedRadial_difference_le {R C M : ℝ} (hR : 0 ≤ R) (hM : 0 ≤ M)
    {w : ℝ → ℝ} {f g : ℝ → ℝ} (hw : ContinuousOn w (Icc 0 R))
    (hf : ContinuousOn f (Icc 0 R)) (hg : ContinuousOn g (Icc 0 R))
    (hwBound : ∀ r ∈ Icc 0 R, |w r| ≤ M) (hdiff : ∀ r ∈ Icc 0 R, |f r - g r| ≤ C) :
    |(∫ r in 0..R, w r * f r) - (∫ r in 0..R, w r * g r)| ≤ R * (M * C) := by
  have hIntF : IntervalIntegrable (fun r => w r * f r) volume 0 R :=
    (hw.mul hf).intervalIntegrable_of_Icc hR
  have hIntG : IntervalIntegrable (fun r => w r * g r) volume 0 R :=
    (hw.mul hg).intervalIntegrable_of_Icc hR
  rw [← intervalIntegral.integral_sub hIntF hIntG, ← Real.norm_eq_abs]
  have hBound (r : ℝ) (hr : r ∈ Ι (0 : ℝ) R) : ‖w r * f r - w r * g r‖ ≤ M * C := by
    have hr' : r ∈ Icc 0 R := by
      rw [uIoc_of_le hR] at hr
      exact Ioc_subset_Icc_self hr
    rw [← mul_sub, Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (hwBound _ hr') (hdiff _ hr') (abs_nonneg _) hM
  simpa only [sub_zero, abs_of_nonneg hR, mul_comm (M * C) R] using
    intervalIntegral.norm_integral_le_of_norm_le_const hBound

/-- The axial derivative of the section mean averages only the axial
first derivative of the velocity. -/
theorem hasDerivAt_radialMean {R C : ℝ} (hR : 0 ≤ R) {u du : ℝ → ℝ → ℝ}
    (hu : Continuous (Function.uncurry u)) (hdu : Continuous (Function.uncurry du))
    (hDeriv : ∀ r ∈ Icc 0 R, ∀ z, HasDerivAt (fun s => u s r) (du z r) z)
    (hBound : ∀ r ∈ Icc 0 R, ∀ z, |du z r| ≤ C) (z : ℝ) :
    HasDerivAt (fun s => radialMean R (u s)) (radialMean R (du z)) z := by
  have hCont (s : ℝ) : Continuous (fun r => r * u s r) :=
    continuous_id.mul (hu.comp (continuous_const.prodMk continuous_id))
  have hCont' : Continuous (fun r => r * du z r) :=
    continuous_id.mul (hdu.comp (continuous_const.prodMk continuous_id))
  refine ((intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (a := 0) (b := R) (μ := volume) (s := univ) (bound := fun r => r * C)
    (F := fun s r => r * u s r) (F' := fun s r => r * du s r)
    Filter.univ_mem (Filter.Eventually.of_forall fun s => (hCont s).aestronglyMeasurable)
    ((hCont z).intervalIntegrable _ _) hCont'.aestronglyMeasurable ?_
    ((continuous_id.mul continuous_const).intervalIntegrable _ _) ?_).2.const_mul (2 / R ^ 2))
  · exact Filter.Eventually.of_forall fun r hr s _ => by
      rw [uIoc_of_le hR] at hr
      have hr' : r ∈ Icc 0 R := Ioc_subset_Icc_self hr
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hr'.1]
      exact mul_le_mul_of_nonneg_left (hBound r hr' s) hr'.1
  · exact Filter.Eventually.of_forall fun r hr s _ => by
      rw [uIoc_of_le hR] at hr
      exact (hDeriv r (Ioc_subset_Icc_self hr) s).const_mul r

def graphWallTrace (R : ℝ) (h : ℝ → ℝ) (uRad uAx : ℝ → ℝ → ℝ) (z : ℝ) : ℝ :=
  uRad z R - deriv h z * (uAx z R - radialMean R (uAx z))

/-- The derivative of the graph wall trace uses first velocity derivatives
on the fixed cylinder and the graph's second derivative. -/
theorem hasDerivAt_graphWallTrace {R C z : ℝ} (hR : 0 ≤ R) {h : ℝ → ℝ}
    {uRad uAx duAx : ℝ → ℝ → ℝ} {duRad : ℝ}
    (hh : HasDerivAt (deriv h) (deriv (deriv h) z) z)
    (huRad : HasDerivAt (fun s => uRad s R) duRad z)
    (huAx : Continuous (Function.uncurry uAx)) (hduAx : Continuous (Function.uncurry duAx))
    (hDeriv : ∀ r ∈ Icc 0 R, ∀ s, HasDerivAt (fun t => uAx t r) (duAx s r) s)
    (hBound : ∀ r ∈ Icc 0 R, ∀ s, |duAx s r| ≤ C) :
    HasDerivAt (graphWallTrace R h uRad uAx)
      (duRad - (deriv (deriv h) z * (uAx z R - radialMean R (uAx z)) +
        deriv h z * (duAx z R - radialMean R (duAx z)))) z := by
  have hDiff := (hDeriv R ⟨hR, le_rfl⟩ z).sub (hasDerivAt_radialMean hR huAx hduAx hDeriv hBound z)
  refine (huRad.sub (hh.fun_mul hDiff)).congr_deriv ?_
  simp only [Pi.sub_apply]

end

end DropFormation.Manuscript.AppC.Prop01RadialTrace
