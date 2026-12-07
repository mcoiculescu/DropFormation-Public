import DropFormation.Manuscript.AppA.Lemma04Integral
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Bessel moments in the cylindrical multiplier calculation

Section C.3 uses the cosine mean and its variance under the density proportional to
the exponential cosine weight. We use the unnormalized moments on [0, π]; the
common normalization cancels in the mean.
-/

set_option autoImplicit false

open MeasureTheory Set Filter
open scoped Interval Topology

namespace DropFormation.Manuscript.AppC.Lemma04Bessel

open DropFormation.Manuscript.AppA.Lemma04Integral

noncomputable def cylinderDenominator (x i0 i1 : ℝ) : ℝ :=
  x ^ 2 * (i0 ^ 2 - i1 ^ 2) - i1 ^ 2

noncomputable def cylinderOmega (x i0 i1 : ℝ) : ℝ :=
  (1 - x ^ 2) * i1 ^ 2 / (2 * cylinderDenominator x i0 i1)

noncomputable def cylinderBe (x i0 i1 : ℝ) : ℝ :=
  3 * x * (x * (i0 ^ 2 - i1 ^ 2) - i0 * i1) / (2 * cylinderDenominator x i0 i1)

noncomputable def cosineMean (x : ℝ) : ℝ :=
  cosineMoment 1 x / cosineMoment 0 x

theorem hasDerivAt_cosineMoment (k : ℕ) (x : ℝ) :
    HasDerivAt (cosineMoment k) (cosineMoment (k + 1) x) x := by
  unfold cosineMoment
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun y t : ℝ => Real.cos t ^ k * Real.exp (y * Real.cos t))
    (F' := fun y t : ℝ => Real.cos t ^ (k + 1) * Real.exp (y * Real.cos t))
    (bound := fun _ => Real.exp (|x| + 1))
    (Metric.ball_mem_nhds x one_pos) ?_ ?_ ?_ ?_ ?_ ?_).2
  · exact Eventually.of_forall fun y => (by fun_prop : Continuous fun t =>
      Real.cos t ^ k * Real.exp (y * Real.cos t)).aestronglyMeasurable
  · apply Continuous.intervalIntegrable
    fun_prop
  · exact (by fun_prop : Continuous fun t =>
      Real.cos t ^ (k + 1) * Real.exp (x * Real.cos t)).aestronglyMeasurable
  · exact Eventually.of_forall fun t _ y hy => by
      have hcos : |Real.cos t| ≤ 1 := Real.abs_cos_le_one _
      have hy' : |y| ≤ |x| + 1 := by
        have hyx : |y - x| < 1 := by simpa [Real.dist_eq] using hy
        calc
          |y| = |(y - x) + x| := by ring_nf
          _ ≤ |y - x| + |x| := abs_add_le _ _
          _ ≤ |x| + 1 := by linarith
      have hmul : y * Real.cos t ≤ |x| + 1 := calc
        y * Real.cos t ≤ |y * Real.cos t| := le_abs_self _
        _ = |y| * |Real.cos t| := abs_mul _ _
        _ ≤ |y| * 1 := mul_le_mul_of_nonneg_left hcos (abs_nonneg _)
        _ ≤ |x| + 1 := by simpa using hy'
      rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos (Real.exp_pos _)]
      have hpow : |Real.cos t| ^ (k + 1) ≤ 1 := pow_le_one₀ (abs_nonneg _) hcos
      calc
        |Real.cos t| ^ (k + 1) * Real.exp (y * Real.cos t)
            ≤ 1 * Real.exp (y * Real.cos t) :=
          mul_le_mul_of_nonneg_right hpow (Real.exp_pos _).le
        _ ≤ Real.exp (|x| + 1) := by simpa using Real.exp_le_exp.mpr hmul
  · exact intervalIntegrable_const
  · exact Eventually.of_forall fun t _ y _ => by
      have h := (((hasDerivAt_id y).mul_const (Real.cos t)).exp).const_mul (Real.cos t ^ k)
      have hd : Real.cos t ^ (k + 1) * Real.exp (y * Real.cos t) =
          Real.cos t ^ k * (Real.exp (y * Real.cos t) * (1 * Real.cos t)) := by
        rw [pow_succ]
        ring
      rw [hd]
      exact h

theorem cosineMoment_zero_pos (x : ℝ) : 0 < cosineMoment 0 x := by
  unfold cosineMoment
  apply intervalIntegral.integral_pos Real.pi_pos (by fun_prop)
  · intro t _
    positivity
  · exact ⟨0, by simp [Real.pi_nonneg], by simpa using Real.exp_pos x⟩

theorem hasDerivAt_cosineMean (x : ℝ) :
    HasDerivAt cosineMean (cosineMoment 2 x / cosineMoment 0 x - cosineMean x ^ 2) x := by
  have hz := (cosineMoment_zero_pos x).ne'
  have heq : cosineMoment 2 x / cosineMoment 0 x - cosineMean x ^ 2 =
      (cosineMoment 2 x * cosineMoment 0 x - cosineMoment 1 x * cosineMoment 1 x) /
        cosineMoment 0 x ^ 2 := by
    unfold cosineMean
    field_simp [hz]
  rw [heq]
  exact (hasDerivAt_cosineMoment 1 x).div (hasDerivAt_cosineMoment 0 x) hz

theorem cosineMean_variance (x : ℝ) :
    cosineMoment 2 x / cosineMoment 0 x - cosineMean x ^ 2 =
      (∫ t in 0..Real.pi,
        (Real.cos t - cosineMean x) ^ 2 * Real.exp (x * Real.cos t)) / cosineMoment 0 x := by
  have h1 : IntervalIntegrable (fun t : ℝ => Real.cos t ^ 2 * Real.exp (x * Real.cos t))
      volume 0 Real.pi := by apply Continuous.intervalIntegrable; fun_prop
  have h2 : IntervalIntegrable
      (fun t : ℝ => (2 * cosineMean x) * (Real.cos t ^ 1 * Real.exp (x * Real.cos t)))
      volume 0 Real.pi := by apply Continuous.intervalIntegrable; fun_prop
  have h3 : IntervalIntegrable
      (fun t : ℝ => cosineMean x ^ 2 * (Real.cos t ^ 0 * Real.exp (x * Real.cos t)))
      volume 0 Real.pi := by apply Continuous.intervalIntegrable; fun_prop
  have hexpansion : ∀ t : ℝ,
      (Real.cos t - cosineMean x) ^ 2 * Real.exp (x * Real.cos t) =
        (Real.cos t ^ 2 * Real.exp (x * Real.cos t) -
          (2 * cosineMean x) * (Real.cos t ^ 1 * Real.exp (x * Real.cos t))) +
        cosineMean x ^ 2 * (Real.cos t ^ 0 * Real.exp (x * Real.cos t)) := by
    intro t
    ring
  simp_rw [hexpansion]
  rw [intervalIntegral.integral_add (h1.sub h2) h3, intervalIntegral.integral_sub h1 h2,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  change cosineMoment 2 x / cosineMoment 0 x - cosineMean x ^ 2 =
    (cosineMoment 2 x - 2 * cosineMean x * cosineMoment 1 x +
      cosineMean x ^ 2 * cosineMoment 0 x) / cosineMoment 0 x
  unfold cosineMean
  field_simp [(cosineMoment_zero_pos x).ne']
  ring

theorem cosineVariance_pos (x : ℝ) :
    0 < cosineMoment 2 x / cosineMoment 0 x - cosineMean x ^ 2 := by
  rw [cosineMean_variance]
  refine div_pos (intervalIntegral.integral_pos Real.pi_pos (by fun_prop) ?_ ?_)
    (cosineMoment_zero_pos x)
  · intro t _
    positivity
  · by_cases hu : cosineMean x = 1
    · refine ⟨Real.pi, by simp [Real.pi_nonneg], ?_⟩
      simpa [hu] using mul_pos (by norm_num : (0 : ℝ) < (-1 - 1) ^ 2)
        (Real.exp_pos (x * -1))
    · refine ⟨0, by simp [Real.pi_nonneg], ?_⟩
      simpa using mul_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr (Ne.symm hu)))
        (Real.exp_pos (x * 1))

theorem cosineVariance_lt_one (x : ℝ) :
    cosineMoment 2 x / cosineMoment 0 x - cosineMean x ^ 2 < 1 := by
  suffices hm : cosineMoment 2 x < cosineMoment 0 x by
    have hratio : cosineMoment 2 x / cosineMoment 0 x < 1 :=
      (div_lt_one (cosineMoment_zero_pos x)).2 hm
    linarith [sq_nonneg (cosineMean x)]
  unfold cosineMoment
  apply intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
    Real.pi_pos (by fun_prop) (by fun_prop)
  · intro t _
    apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
    rw [pow_zero]
    nlinarith [Real.sin_sq_add_cos_sq t, sq_nonneg (Real.sin t)]
  · refine ⟨Real.pi / 2, ⟨by positivity, by linarith [Real.pi_pos]⟩, ?_⟩
    simp

theorem cosineMean_zero : cosineMean 0 = 0 := by
  unfold cosineMean cosineMoment
  simp

theorem cosineMean_pos_and_lt {x : ℝ} (hx : 0 < x) :
    0 < cosineMean x ∧ cosineMean x < x := by
  have hdiff : Differentiable ℝ cosineMean := fun y => (hasDerivAt_cosineMean y).differentiableAt
  obtain ⟨y, -, hy⟩ := exists_hasDerivAt_eq_slope cosineMean
    (fun t => cosineMoment 2 t / cosineMoment 0 t - cosineMean t ^ 2) hx
    hdiff.continuous.continuousOn (fun t _ => hasDerivAt_cosineMean t)
  rw [cosineMean_zero, sub_zero, sub_zero] at hy
  exact ⟨(div_pos_iff_of_pos_right hx).1 (hy ▸ cosineVariance_pos y),
    (div_lt_one hx).1 (hy ▸ cosineVariance_lt_one y)⟩

theorem cosineMoment_one_eq_sub (x : ℝ) :
    cosineMoment 1 x = x * (cosineMoment 0 x - cosineMoment 2 x) := by
  let f := fun t : ℝ => Real.sin t * Real.exp (x * Real.cos t)
  let f' := fun t : ℝ => Real.cos t ^ 1 * Real.exp (x * Real.cos t) -
    x * (Real.cos t ^ 0 * Real.exp (x * Real.cos t) -
      Real.cos t ^ 2 * Real.exp (x * Real.cos t))
  have hd (t : ℝ) : HasDerivAt f (f' t) t := by
    have heq : f' t = Real.cos t * Real.exp (x * Real.cos t) +
        Real.sin t * (Real.exp (x * Real.cos t) * (x * -Real.sin t)) := by
      unfold f'
      simp only [pow_one, pow_zero, one_mul]
      have hsin := congrArg (fun a : ℝ => x * Real.exp (x * Real.cos t) * a)
        (Real.sin_sq_add_cos_sq t)
      nlinarith only [hsin]
    rw [heq]
    exact (Real.hasDerivAt_sin t).mul (((Real.hasDerivAt_cos t).const_mul x).exp)
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := Real.pi)
    (fun t _ => hd t) (by apply Continuous.intervalIntegrable; unfold f'; fun_prop)
  have hint₀ : (∫ t in 0..Real.pi, f' t) = 0 := by
    simpa [f] using hint
  unfold f' at hint₀
  rw [intervalIntegral.integral_sub, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub] at hint₀
  · exact sub_eq_zero.mp hint₀
  all_goals apply Continuous.intervalIntegrable; fun_prop

theorem cosineVariance_riccati {x : ℝ} (hx : x ≠ 0) :
    cosineMoment 2 x / cosineMoment 0 x - cosineMean x ^ 2 =
      1 - cosineMean x / x - cosineMean x ^ 2 := by
  have hz := (cosineMoment_zero_pos x).ne'
  have hid : cosineMoment 2 x / cosineMoment 0 x = 1 - cosineMean x / x := by
    unfold cosineMean
    field_simp [hx, hz]
    nlinarith [cosineMoment_one_eq_sub x]
  rw [hid]

theorem hasDerivAt_besselI0 {x : ℝ} (hx : 0 ≤ x) :
    HasDerivAt besselI0 (besselI1 x) x := by
  have h := (hasDerivAt_cosineMoment 0 x).div_const Real.pi
  have heq : (fun y => cosineMoment 0 y / Real.pi) = besselI0 := by
    funext y
    rw [cosineMoment_zero_eq_besselI0]
    field_simp [Real.pi_pos.ne']
  change HasDerivAt (fun y => cosineMoment 0 y / Real.pi)
    (cosineMoment 1 x / Real.pi) x at h
  rw [cosineMoment_one_eq_besselI1 hx] at h
  simpa only [heq, mul_comm Real.pi, mul_div_cancel_right₀ _ Real.pi_pos.ne'] using h

theorem hasDerivAt_besselI1 {x : ℝ} (hx : 0 < x) :
    HasDerivAt besselI1 (besselI0 x - besselI1 x / x) x := by
  have h := (hasDerivAt_cosineMoment 1 x).div_const Real.pi
  change HasDerivAt (fun y => cosineMoment 1 y / Real.pi)
    (cosineMoment 2 x / Real.pi) x at h
  have heq : besselI1 =ᶠ[𝓝 x] fun y => cosineMoment 1 y / Real.pi := by
    filter_upwards [Ioi_mem_nhds hx] with y hy
    rw [cosineMoment_one_eq_besselI1 hy.le]
    field_simp [Real.pi_pos.ne']
  have hr : cosineMoment 2 x / Real.pi = besselI0 x - besselI1 x / x := by
    have hid := cosineMoment_one_eq_sub x
    rw [cosineMoment_one_eq_besselI1 hx.le, cosineMoment_zero_eq_besselI0] at hid
    field_simp [hx.ne', Real.pi_pos.ne']
    nlinarith only [hid]
  rw [hr] at h
  exact h.congr_of_eventuallyEq heq

theorem cylinderDenominator_pos {x : ℝ} (hx : 0 < x) :
    0 < cylinderDenominator x (besselI0 x) (besselI1 x) := by
  have hi0 : 0 < besselI0 x := by
    have hm := cosineMoment_zero_pos x
    rw [cosineMoment_zero_eq_besselI0] at hm
    exact (mul_pos_iff_of_pos_left Real.pi_pos).1 hm
  have hratio : cosineMean x = besselI1 x / besselI0 x := by
    unfold cosineMean
    rw [cosineMoment_one_eq_besselI1 hx.le, cosineMoment_zero_eq_besselI0]
    exact mul_div_mul_left _ _ Real.pi_pos.ne'
  have hid : cylinderDenominator x (besselI0 x) (besselI1 x) / besselI0 x ^ 2 =
      x ^ 2 * (cosineMoment 2 x / cosineMoment 0 x - cosineMean x ^ 2) +
        cosineMean x * (x - cosineMean x) := by
    rw [cosineVariance_riccati hx.ne', hratio]
    unfold cylinderDenominator
    field_simp [hx.ne', hi0.ne']
    ring
  have hpos := cosineMean_pos_and_lt hx
  have hr : 0 < x ^ 2 * (cosineMoment 2 x / cosineMoment 0 x - cosineMean x ^ 2) +
        cosineMean x * (x - cosineMean x) :=
    add_pos (mul_pos (sq_pos_of_pos hx) (cosineVariance_pos x))
      (mul_pos hpos.1 (sub_pos.mpr hpos.2))
  rw [← hid] at hr
  exact (div_pos_iff_of_pos_right (sq_pos_of_pos hi0)).1 hr


end DropFormation.Manuscript.AppC.Lemma04Bessel
