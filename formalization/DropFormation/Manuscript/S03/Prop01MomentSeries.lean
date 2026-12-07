import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Probability.Distributions.Beta
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.FieldSimp
import Mathlib.MeasureTheory.Function.JacobianOneDim
import DropFormation.Manuscript.S03.Prop01MomentFormula
import DropFormation.Manuscript.S03.Prop01Tail

/-!
# Proposition 3.1, beta integrals for the coefficient calculation

The change of variables in Proposition 3.1 produces beta weights multiplied
by a binomial factor. We use the real beta function from Mathlib and verify
the coefficient recurrence against the 60-term calculation.
-/

open MeasureTheory Set

noncomputable section

namespace DropFormation.Manuscript.S03.Prop01MomentSeries

open Prop01Tail (delta weight term)
open ProbabilityTheory (beta beta_pos)

def betaKernel (u v r : ℝ) : ℝ := r ^ (u - 1) * (1 - r) ^ (v - 1)

private theorem betaKernel_ofReal {u v r : ℝ} (hr : r ∈ Ioc (0 : ℝ) 1) :
    ((betaKernel u v r : ℝ) : ℂ) =
      (r : ℂ) ^ ((u : ℂ) - 1) * (1 - (r : ℂ)) ^ ((v : ℂ) - 1) := by
  simp only [betaKernel, Complex.ofReal_mul, Complex.ofReal_cpow hr.1.le,
    Complex.ofReal_cpow (sub_nonneg.mpr hr.2), Complex.ofReal_sub, Complex.ofReal_one]

theorem integrableOn_betaKernel {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    IntegrableOn (betaKernel u v) (Ioc (0 : ℝ) 1) := by
  have hComplex := (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (0 : ℝ) ≤ 1)).mp
    (Complex.betaIntegral_convergent (u := u) (v := v) (by simpa) (by simpa))
  have hReal := Complex.reCLM.integrable_comp hComplex
  refine hReal.congr (ae_restrict_of_forall_mem measurableSet_Ioc (fun r hr => ?_))
  change ((r : ℂ) ^ ((u : ℂ) - 1) * (1 - (r : ℂ)) ^ ((v : ℂ) - 1)).re = _
  simp only [← betaKernel_ofReal (u := u) (v := v) hr, Complex.ofReal_re]

theorem integral_betaKernel {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    (∫ r in Ioc (0 : ℝ) 1, betaKernel u v r) = beta u v := by
  rw [ProbabilityTheory.beta_eq_betaIntegralReal u v hu hv, Complex.betaIntegral,
    intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  have h :
      (∫ r in Ioc (0 : ℝ) 1, (betaKernel u v r : ℂ)) =
      ∫ r in Ioc (0 : ℝ) 1, (r : ℂ) ^ ((u : ℂ) - 1) * (1 - (r : ℂ)) ^ ((v : ℂ) - 1) :=
    setIntegral_congr_fun measurableSet_Ioc fun _ hr => betaKernel_ofReal hr
  rw [← h, integral_complex_ofReal, Complex.ofReal_re]

theorem beta_add_one_left {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    beta (u + 1) v = u / (u + v) * beta u v := by
  unfold beta
  rw [Real.Gamma_add_one hu.ne', show u + 1 + v = u + v + 1 by ring,
    Real.Gamma_add_one (add_pos hu hv).ne']
  field_simp [(add_pos hu hv).ne', (Real.Gamma_pos_of_pos (add_pos hu hv)).ne']

theorem beta_add_one_right {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    beta u (v + 1) = v / (u + v) * beta u v := by
  unfold beta
  rw [Real.Gamma_add_one hv.ne', ← add_assoc, Real.Gamma_add_one (add_pos hu hv).ne']
  field_simp [(add_pos hu hv).ne', (Real.Gamma_pos_of_pos (add_pos hu hv)).ne']

theorem choose_succ_eq (a : ℝ) (n : ℕ) :
    Ring.choose a (n + 1) = Ring.choose a n * (a - n) / ((n : ℝ) + 1) := by
  have h := Ring.choose_smul_choose a (Nat.le_succ n)
  rw [Nat.choose_succ_self_right, nsmul_eq_mul, show n.succ - n = 1 by omega, Ring.choose_one_right,
    Nat.cast_succ] at h
  exact (eq_div_iff (by positivity : (n : ℝ) + 1 ≠ 0)).mpr (by rw [mul_comm]; exact h)

theorem term_eq_beta_coefficient {q : ℝ} (h : delta q < 4) (n : ℕ) :
    term q n =
      Ring.choose (delta q - 1 / 2) n * (-weight q) ^ n *
        beta ((n : ℝ) + 3 / 2) (4 - delta q) / beta (3 / 2) (4 - delta q) := by
  have hBeta : 0 < beta (3 / 2) (4 - delta q) :=
    beta_pos (by norm_num) (sub_pos.mpr h)
  induction n with
  | zero => simp [term, hBeta.ne']
  | succ n ih =>
      rw [term, ih, choose_succ_eq, pow_succ, Nat.cast_succ,
        show (n : ℝ) + 1 + 3 / 2 = ((n : ℝ) + 3 / 2) + 1 by ring,
        beta_add_one_left (by positivity : 0 < (n : ℝ) + 3 / 2) (sub_pos.mpr h),
        Prop01Tail.ratio]
      have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
      have hD : 0 < (n : ℝ) + 11 / 2 - delta q := by linarith
      have hD' : 0 < (n : ℝ) + 3 / 2 + (4 - delta q) := by linarith
      have hN : 0 < (n : ℝ) + 1 := by positivity
      field_simp [hBeta.ne', hD.ne', hD'.ne', hN.ne']
      ring


def coefficient (a w : ℝ) (n : ℕ) : ℝ := Ring.choose a n * (-w) ^ n

private theorem mem_eball_one {r : ℝ} (hr : |r| < 1) : r ∈ Metric.eball (0 : ℝ) 1 := by
  rw [Metric.mem_eball, edist_dist, Real.dist_eq, sub_zero, ← ENNReal.ofReal_one]
  exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).2 hr

theorem hasSum_binomial (a : ℝ) {r : ℝ} (hr : |r| < 1) :
    HasSum (fun n : ℕ => Ring.choose a n * r ^ n) ((1 + r) ^ a) := by
  simpa only [sub_zero, binomialSeries_apply, List.ofFn_const, List.prod_replicate, smul_eq_mul]
    using (Real.one_add_rpow_hasFPowerSeriesOnBall_zero (a := a)).hasSum_sub (mem_eball_one hr)

theorem summable_abs_coefficient (a : ℝ) {w : ℝ} (hw : 0 ≤ w) (hw' : w < 1) :
    Summable (fun n : ℕ => |coefficient a w n|) := by
  have h := (Real.one_add_rpow_hasFPowerSeriesOnBall_zero (a := a)).r_le
  have hm : (-w : ℝ) ∈ Metric.eball 0 1 := mem_eball_one (by rwa [abs_neg, abs_of_nonneg hw])
  refine (show Summable (fun n : ℕ => ‖binomialSeries ℝ a n (fun _ => -w)‖) from
    (binomialSeries ℝ a).summable_norm_apply (Metric.eball_subset_eball h hm)).congr ?_
  intro n
  simp only [coefficient, binomialSeries_apply, List.ofFn_const, List.prod_replicate, smul_eq_mul,
    Real.norm_eq_abs]

/-- Termwise integration of the binomial expansion against a beta weight. -/
theorem hasSum_weightedBeta {u v w : ℝ} (a : ℝ) (hu : 0 < u) (hv : 0 < v)
    (hw : 0 ≤ w) (hw' : w < 1) :
    HasSum (fun n : ℕ => coefficient a w n * beta (u + n) v)
      (∫ r in Ioc (0 : ℝ) 1, betaKernel u v r * (1 - w * r) ^ a) := by
  let μ := volume.restrict (Ioc (0 : ℝ) 1)
  let F (n : ℕ) (r : ℝ) := betaKernel u v r * coefficient a w n * r ^ n
  let B (n : ℕ) (r : ℝ) := betaKernel u v r * |coefficient a w n|
  have hS := summable_abs_coefficient a hw hw'
  have hBg : Integrable (fun r => ∑' n, B n r) μ := by
    have hEq : (fun r => (∑' n, B n r)) =
        (fun r => betaKernel u v r * ∑' n, |coefficient a w n|) := by
      funext r
      exact tsum_mul_left
    rw [hEq]
    exact (integrableOn_betaKernel hu hv).mul_const _
  have hMeas (n : ℕ) : AEStronglyMeasurable (F n) μ := by
    apply Measurable.aestronglyMeasurable
    unfold F betaKernel
    fun_prop
  have hBound (n : ℕ) : ∀ᵐ r ∂μ, ‖F n r‖ ≤ B n r := by
    refine ae_restrict_of_forall_mem measurableSet_Ioc (fun r hr => ?_)
    have hNonneg : 0 ≤ betaKernel u v r := by
      unfold betaKernel
      exact mul_nonneg (Real.rpow_nonneg hr.1.le _) (Real.rpow_nonneg (sub_nonneg.mpr hr.2) _)
    simp only [F, B, norm_mul, Real.norm_eq_abs, abs_of_nonneg hNonneg,
      abs_of_nonneg (pow_nonneg hr.1.le n)]
    exact mul_le_of_le_one_right (mul_nonneg hNonneg (abs_nonneg _)) (pow_le_one₀ hr.1.le hr.2)
  have hLimits : ∀ᵐ r ∂μ, HasSum (F · r) (betaKernel u v r * (1 - w * r) ^ a) := by
    refine ae_restrict_of_forall_mem measurableSet_Ioc (fun r hr => ?_)
    have hMul : |-(w * r)| < 1 := by
      rw [abs_neg, abs_of_nonneg (mul_nonneg hw hr.1.le)]
      exact (mul_le_of_le_one_right hw hr.2).trans_lt hw'
    have hF := (hasSum_binomial a hMul).mul_left (betaKernel u v r)
    have hEq : (F · r) = (fun n : ℕ =>
        betaKernel u v r * (Ring.choose a n * (-(w * r)) ^ n)) := by
      funext n
      dsimp [F, coefficient]
      rw [← neg_mul, mul_pow]
      ring
    rw [hEq, sub_eq_add_neg]
    exact hF
  have hSeries := hasSum_integral_of_dominated_convergence B hMeas hBound
    (ae_of_all _ fun r => hS.mul_left (betaKernel u v r)) hBg hLimits
  have hEq : (fun n : ℕ => coefficient a w n * beta (u + n) v) =
      (fun n => ∫ r, F n r ∂μ) := by
    funext n
    have hAlpha : 0 < u + (n : ℝ) := by positivity
    rw [← integral_betaKernel hAlpha hv, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioc (fun r hr => ?_)
    unfold F betaKernel
    rw [show u + (n : ℝ) - 1 = (u - 1) + n by ring, Real.rpow_add hr.1, Real.rpow_natCast]
    ring
  rw [hEq]
  exact hSeries


def weightedBeta (q : ℝ) (k : ℕ) : ℝ :=
  ∫ r in Ioc (0 : ℝ) 1, betaKernel (3 / 2) ((k : ℝ) - delta q) r *
    (1 - weight q * r) ^ (delta q - 1 / 2)

theorem weightedBeta_difference {q : ℝ} (hDelta : delta q < 3)
    (hw : 0 ≤ weight q) (hwUpper : weight q < 1) :
    3 * weightedBeta q 3 - 4 * q * weightedBeta q 4 =
      (3 * beta (3 / 2) (4 - delta q) / (3 - delta q)) *
      (∑' n, Prop01Tail.summand q n) := by
  let a := delta q - 1 / 2
  let b := 3 - delta q
  let B₀ := beta (3 / 2) (4 - delta q)
  let coef := coefficient a (weight q)
  have hb : 0 < b := sub_pos.mpr hDelta
  have hB₀ : 0 < B₀ := beta_pos (by norm_num) (by linarith)
  have h3 : HasSum (fun n : ℕ => coef n * beta (3 / 2 + (n : ℝ)) b) (weightedBeta q 3) := by
    simpa only [weightedBeta, Nat.cast_ofNat] using
      (hasSum_weightedBeta a (u := 3 / 2) (v := b) (by norm_num) hb hw hwUpper)
  have h4 : HasSum (fun n : ℕ => coef n * beta (3 / 2 + (n : ℝ)) (4 - delta q))
      (weightedBeta q 4) := by
    simpa only [weightedBeta, Nat.cast_ofNat] using
      (hasSum_weightedBeta a (u := 3 / 2) (v := 4 - delta q) (by norm_num) (by linarith) hw hwUpper)
  have hDiff := (h3.mul_left 3).sub (h4.mul_left (4 * q))
  have hFactor : (fun n : ℕ => 3 * (coef n * beta (3 / 2 + (n : ℝ)) b) -
        (4 * q) * (coef n * beta (3 / 2 + (n : ℝ)) (4 - delta q))) =
      (fun n => (3 * B₀ / b) * Prop01Tail.summand q n) := by
    funext n
    have hBetaStep : beta (3 / 2 + (n : ℝ)) b =
        ((3 / 2 + (n : ℝ) + b) / b) * beta (3 / 2 + (n : ℝ)) (4 - delta q) := by
      rw [show 4 - delta q = b + 1 by dsimp [b]; ring,
        beta_add_one_right (by positivity : 0 < 3 / 2 + (n : ℝ)) hb]
      have hSum : 0 < 3 / 2 + (n : ℝ) + b := by positivity
      field_simp [hb.ne', hSum.ne']
    have hTerm : term q n = coef n * beta (3 / 2 + (n : ℝ)) (4 - delta q) / B₀ := by
      rw [add_comm (3 / 2 : ℝ) ↑n]
      exact term_eq_beta_coefficient (by linarith) n
    rw [hBetaStep, Prop01Tail.summand, hTerm]
    field_simp [hb.ne', hB₀.ne']
    unfold b Prop01Tail.ell
    ring
  rw [hFactor] at hDiff
  rw [← hDiff.tsum_eq, tsum_mul_left]


open DropFormation.Similarity (heightCoordinate)

theorem weight_eq_delta {q : ℝ} (hq : 1 < q) :
    weight q = (2 * delta q - 1) / (2 * delta q) := by
  have hs := sub_pos.mpr hq
  have hc : q / (q - 1) = 2 * delta q - 1 := by
    unfold delta
    field_simp [hs.ne']
    ring
  simp only [weight, hc]
  congr 1
  ring

/-- The manuscript's substitution $r=1-1/x$ for the integration-by-parts moment. -/
theorem transformed_height_integral {q : ℝ} (hq : 1 < q) (hDelta : 2 < delta q)
    (k : ℕ) :
    (∫ x in Ioi (1 : ℝ), heightCoordinate (delta q) x * x ^ (-(k : ℝ) - 1)) =
      (2 * delta q) ^ (delta q - 1 / 2) * weightedBeta q k := by
  let f (r : ℝ) := (1 - r)⁻¹
  have hImg : f '' Ioo (0 : ℝ) 1 = Ioi 1 := by
    ext x
    constructor
    · rintro ⟨r, hr, rfl⟩
      have h : 0 < (1 : ℝ) - r := sub_pos.mpr hr.2
      exact (one_lt_inv₀ h).mpr (by linarith [hr.1])
    · intro hx
      have hx' : 1 < x := hx
      have hx0 : 0 < x := by linarith
      have hinv : 0 < x⁻¹ := inv_pos.mpr hx0
      refine ⟨1 - x⁻¹, ⟨sub_pos.mpr ((inv_lt_one₀ hx0).mpr hx'), by linarith⟩, ?_⟩
      simp [f]
  have hInj : InjOn f (Ioo (0 : ℝ) 1) := by
    intro x _ y _ he
    have hv : 1 - x = 1 - y := inv_injective he
    linarith
  have hDeriv (r : ℝ) (hr : r ∈ Ioo (0 : ℝ) 1) :
      HasDerivWithinAt f (((1 - r)⁻¹) ^ 2) (Ioo 0 1) r := by
    have hr1 : (1 : ℝ) - r ≠ 0 := (sub_pos.mpr hr.2).ne'
    have hv := (hasDerivAt_inv hr1).comp r
      ((hasDerivAt_const r (1 : ℝ)).sub (hasDerivAt_id r))
    apply HasDerivAt.hasDerivWithinAt
    simpa [f, Function.comp_def, id, inv_pow] using hv
  rw [← hImg, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hDeriv hInj]
  unfold weightedBeta
  rw [integral_Ioc_eq_integral_Ioo, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioo fun r hr => ?_
  let t := 1 - r
  let a := delta q - 1 / 2
  let z := 1 - weight q * r
  have ht : 0 < t := sub_pos.mpr hr.2
  have hinv : 0 < t⁻¹ := inv_pos.mpr ht
  have hδ2 : 0 < 2 * delta q := by linarith
  have hw : 0 < weight q := by
    rw [weight_eq_delta hq]
    exact div_pos (by linarith) hδ2
  have hw' : weight q < 1 := by
    rw [weight_eq_delta hq, div_lt_one hδ2]
    linarith
  have hz : 0 < z := by
    exact sub_pos.mpr ((mul_le_of_le_one_right hw.le hr.2.le).trans_lt hw')
  have hr₀ : (1 : ℝ) - r ≠ 0 := (sub_pos.mpr hr.2).ne'
  have hMinus : t⁻¹ - 1 = r * t⁻¹ := by
    unfold t
    field_simp [hr₀]
    ring
  have hPlus : t⁻¹ + (2 * delta q - 1) = (2 * delta q * t⁻¹) * z := by
    unfold z
    rw [weight_eq_delta hq]
    unfold t
    field_simp [hr₀, hδ2.ne']
    ring
  have hPow :
      t⁻¹ ^ 2 * t⁻¹ ^ (-(k : ℝ) - 1) * t⁻¹ ^ (1 / 2 : ℝ) * t⁻¹ ^ a =
        t ^ ((k : ℝ) - delta q - 1) := by
    rw [← Real.rpow_natCast t⁻¹ 2, ← Real.rpow_add hinv, ← Real.rpow_add hinv, ← Real.rpow_add hinv,
      ← Real.rpow_neg_eq_inv_rpow]
    congr 1
    unfold a
    push_cast
    ring
  change |t⁻¹ ^ 2| • (heightCoordinate (delta q) t⁻¹ * t⁻¹ ^ (-(k : ℝ) - 1)) =
    (2 * delta q) ^ a * (betaKernel (3 / 2) ((k : ℝ) - delta q) r * z ^ a)
  rw [abs_of_nonneg (sq_nonneg _), smul_eq_mul, heightCoordinate, Real.sqrt_eq_rpow, hMinus, hPlus,
    Real.mul_rpow hr.1.le hinv.le, Real.mul_rpow (mul_nonneg hδ2.le hinv.le) hz.le,
    Real.mul_rpow hδ2.le hinv.le,
    show (2 * delta q - 1) / 2 = a by unfold a; ring, betaKernel,
    show (3 : ℝ) / 2 - 1 = 1 / 2 by norm_num, ← hPow]
  ring


/-- After the change of variables, the sign of $J_3-qJ_4$ is the sign of the
series in Proposition 3.1. -/
theorem halfMomentDifference_eq_series {q : ℝ} (hq : 1 < q)
    (hδL : 2 < delta q) (hδU : delta q < 3) :
    (∫ y in Ioi (0 : ℝ), ((Similarity.profile (delta q) hδL y) ^ (3 : ℕ))⁻¹) -
      q * (∫ y in Ioi (0 : ℝ), ((Similarity.profile (delta q) hδL y) ^ (4 : ℕ))⁻¹) =
    ((2 * delta q) ^ (delta q - 1 / 2) *
       (3 * beta (3 / 2) (4 - delta q) / (3 - delta q))) *
      (∑' n, Prop01Tail.summand q n) := by
  have hw : 0 ≤ weight q := by
    rw [weight_eq_delta hq]
    exact div_nonneg (by linarith) (by linarith)
  have hw' : weight q < 1 := by
    rw [weight_eq_delta hq, div_lt_one (by linarith : 0 < 2 * delta q)]
    linarith
  rw [Similarity.half_moment_eq_integral_heightCoordinate (delta q) hδL 3 (by simpa),
    Similarity.half_moment_eq_integral_heightCoordinate (delta q) hδL 4 (by norm_num; linarith),
    transformed_height_integral hq hδL 3, transformed_height_integral hq hδL 4]
  simp only [Nat.cast_ofNat]
  calc
    _ = (2 * delta q) ^ (delta q - 1 / 2) * (3 * weightedBeta q 3 - 4 * q * weightedBeta q 4) := by ring
    _ = _ := by rw [weightedBeta_difference hδU hw hw']; ring

theorem halfMomentDifference_sign_iff {q : ℝ} (hq : 1 < q)
    (hδL : 2 < delta q) (hδU : delta q < 3) :
    (0 < (∫ y in Ioi (0 : ℝ), ((Similarity.profile (delta q) hδL y) ^ (3 : ℕ))⁻¹) -
        q * (∫ y in Ioi (0 : ℝ), ((Similarity.profile (delta q) hδL y) ^ (4 : ℕ))⁻¹) ↔
      0 < (∑' n, Prop01Tail.summand q n)) ∧
    ((∫ y in Ioi (0 : ℝ), ((Similarity.profile (delta q) hδL y) ^ (3 : ℕ))⁻¹) -
        q * (∫ y in Ioi (0 : ℝ), ((Similarity.profile (delta q) hδL y) ^ (4 : ℕ))⁻¹) < 0 ↔
      (∑' n, Prop01Tail.summand q n) < 0) := by
  rw [halfMomentDifference_eq_series hq hδL hδU]
  have hBeta : 0 < beta (3 / 2) (4 - delta q) := beta_pos (by norm_num) (by linarith)
  have hPower : 0 < (2 * delta q) ^ (delta q - 1 / 2) :=
    Real.rpow_pos_of_pos (by linarith) _
  have hPrefactor : 0 < (2 * delta q) ^ (delta q - 1 / 2) *
      (3 * beta (3 / 2) (4 - delta q) / (3 - delta q)) :=
    mul_pos hPower (div_pos (by positivity) (sub_pos.mpr hδU))
  constructor
  · exact mul_pos_iff_of_pos_left hPrefactor
  · exact ⟨fun h => lt_of_not_ge
        (fun hGe => (not_lt_of_ge (mul_nonneg hPrefactor.le hGe)) h),
      fun h => mul_neg_of_pos_of_neg hPrefactor h⟩


theorem tension_eq_delta {q : ℝ} (hq : 1 < q) :
    q = (2 * delta q - 1) / (2 * (delta q - 1)) := by
  have hs : 0 < q - 1 := sub_pos.mpr hq
  have hRecip : 0 < 1 / (2 * (q - 1)) := div_pos one_pos (mul_pos two_pos hs)
  have hd : 0 < delta q - 1 := by
    unfold delta
    linarith
  apply (eq_div_iff (mul_pos two_pos hd).ne').mpr
  unfold delta
  field_simp [hs.ne']
  ring

open Prop01Arithmetic (qLower qUpper)

theorem lower_halfMomentDifference_pos (hδL : 2 < delta (qLower : ℝ)) :
    0 < (∫ y in Ioi (0 : ℝ), ((Similarity.profile (delta (qLower : ℝ)) hδL y) ^ (3 : ℕ))⁻¹) -
      (qLower : ℝ) *
        (∫ y in Ioi (0 : ℝ), ((Similarity.profile (delta (qLower : ℝ)) hδL y) ^ (4 : ℕ))⁻¹) := by
  have hq : 1 < (qLower : ℝ) := by norm_num [qLower]
  have hUpper : delta (qLower : ℝ) < (5 : ℝ) / 2 := by
    simpa using (Rat.cast_lt (K := ℝ)).2 Prop01Arithmetic.lowerEndpointParameters.2.1
  exact (halfMomentDifference_sign_iff hq hδL (by linarith)).1.mpr
    Prop01Tail.endpointSeriesSigns.1

theorem upper_halfMomentDifference_neg (hδL : 2 < delta (qUpper : ℝ)) :
    (∫ y in Ioi (0 : ℝ), ((Similarity.profile (delta (qUpper : ℝ)) hδL y) ^ (3 : ℕ))⁻¹) -
      (qUpper : ℝ) *
        (∫ y in Ioi (0 : ℝ), ((Similarity.profile (delta (qUpper : ℝ)) hδL y) ^ (4 : ℕ))⁻¹) < 0 := by
  have hq : 1 < (qUpper : ℝ) := by norm_num [qUpper]
  have hUpper : delta (qUpper : ℝ) < (5 : ℝ) / 2 := by
    simpa using (Rat.cast_lt (K := ℝ)).2 Prop01Arithmetic.upperEndpointParameters.2.1
  exact (halfMomentDifference_sign_iff hq hδL (by linarith)).2.mpr
    Prop01Tail.endpointSeriesSigns.2

end DropFormation.Manuscript.S03.Prop01MomentSeries
