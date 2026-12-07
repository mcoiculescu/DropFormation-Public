import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Positivity
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Integral representations used in Lemma A.4

The Bessel series and cosine moments are shared with the cylinder calculation.
For the Laplace representation, the substitution \(t=1-\cos x\) maps the
interior of \([0,\pi]\) to the interior of \([0,2]\), where its Jacobian is
nonzero. The resulting density is integrable through both endpoints.
-/

namespace DropFormation.Manuscript.AppA.Lemma04Integral

open MeasureTheory Set Filter
open scoped Interval Topology

noncomputable section

/-- The summand for `I₀` with the even powers grouped. -/
noncomputable def besselI0Term (x : ℝ) (n : ℕ) : ℝ :=
  ((x / 2) ^ 2) ^ n / (n.factorial : ℝ) ^ 2

/-- The summand for `I₁` with the factor `x / 2` pulled out. -/
noncomputable def besselI1Term (x : ℝ) (n : ℕ) : ℝ :=
  (x / 2) * ((x / 2) ^ 2) ^ n / ((n.factorial : ℝ) * ((n + 1).factorial : ℝ))

noncomputable def besselI0 (x : ℝ) : ℝ := ∑' n : ℕ, besselI0Term x n

noncomputable def besselI1 (x : ℝ) : ℝ := ∑' n : ℕ, besselI1Term x n

theorem besselI0Term_nonneg (x : ℝ) (n : ℕ) : 0 ≤ besselI0Term x n := by
  unfold besselI0Term
  positivity

theorem besselI1Term_nonneg {x : ℝ} (hx : 0 ≤ x) (n : ℕ) : 0 ≤ besselI1Term x n := by
  unfold besselI1Term
  positivity

theorem summable_besselI0Term (x : ℝ) : Summable (besselI0Term x) := by
  apply Summable.of_nonneg_of_le (besselI0Term_nonneg x) _
    (Real.summable_pow_div_factorial ((x / 2) ^ 2))
  intro n
  have hfac : 1 ≤ (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
  unfold besselI0Term
  exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by nlinarith)

theorem summable_besselI1Term {x : ℝ} (hx : 0 ≤ x) : Summable (besselI1Term x) := by
  apply Summable.of_nonneg_of_le (besselI1Term_nonneg hx) _
    ((Real.summable_pow_div_factorial ((x / 2) ^ 2)).mul_left (x / 2))
  intro n
  have hfac : 1 ≤ ((n + 1).factorial : ℝ) := by
    exact_mod_cast Nat.factorial_pos (n + 1)
  rw [← mul_div_assoc]
  unfold besselI1Term
  exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by nlinarith)

theorem besselI1_pos {x : ℝ} (hx : 0 < x) : 0 < besselI1 x := by
  unfold besselI1
  apply (summable_besselI1Term hx.le).tsum_pos (besselI1Term_nonneg hx.le) 0
  simpa [besselI1Term, Nat.factorial] using div_pos hx (by norm_num : (0 : ℝ) < 2)

/-- Unnormalized moments of the exponential cosine weight. -/
noncomputable def cosineMoment (k : ℕ) (x : ℝ) : ℝ :=
  ∫ t in 0..Real.pi, Real.cos t ^ k * Real.exp (x * Real.cos t)

theorem integral_cos_even (n : ℕ) :
    (∫ t in 0..Real.pi, Real.cos t ^ (2 * n)) =
      Real.pi * ((2 * n).factorial : ℝ) / (4 ^ n * (n.factorial : ℝ) ^ 2) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2 * (n + 1) = 2 * n + 2 by omega, integral_cos_pow, ih]
    simp only [Real.sin_pi, Real.sin_zero, mul_zero, sub_self, zero_div, zero_add]
    rw [Nat.factorial_succ (2 * n + 1), Nat.factorial_succ (2 * n),
      Nat.factorial_succ n, pow_succ (4 : ℝ)]
    push_cast
    field_simp
    ring

theorem integral_cos_odd (n : ℕ) :
    (∫ t in 0..Real.pi, Real.cos t ^ (2 * n + 1)) = 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2 * (n + 1) + 1 = (2 * n + 1) + 2 by omega, integral_cos_pow, ih]
    simp

theorem hasSum_cosineMoment (k : ℕ) (x : ℝ) :
    HasSum
      (fun n : ℕ => x ^ n / (n.factorial : ℝ) *
        (∫ t in 0..Real.pi, Real.cos t ^ (k + n))) (cosineMoment k x) := by
  let measure := volume.restrict (Ioc 0 Real.pi)
  let F (n : ℕ) (t : ℝ) := x ^ n / (n.factorial : ℝ) * Real.cos t ^ (k + n)
  have hfun (n : ℕ) : Continuous (F n) := by unfold F; fun_prop
  have h := hasSum_integral_of_dominated_convergence (μ := measure) (F := F)
    (f := fun t : ℝ => Real.cos t ^ k * Real.exp (x * Real.cos t))
    (fun n _ => |x| ^ n / (n.factorial : ℝ))
    (fun n => (hfun n).aestronglyMeasurable) ?_ ?_ ?_ ?_
  · unfold cosineMoment
    simpa only [F, measure, intervalIntegral.integral_of_le Real.pi_nonneg, integral_const_mul] using h
  · intro n
    exact Eventually.of_forall fun t => by
      unfold F
      rw [Real.norm_eq_abs, abs_mul, abs_div, abs_pow, abs_pow,
        abs_of_nonneg (by positivity : 0 ≤ (n.factorial : ℝ))]
      simpa using mul_le_mul_of_nonneg_left
        (pow_le_one₀ (abs_nonneg (Real.cos t)) (Real.abs_cos_le_one _) (n := k + n))
        (by positivity : 0 ≤ |x| ^ n / (n.factorial : ℝ))
  · exact Eventually.of_forall fun _ => Real.summable_pow_div_factorial |x|
  · exact integrable_const _
  · exact Eventually.of_forall fun t => by
      have hexp := NormedSpace.expSeries_div_hasSum_exp (x * Real.cos t)
      rw [← Real.exp_eq_exp_ℝ] at hexp
      have heq (n : ℕ) : F n t =
          Real.cos t ^ k * ((x * Real.cos t) ^ n / (n.factorial : ℝ)) := by
        simp only [F, mul_pow, pow_add]
        ring
      simpa only [heq] using hexp.mul_left (Real.cos t ^ k)

private theorem pow_half_even (x : ℝ) (n : ℕ) :
    ((x / 2) ^ 2) ^ n = x ^ (2 * n) / 4 ^ n := by
  rw [div_pow, div_pow, ← pow_mul, show (2 : ℝ) ^ 2 = 4 by norm_num]

theorem cosineMoment_zero_eq_besselI0 (x : ℝ) :
    cosineMoment 0 x = Real.pi * besselI0 x := by
  have he : HasSum
      (fun n : ℕ => x ^ (2 * n) / ((2 * n).factorial : ℝ) *
        (∫ t in 0..Real.pi, Real.cos t ^ (0 + 2 * n))) (Real.pi * besselI0 x) := by
    have heq (n : ℕ) : x ^ (2 * n) / ((2 * n).factorial : ℝ) *
        (∫ t in 0..Real.pi, Real.cos t ^ (0 + 2 * n)) = Real.pi * besselI0Term x n := by
      simp only [zero_add, integral_cos_even, besselI0Term, pow_half_even]
      field_simp
    simp only [heq, besselI0]
    exact (summable_besselI0Term x).hasSum.mul_left Real.pi
  have ho : HasSum
      (fun n : ℕ => x ^ (2 * n + 1) / ((2 * n + 1).factorial : ℝ) *
        (∫ t in 0..Real.pi, Real.cos t ^ (0 + (2 * n + 1)))) 0 := by
    simp only [zero_add, integral_cos_odd, mul_zero, hasSum_zero]
  simpa using (hasSum_cosineMoment 0 x).unique (he.even_add_odd ho)

theorem cosineMoment_one_eq_besselI1 {x : ℝ} (hx : 0 ≤ x) :
    cosineMoment 1 x = Real.pi * besselI1 x := by
  have he : HasSum
      (fun n : ℕ => x ^ (2 * n) / ((2 * n).factorial : ℝ) *
        (∫ t in 0..Real.pi, Real.cos t ^ (1 + 2 * n))) 0 := by
    simp only [add_comm 1, integral_cos_odd, mul_zero, hasSum_zero]
  have ho : HasSum
      (fun n : ℕ => x ^ (2 * n + 1) / ((2 * n + 1).factorial : ℝ) *
        (∫ t in 0..Real.pi, Real.cos t ^ (1 + (2 * n + 1)))) (Real.pi * besselI1 x) := by
    have heq (n : ℕ) : x ^ (2 * n + 1) / ((2 * n + 1).factorial : ℝ) *
        (∫ t in 0..Real.pi, Real.cos t ^ (1 + (2 * n + 1))) =
        Real.pi * besselI1Term x n := by
      rw [show 1 + (2 * n + 1) = 2 * (n + 1) by omega, integral_cos_even]
      simp only [besselI1Term, pow_half_even, show 2 * (n + 1) = (2 * n + 1) + 1 by omega]
      rw [Nat.factorial_succ (2 * n + 1), Nat.factorial_succ n]
      push_cast
      rw [pow_succ (4 : ℝ), pow_succ x]
      field_simp
      ring
    simp only [heq, besselI1]
    exact (summable_besselI1Term hx).hasSum.mul_left Real.pi
  simpa using (hasSum_cosineMoment 1 x).unique (he.even_add_odd ho)


/-- The cosine representation of the modified Bessel function of integer order. -/
def besselCosine (ν : ℕ) (z : ℂ) : ℂ :=
  (∫ x in 0..Real.pi, Complex.exp (z * (Real.cos x : ℂ)) *
    (Real.cos ((ν : ℝ) * x) : ℂ)) / (Real.pi : ℂ)

/-- Complex \(I_0\) from its grouped power series. -/
def complexI0Term (z : ℂ) (n : ℕ) : ℂ :=
  ((z / 2) ^ 2) ^ n / (n.factorial : ℂ) ^ 2

/-- Complex \(I_1\) from its grouped power series. -/
def complexI1Term (z : ℂ) (n : ℕ) : ℂ :=
  (z / 2) * ((z / 2) ^ 2) ^ n / ((n.factorial : ℂ) * ((n + 1).factorial : ℂ))

def complexI0 (z : ℂ) : ℂ := ∑' n : ℕ, complexI0Term z n

def complexI1 (z : ℂ) : ℂ := ∑' n : ℕ, complexI1Term z n

theorem summable_complexI0Term (z : ℂ) : Summable (complexI0Term z) := by
  apply Summable.of_norm
  convert summable_besselI0Term ‖z‖ using 1
  ext n
  simp [complexI0Term, besselI0Term, norm_pow]

theorem summable_complexI1Term (z : ℂ) : Summable (complexI1Term z) := by
  apply Summable.of_norm
  convert summable_besselI1Term (norm_nonneg z) using 1
  ext n
  simp [complexI1Term, besselI1Term, norm_pow]

@[simp] theorem complexI0_ofReal (x : ℝ) : complexI0 (x : ℂ) = (besselI0 x : ℂ) := by
  unfold complexI0 besselI0
  rw [Complex.ofReal_tsum]
  congr 1
  funext n
  unfold complexI0Term besselI0Term
  push_cast
  rfl

@[simp] theorem complexI1_ofReal (x : ℝ) : complexI1 (x : ℂ) = (besselI1 x : ℂ) := by
  unfold complexI1 besselI1
  rw [Complex.ofReal_tsum]
  congr 1
  funext n
  unfold complexI1Term besselI1Term
  push_cast
  rfl

private def complexCosineMoment (k : ℕ) (z : ℂ) : ℂ :=
  ∫ x in 0..Real.pi, (Real.cos x : ℂ) ^ k * Complex.exp (z * (Real.cos x : ℂ))

private def realCosineIntegral (k : ℕ) : ℝ :=
  ∫ x in 0..Real.pi, Real.cos x ^ k

private theorem hasSum_complexCosineMoment (k : ℕ) (z : ℂ) :
    HasSum (fun n : ℕ => z ^ n / (n.factorial : ℂ) *
      (realCosineIntegral (k + n) : ℂ)) (complexCosineMoment k z) := by
  let measure := volume.restrict (Ioc 0 Real.pi)
  let F (n : ℕ) (x : ℝ) := z ^ n / (n.factorial : ℂ) * (Real.cos x : ℂ) ^ (k + n)
  have hfun (n : ℕ) : Continuous (F n) := by unfold F; fun_prop
  have h := hasSum_integral_of_dominated_convergence (μ := measure) (F := F)
    (f := fun x : ℝ => (Real.cos x : ℂ) ^ k * Complex.exp (z * (Real.cos x : ℂ)))
    (fun n _ => ‖z‖ ^ n / (n.factorial : ℝ))
    (fun n => (hfun n).aestronglyMeasurable) ?_ ?_ ?_ ?_
  · unfold complexCosineMoment
    simpa only [F, measure, realCosineIntegral, intervalIntegral.integral_of_le Real.pi_nonneg, integral_const_mul,
      ← Complex.ofReal_pow, integral_complex_ofReal] using h
  · intro n
    exact Eventually.of_forall fun x => by
      unfold F
      rw [norm_mul, norm_div, norm_pow, Complex.norm_natCast, norm_pow,
        Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_of_le_one_right (by positivity)
        (pow_le_one₀ (abs_nonneg (Real.cos x)) (Real.abs_cos_le_one _))
  · exact Eventually.of_forall fun _ => Real.summable_pow_div_factorial ‖z‖
  · exact integrable_const _
  · exact Eventually.of_forall fun x => by
      have hexp := NormedSpace.expSeries_div_hasSum_exp (z * (Real.cos x : ℂ))
      rw [← Complex.exp_eq_exp_ℂ] at hexp
      have heq (n : ℕ) : F n x = (Real.cos x : ℂ) ^ k *
          ((z * (Real.cos x : ℂ)) ^ n / (n.factorial : ℂ)) := by
        simp only [F, mul_pow, pow_add]
        ring
      simpa only [heq] using hexp.mul_left ((Real.cos x : ℂ) ^ k)

private theorem complex_pow_half_even (z : ℂ) (n : ℕ) :
    ((z / 2) ^ 2) ^ n = z ^ (2 * n) / 4 ^ n := by
  rw [div_pow, div_pow, ← pow_mul, show (2 : ℂ) ^ 2 = 4 by norm_num]

theorem besselCosine_zero_eq_series (z : ℂ) : besselCosine 0 z = complexI0 z := by
  have he : HasSum
      (fun n : ℕ => z ^ (2 * n) / ((2 * n).factorial : ℂ) *
        (realCosineIntegral (0 + 2 * n) : ℂ)) ((Real.pi : ℂ) * complexI0 z) := by
    have heq (n : ℕ) : z ^ (2 * n) / ((2 * n).factorial : ℂ) *
        (realCosineIntegral (0 + 2 * n) : ℂ) =
          (Real.pi : ℂ) * complexI0Term z n := by
      simp only [zero_add, realCosineIntegral, integral_cos_even, complexI0Term, complex_pow_half_even]
      push_cast
      have hn : ((2 * n).factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (2 * n)
      field_simp [hn]
    simp only [heq, complexI0]
    exact (summable_complexI0Term z).hasSum.mul_left _
  have ho : HasSum
      (fun n : ℕ => z ^ (2 * n + 1) / ((2 * n + 1).factorial : ℂ) *
        (realCosineIntegral (0 + (2 * n + 1)) : ℂ)) 0 := by
    simp only [zero_add, realCosineIntegral, integral_cos_odd, Complex.ofReal_zero, mul_zero, hasSum_zero]
  have hm := (hasSum_complexCosineMoment 0 z).unique (he.even_add_odd ho)
  have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  calc
    besselCosine 0 z = complexCosineMoment 0 z / (Real.pi : ℂ) := by
      simp [besselCosine, complexCosineMoment]
    _ = complexI0 z := by rw [hm, add_zero]; field_simp

theorem besselCosine_one_eq_series (z : ℂ) : besselCosine 1 z = complexI1 z := by
  have he : HasSum
      (fun n : ℕ => z ^ (2 * n) / ((2 * n).factorial : ℂ) *
        (realCosineIntegral (1 + 2 * n) : ℂ)) 0 := by
    simp only [add_comm 1, realCosineIntegral, integral_cos_odd, Complex.ofReal_zero, mul_zero, hasSum_zero]
  have ho : HasSum
      (fun n : ℕ => z ^ (2 * n + 1) / ((2 * n + 1).factorial : ℂ) *
        (realCosineIntegral (1 + (2 * n + 1)) : ℂ)) ((Real.pi : ℂ) * complexI1 z) := by
    have heq (n : ℕ) : z ^ (2 * n + 1) / ((2 * n + 1).factorial : ℂ) *
        (realCosineIntegral (1 + (2 * n + 1)) : ℂ) =
          (Real.pi : ℂ) * complexI1Term z n := by
      rw [show 1 + (2 * n + 1) = 2 * (n + 1) by omega, realCosineIntegral, integral_cos_even]
      simp only [complexI1Term, complex_pow_half_even, show 2 * (n + 1) = (2 * n + 1) + 1 by omega]
      rw [Nat.factorial_succ (2 * n + 1), Nat.factorial_succ n]
      push_cast
      rw [pow_succ (4 : ℂ), pow_succ z]
      have hn : ((2 * n + 1).factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (2 * n + 1)
      field_simp [hn]
      ring
    simp only [heq, complexI1]
    exact (summable_complexI1Term z).hasSum.mul_left _
  have hm := (hasSum_complexCosineMoment 1 z).unique (he.even_add_odd ho)
  have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  calc
    besselCosine 1 z = complexCosineMoment 1 z / (Real.pi : ℂ) := by
      simp [besselCosine, complexCosineMoment, mul_comm]
    _ = complexI1 z := by rw [hm, zero_add]; field_simp

/-- The integrand after the substitution in the proof of Lemma A.4. -/
def laplaceDensity (ν : ℕ) (z : ℂ) (t : ℝ) : ℂ :=
  Complex.exp (-z * (t : ℂ)) * (1 - (ν : ℂ) * (t : ℂ)) /
    (Real.sqrt (t * (2 - t)) : ℂ)

private def cosineCoordinate (x : ℝ) : ℝ := 1 - Real.cos x

private theorem hasDerivAt_cosineCoordinate (x : ℝ) :
    HasDerivAt cosineCoordinate (Real.sin x) x := by
  change HasDerivAt (fun y : ℝ ↦ (1 : ℝ) - Real.cos y) (Real.sin x) x
  simpa only [neg_neg] using (Real.hasDerivAt_cos x).const_sub (1 : ℝ)

private theorem sqrt_cosineCoordinate {x : ℝ} (hx : x ∈ Ioo 0 Real.pi) :
    Real.sqrt (cosineCoordinate x * (2 - cosineCoordinate x)) = Real.sin x := by
  have hs : 0 < Real.sin x := Real.sin_pos_of_pos_of_lt_pi hx.1 hx.2
  rw [show cosineCoordinate x * (2 - cosineCoordinate x) = Real.sin x ^ 2 by
    unfold cosineCoordinate
    nlinarith only [Real.sin_sq_add_cos_sq x] ]
  exact Real.sqrt_sq hs.le

private theorem cosine_weight {ν : ℕ} (hν : ν = 0 ∨ ν = 1) (x : ℝ) :
    (Real.cos ((ν : ℝ) * x) : ℂ) = 1 - (ν : ℂ) * (cosineCoordinate x : ℂ) := by
  rcases hν with rfl | rfl
  · simp
  · simp [cosineCoordinate]

private theorem jacobian_density {ν : ℕ} (hν : ν = 0 ∨ ν = 1) (z : ℂ)
    {x : ℝ} (hx : x ∈ Ioo 0 Real.pi) :
    Real.sin x • laplaceDensity ν z (cosineCoordinate x) =
      Complex.exp (-z) * (Complex.exp (z * (Real.cos x : ℂ)) *
        (Real.cos ((ν : ℝ) * x) : ℂ)) := by
  have hs : (Real.sin x : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sin_pos_of_pos_of_lt_pi hx.1 hx.2).ne'
  rw [laplaceDensity, sqrt_cosineCoordinate hx, Complex.real_smul,
    cosine_weight hν, ← mul_assoc (Complex.exp (-z)), ← Complex.exp_add]
  have he : -(z * (cosineCoordinate x : ℂ)) = -z + z * (Real.cos x : ℂ) := by
    simp [cosineCoordinate]
    ring
  rw [neg_mul, he]
  field_simp

theorem besselCosine_eq_laplaceIntegral {ν : ℕ} (hν : ν = 0 ∨ ν = 1) (z : ℂ) :
    besselCosine ν z = Complex.exp z / (Real.pi : ℂ) *
      ∫ t in (0 : ℝ)..2, laplaceDensity ν z t := by
  have hcv := integral_Icc_deriv_smul_of_deriv_nonneg (f := cosineCoordinate) (f' := Real.sin)
    ((continuous_const.sub Real.continuous_cos).continuousOn :
      ContinuousOn cosineCoordinate (Icc 0 Real.pi))
    (fun x _ ↦ hasDerivAt_cosineCoordinate x)
    (fun x hx ↦ (Real.sin_pos_of_pos_of_lt_pi hx.1 hx.2).le)
    Real.pi_pos.le (g := laplaceDensity ν z)
  have h0 : cosineCoordinate 0 = 0 := by simp [cosineCoordinate]
  have hπ : cosineCoordinate Real.pi = 2 := by norm_num [cosineCoordinate]
  rw [h0, hπ, integral_Icc_eq_integral_Ioo, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 2)] at hcv
  rw [← hcv, besselCosine, intervalIntegral.integral_of_le Real.pi_pos.le,
    integral_Ioc_eq_integral_Ioo, ← integral_const_mul]
  calc
    (∫ x in Ioo 0 Real.pi, Complex.exp (z * (Real.cos x : ℂ)) *
          (Real.cos ((ν : ℝ) * x) : ℂ)) / (Real.pi : ℂ) =
        ∫ x in Ioo 0 Real.pi, (Complex.exp (z * (Real.cos x : ℂ)) *
          (Real.cos ((ν : ℝ) * x) : ℂ)) / (Real.pi : ℂ) := by
      rw [integral_div]
    _ = _ := by
      apply setIntegral_congr_fun measurableSet_Ioo
      intro x hx
      change Complex.exp (z * (Real.cos x : ℂ)) * (Real.cos ((ν : ℝ) * x) : ℂ) /
        (Real.pi : ℂ) = (Complex.exp z / (Real.pi : ℂ)) *
          (Real.sin x • laplaceDensity ν z (cosineCoordinate x))
      rw [jacobian_density hν z hx]
      symm
      calc
        _ = (Complex.exp z * Complex.exp (-z)) *
            (Complex.exp (z * (Real.cos x : ℂ)) * (Real.cos ((ν : ℝ) * x) : ℂ)) /
              (Real.pi : ℂ) := by ring
        _ = _ := by rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_mul]

theorem intervalIntegrable_laplaceDensity {ν : ℕ} (hν : ν = 0 ∨ ν = 1) (z : ℂ) :
    IntervalIntegrable (laplaceDensity ν z) volume 0 2 := by
  have hcv := integrableOn_Icc_deriv_smul_iff_of_deriv_nonneg
    (f := cosineCoordinate) (f' := Real.sin)
    ((continuous_const.sub Real.continuous_cos).continuousOn :
      ContinuousOn cosineCoordinate (Icc 0 Real.pi))
    (fun x _ ↦ hasDerivAt_cosineCoordinate x)
    (fun x hx ↦ (Real.sin_pos_of_pos_of_lt_pi hx.1 hx.2).le)
    Real.pi_pos.le (g := laplaceDensity ν z)
  have h0 : cosineCoordinate 0 = 0 := by simp [cosineCoordinate]
  have hπ : cosineCoordinate Real.pi = 2 := by norm_num [cosineCoordinate]
  rw [h0, hπ, integrableOn_Icc_iff_integrableOn_Ioo] at hcv
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num : (0 : ℝ) ≤ 2)]
  apply hcv.mp
  have hcont : Continuous (fun x : ℝ => Complex.exp (-z) *
      (Complex.exp (z * (Real.cos x : ℂ)) * (Real.cos ((ν : ℝ) * x) : ℂ))) := by
    fun_prop
  refine (hcont.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self).congr_fun
    (fun x hx ↦ (jacobian_density hν z hx).symm) measurableSet_Ioo

/-- A uniform quadratic remainder for the smooth factor in the Laplace
integrand, for the two orders used in the manuscript. -/
theorem smoothFactor_taylor_bound {ν t : ℝ} (hν : ν ∈ Icc 0 1) (ht : t ∈ Icc 0 1) :
    |(1 - ν * t) / Real.sqrt (2 - t) -
      (1 + (1 / 4 - ν) * t) / Real.sqrt 2| ≤ t ^ 2 := by
  let a := Real.sqrt (1 - t / 2)
  have ha₀ : 0 ≤ a := Real.sqrt_nonneg _
  have hasq : a ^ 2 = 1 - t / 2 := Real.sq_sqrt (by linarith [ht.2])
  have ha₁ : a ≤ 1 := (sq_le_sq₀ ha₀ zero_le_one).mp (by linarith [ht.1])
  have ha₂ : 1 / 2 ≤ a := (sq_le_sq₀ (by norm_num) ha₀).mp (by linarith [ht.2])
  have ha : 0 < a := lt_of_lt_of_le (by norm_num) ha₂
  let R := a⁻¹ - 1 - t / 4
  have hR : R = (1 - a) ^ 2 * ((a + 2) / (2 * a)) := by
    dsimp only [R]
    field_simp
    have ht' : t = 2 * (1 - a ^ 2) := by linarith only [hasq]
    rw [ht']
    ring
  have hR₀ : 0 ≤ R := by rw [hR]; positivity
  have hfactor : (a + 2) / (2 * a) ≤ 3 :=
    (div_le_iff₀ (by positivity)).mpr (by linarith)
  have hdiff : 1 - a ≤ t / 2 := by nlinarith only [hasq, mul_nonneg ha₀ (sub_nonneg.mpr ha₁)]
  have hdiffSq : (1 - a) ^ 2 ≤ (t / 2) ^ 2 :=
    (sq_le_sq₀ (sub_nonneg.mpr ha₁) (by linarith [ht.1])).mpr hdiff
  have hR₁ : R ≤ 3 * t ^ 2 / 4 := by
    rw [hR]
    exact (mul_le_mul hdiffSq hfactor (by positivity) (sq_nonneg _)).trans_eq
      (by ring)
  have hνt₀ : 0 ≤ ν * t := mul_nonneg hν.1 ht.1
  have hνt₁ : ν * t ≤ 1 := by nlinarith [hν.2, ht.2, mul_nonneg hν.1 (sub_nonneg.mpr ht.2)]
  have habs : |(1 - ν * t) * R - ν * t ^ 2 / 4| ≤ t ^ 2 := by
    have h₁ := mul_le_mul_of_nonneg_right (show 1 - ν * t ≤ 1 by linarith) hR₀
    have h₂ := mul_nonneg (sub_nonneg.mpr hνt₁) hR₀
    have h₃ := mul_le_mul_of_nonneg_right hν.2 (sq_nonneg t)
    have h₄ := mul_nonneg hν.1 (sq_nonneg t)
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hs : 1 ≤ Real.sqrt 2 := by norm_num
  rw [show 2 - t = 2 * (1 - t / 2) by ring, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
  change |(1 - ν * t) / (Real.sqrt 2 * a) -
    (1 + (1 / 4 - ν) * t) / Real.sqrt 2| ≤ t ^ 2
  rw [show (1 - ν * t) / (Real.sqrt 2 * a) - (1 + (1 / 4 - ν) * t) / Real.sqrt 2 =
    ((1 - ν * t) * R - ν * t ^ 2 / 4) / Real.sqrt 2 by dsimp [R]; ring, abs_div,
    abs_of_nonneg (Real.sqrt_nonneg _)]
  exact (div_le_iff₀ (by linarith)).mpr (habs.trans (le_mul_of_one_le_right (sq_nonneg t) hs))
/-- The two leading terms in the near-zero expansion of the Laplace density. -/
def laplaceLeading (ν : ℕ) (z : ℂ) (t : ℝ) : ℂ :=
  Complex.exp (-z * (t : ℂ)) *
    (((1 + (1 / 4 - (ν : ℝ)) * t) / Real.sqrt 2 / Real.sqrt t : ℝ) : ℂ)

theorem norm_laplaceDensity_sub_leading {ν : ℕ} (hν : ν = 0 ∨ ν = 1) (z : ℂ)
    {t : ℝ} (ht₀ : 0 < t) (ht₁ : t ≤ 1) :
    ‖laplaceDensity ν z t - laplaceLeading ν z t‖ ≤
      Real.exp (-z.re * t) * t ^ (3 / 2 : ℝ) := by
  have hν' : (ν : ℝ) ∈ Icc 0 1 := by rcases hν with rfl | rfl <;> norm_num
  have hs₁ : 0 < Real.sqrt t := Real.sqrt_pos.2 ht₀
  have hs₂ : 0 < Real.sqrt (2 - t) := Real.sqrt_pos.2 (by linarith)
  have hexp : (-z * (t : ℂ)).re = -z.re * t := by simp [Complex.mul_re]
  have hrepr :
      laplaceDensity ν z t - laplaceLeading ν z t =
        Complex.exp (-z * (t : ℂ)) *
          ((((1 - (ν : ℝ) * t) / Real.sqrt (2 - t) -
            (1 + (1 / 4 - (ν : ℝ)) * t) / Real.sqrt 2) / Real.sqrt t : ℝ) : ℂ) := by
    unfold laplaceDensity laplaceLeading
    rw [Real.sqrt_mul ht₀.le]
    push_cast
    field_simp
  rw [hrepr, norm_mul, Complex.norm_exp, hexp, Complex.norm_real, Real.norm_eq_abs, abs_div,
    abs_of_pos hs₁]
  apply mul_le_mul_of_nonneg_left _ (Real.exp_nonneg _)
  have hrem := smoothFactor_taylor_bound hν' ⟨ht₀.le, ht₁⟩
  calc
    _ ≤ t ^ 2 / Real.sqrt t := div_le_div_of_nonneg_right hrem hs₁.le
    _ = t ^ (3 / 2 : ℝ) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast t 2, ← Real.rpow_sub ht₀]
      norm_num


theorem norm_laplaceDensity_tail_le {ν : ℕ} (hν : ν = 0 ∨ ν = 1) {z : ℂ}
    (hz : 0 ≤ z.re) :
    ‖∫ t in (1 : ℝ)..2, laplaceDensity ν z t‖ ≤
      Real.exp (-z.re) * ∫ t in (1 : ℝ)..2, ‖laplaceDensity ν 0 t‖ := by
  have hsub : uIcc (1 : ℝ) 2 ⊆ uIcc 0 2 := by
    rw [uIcc_of_le (by norm_num : (1 : ℝ) ≤ 2), uIcc_of_le (by norm_num : (0 : ℝ) ≤ 2)]
    exact Icc_subset_Icc_left (by norm_num)
  have hzIntegrable := (intervalIntegrable_laplaceDensity hν z).mono_set hsub
  have h0Integrable := (intervalIntegrable_laplaceDensity hν 0).mono_set hsub
  rw [← intervalIntegral.integral_const_mul]
  refine (intervalIntegral.norm_integral_le_integral_norm
    (by norm_num : (1 : ℝ) ≤ 2)).trans ?_
  apply intervalIntegral.integral_mono_on (by norm_num) hzIntegrable.norm
    (h0Integrable.norm.const_mul _)
  intro t ht
  have heq : laplaceDensity ν z t = Complex.exp (-z * (t : ℂ)) * laplaceDensity ν 0 t := by
    simp [laplaceDensity, mul_div_assoc]
  rw [heq, norm_mul, Complex.norm_exp]
  have hre : (-z * (t : ℂ)).re = -z.re * t := by simp [Complex.mul_re]
  rw [hre]
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by nlinarith [ht.1])) (norm_nonneg _)
private theorem integrable_scaled_gamma {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    IntegrableOn (fun t : ℝ ↦ Real.exp (-(r * t)) * t ^ (a - 1)) (Ioi 0) := by
  have h := (integrableOn_Ioi_comp_mul_left_iff
    (fun t : ℝ ↦ Real.exp (-t) * t ^ (a - 1)) 0 hr).2 (by
      simpa using Real.GammaIntegral_convergent ha)
  have ht : IntegrableOn (fun t : ℝ ↦ r⁻¹ ^ (a - 1) *
      (Real.exp (-(r * t)) * (r * t) ^ (a - 1))) (Ioi 0) := h.const_mul _
  apply ht.congr_fun _ measurableSet_Ioi
  intro t ht
  have hmul : r⁻¹ ^ (a - 1) * (r * t) ^ (a - 1) = t ^ (a - 1) := by
    rw [← Real.mul_rpow (inv_nonneg.mpr hr.le) (mul_nonneg hr.le ht.le),
      ← mul_assoc, inv_mul_cancel₀ hr.ne', one_mul]
  change r⁻¹ ^ (a - 1) * (Real.exp (-(r * t)) * (r * t) ^ (a - 1)) = _
  rw [← mul_left_comm, hmul]

private def gammaDensity (a : ℝ) (z : ℂ) (t : ℝ) : ℂ :=
  Complex.exp (-z * (t : ℂ)) * ((t ^ (a - 1) : ℝ) : ℂ)

private theorem continuousOn_gammaDensity (a : ℝ) (z : ℂ) :
    ContinuousOn (gammaDensity a z) (Ioi 0) := by
  have hpow : ContinuousOn (fun t : ℝ ↦ t ^ (a - 1)) (Ioi 0) :=
    continuousOn_id.rpow_const (fun _ ht ↦ Or.inl (ne_of_gt ht))
  exact (by fun_prop : Continuous fun t : ℝ ↦ Complex.exp (-z * (t : ℂ))).continuousOn.mul
    (Complex.continuous_ofReal.comp_continuousOn hpow)

private theorem norm_gammaDensity (a : ℝ) (z : ℂ) {t : ℝ} (ht : 0 < t) :
    ‖gammaDensity a z t‖ = Real.exp (-(z.re * t)) * t ^ (a - 1) := by
  rw [gammaDensity, norm_mul, Complex.norm_exp, Complex.norm_of_nonneg (Real.rpow_nonneg ht.le _)]
  simp [Complex.mul_re, neg_mul]

private theorem integrableOn_gammaDensity {a : ℝ} {z : ℂ} (ha : 0 < a) (hz : 0 < z.re) :
    IntegrableOn (gammaDensity a z) (Ioi 0) := by
  refine (integrable_norm_iff ((continuousOn_gammaDensity a z).aestronglyMeasurable
    measurableSet_Ioi)).mp ?_
  exact (integrable_scaled_gamma ha hz).congr_fun (fun t ht ↦ (norm_gammaDensity a z ht).symm)
    measurableSet_Ioi

/-- The Gamma Laplace integral as a function of its complex decay rate. -/
def complexGammaLaplace (a : ℝ) (z : ℂ) : ℂ :=
  ∫ t in Ioi (0 : ℝ), gammaDensity a z t

private theorem hasDerivAt_complexGammaLaplace {a : ℝ} {z : ℂ}
    (ha : 0 < a) (hz : 0 < z.re) :
    HasDerivAt (complexGammaLaplace a)
      (∫ t in Ioi (0 : ℝ), -(t : ℂ) * gammaDensity a z t) z := by
  let r : ℝ := z.re / 2
  let s : Set ℂ := {w | r < w.re}
  let μ : Measure ℝ := volume.restrict (Ioi 0)
  have hr : 0 < r := by dsimp [r]; positivity
  have hs : s ∈ 𝓝 z :=
    (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by dsimp [s, r]; linarith)
  unfold complexGammaLaplace
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ) (F := gammaDensity a)
    (F' := fun w t ↦ -(t : ℂ) * gammaDensity a w t)
    (bound := fun t ↦ Real.exp (-(r * t)) * t ^ a) hs
    (Eventually.of_forall (fun w ↦
      (continuousOn_gammaDensity a w).aestronglyMeasurable measurableSet_Ioi))
    (integrableOn_gammaDensity ha hz) ?_ ?_ ?_ ?_).2
  · exact ((Complex.continuous_ofReal.neg.continuousOn.mul
      (continuousOn_gammaDensity a z)).aestronglyMeasurable measurableSet_Ioi)
  · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
    intro w hw
    change 0 < t at ht
    change r < w.re at hw
    rw [norm_mul, norm_neg, Complex.norm_of_nonneg ht.le, norm_gammaDensity a w ht]
    have hsum : (1 : ℝ) + (a - 1) = a := by ring
    calc
      t * (Real.exp (-(w.re * t)) * t ^ (a - 1)) =
          Real.exp (-(w.re * t)) * (t ^ (1 : ℝ) * t ^ (a - 1)) := by rw [Real.rpow_one, mul_left_comm]
      _ = Real.exp (-(w.re * t)) * t ^ a := by rw [← Real.rpow_add ht, hsum]
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right hw.le ht.le)))
        (Real.rpow_nonneg ht.le _)
  · have h := integrable_scaled_gamma (a := a + 1) (r := r) (by linarith) hr
    simpa only [IntegrableOn, μ, add_sub_cancel_right] using h
  · exact Eventually.of_forall (fun t w _ ↦ by
      unfold gammaDensity
      have hd : HasDerivAt (fun v : ℂ ↦ Complex.exp (-v * (t : ℂ)))
          (Complex.exp (-w * (t : ℂ)) * -(t : ℂ)) w := by
        simpa using (((hasDerivAt_id w).neg).mul_const (t : ℂ)).cexp
      simpa only [mul_left_comm, mul_assoc] using hd.mul_const ((t ^ (a - 1) : ℝ) : ℂ))

private theorem complexGammaLaplace_ofReal {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    complexGammaLaplace a (r : ℂ) = (r : ℂ) ^ (-(a : ℂ)) * (Real.Gamma a : ℂ) := by
  have h := Complex.integral_cpow_mul_exp_neg_mul_Ioi
    (a := (a : ℂ)) (by simpa using ha) hr
  rw [Complex.Gamma_ofReal, one_div, Complex.inv_cpow_ofReal_nonneg hr.le, ← Complex.cpow_neg] at h
  rw [← h]
  unfold complexGammaLaplace
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t ht
  change Complex.exp (-(r : ℂ) * (t : ℂ)) * ((t ^ (a - 1) : ℝ) : ℂ) =
    (t : ℂ) ^ ((a : ℂ) - 1) * Complex.exp (-((r : ℂ) * (t : ℂ)))
  have ha1 : (a : ℂ) - 1 = ((a - 1 : ℝ) : ℂ) := by norm_cast
  rw [ha1, ← Complex.ofReal_cpow ht.le, neg_mul, mul_comm]

/-- The exact Gamma Laplace integral for a complex argument in the right half-plane. -/
theorem complexGammaLaplace_eq {a : ℝ} {z : ℂ} (ha : 0 < a) (hz : 0 < z.re) :
    complexGammaLaplace a z = z ^ (-(a : ℂ)) * (Real.Gamma a : ℂ) := by
  let s : Set ℂ := {w | 0 < w.re}
  let g : ℂ → ℂ := fun w ↦ w ^ (-(a : ℂ)) * (Real.Gamma a : ℂ)
  have hs : IsOpen s := isOpen_lt continuous_const Complex.continuous_re
  have hf : AnalyticOnNhd ℂ (complexGammaLaplace a) s :=
    (show DifferentiableOn ℂ (complexGammaLaplace a) s from fun _ hw ↦
      (hasDerivAt_complexGammaLaplace ha hw).differentiableAt.differentiableWithinAt).analyticOnNhd hs
  have hg : AnalyticOnNhd ℂ g s := fun _ hw ↦
    (analyticAt_id.cpow analyticAt_const (Or.inl hw)).mul analyticAt_const
  have hm : (1 : ℝ) ∈ closure (Ioo (1 : ℝ) 2) := by
    rw [closure_Ioo (by norm_num : (1 : ℝ) ≠ 2)]
    norm_num
  have hmc : (1 : ℂ) ∈ closure (Complex.ofReal '' Ioo (1 : ℝ) 2) := by
    simpa using mem_closure_image Complex.continuous_ofReal.continuousAt hm
  have hsub : Complex.ofReal '' Ioo (1 : ℝ) 2 ⊆
      {w | complexGammaLaplace a w = g w} \ {(1 : ℂ)} := by
    rintro _ ⟨r, hr, rfl⟩
    exact ⟨complexGammaLaplace_ofReal ha (zero_lt_one.trans hr.1),
      by simpa using (ne_of_gt hr.1)⟩
  exact (hf.eqOn_of_preconnected_of_mem_closure hg
    (convex_halfSpace_re_gt 0).isPreconnected
    (by simp [s] : (1 : ℂ) ∈ s) (closure_mono hsub hmc)) hz

theorem sector_re_lower {δ : ℝ} {z : ℂ} (hδ : 0 < δ)
    (hsector : |z.arg| ≤ Real.pi / 2 - δ) :
    ‖z‖ * Real.sin δ ≤ z.re := by
  calc
    ‖z‖ * Real.sin δ = ‖z‖ * Real.cos (Real.pi / 2 - δ) := by
      rw [Real.cos_pi_div_two_sub]
    _ ≤ ‖z‖ * Real.cos |z.arg| := by
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _)
        (by linarith [Real.pi_pos]) hsector
    _ = z.re := by rw [Real.cos_abs, Complex.norm_mul_cos_arg]

private theorem laplaceLeading_eq_gammaDensity (ν : ℕ) (z : ℂ) {t : ℝ} (ht : 0 < t) :
    laplaceLeading ν z t = (Real.sqrt 2 : ℂ)⁻¹ *
      (gammaDensity (1 / 2) z t + ((1 / 4 - (ν : ℝ) : ℝ) : ℂ) * gammaDensity (3 / 2) z t) := by
  have hhalf : t ^ ((1 / 2 : ℝ) - 1) = (Real.sqrt t)⁻¹ := by
    rw [show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by norm_num,
      Real.rpow_neg ht.le, Real.sqrt_eq_rpow]
  have hthree : t ^ ((3 / 2 : ℝ) - 1) = Real.sqrt t := by
    rw [show (3 / 2 : ℝ) - 1 = (1 / 2 : ℝ) by norm_num, Real.sqrt_eq_rpow]
  have ht₀ : (Real.sqrt t : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.2 ht).ne'
  have h2 : (Real.sqrt 2 : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 2)).ne'
  have hs : (Real.sqrt t : ℂ) ^ 2 = (t : ℂ) := by
    exact_mod_cast Real.sq_sqrt ht.le
  unfold laplaceLeading gammaDensity
  rw [hhalf, hthree]
  push_cast
  field_simp [ht₀, h2]
  rw [← hs]
  ring

private theorem integrableOn_laplaceLeading (ν : ℕ) {z : ℂ} (hz : 0 < z.re) :
    IntegrableOn (laplaceLeading ν z) (Ioi 0) := by
  have h1 := integrableOn_gammaDensity (a := 1 / 2) (by norm_num) hz
  have h2 := (integrableOn_gammaDensity (a := 3 / 2) (by norm_num) hz).const_mul
    (((1 / 4 - (ν : ℝ) : ℝ) : ℂ))
  have ht : IntegrableOn
      (fun t ↦ (Real.sqrt 2 : ℂ)⁻¹ *
        (gammaDensity (1 / 2) z t + ((1 / 4 - (ν : ℝ) : ℝ) : ℂ) * gammaDensity (3 / 2) z t))
      (Ioi 0) := (h1.add h2).const_mul _
  exact ht.congr_fun (fun t ht ↦ (laplaceLeading_eq_gammaDensity ν z ht).symm) measurableSet_Ioi

/-- The exact two-term Laplace integral of the model density. -/
theorem integral_laplaceLeading (ν : ℕ) {z : ℂ} (hz : 0 < z.re) :
    ∫ t in Ioi (0 : ℝ), laplaceLeading ν z t =
      (Real.sqrt 2 : ℂ)⁻¹ *
        (complexGammaLaplace (1 / 2) z +
          ((1 / 4 - (ν : ℝ) : ℝ) : ℂ) * complexGammaLaplace (3 / 2) z) := by
  have h1 := integrableOn_gammaDensity (a := 1 / 2) (by norm_num) hz
  have h2 := (integrableOn_gammaDensity (a := 3 / 2) (by norm_num) hz).const_mul
    (((1 / 4 - (ν : ℝ) : ℝ) : ℂ))
  calc
    _ = ∫ t in Ioi (0 : ℝ), (Real.sqrt 2 : ℂ)⁻¹ *
        (gammaDensity (1 / 2) z t + ((1 / 4 - (ν : ℝ) : ℝ) : ℂ) *
          gammaDensity (3 / 2) z t) :=
      setIntegral_congr_fun measurableSet_Ioi (fun t ht ↦ laplaceLeading_eq_gammaDensity ν z ht)
    _ = _ := by
      rw [integral_const_mul, integral_add h1 h2, integral_const_mul]
      rfl

private theorem norm_integral_nearLeading_error {ν : ℕ} (hν : ν = 0 ∨ ν = 1)
    {z : ℂ} (hz : 0 < z.re) :
    ‖∫ t in (0 : ℝ)..1, laplaceDensity ν z t - laplaceLeading ν z t‖ ≤
      (1 / z.re) ^ (5 / 2 : ℝ) * Real.Gamma (5 / 2) := by
  let B (t : ℝ) := t ^ (3 / 2 : ℝ) * Real.exp (-(z.re * t))
  have hB : IntegrableOn B (Ioi 0) := by
    have h := integrable_scaled_gamma (a := 5 / 2) (r := z.re) (by norm_num) hz
    simpa only [B, show (5 / 2 : ℝ) - 1 = 3 / 2 by norm_num, mul_comm] using h
  have hB₁ : IntervalIntegrable B volume 0 1 :=
    intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one |>.mpr
      (hB.mono_set Ioc_subset_Ioi_self)
  have hD : IntervalIntegrable (laplaceDensity ν z) volume 0 1 :=
    (intervalIntegrable_laplaceDensity hν z).mono_set' (by
      rw [uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1), uIoc_of_le (by norm_num : (0 : ℝ) ≤ 2)]
      exact Ioc_subset_Ioc le_rfl (by norm_num))
  have hL : IntervalIntegrable (laplaceLeading ν z) volume 0 1 :=
    intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one |>.mpr
      ((integrableOn_laplaceLeading ν hz).mono_set Ioc_subset_Ioi_self)
  calc
    _ ≤ ∫ t in (0 : ℝ)..1, ‖laplaceDensity ν z t - laplaceLeading ν z t‖ :=
      intervalIntegral.norm_integral_le_integral_norm zero_le_one
    _ ≤ ∫ t in (0 : ℝ)..1, B t := by
      apply intervalIntegral.integral_mono_on_of_le_Ioo zero_le_one (hD.sub hL).norm hB₁
      intro t ht
      calc
        _ ≤ Real.exp (-z.re * t) * t ^ (3 / 2 : ℝ) :=
          norm_laplaceDensity_sub_leading hν z ht.1 ht.2.le
        _ = B t := by unfold B; rw [neg_mul, mul_comm]
    _ ≤ ∫ t in Ioi (0 : ℝ), B t := by
      rw [intervalIntegral.integral_of_le zero_le_one]
      apply setIntegral_mono_set hB _ Ioc_subset_Ioi_self.eventuallyLE
      filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
      exact mul_nonneg (Real.rpow_nonneg (le_of_lt ht) _) (Real.exp_nonneg _)
    _ = _ := by
      simpa only [B, show (5 / 2 : ℝ) - 1 = 3 / 2 by norm_num] using
        Real.integral_rpow_mul_exp_neg_mul_Ioi (a := 5 / 2) (r := z.re) (by norm_num) hz

private theorem norm_integral_tailLeading (ν : ℕ) {z : ℂ} (hz : 2 ≤ z.re) :
    ‖∫ t in Ioi (1 : ℝ), laplaceLeading ν z t‖ ≤
      Real.exp (-z.re / 2) * ∫ t in Ioi (1 : ℝ), ‖laplaceLeading ν 1 t‖ := by
  have hz₀ : 0 < z.re := by linarith
  have hD := (integrableOn_laplaceLeading ν hz₀).mono_set (Ioi_subset_Ioi (by norm_num : (0 : ℝ) ≤ 1))
  have hL := (integrableOn_laplaceLeading ν (z := 1) (by norm_num)).mono_set
    (Ioi_subset_Ioi (by norm_num : (0 : ℝ) ≤ 1))
  have hL' : IntegrableOn (fun t ↦ Real.exp (-z.re / 2) * ‖laplaceLeading ν 1 t‖) (Ioi 1) :=
    hL.norm.const_mul _
  rw [← integral_const_mul]
  apply (norm_integral_le_integral_norm _).trans
  apply setIntegral_mono_on hD.norm hL' measurableSet_Ioi
  intro t ht
  have hmult : laplaceLeading ν z t =
      Complex.exp (-(z - 1) * (t : ℂ)) * laplaceLeading ν 1 t := by
    unfold laplaceLeading
    rw [← mul_assoc, ← Complex.exp_add]
    congr 3
    ring
  rw [hmult, norm_mul, Complex.norm_exp]
  have hre : (-(z - 1) * (t : ℂ)).re = -(z.re - 1) * t := by simp [Complex.mul_re]
  rw [hre]
  apply mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (norm_nonneg _)
  have ht' : 1 ≤ t := ht.le
  nlinarith only [hz, mul_nonneg (show 0 ≤ z.re - 1 by linarith) (sub_nonneg.mpr ht')]

private theorem exp_decay_half_le {r : ℝ} (hr : 2 ≤ r) :
    Real.exp (-r / 2) ≤ 48 / r ^ (5 / 2 : ℝ) := by
  have hr₀ : 0 < r := by linarith
  have hpow : r ^ (5 / 2 : ℝ) ≤ r ^ (3 : ℕ) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  have hExp : r ^ (3 : ℕ) / 48 ≤ Real.exp (r / 2) := by
    have h := Real.pow_div_factorial_le_exp (x := r / 2) (by linarith) 3
    norm_num at h
    convert h using 1
    ring
  rw [show -r / 2 = -(r / 2) by ring, Real.exp_neg]
  apply (le_div_iff₀ (Real.rpow_pos_of_pos hr₀ _)).mpr
  rw [mul_comm, ← div_eq_mul_inv]
  apply (div_le_iff₀ (Real.exp_pos _)).mpr
  linarith

/-- The unnormalized \(O((\operatorname{Re}z)^{-5/2})\) Laplace remainder. -/
theorem laplace_remainder_le {ν : ℕ} (hν : ν = 0 ∨ ν = 1) {z : ℂ} (hz : 2 ≤ z.re) :
    ‖(∫ t in (0 : ℝ)..2, laplaceDensity ν z t) -
        (∫ t in Ioi (0 : ℝ), laplaceLeading ν z t)‖ ≤
      (Real.Gamma (5 / 2) + 48 *
        ((∫ t in (1 : ℝ)..2, ‖laplaceDensity ν 0 t‖) +
          (∫ t in Ioi (1 : ℝ), ‖laplaceLeading ν 1 t‖))) / z.re ^ (5 / 2 : ℝ) := by
  have hz₀ : 0 < z.re := by linarith
  have hD₁ : IntervalIntegrable (laplaceDensity ν z) volume 0 1 :=
    (intervalIntegrable_laplaceDensity hν z).mono_set' (by
      rw [uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1), uIoc_of_le (by norm_num : (0 : ℝ) ≤ 2)]
      exact Ioc_subset_Ioc le_rfl (by norm_num))
  have hD₂ : IntervalIntegrable (laplaceDensity ν z) volume 1 2 :=
    (intervalIntegrable_laplaceDensity hν z).mono_set' (by
      rw [uIoc_of_le (by norm_num : (1 : ℝ) ≤ 2), uIoc_of_le (by norm_num : (0 : ℝ) ≤ 2)]
      exact Ioc_subset_Ioc (by norm_num) le_rfl)
  have hL := integrableOn_laplaceLeading ν hz₀
  have hL₁ := hL.mono_set (Ioc_subset_Ioi_self : Ioc (0 : ℝ) 1 ⊆ Ioi 0)
  have hL₂ := hL.mono_set (Ioi_subset_Ioi (by norm_num : (0 : ℝ) ≤ 1))
  have hLi : IntervalIntegrable (laplaceLeading ν z) volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr hL₁
  have hsplitD := intervalIntegral.integral_add_adjacent_intervals hD₁ hD₂
  have hsplitL := setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi hL₁ hL₂
  rw [Ioc_union_Ioi_eq_Ioi (by norm_num : (0 : ℝ) ≤ 1), ← intervalIntegral.integral_of_le
    (by norm_num : (0 : ℝ) ≤ 1)] at hsplitL
  have hdiff : (∫ t in (0 : ℝ)..2, laplaceDensity ν z t) -
      (∫ t in Ioi (0 : ℝ), laplaceLeading ν z t) =
      (∫ t in (0 : ℝ)..1, laplaceDensity ν z t - laplaceLeading ν z t) +
      (∫ t in (1 : ℝ)..2, laplaceDensity ν z t) -
      (∫ t in Ioi (1 : ℝ), laplaceLeading ν z t) := by
    rw [← hsplitD, hsplitL, intervalIntegral.integral_sub hD₁ hLi]
    ring
  rw [hdiff]
  have hdecay := exp_decay_half_le hz
  have hD₀ : 0 ≤ ∫ t in (1 : ℝ)..2, ‖laplaceDensity ν 0 t‖ :=
    intervalIntegral.integral_nonneg_of_forall (by norm_num) (fun _ ↦ norm_nonneg _)
  have hL₀ : 0 ≤ ∫ t in Ioi (1 : ℝ), ‖laplaceLeading ν 1 t‖ :=
    MeasureTheory.integral_nonneg (fun _ ↦ norm_nonneg _)
  have hdecayD : Real.exp (-z.re) ≤ 48 / z.re ^ (5 / 2 : ℝ) :=
    (Real.exp_le_exp.mpr (by linarith)).trans hdecay
  have hnear := norm_integral_nearLeading_error hν hz₀
  have htailD := (norm_laplaceDensity_tail_le hν hz₀.le).trans
    (mul_le_mul_of_nonneg_right hdecayD hD₀)
  have htailL := (norm_integral_tailLeading ν hz).trans
    (mul_le_mul_of_nonneg_right hdecay hL₀)
  refine (norm_sub_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans ?_)
  rw [one_div, Real.inv_rpow hz₀.le] at hnear
  simp only [div_eq_mul_inv] at htailD htailL ⊢
  linarith

private theorem integral_laplaceLeading_eq_coefficients (ν : ℕ) {z : ℂ} (hz : 0 < z.re) :
    ∫ t in Ioi (0 : ℝ), laplaceLeading ν z t =
      ((Real.sqrt Real.pi : ℂ) / (Real.sqrt 2 : ℂ)) *
        z ^ (-(1 / 2 : ℂ)) * (1 + (1 / 8 - (ν : ℂ) / 2) / z) := by
  have hzne : z ≠ 0 := by intro h; simp [h] at hz
  have hthree : Real.Gamma (3 / 2) = (1 / 2 : ℝ) * Real.sqrt Real.pi := by
    rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num,
      Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]
  have hpowers : z ^ (-(3 / 2 : ℂ)) = z ^ (-(1 / 2 : ℂ)) * z⁻¹ := by
    rw [← Complex.cpow_neg_one z, ← Complex.cpow_add _ _ hzne]
    congr 1
    ring
  rw [integral_laplaceLeading ν hz, complexGammaLaplace_eq (by norm_num : (0 : ℝ) < 1 / 2) hz,
    complexGammaLaplace_eq (by norm_num : (0 : ℝ) < 3 / 2) hz, hthree, Real.Gamma_one_half_eq]
  push_cast
  rw [hpowers]
  ring

private def normalizedBessel (ν : ℕ) (z : ℂ) : ℂ :=
  ((Real.sqrt (2 * Real.pi) : ℂ) * z ^ (1 / 2 : ℂ)) * besselCosine ν z / Complex.exp z

private theorem normalizedBessel_sub_eq_laplaceRemainder {ν : ℕ} (hν : ν = 0 ∨ ν = 1)
    {z : ℂ} (hz : 0 < z.re) :
    normalizedBessel ν z - (1 + (1 / 8 - (ν : ℂ) / 2) / z) =
      (((Real.sqrt (2 * Real.pi) : ℂ) * z ^ (1 / 2 : ℂ)) / (Real.pi : ℂ)) *
        ((∫ t in (0 : ℝ)..2, laplaceDensity ν z t) -
          (∫ t in Ioi (0 : ℝ), laplaceLeading ν z t)) := by
  have hzne : z ≠ 0 := by intro h; simp [h] at hz
  have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have h₂ : (Real.sqrt 2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  have hzs : z ^ (1 / 2 : ℂ) ≠ 0 := by
    rw [Complex.cpow_def_of_ne_zero hzne]
    exact Complex.exp_ne_zero _
  have hπsq : (Real.sqrt Real.pi : ℂ) ^ 2 = (Real.pi : ℂ) := by
    exact_mod_cast Real.sq_sqrt Real.pi_nonneg
  have hΘ : ((Real.sqrt (2 * Real.pi) : ℂ) * z ^ (1 / 2 : ℂ) / (Real.pi : ℂ)) *
      (∫ t in Ioi (0 : ℝ), laplaceLeading ν z t) =
      1 + (1 / 8 - (ν : ℂ) / 2) / z := by
    rw [integral_laplaceLeading_eq_coefficients ν hz,
      Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), Complex.ofReal_mul, Complex.cpow_neg]
    field_simp [hπ, h₂, hzs, hzne]
    rw [← hπsq]
  unfold normalizedBessel
  rw [besselCosine_eq_laplaceIntegral hν z, ← hΘ]
  field_simp [Complex.exp_ne_zero z]

private theorem principalRoot_scale {c : ℝ} (hc : 0 < c) {z : ℂ} (hz : z ≠ 0) :
    ((c : ℂ) * z) ^ (1 / 2 : ℂ) = (Real.sqrt c : ℂ) * z ^ (1 / 2 : ℂ) := by
  have hcn : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc.ne'
  rw [Complex.cpow_def_of_ne_zero (mul_ne_zero hcn hz), Complex.log_ofReal_mul hc hz,
    Complex.ofReal_log hc.le, add_mul, Complex.exp_add,
    ← Complex.cpow_def_of_ne_zero hcn, ← Complex.cpow_def_of_ne_zero hz, Real.sqrt_eq_rpow]
  rw [Complex.ofReal_cpow hc.le]
  simp

private def laplaceErrorConstant (ν : ℕ) : ℝ :=
  Real.Gamma (5 / 2) + 48 *
    ((∫ t in (1 : ℝ)..2, ‖laplaceDensity ν 0 t‖) +
      (∫ t in Ioi (1 : ℝ), ‖laplaceLeading ν 1 t‖))

private theorem laplaceErrorConstant_nonneg (ν : ℕ) : 0 ≤ laplaceErrorConstant ν := by
  have hD₀ : 0 ≤ ∫ t in (1 : ℝ)..2, ‖laplaceDensity ν 0 t‖ :=
    intervalIntegral.integral_nonneg_of_forall (by norm_num) (fun _ ↦ norm_nonneg _)
  have hL₀ : 0 ≤ ∫ t in Ioi (1 : ℝ), ‖laplaceLeading ν 1 t‖ :=
    MeasureTheory.integral_nonneg (fun _ ↦ norm_nonneg _)
  have hG := Real.Gamma_pos_of_pos (by norm_num : (0 : ℝ) < 5 / 2)
  unfold laplaceErrorConstant
  positivity

/-- Lemma A.4. The power \( (2\pi z)^{1/2} \) uses the principal complex
branch. The bound is on the normalized expansion, uniformly in the indicated
sector as \(\|z\|\) increases. -/
theorem bessel_sector_expansion {ν : ℕ} (hν : ν = 0 ∨ ν = 1) {δ : ℝ} (hδ₀ : 0 < δ)
    (hδ₁ : δ < Real.pi / 2) :
    ∃ C R : ℝ, 0 < C ∧ 0 < R ∧
      ∀ z : ℂ, R ≤ ‖z‖ → |z.arg| ≤ Real.pi / 2 - δ →
        ‖((2 * (Real.pi : ℂ) * z) ^ (1 / 2 : ℂ)) * besselCosine ν z / Complex.exp z -
          (1 + (1 / 8 - (ν : ℂ) / 2) / z)‖ ≤ C / ‖z‖ ^ 2 := by
  let q : ℝ := Real.sin δ
  have hq : 0 < q := Real.sin_pos_of_pos_of_lt_pi hδ₀ (by linarith [Real.pi_pos])
  let R : ℝ := 2 / q
  have hR : 0 < R := by dsimp [R]; positivity
  let c : ℝ := (Real.sqrt (2 * Real.pi) / Real.pi) * laplaceErrorConstant ν
  have hc : 0 ≤ c := by unfold c; exact mul_nonneg (by positivity) (laplaceErrorConstant_nonneg ν)
  let C : ℝ := 1 + c / q ^ (5 / 2 : ℝ)
  have hC : 0 < C := by unfold C; positivity
  refine ⟨C, R, hC, hR, ?_⟩
  intro z hz hsector
  have hn : 0 < ‖z‖ := hR.trans_le hz
  have hzne : z ≠ 0 := norm_pos_iff.mp hn
  have hare : ‖z‖ * q ≤ z.re := sector_re_lower hδ₀ hsector
  have hz₂ : 2 ≤ z.re := by
    apply ((div_le_iff₀ hq).mp hz).trans hare
  have hz₀ : 0 < z.re := lt_of_lt_of_le (by norm_num) hz₂
  have hroot :
      (2 * (Real.pi : ℂ) * z) ^ (1 / 2 : ℂ) = (Real.sqrt (2 * Real.pi) : ℂ) * z ^ (1 / 2 : ℂ) := by
    rw [show 2 * (Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; rfl]
    exact principalRoot_scale (by positivity) hzne
  rw [hroot]
  change ‖normalizedBessel ν z - _‖ ≤ _
  rw [normalizedBessel_sub_eq_laplaceRemainder hν hz₀, norm_mul]
  have hcoef : ‖(Real.sqrt (2 * Real.pi) : ℂ) * z ^ (1 / 2 : ℂ) / (Real.pi : ℂ)‖ =
      Real.sqrt (2 * Real.pi) / Real.pi * ‖z‖ ^ (1 / 2 : ℝ) := by
    rw [norm_div, norm_mul, Complex.norm_of_nonneg (Real.sqrt_nonneg _),
      Complex.norm_of_nonneg Real.pi_nonneg]
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by simp, Complex.norm_cpow_real]
    ring
  have hrem := laplace_remainder_le hν hz₂
  change _ ≤ laplaceErrorConstant ν / z.re ^ (5 / 2 : ℝ) at hrem
  have hpowBound : (‖z‖ * q) ^ (5 / 2 : ℝ) ≤ z.re ^ (5 / 2 : ℝ) :=
    Real.rpow_le_rpow (by positivity) hare (by norm_num)
  have hnormPow : ‖z‖ ^ (5 / 2 : ℝ) = ‖z‖ ^ (1 / 2 : ℝ) * ‖z‖ ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hn]
    norm_num
  have hp : 0 < q ^ (5 / 2 : ℝ) := Real.rpow_pos_of_pos hq _
  rw [hcoef]
  calc
    _ ≤ Real.sqrt (2 * Real.pi) / Real.pi * ‖z‖ ^ (1 / 2 : ℝ) *
        (laplaceErrorConstant ν / z.re ^ (5 / 2 : ℝ)) :=
      mul_le_mul_of_nonneg_left hrem (by positivity)
    _ = c * ‖z‖ ^ (1 / 2 : ℝ) / z.re ^ (5 / 2 : ℝ) := by unfold c; ring
    _ ≤ c * ‖z‖ ^ (1 / 2 : ℝ) / (‖z‖ * q) ^ (5 / 2 : ℝ) :=
      div_le_div_of_nonneg_left (by positivity) (Real.rpow_pos_of_pos (mul_pos hn hq) _) hpowBound
    _ = (c / q ^ (5 / 2 : ℝ)) / ‖z‖ ^ 2 := by
      rw [Real.mul_rpow hn.le hq.le, hnormPow]
      field_simp
    _ ≤ C / ‖z‖ ^ 2 := div_le_div_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (sq_nonneg _)

end

end DropFormation.Manuscript.AppA.Lemma04Integral
