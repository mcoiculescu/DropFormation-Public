import DropFormation.Manuscript.AppF.Lemma02ShapeComp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inv

/-!
The core source terms in the third and fourth spatial derivative equations
of Proposition 8.1. The derivatives of the scalar velocity follow from the
quotient rule. The polynomials follow from the scalar composition rules.
-/

noncomputable section

open Filter Set
open scoped ContDiff Topology

namespace DropFormation.Manuscript.S08.BootstrapCoreTaylor

/-- The scalar velocity in the normalized height equation. -/
def u (q x : ℝ) : ℝ := (q - 1) * x + 1 - q / x

/-- The first derivative of the scalar velocity on positive heights. -/
def u1 (q x : ℝ) : ℝ := q - 1 + q / x ^ 2

/-- The second derivative of the scalar velocity on positive heights. -/
def u2 (q x : ℝ) : ℝ := -2 * q / x ^ 3

/-- The third derivative of the scalar velocity on positive heights. -/
def u3 (q x : ℝ) : ℝ := 6 * q / x ^ 4

/-- The fourth derivative of the scalar velocity on positive heights. -/
def u4 (q x : ℝ) : ℝ := -24 * q / x ^ 5

/-- The terms in the third spatial derivative that use lower height jets. -/
def sourceThree (q x x1 x2 : ℝ) : ℝ :=
  u3 q x * x1 ^ 3 + 3 * u2 q x * x1 * x2

/-- The terms in the fourth spatial derivative that use lower height jets. -/
def sourceFour (q x x1 x2 x3 : ℝ) : ℝ :=
  u4 q x * x1 ^ 4 + 6 * u3 q x * x1 ^ 2 * x2 +
    3 * u2 q x * x2 ^ 2 + 4 * u2 q x * x1 * x3

private theorem hasDerivAt_div_pow (c : ℝ) {n : ℕ} (hn : 0 < n) {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (fun y : ℝ => c / y ^ n) (-(c * (n : ℝ)) / x ^ (n + 1)) x := by
  have h := (hasDerivAt_const x c).fun_div (hasDerivAt_pow n x) (pow_ne_zero n hx)
  have hpow : (x ^ n) ^ 2 = x ^ (n - 1) * x ^ (n + 1) := by
    rw [← pow_mul, ← pow_add]
    congr 1
    omega
  have hcoef : (0 * x ^ n - c * ((n : ℝ) * x ^ (n - 1))) / (x ^ n) ^ 2 =
      -(c * (n : ℝ)) / x ^ (n + 1) := by
    rw [hpow, zero_mul, zero_sub,
      show -(c * ((n : ℝ) * x ^ (n - 1))) = x ^ (n - 1) * -(c * (n : ℝ)) by ring]
    exact mul_div_mul_left _ _ (pow_ne_zero _ hx)
  exact h.congr_deriv hcoef

/-- The scalar velocity is `C⁴` at every positive height. -/
theorem contDiffAt_u (q : ℝ) {x : ℝ} (hx : 0 < x) : ContDiffAt ℝ 4 (u q) x := by
  have hi : ContDiffAt ℝ 4 (fun y : ℝ => y) x := contDiffAt_id
  have hc (c : ℝ) : ContDiffAt ℝ 4 (fun _ : ℝ => c) x := contDiffAt_const
  exact (((hc (q - 1)).mul hi).add (hc 1)).sub ((hc q).div hi hx.ne')

/-- Differentiating the scalar velocity gives the coefficient of the highest
height jet before the characteristic stretching term. -/
theorem deriv_u (q : ℝ) {x : ℝ} (hx : 0 < x) : deriv (u q) x = u1 q x := by
  have hd := (((hasDerivAt_id' x).const_mul (q - 1)).add_const 1).sub
    ((hasDerivAt_inv hx.ne').const_mul q)
  have he := hd.deriv
  change deriv (fun y : ℝ => (q - 1) * y + 1 - q * y⁻¹) x = _ at he
  change deriv (fun y : ℝ => (q - 1) * y + 1 - q / y) x = q - 1 + q / x ^ 2
  simpa only [mul_one, div_eq_mul_inv, mul_neg, sub_neg_eq_add] using he

private theorem hasDerivAt_u1 (q : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (u1 q) (u2 q x) x := by
  have h := (hasDerivAt_div_pow q (n := 2) (by norm_num) hx.ne').const_add (q - 1)
  refine h.congr_deriv ?_
  unfold u2
  ring

private theorem hasDerivAt_u2 (q : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (u2 q) (u3 q x) x := by
  have h := hasDerivAt_div_pow (-2 * q) (n := 3) (by norm_num) hx.ne'
  refine h.congr_deriv ?_
  unfold u3
  ring

private theorem hasDerivAt_u3 (q : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (u3 q) (u4 q x) x := by
  have h := hasDerivAt_div_pow (6 * q) (n := 4) (by norm_num) hx.ne'
  refine h.congr_deriv ?_
  unfold u4
  ring

/-- The second scalar derivative on a positive height. -/
theorem iteratedDeriv_two_u (q : ℝ) {x : ℝ} (hx : 0 < x) :
    iteratedDeriv 2 (u q) x = u2 q x := by
  have heq : deriv (u q) =ᶠ[𝓝 x] u1 q := by
    filter_upwards [Ioi_mem_nhds hx] with y hy
    exact deriv_u q hy
  rw [iteratedDeriv_succ (n := 1), iteratedDeriv_one, heq.deriv_eq]
  exact (hasDerivAt_u1 q hx).deriv

/-- The third scalar derivative on a positive height. -/
theorem iteratedDeriv_three_u (q : ℝ) {x : ℝ} (hx : 0 < x) :
    iteratedDeriv 3 (u q) x = u3 q x := by
  have heq : iteratedDeriv 2 (u q) =ᶠ[𝓝 x] u2 q := by
    filter_upwards [Ioi_mem_nhds hx] with y hy
    exact iteratedDeriv_two_u q hy
  rw [iteratedDeriv_succ (n := 2), heq.deriv_eq]
  exact (hasDerivAt_u2 q hx).deriv

/-- The fourth scalar derivative on a positive height. -/
theorem iteratedDeriv_four_u (q : ℝ) {x : ℝ} (hx : 0 < x) :
    iteratedDeriv 4 (u q) x = u4 q x := by
  have heq : iteratedDeriv 3 (u q) =ᶠ[𝓝 x] u3 q := by
    filter_upwards [Ioi_mem_nhds hx] with y hy
    exact iteratedDeriv_three_u q hy
  rw [iteratedDeriv_succ (n := 3), heq.deriv_eq]
  exact (hasDerivAt_u3 q hx).deriv

/-- Third spatial derivative of the velocity evaluated on the normalized
height, with its leading height jet separated. -/
theorem iteratedDeriv_u_comp_three (q : ℝ) {X : ℝ → ℝ} {ζ : ℝ}
    (hX : ContDiffAt ℝ 4 X ζ) (hpos : 0 < X ζ) :
    iteratedDeriv 3 (u q ∘ X) ζ = u1 q (X ζ) * iteratedDeriv 3 X ζ +
      sourceThree q (X ζ) (iteratedDeriv 1 X ζ) (iteratedDeriv 2 X ζ) := by
  have h34 : (3 : ℕ∞ω) ≤ 4 := by norm_num
  rw [iteratedDeriv_comp_three ((contDiffAt_u q hpos).of_le h34) (hX.of_le h34)]
  simp only [iteratedDeriv_three_u q hpos, iteratedDeriv_two_u q hpos, deriv_u q hpos,
    iteratedDeriv_one, sourceThree]
  ring

/-- Fourth spatial derivative of the velocity evaluated on the normalized
height, with its leading height jet separated. -/
theorem iteratedDeriv_u_comp_four (q : ℝ) {X : ℝ → ℝ} {ζ : ℝ}
    (hX : ContDiffAt ℝ 4 X ζ) (hpos : 0 < X ζ) :
    iteratedDeriv 4 (u q ∘ X) ζ = u1 q (X ζ) * iteratedDeriv 4 X ζ +
      sourceFour q (X ζ) (iteratedDeriv 1 X ζ) (iteratedDeriv 2 X ζ) (iteratedDeriv 3 X ζ) := by
  rw [AppF.Lemma02ShapeComp.iteratedDeriv_comp_four (contDiffAt_u q hpos) hX]
  simp only [iteratedDeriv_one, iteratedDeriv_four_u q hpos, iteratedDeriv_three_u q hpos,
    iteratedDeriv_two_u q hpos, deriv_u q hpos, sourceFour]
  ring

end DropFormation.Manuscript.S08.BootstrapCoreTaylor
