import DropFormation.Manuscript.AppC.Lemma06Kinematics
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The order-nine drift and Leibniz terms on a moving window

The affine drift supplies `-9 e ∂⁹ h` in the order-nine equation following
`win:lin:remeq`. Each positive derivative of `β` contributes one of the nine
Leibniz terms in the forcing.
-/

namespace DropFormation.Manuscript.S05.WindowOrderNineLeibniz

open AppC.Lemma06Kinematics
open MeasureTheory Set
open scoped ContDiff

/-- The nine terms in which a positive number of derivatives land on `β`.
The summation index `i` counts one fewer than this number. -/
noncomputable def betaLeibniz (h β : ℝ → ℝ) (z : ℝ) : ℝ :=
  ∑ i ∈ Finset.range 9, ((9 : ℕ).choose (i + 1) : ℝ) *
    iteratedDeriv (i + 1) β z * iteratedDeriv (9 - i) h z

private theorem iteratedDeriv_linear (e z : ℝ) (j : ℕ) :
    iteratedDeriv j (fun x : ℝ => -e * x) z =
      -e * (if j = 0 then z else if j = 1 then 1 else 0) :=
  (iteratedDeriv_const_mul_field (n := j) (-e) (id : ℝ → ℝ)).trans
    (congrArg (fun a : ℝ => -e * a) iteratedDeriv_id)

private theorem iteratedDeriv_nine_linear_mul {g : ℝ → ℝ} {e z : ℝ}
    (hg : ContDiffAt ℝ 9 g z) :
    iteratedDeriv 9 (fun x => (-e * x) * g x) z =
      (-e * z) * iteratedDeriv 9 g z - 9 * e * iteratedDeriv 8 g z := by
  have hl : ContDiffAt ℝ 9 (fun x : ℝ => -e * x) z :=
    contDiffAt_const.mul contDiffAt_id
  have hTail : (∑ i ∈ Finset.range 8, ((9 : ℕ).choose (i + 1 + 1) : ℝ) *
      iteratedDeriv (i + 1 + 1) (fun x : ℝ => -e * x) z *
      iteratedDeriv (9 - (i + 1 + 1)) g z) = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    rw [iteratedDeriv_linear, ite_eq_right (by omega : i + 1 + 1 ≠ 0),
      ite_eq_right (by omega : i + 1 + 1 ≠ 1), mul_zero, mul_zero, zero_mul]
  rw [iteratedDeriv_fun_mul hl hg, Finset.sum_range_succ' _ 9,
    Finset.sum_range_succ' _ 8, hTail]
  norm_num [iteratedDeriv_linear, iteratedDeriv_zero, Nat.choose_one_right, Nat.choose_zero_right]
  ring

private theorem iteratedDeriv_nine_beta_mul {h β : ℝ → ℝ} {z : ℝ}
    (hβ : ContDiffAt ℝ 9 β z) (hg : ContDiffAt ℝ 9 (deriv h) z) :
    iteratedDeriv 9 (fun x => β x * deriv h x) z =
      β z * iteratedDeriv 9 (deriv h) z + betaLeibniz h β z := by
  have hTail : (∑ i ∈ Finset.range 9, ((9 : ℕ).choose (i + 1) : ℝ) *
      iteratedDeriv (i + 1) β z * iteratedDeriv (9 - (i + 1)) (deriv h) z) =
      betaLeibniz h β z := by
    unfold betaLeibniz
    apply Finset.sum_congr rfl
    intro i hi
    rw [← iteratedDeriv_succ', show 9 - (i + 1) + 1 = 9 - i by
      have hi' := Finset.mem_range.mp hi
      omega]
  rw [iteratedDeriv_fun_mul hβ hg, Finset.sum_range_succ' _ 9, hTail]
  simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, iteratedDeriv_zero, Nat.sub_zero]
  exact add_comm _ _

/-- The differentiated drift, with the zero-derivative term and the affine
commutator separated from the nine positive-derivative terms. -/
theorem iteratedDeriv_nine_drift {h β : ℝ → ℝ} {e z : ℝ}
    (hh : ContDiffAt ℝ 10 h z) (hβ : ContDiffAt ℝ 9 β z) :
    iteratedDeriv 9 (fun x => (-e * x + β x) * deriv h x) z =
      (-e * z + β z) * deriv (iteratedDeriv 9 h) z -
        9 * e * iteratedDeriv 9 h z + betaLeibniz h β z := by
  have hg : ContDiffAt ℝ 9 (deriv h) z := hh.derivWithin (by norm_num)
  have hl : ContDiffAt ℝ 9 (fun x : ℝ => -e * x) z :=
    contDiffAt_const.mul contDiffAt_id
  have hSplit : (fun x => (-e * x + β x) * deriv h x) =
      (fun x => (-e * x) * deriv h x + β x * deriv h x) := by
    funext x
    exact add_mul _ _ _
  have hNine : iteratedDeriv 9 (deriv h) = deriv (iteratedDeriv 9 h) :=
    iteratedDeriv_succ'.symm.trans iteratedDeriv_succ
  have hEight : iteratedDeriv 8 (deriv h) = iteratedDeriv 9 h := iteratedDeriv_succ'.symm
  rw [hSplit, iteratedDeriv_fun_add (hl.mul hg) (hβ.mul hg),
    iteratedDeriv_nine_linear_mul (e := e) hg, iteratedDeriv_nine_beta_mul hβ hg,
    hNine, hEight]
  ring

/-- The fundamental theorem for the integral defining the central frame. -/
theorem hasDerivAt_framePrimitive {b : ℝ → ℝ} {u : Cartesian → Cartesian} {e z : ℝ}
    {J : Set ℝ} (hJ : IsOpen J) (hz : z ∈ J)
    (hInt : IntervalIntegrable (frameIntegrand b u e) volume 0 z)
    (hCont : ContinuousOn (frameIntegrand b u e) J) :
    HasDerivAt (framePrimitive b u e) (frameIntegrand b u e z) z :=
  intervalIntegral.integral_hasDerivAt_right hInt
    (ContinuousOn.stronglyMeasurableAtFilter hJ hCont z hz)
    (hCont.continuousAt (hJ.mem_nhds hz))

/-- A positive-order derivative of `β` is the corresponding lower-order
derivative of `2 U / h`, with `U` the corrected graph velocity. -/
theorem iteratedDeriv_succ_framePrimitive {b : ℝ → ℝ} {u : Cartesian → Cartesian} {e z : ℝ}
    {J : Set ℝ} (hJ : IsOpen J) (hz : z ∈ J)
    (hInt : ∀ y ∈ J, IntervalIntegrable (frameIntegrand b u e) volume 0 y)
    (hCont : ContinuousOn (frameIntegrand b u e) J) (n : ℕ) :
    iteratedDeriv (n + 1) (framePrimitive b u e) z = iteratedDeriv n (frameIntegrand b u e) z := by
  have hEq : EqOn (deriv (framePrimitive b u e)) (frameIntegrand b u e) J :=
    fun y hy => (hasDerivAt_framePrimitive hJ hy (hInt y hy) hCont).deriv
  rw [iteratedDeriv_succ']
  exact (hEq.iteratedDeriv_of_isOpen hJ n) hz

/-- The primitive gains one derivative wherever the integrand has the
stated regularity and its integrals from zero exist. -/
theorem contDiffOn_framePrimitive {b : ℝ → ℝ} {u : Cartesian → Cartesian} {e : ℝ}
    {J : Set ℝ} {n : ℕ} (hJ : IsOpen J)
    (hInt : ∀ y ∈ J, IntervalIntegrable (frameIntegrand b u e) volume 0 y)
    (hReg : ContDiffOn ℝ n (frameIntegrand b u e) J) :
    ContDiffOn ℝ ((n : ℕ∞ω) + 1) (framePrimitive b u e) J := by
  have hDeriv (y : ℝ) (hy : y ∈ J) :
      HasDerivAt (framePrimitive b u e) (frameIntegrand b u e y) y :=
    hasDerivAt_framePrimitive hJ hy (hInt y hy) hReg.continuousOn
  apply (contDiffOn_succ_iff_deriv_of_isOpen hJ).2
  refine ⟨fun y hy => (hDeriv y hy).differentiableAt.differentiableWithinAt, ?_, ?_⟩
  · intro hn
    exact False.elim ((by simp : (n : ℕ∞ω) ≠ ω) hn)
  · exact hReg.congr fun y hy => (hDeriv y hy).deriv

/-- On an open interval containing zero, the height and corrected velocity
regularity supply the hypotheses for differentiating the central primitive. -/
theorem contDiffOn_framePrimitive_of_correctedVelocity {b : ℝ → ℝ}
    {u : Cartesian → Cartesian} {e : ℝ} {J : Set ℝ} {n : ℕ}
    (hJ : IsOpen J) (hInterval : OrdConnected J) (hZero : (0 : ℝ) ∈ J)
    (hb : ContDiffOn ℝ n b J) (hU : ContDiffOn ℝ n (correctedGraphVelocity b u e) J)
    (hPos : ∀ x ∈ J, 0 < b x) :
    ContDiffOn ℝ ((n : ℕ∞ω) + 1) (framePrimitive b u e) J := by
  have hIntegrand : ContDiffOn ℝ n (frameIntegrand b u e) J :=
    (contDiffOn_const.mul hU).div hb (fun x hx => (hPos x hx).ne')
  exact contDiffOn_framePrimitive hJ
    (fun y hy => (hIntegrand.continuousOn.mono (hInterval.uIcc_subset hZero hy)).intervalIntegrable)
    hIntegrand

/-- The nine `β` terms expressed directly in derivatives of `2 U / h`. -/
theorem betaLeibniz_framePrimitive_eq {b : ℝ → ℝ} {u : Cartesian → Cartesian} {e z : ℝ}
    {J : Set ℝ} (hJ : IsOpen J) (hz : z ∈ J)
    (hInt : ∀ y ∈ J, IntervalIntegrable (frameIntegrand b u e) volume 0 y)
    (hCont : ContinuousOn (frameIntegrand b u e) J) :
    betaLeibniz b (framePrimitive b u e) z =
      ∑ i ∈ Finset.range 9, ((9 : ℕ).choose (i + 1) : ℝ) *
        iteratedDeriv i (frameIntegrand b u e) z * iteratedDeriv (9 - i) b z := by
  unfold betaLeibniz
  apply Finset.sum_congr rfl
  intro i _
  rw [iteratedDeriv_succ_framePrimitive hJ hz hInt hCont i]

/-- The differentiated moving-frame graph operator, before expanding the
shape derivative of the reduced graph velocity. -/
theorem iteratedDeriv_nine_framedGraphVelocity {b : ℝ → ℝ} {u : Cartesian → Cartesian} {e z : ℝ}
    (hb : ContDiffAt ℝ 10 b z) (hV : ContDiffAt ℝ 9 (reducedGraphVelocity b u) z)
    (hβ : ContDiffAt ℝ 9 (framePrimitive b u e) z) :
    iteratedDeriv 9 (framedGraphVelocity b u e) z =
      iteratedDeriv 9 (reducedGraphVelocity b u) z - e * z * deriv (iteratedDeriv 9 b) z -
        9 * e * iteratedDeriv 9 b z + framePrimitive b u e z * deriv (iteratedDeriv 9 b) z +
        betaLeibniz b (framePrimitive b u e) z := by
  have hSplit : framedGraphVelocity b u e = fun x =>
      reducedGraphVelocity b u x + (-e * x + framePrimitive b u e x) * deriv b x := by
    funext x
    unfold framedGraphVelocity
    ring
  have hlin : ContDiffAt ℝ 9 (fun x : ℝ => -e * x) z :=
    contDiffAt_const.mul contDiffAt_id
  have hd : ContDiffAt ℝ 9 (deriv b) z := hb.derivWithin (by norm_num)
  rw [hSplit, iteratedDeriv_fun_add hV ((hlin.add hβ).mul hd), iteratedDeriv_nine_drift hb hβ]
  ring

end DropFormation.Manuscript.S05.WindowOrderNineLeibniz
