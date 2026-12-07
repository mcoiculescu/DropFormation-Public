import DropFormation.Manuscript.AppC.Lemma04Bessel
import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-!
# Positive real frequencies in Lemma C.4

The real cylinder symbols and their first derivatives are continuous on the
positive half-line. The denominator has a positive minimum on each compact
interval contained in that half-line.
-/

set_option autoImplicit false

open Set

namespace DropFormation.Manuscript.AppC.Lemma04PositiveFrequency

open DropFormation.Manuscript.AppA.Lemma04Integral
open DropFormation.Manuscript.AppC.Lemma04Bessel

theorem contDiffOn_besselI0 :
    ContDiffOn ℝ 1 besselI0 (Ioi 0) := by
  refine (contDiffOn_one_iff_derivWithin isOpen_Ioi.uniqueDiffOn).2 ⟨?_, ?_⟩
  · exact fun x hx => (hasDerivAt_besselI0 hx.le).differentiableAt.differentiableWithinAt
  · have hI1 : ContinuousOn besselI1 (Ioi 0) :=
      fun x hx => (hasDerivAt_besselI1 hx).continuousAt.continuousWithinAt
    exact hI1.congr fun x hx =>
      (hasDerivAt_besselI0 hx.le).hasDerivWithinAt.derivWithin
        (isOpen_Ioi.uniqueDiffOn x hx)

theorem contDiffOn_besselI1 :
    ContDiffOn ℝ 1 besselI1 (Ioi 0) := by
  refine (contDiffOn_one_iff_derivWithin isOpen_Ioi.uniqueDiffOn).2 ⟨?_, ?_⟩
  · exact fun x hx => (hasDerivAt_besselI1 hx).differentiableAt.differentiableWithinAt
  · have hI1 : ContinuousOn besselI1 (Ioi 0) :=
      fun x hx => (hasDerivAt_besselI1 hx).continuousAt.continuousWithinAt
    have h : ContinuousOn (fun x => besselI0 x - besselI1 x / x) (Ioi 0) :=
      contDiffOn_besselI0.continuousOn.sub
        (hI1.div continuous_id.continuousOn fun _ hx => (mem_Ioi.mp hx).ne')
    exact h.congr fun x hx =>
      (hasDerivAt_besselI1 hx).hasDerivWithinAt.derivWithin
        (isOpen_Ioi.uniqueDiffOn x hx)

theorem contDiffOn_cylinderDenominator :
    ContDiffOn ℝ 1 (fun x => cylinderDenominator x (besselI0 x) (besselI1 x)) (Ioi 0) := by
  unfold cylinderDenominator
  exact ((contDiffOn_id.pow 2).mul ((contDiffOn_besselI0.pow 2).sub
    (contDiffOn_besselI1.pow 2))).sub (contDiffOn_besselI1.pow 2)

theorem contDiffOn_cylinderOmega :
    ContDiffOn ℝ 1 (fun x => cylinderOmega x (besselI0 x) (besselI1 x)) (Ioi 0) := by
  unfold cylinderOmega
  exact (((contDiffOn_const.sub (contDiffOn_id.pow 2)).mul (contDiffOn_besselI1.pow 2)).div
    (contDiffOn_const.mul contDiffOn_cylinderDenominator)
    fun _ hx => mul_ne_zero two_ne_zero (cylinderDenominator_pos hx).ne')

theorem contDiffOn_cylinderBe :
    ContDiffOn ℝ 1 (fun x => cylinderBe x (besselI0 x) (besselI1 x)) (Ioi 0) := by
  unfold cylinderBe
  exact ((contDiffOn_const.mul contDiffOn_id).mul
    ((contDiffOn_id.mul ((contDiffOn_besselI0.pow 2).sub (contDiffOn_besselI1.pow 2))).sub
      (contDiffOn_besselI0.mul contDiffOn_besselI1))).div
    (contDiffOn_const.mul contDiffOn_cylinderDenominator)
    fun _ hx => mul_ne_zero two_ne_zero (cylinderDenominator_pos hx).ne'

theorem compact_cylinder_bounds {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    let denominator := fun x => cylinderDenominator x (besselI0 x) (besselI1 x)
    let omega := fun x => cylinderOmega x (besselI0 x) (besselI1 x)
    let be := fun x => cylinderBe x (besselI0 x) (besselI1 x)
    ∃ δ > 0, ∃ M > 0, ∀ x ∈ Icc a b,
      δ ≤ denominator x ∧ |omega x| + |deriv omega x| + |be x| + |deriv be x| ≤ M := by
  intro denominator omega be
  have hsubset : Icc a b ⊆ Ioi (0 : ℝ) :=
    fun _ hx => mem_Ioi.mpr (ha.trans_le (mem_Icc.mp hx).1)
  obtain ⟨δ, hδ, hmin⟩ := isCompact_Icc.exists_forall_le'
    (f := denominator) (contDiffOn_cylinderDenominator.continuousOn.mono hsubset)
      (fun _ hx => cylinderDenominator_pos (hsubset hx))
  let envelope : ℝ → ℝ := fun x => |omega x| + |deriv omega x| + |be x| + |deriv be x|
  have hω : ContinuousOn omega (Ioi 0) := contDiffOn_cylinderOmega.continuousOn
  have hω' : ContinuousOn (deriv omega) (Ioi 0) :=
    contDiffOn_cylinderOmega.continuousOn_deriv_of_isOpen isOpen_Ioi le_rfl
  have hbe : ContinuousOn be (Ioi 0) := contDiffOn_cylinderBe.continuousOn
  have hbe' : ContinuousOn (deriv be) (Ioi 0) :=
    contDiffOn_cylinderBe.continuousOn_deriv_of_isOpen isOpen_Ioi le_rfl
  have henvelope : ContinuousOn envelope (Ioi 0) :=
    (((continuous_abs.comp_continuousOn hω).add (continuous_abs.comp_continuousOn hω')).add
      (continuous_abs.comp_continuousOn hbe)).add (continuous_abs.comp_continuousOn hbe')
  obtain ⟨y, _, hmax⟩ := isCompact_Icc.exists_isMaxOn
    ⟨a, left_mem_Icc.mpr hab⟩ (henvelope.mono hsubset)
  have hy : 0 ≤ envelope y := by
    dsimp [envelope]
    positivity
  exact ⟨δ, hδ, envelope y + 1, by linarith, fun x hx =>
    ⟨hmin x hx, (hmax hx).trans (le_add_of_nonneg_right zero_le_one)⟩⟩

theorem besselRatio_sub_two_le {x : ℝ} (hx : 0 < x) (hx₂ : x ≤ 2) :
    x * besselI0 x / besselI1 x - 2 ≤
      (∑' n : ℕ, 1 / (n.factorial : ℝ)) * x ^ 2 / 2 := by
  let q : ℝ := (x / 2) ^ 2
  have hq0 : 0 ≤ q := sq_nonneg _
  have hq1 : q ≤ 1 := by
    have : x / 2 ≤ 1 := by linarith
    exact pow_le_one₀ (by positivity) this
  have hsum : Summable (fun n : ℕ => 1 / (n.factorial : ℝ)) := by
    simpa using Real.summable_pow_div_factorial 1
  let S := ∑' n : ℕ, 1 / (n.factorial : ℝ)
  have hS : 0 ≤ S := tsum_nonneg (fun _ => by positivity)
  have hterm (n : ℕ) :
      x * besselI0Term x n - 2 * besselI1Term x n ≤
        x * q * (1 / (n.factorial : ℝ)) := by
    cases n with
    | zero =>
        simp only [besselI0Term, besselI1Term, Nat.factorial_zero,
          Nat.zero_add, Nat.factorial_one, Nat.cast_one, pow_zero, one_pow, div_one, mul_one]
        have h : 0 ≤ x * q := mul_nonneg hx.le hq0
        linarith
    | succ n =>
        have hp : q ^ (n + 1) ≤ q := by
          rw [pow_succ]
          simpa only [one_mul] using mul_le_mul_of_nonneg_right (pow_le_one₀ hq0 hq1) hq0
        have hfac : 1 ≤ ((n + 1).factorial : ℝ) := by
          exact_mod_cast Nat.factorial_pos (n + 1)
        have hfac₂ : ((n + 1).factorial : ℝ) ≤ ((n + 1).factorial : ℝ) ^ 2 := by
          nlinarith [mul_nonneg (sub_nonneg.mpr hfac) (show 0 ≤ ((n + 1).factorial : ℝ) from
            zero_le_one.trans hfac)]
        calc
          _ ≤ x * besselI0Term x (n + 1) := by
            linarith [besselI1Term_nonneg hx.le (n + 1)]
          _ = x * (q ^ (n + 1) / ((n + 1).factorial : ℝ) ^ 2) := rfl
          _ ≤ x * (q / ((n + 1).factorial : ℝ) ^ 2) :=
            mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hp (sq_nonneg _)) hx.le
          _ ≤ x * (q / ((n + 1).factorial : ℝ)) :=
            mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left hq0 (by positivity) hfac₂) hx.le
          _ = _ := by rw [mul_one_div, mul_div_assoc]
  have hnum : x * besselI0 x - 2 * besselI1 x ≤ x * q * S := by
    have h0 := (summable_besselI0Term x).mul_left x
    have h1 := (summable_besselI1Term hx.le).mul_left 2
    have hsum' := (h0.sub h1).tsum_le_tsum hterm (hsum.mul_left (x * q))
    rwa [h0.tsum_sub h1, tsum_mul_left, tsum_mul_left, tsum_mul_left] at hsum'
  have hfirst : x / 2 ≤ besselI1 x := by
    have h := (summable_besselI1Term hx.le).le_tsum 0 (fun n _ => besselI1Term_nonneg hx.le n)
    simpa [besselI1, besselI1Term] using h
  have hpos := besselI1_pos hx
  have hrewrite : x * besselI0 x / besselI1 x - 2 =
      (x * besselI0 x - 2 * besselI1 x) / besselI1 x := by
    field_simp
  rw [hrewrite]
  apply (div_le_iff₀ hpos).2
  calc
    _ ≤ x * q * S := hnum
    _ = S * x ^ 2 / 2 * (x / 2) := by dsimp [q]; ring
    _ ≤ S * x ^ 2 / 2 * besselI1 x := mul_le_mul_of_nonneg_left hfirst (by positivity)

end DropFormation.Manuscript.AppC.Lemma04PositiveFrequency
