import DropFormation.Manuscript.AppC.Lemma06Cutoff
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# The local and exterior parts of the ninth cutoff derivative

The term with no derivative of the cutoff is the local graph jet. Each
remaining Leibniz term contains a positive derivative of the cutoff and
a graph derivative of order at most eight.
-/

namespace DropFormation.Manuscript.S05.WindowNinthCutoffSplit

open Filter Set AppC.Lemma06Cutoff
open scoped BigOperators ContDiff Topology

noncomputable def localNinthJet (M : ℝ) (b : ℝ → ℝ) (z : ℝ) : ℝ :=
  windowCutoff M z * iteratedDeriv 9 b z

noncomputable def exteriorNinthJet (M : ℝ) (b : ℝ → ℝ) (z : ℝ) : ℝ :=
  ∑ k ∈ Finset.range 9, ((9 : ℕ).choose (k + 1) : ℝ) *
    iteratedDeriv (k + 1) (windowCutoff M) z *
    iteratedDeriv (9 - (k + 1)) (fun x => b x - b 0) z

/-- Split the actual derivative used in the linearized shape defect. -/
theorem iteratedDeriv_nine_localizedRadius_eq {M z : ℝ} {b : ℝ → ℝ}
    (hb : ContDiffAt ℝ 9 b z) :
    iteratedDeriv 9 (localizedRadius M b) z = localNinthJet M b z + exteriorNinthJet M b z := by
  have hRadius : localizedRadius M b = fun x => b 0 + windowCutoff M x * (b x - b 0) := rfl
  have hχ : ContDiffAt ℝ 9 (windowCutoff M) z := (contDiff_windowCutoff M).contDiffAt
  have hSub : ContDiffAt ℝ 9 (fun x => b x - b 0) z := hb.sub contDiffAt_const
  have hDefect : (fun x => b x - b 0) = fun x => -b 0 + b x := by funext x; ring
  have hJet : iteratedDeriv 9 (fun x => b x - b 0) z = iteratedDeriv 9 b z := by
    rw [hDefect, iteratedDeriv_const_add (by decide : (0 : ℕ) < 9)]
  rw [hRadius, iteratedDeriv_const_add (by decide : (0 : ℕ) < 9), iteratedDeriv_fun_mul hχ hSub,
    Finset.sum_range_succ' _ 9]
  simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, iteratedDeriv_zero, Nat.sub_zero, hJet,
    localNinthJet, exteriorNinthJet]
  exact add_comm _ _

/-- The exterior jet vanishes on the common half-window. -/
theorem exteriorNinthJet_eq_zero_inner {M z : ℝ} {b : ℝ → ℝ} (hM : 0 < M)
    (hb : ContDiffAt ℝ 9 b z) (hz : |z| < M / 2) : exteriorNinthJet M b z = 0 := by
  have hAgrees := Filter.EventuallyEq.iteratedDeriv_eq 9 (localizedRadius_eventuallyEq hM b hz)
  rw [iteratedDeriv_nine_localizedRadius_eq hb, localNinthJet, windowCutoff_eq_one hM hz.le, one_mul] at hAgrees
  linarith only [hAgrees]

/-- Outside the compact cutoff, both terms of the derivative vanish. -/
theorem exteriorNinthJet_eq_zero_outer {M z : ℝ} {b : ℝ → ℝ} (hM : 0 < M)
    (hb : ContDiffAt ℝ 9 b z) (hz : (3 / 4 : ℝ) * M < |z|) : exteriorNinthJet M b z = 0 := by
  have hNear : {x : ℝ | (3 / 4 : ℝ) * M < |x|} ∈ 𝓝 z :=
    (isOpen_lt continuous_const continuous_abs).mem_nhds hz
  have hRadius : localizedRadius M b =ᶠ[𝓝 z] (fun _ : ℝ => b 0) := by
    filter_upwards [hNear] with x hx
    exact localizedRadius_eq_center hM b (le_of_lt hx)
  have hJet := Filter.EventuallyEq.iteratedDeriv_eq 9 hRadius
  rw [iteratedDeriv_nine_localizedRadius_eq hb, localNinthJet, windowCutoff_eq_zero hM hz.le, zero_mul,
    zero_add] at hJet
  simpa only [iteratedDeriv_const, ite_eq_right (by decide : (9 : ℕ) ≠ 0)] using hJet

end DropFormation.Manuscript.S05.WindowNinthCutoffSplit
