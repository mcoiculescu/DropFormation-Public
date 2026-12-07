import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Tactic.Ring

/-!
# Natural and ordinary derivatives in the volume label
-/

namespace DropFormation.Manuscript.AppF.Lemma04LabelConversion

noncomputable section

/-- Natural differentiation in the volume label. -/
def natural (H f : ℝ → ℝ) (s : ℝ) : ℝ := H s ^ 3 * deriv f s

/-- Scaled ordinary label derivatives. -/
def ordinary (H : ℝ → ℝ) (j : ℕ) (f : ℝ → ℝ) (s : ℝ) : ℝ :=
  H s ^ (3 * j) * iteratedDeriv j f s

/-- The first dimensionless jet in the volume label. -/
def firstJet (H : ℝ → ℝ) (s : ℝ) : ℝ := H s ^ 2 * deriv H s

theorem ordinary_zero (H f : ℝ → ℝ) : ordinary H 0 f = f := by
  funext s
  simp [ordinary]

theorem ordinary_one (H f : ℝ → ℝ) : ordinary H 1 f = natural H f := by
  funext s
  simp [ordinary, natural]

/-- Recurrence between the scaled ordinary derivative and natural
differentiation. The product rule loses exactly one first jet. -/
theorem ordinary_succ {H f : ℝ → ℝ} {j : ℕ} {s : ℝ}
    (hH : DifferentiableAt ℝ H s) (hf : DifferentiableAt ℝ (iteratedDeriv j f) s) :
    ordinary H (j + 1) f s = natural H (ordinary H j f) s -
      3 * (j : ℝ) * firstJet H s * ordinary H j f s := by
  cases j with
  | zero => simp [ordinary_one, ordinary_zero]
  | succ j =>
    rw [natural, ordinary, iteratedDeriv_succ]
    have hDeriv := ((hH.hasDerivAt.pow (3 * (j + 1))).mul hf.hasDerivAt).deriv
    change deriv (ordinary H (j + 1) f) s = _ at hDeriv
    simp only [Pi.pow_apply] at hDeriv
    rw [hDeriv, firstJet, ordinary]
    push_cast
    rw [show 3 * (j + 1 + 1) = 3 * (j + 1) + 3 by omega, pow_add]
    have hPower : H s ^ (3 * (j + 1)) = H s ^ (3 * (j + 1) - 1) * H s := by
      conv_lhs => rw [show 3 * (j + 1) = 3 * (j + 1) - 1 + 1 by omega, pow_succ]
    rw [hPower]
    ring

end

end DropFormation.Manuscript.AppF.Lemma04LabelConversion
