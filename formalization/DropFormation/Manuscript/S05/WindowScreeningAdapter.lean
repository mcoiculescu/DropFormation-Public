import DropFormation.Manuscript.AppC.Prop01HolderRestriction
import DropFormation.Manuscript.S06.Prop01HolderCalculus

/-!
# The local Hölder form of the fixed-force operator estimates

The constant-endpoint restriction in C.1 retains the original values on
the central interval. Its (C_b^\sigma) norm supplies both inequalities
used by the window partition estimates.
-/

namespace DropFormation.Manuscript.S05.WindowScreeningAdapter

open Set
open AppC.Prop01HolderRestriction S06.Prop01HolderCalculus

theorem holderBound_of_restrictLineHolder {a b σ B : ℝ} (hab : a ≤ b)
    (hσ : 0 ≤ σ) (hσ₁ : σ ≤ 1) (f : LineHolderProfile 1 σ)
    (hBound : ‖restrictLineHolder hab hσ hσ₁ f‖ ≤ B) :
    HolderBound (Icc a b) σ B B f.onReal := by
  let g := restrictLineHolder hab hσ hσ₁ f
  have hB : 0 ≤ B := (norm_nonneg g).trans hBound
  have hEval (z : ℝ) (hz : z ∈ Icc a b) : g.onReal z = f.onReal z :=
    restrictLineHolder_apply_of_mem hab hσ hσ₁ f hz
  refine ⟨hB, hB, ?_, ?_⟩
  · intro x hx
    rw [← hEval x hx]
    exact (g.abs_apply_le x).trans hBound
  · intro x hx y hy
    rw [← hEval x hx, ← hEval y hy]
    have h := g.abs_topJet_sub_le y x
    rw [iteratedDeriv_zero] at h
    exact h.trans (mul_le_mul_of_nonneg_right hBound (Real.rpow_nonneg (abs_nonneg _) _))

theorem holderBound_onReal_one {a b σ : ℝ} (hab : a ≤ b)
    (hσ : 0 ≤ σ) (hσ₁ : σ ≤ 1) (f : LineHolderProfile 1 σ) :
    HolderBound (Icc a b) σ (3 * ‖f‖) (3 * ‖f‖) f.onReal := by
  apply holderBound_of_restrictLineHolder hab hσ hσ₁ f
  calc
    _ ≤ ‖restrictLineHolder hab hσ hσ₁‖ * ‖f‖ := (restrictLineHolder hab hσ hσ₁).le_opNorm f
    _ ≤ _ := mul_le_mul_of_nonneg_right (norm_restrictLineHolder_le hab hσ hσ₁) (norm_nonneg _)

end DropFormation.Manuscript.S05.WindowScreeningAdapter
