import DropFormation.Manuscript.S05.Theorem02FirstContact

/-!
# Statement of Theorem 5.2 (Derivatives on moving windows)

Reference manuscript, `reference/manuscript/stokes-estimates.tex`, lines 65–95
(`\label{win:statement}`), with the window frame `\eqref{red:window}` and the
strain bound `\eqref{red:window-energy}` of lines 52–64.

The evolution and the window hypotheses at every centre are collected in
`Theorem02FirstContact.WindowFamily L α A K KE BD M₂`:

* `h : ℝ → HolderProfile L 10 α`, continuous on `[0, t_b]`: the positive
  periodic profile with `h ∈ C([0,t_b]; C^{10+α})`;
* `smooth_positive_time`, `stokes`, `kinematic`: a classical periodic Stokes
  evolution (normalized `η = γ = 1`), smooth at positive times;
* `u`: the positive continuous scale given to each centre (periodic in the
  axial variable, since centres lie on the periodic profile);
* `windows`: at every centre `(z₀,t₀)`, including `t₀ = 0`, the
  characteristic `Z' = v̄(Z,t)` through it and a width `M` such that, in the
  frame `ζ = (z - Z)/h₀`, `τ = (t-t₀)/h₀`, `b = h/h₀` on
  `|ζ| ≤ M`, `-min(1,t₀/h₀) ≤ τ ≤ 0`:
  `M₂ log(1/ε) ≤ M ≤ 2 M₂ log(1/ε)`, `A⁻¹ε ≤ u ≤ Aε`, (D1)–(D4), and, when
  `t₀ < h₀`, the initial bound `\eqref{win:data:initial}` for `5 ≤ j ≤ 11`
  (`Theorem02WindowHypotheses.WindowData`).

The hypothesis `ε = u(z₀,t₀) ≤ ε₀` at every centre is `F.scalesAtMost ε₀`.
The order of quantifiers records that `M₂` and `C` depend only on
`α, A, K, B_D`, and only `ε₀` depends on `K_E`.
-/

namespace DropFormation.Manuscript.S05.Theorem02Statement

open Set
open Theorem02FirstContact Theorem02WindowHypotheses Theorem02InductionQuantity

/-- Theorem 5.2: the derivative output `\eqref{red:window-output}`,
`|∂_ζ^j b(0,0)| = |a_j(z₀,t₀)| ≤ C ε^{min(j,4+α)}` for `1 ≤ j ≤ 10`. -/
def statement : Prop :=
  ∀ α : ℝ, 0 < α → α < 1 →
  ∀ A K BD : ℝ, 1 ≤ A → 1 ≤ K → 1 ≤ BD →
    ∃ M₂ > (0 : ℝ), ∃ C > (0 : ℝ), ∀ KE ≥ (1 : ℝ), ∃ ε₀ > (0 : ℝ),
      ∀ (L : ℝ) (F : WindowFamily L α A K KE BD M₂), F.scalesAtMost ε₀ →
        ∀ t ∈ Icc 0 F.tb, ∀ z : ℝ, ∀ j : ℕ, 1 ≤ j → j ≤ 10 →
          |iteratedDeriv j (centerChart (graphLift F.h) t z) 0| =
              |AppF.Lemma03.jet (graphLift F.h t) j z| ∧
            |iteratedDeriv j (centerChart (graphLift F.h) t z) 0| ≤
              C * (F.u t z) ^ min (j : ℝ) (4 + α)

end DropFormation.Manuscript.S05.Theorem02Statement
