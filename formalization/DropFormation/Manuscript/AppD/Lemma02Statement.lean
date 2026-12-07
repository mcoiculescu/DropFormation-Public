import DropFormation.Definitions.LineHolder
import DropFormation.Manuscript.AppC.Lemma04DyadicMultiplier
import DropFormation.Manuscript.AppC.Lemma04HolderInput
import DropFormation.Manuscript.AppD.Lemma01SymbolDerivativeBounds
import DropFormation.Manuscript.AppD.Lemma02PhysicalFrame
import DropFormation.Manuscript.AppF.Lemma03Statement
import DropFormation.Manuscript.S02.Prop01

/-!
# Statement of Lemma D.2 (`famp:freeze`)

Reference manuscript, `reference/manuscript/proof-famp.tex`, lines 66--89.

At any smooth time of a positive normalized Stokes slice satisfying the global
hypotheses of Lemma F.3 (`appf:slice`) and the graded hypothesis (`asm:graded`)
through order 7, choose `M₂` sufficiently large and `ε₀` sufficiently small.
Given any base volume label `s₁` with `z₁ = Z(s₁)`, `H₁ = H(s₁)`, tension ratio
`θ = T / H₁ ∈ (0, 3/2)`, parameter `u = C_D' * w₁` with
`w₁ = C_σ ε min(1, H₁)^ω`, any window width `M_D ∈ [M₂ log(1/u), 2 M₂ log(1/u)]`
with `N = M_D / 16`, and any label `s₂` whose Eulerian displacement
`τ = (Z(s₂) - z₁) / H₁` satisfies `|τ| ≤ N / 8`, the fourth-jet section error
difference is approximated by the frozen cylinder operator `P_θ a₄` up to
`C_D ((1 + M_D)^{p_* + 1} u^5 |τ| + u^7 |τ|^α)`.
-/

set_option autoImplicit false

open MeasureTheory Set
open scoped ContDiff

namespace DropFormation.Manuscript.AppD.Lemma02Statement

open DropFormation.Manuscript.AppC.Lemma04DyadicMultiplier (lineMultiplier)
open DropFormation.Manuscript.AppC.Lemma04HolderInput (realProfileLInf)
open DropFormation.Manuscript.AppD.Lemma01FrequencyBounds (extendedCylinderPsi)
open DropFormation.Manuscript.AppD.Lemma02PhysicalFrame (labelDerivative)
open DropFormation.Manuscript.AppF.Lemma03 (envelope jet naturalDistance)
open DropFormation.Manuscript.AppF.Lemma03Statement (Slice)
open DropFormation.Manuscript.S02.Prop01 (sectionError)

noncomputable section

/-- Smooth-time, inverse-label, F.3 global, and order-7 graded hypotheses at a
single Stokes slice (`proof-famp.tex`, lines 66--89). -/
structure SliceHypotheses {L : ℝ} [Fact (0 < L)] (S : Slice L)
    (α omega κ C C₄ C₅ Cσ ε : ℝ) (Z : ℝ → ℝ) : Prop where
  smoothInf : ContDiff ℝ ∞ (liftCircle L S.h)
  inverseAxial : ∀ s : ℝ, HasDerivAt Z ((liftCircle L S.h (Z s) ^ 2)⁻¹) s
  errorSmooth : ContDiff ℝ 4
    (fun s => sectionError 1 1 (fun _ => S.h) (fun _ => S.v) (fun _ => S.p) (Z s) 0 /
      liftCircle L S.h (Z s))
  tension_ratio : ∀ z : ℝ, 0 < S.tension / liftCircle L S.h z ∧
    S.tension / liftCircle L S.h z < 3 / 2
  first_jet : ∀ z : ℝ, |jet (liftCircle L S.h) 1 z| ≤
    envelope (Cσ * ε) omega (liftCircle L S.h z)
  jets : ∀ z : ℝ, ∀ j : ℕ, 1 ≤ j → j ≤ 4 →
    |jet (liftCircle L S.h) j z| ≤ C * envelope (Cσ * ε) omega (liftCircle L S.h z) ^ j
  fourth_modulus : ∀ x y : ℝ, naturalDistance (liftCircle L S.h) x y ≤ 1 →
    |jet (liftCircle L S.h) 4 x - jet (liftCircle L S.h) 4 y| ≤
      C₄ * envelope (Cσ * ε) omega (liftCircle L S.h x) ^ (4 + α) *
        naturalDistance (liftCircle L S.h) x y ^ α
  graded_jets : ∀ z : ℝ, ∀ j ∈ Icc (1 : ℕ) 7,
    |jet (liftCircle L S.h) j z| ≤
      (C₅ * envelope (Cσ * ε) omega (liftCircle L S.h z)) ^ min (j : ℝ) κ

/-- The freezing estimate `\eqref{famp:freeze-bd}` of Lemma D.2
(`proof-famp.tex`, lines 84--89), with `P_θ a₄` identified via the
distributional cylinder multiplier `-extendedCylinderPsi θ (2 * π * ξ)`. -/
def Conclusion {L : ℝ} [Fact (0 < L)] (S : Slice L) (Z : ℝ → ℝ)
    (α CD' M₂ pstar CD ε Cσ omega : ℝ) : Prop :=
  let H : ℝ → ℝ := fun s => liftCircle L S.h (Z s)
  let e : ℝ → ℝ := fun s =>
    sectionError 1 1 (fun _ => S.h) (fun _ => S.v) (fun _ => S.p) (Z s) 0 / H s
  ∀ (s₁ s₂ : ℝ) (MD : ℝ),
    let z₁ := Z s₁
    let H₁ := H s₁
    let θ := S.tension / H₁
    let u := CD' * envelope (Cσ * ε) omega H₁
    M₂ * Real.log (1 / u) ≤ MD → MD ≤ 2 * M₂ * Real.log (1 / u) →
    let N := MD / 16
    let τ := (Z s₂ - z₁) / H₁
    |τ| ≤ N / 8 →
    ∃ (a₄ : LineHolderProfile 2 α) (Pa₄ : LineHolderProfile 1 α),
      a₄.onReal = (fun x => jet (liftCircle L S.h) 4 (z₁ + H₁ * x)) ∧
      Lp.toTemperedDistribution (realProfileLInf Pa₄.contDiff.continuous Pa₄.abs_apply_le) =
        lineMultiplier (fun ξ : ℝ => -(extendedCylinderPsi θ (2 * Real.pi * ξ) : ℂ))
          (Lp.toTemperedDistribution (realProfileLInf a₄.contDiff.continuous a₄.abs_apply_le)) ∧
      |H₁ * ((((labelDerivative H)^[4]) e) s₁ / H s₁ -
          (((labelDerivative H)^[4]) e) s₂ / H s₂) -
        (Pa₄.onReal 0 - Pa₄.onReal τ)| ≤
        CD * ((1 + MD) ^ (pstar + 1) * u ^ (5 : ℝ) * |τ| + u ^ (7 : ℝ) * |τ| ^ α)

/-- Lemma D.2 (`famp:freeze`), `reference/manuscript/proof-famp.tex`, lines 80--89. -/
def statement : Prop :=
  ∀ {α omega κ C C₄ C₅ Cσ : ℝ},
    0 < α → α < 1 → 0 < omega → omega < 1 → 4 + α ≤ κ →
    1 ≤ C → 0 ≤ C₄ → 1 ≤ C₅ → 0 < Cσ →
    ∃ CD' ≥ (1 : ℝ), ∃ M₂ ≥ (1 : ℝ), ∃ pstar ≥ (0 : ℝ), ∃ CD > (0 : ℝ), ∃ ε₀ > (0 : ℝ),
      ∀ {L : ℝ} [Fact (0 < L)] (S : Slice L) (Z : ℝ → ℝ) {ε : ℝ},
        0 < ε → ε ≤ ε₀ → SliceHypotheses S α omega κ C C₄ C₅ Cσ ε Z →
        Conclusion S Z α CD' M₂ pstar CD ε Cσ omega

end

end DropFormation.Manuscript.AppD.Lemma02Statement
