import DropFormation.Definitions.Stokes
import DropFormation.Manuscript.S02.Prop01
import DropFormation.Manuscript.S05.Prop01ClosureComparison
import DropFormation.Manuscript.S05.Prop01Rate

/-!
# Proposition 5.1 statement

Formal statement of Proposition 5.1 (`\label{red:local-closure}`) from
`reference/manuscript/stokes-estimates.tex`, lines 30--42 (using the notation of
lines 3--29, the normalized Stokes problem `\eqref{eq:stokes}` with
`η = γ = 1` from `reference/manuscript/reduction.tex`, lines 9--13, and the
screened-energy rate constant `μC` of `\eqref{el:sv-energy}` defined in
`DropFormation.Manuscript.S05.Prop01Rate`).
-/

namespace DropFormation.Manuscript.S05.Prop01Statement

open Set
open DropFormation.Manuscript.AppF.Lemma04ClosureBounds
open DropFormation.Manuscript.S05.Prop01ClosureComparison
open DropFormation.Manuscript.S05.Prop01JetIdentities
open DropFormation.Manuscript.S05.Prop01JetScale
open DropFormation.Manuscript.S05.Prop01Rate (μC)

/-- Instantaneous normalized axial tension `T = F / π` from `\eqref{red:error}`
at `η = γ = 1`. -/
noncomputable def stokesTension {L : ℝ} (h : AddCircle L → ℝ)
    (u : Velocity L) (p : Pressure L) : ℝ :=
  S02.Prop01.tension 1 1 (fun _ => h) (fun _ => u) (fun _ => p) 0

/-- Instantaneous closure error `E = T - h - 3 h² ∂_z v̄` from `\eqref{red:error}`
at `η = γ = 1`. -/
noncomputable def stokesSectionError {L : ℝ} (h : AddCircle L → ℝ)
    (u : Velocity L) (p : Pressure L) (z : ℝ) : ℝ :=
  S02.Prop01.sectionError 1 1 (fun _ => h) (fun _ => u) (fun _ => p) z 0

/-- Proposition 5.1 (`red:local-closure`, `reference/manuscript/stokes-estimates.tex`
lines 30--42): local closure remainder bounds and concentric half-interval fourth-order
Hölder increment for a positive periodic classical Stokes solution normalized by `η = γ = 1`. -/
def statement : Prop :=
  ∀ {ν α₅ μ : ℝ}, 4 < ν → ν < 5 → 0 < α₅ → α₅ < 1 → 0 < μ → μ ≤ μC →
    ∃ C > 0, ∃ δ₀ > 0,
      ∀ {L : ℝ} (hL : 0 < L) {h : AddCircle L → ℝ} {u : Velocity L} {p : Pressure L} {z₀ : ℝ},
          letI : Fact (0 < L) := ⟨hL⟩
          let hl := liftCircle L h
          let T := stokesTension h u p
          let E := stokesSectionError h u p
          (∀ z : AddCircle L, 0 < h z) →
          ContDiff ℝ 6 hl →
          ContDiffOn ℝ 10 hl (Icc (z₀ - hl z₀) (z₀ + hl z₀)) →
          ClassicalStokes 1 1 h u p →
          (∀ z : ℝ, jetScale ν 6 (fun k => jet hl k z) ≤ δ₀) →
          (∀ z ∈ Icc (z₀ - hl z₀) (z₀ + hl z₀),
            jetScale ν 10 (fun k => jet hl k z) ≤ δ₀) →
          ContDiffOn ℝ 4 (normalizedRemainder hl E T) (halfSlab hl z₀) ∧
          RemainderPointwise hl E T μ ν C z₀ ∧
          RemainderHolder hl E T μ ν α₅ C z₀

end DropFormation.Manuscript.S05.Prop01Statement
