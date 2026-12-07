import DropFormation.Definitions.Evolution
import DropFormation.Manuscript.S07.Prop01AxialDerivative
import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Topology.ContinuousMap.Compact

/-!
# Statement of Proposition 7.1

Lean encoding of `hier:lwp` (`reference/manuscript/proof-evolution.tex`,
lines 3–13): local well-posedness, unique maximal positive solution,
local analytic dependence on the initial datum, common lifetimes on
compact sets of data, positive-time smoothness, and higher-order
persistence in `C_t c^{j+3,ν} ∩ C_t^1 c^{j+2,ν}`.
-/

namespace DropFormation.Manuscript.S07.Prop01Statement

open Set
open DropFormation.Manuscript.S07.Prop01AxialDerivative

noncomputable section

/-- Continuity in `c^{j+3,α}` and continuous differentiability in `c^{j+2,α}` on `times`. -/
def HasHigherGraphTimeRegularity {L : ℝ} [Fact (0 < L)] (times : Set ℝ)
    (j : ℕ) (α : ℝ) (h : ℝ → AddCircle L → ℝ) : Prop :=
  ∃ (valuesHi : ℝ → LittleHolder L (j + 3) α)
    (valuesLo derivativeLo : ℝ → LittleHolder L (j + 2) α),
    ContinuousOn valuesHi times ∧ ContinuousOn valuesLo times ∧
      ContinuousOn derivativeLo times ∧
      (∀ t ∈ times, (fun z ↦ valuesHi t z) = h t ∧ (fun z ↦ valuesLo t z) = h t) ∧
      ∀ t ∈ times, HasDerivWithinAt valuesLo (derivativeLo t) times t

/-- A positive evolution with maximal lifetime `T : WithTop ℝ` (`0 < T`):
every positive evolution from the same datum has lifetime at most `T` and
agrees with `h` on its existence interval. -/
def IsUniqueMaximalPositiveEvolution {L : ℝ} [Fact (0 < L)] (η γ ν : ℝ)
    (T : WithTop ℝ) (h₀ : AddCircle L → ℝ) (h : ℝ → AddCircle L → ℝ) : Prop :=
  (0 : WithTop ℝ) < T ∧
  (∀ S : ℝ, 0 < S → (S : WithTop ℝ) ≤ T → IsPositiveStokesEvolution η γ ν S h₀ h) ∧
  (∀ S : ℝ, 0 < S → ∀ g : ℝ → AddCircle L → ℝ,
    IsPositiveStokesEvolution η γ ν S h₀ g →
    (S : WithTop ℝ) ≤ T ∧ EqOn g h (Ico 0 S))

/-- Statement of Proposition 7.1 (`hier:lwp`, `reference/manuscript/proof-evolution.tex`,
lines 3–13).

Standing assumptions: `0 < L`, `0 < η`, `0 < γ`.
Hypotheses: `0 < ν < 1`, positive `h₀ ∈ c^{3,ν}(𝕋_L)`.
Conclusions:
1. Unique maximal positive solution `(T, h)` in `C_t c^{3,ν} ∩ C_t^1 c^{2,ν}`
   (covering both finite `T` and global `T = ⊤`).
2. Local analytic dependence on `h₀`: near each positive datum `h₀`, there is
   `T₀ > 0`, an open neighborhood `U` of positive data, and maps `S, dS` analytic
   at `h₀` valued in `C([0, T₀]; c^{3,ν})` and `C([0, T₀]; c^{2,ν})` giving the
   solution and its `c^{2,ν}` time derivative for every `g ∈ U`.
3. Common lifetimes on compact sets of positive data in `c^{3,ν}`.
4. Smoothness of `h` at positive times `(t, z) ∈ (0, T) × ℝ`.
5. For every `j : ℕ`, a positive datum in `c^{j+3,ν}` gives a solution in
   `C_t c^{j+3,ν} ∩ C_t^1 c^{j+2,ν}` on its maximal positive interval. -/
def statement : Prop :=
  ∀ (L : ℝ) [Fact (0 < L)] (η γ : ℝ), 0 < η → 0 < γ →
    ∀ (ν : ℝ) (hν₀ : 0 < ν) (hν₁ : ν < 1),
      (∀ (h₀ : LittleHolder L 3 ν), (∀ z, 0 < h₀ z) →
        ∃ (T : WithTop ℝ) (h : ℝ → AddCircle L → ℝ),
          IsUniqueMaximalPositiveEvolution η γ ν T (fun z ↦ h₀ z) h ∧
          ContDiffOn ℝ (↑(⊤ : ℕ∞)) (fun tz : ℝ × ℝ ↦ liftCircle L (h tz.1) tz.2)
            {tz : ℝ × ℝ | 0 < tz.1 ∧ (tz.1 : WithTop ℝ) < T}) ∧
      (∀ (h₀ : LittleHolder L 3 ν), (∀ z, 0 < h₀ z) →
        ∃ (T₀ : ℝ) (hT₀ : 0 < T₀) (U : Set (LittleHolder L 3 ν))
          (S : LittleHolder L 3 ν → C(Icc (0 : ℝ) T₀, LittleHolder L 3 ν))
          (dS : LittleHolder L 3 ν → C(Icc (0 : ℝ) T₀, LittleHolder L 2 ν)),
          IsOpen U ∧ h₀ ∈ U ∧ AnalyticAt ℝ S h₀ ∧ AnalyticAt ℝ dS h₀ ∧
          ∀ g ∈ U, (∀ z, 0 < g z) ∧
            ∃ (T₁ : ℝ) (w : ℝ → AddCircle L → ℝ), T₀ < T₁ ∧
              IsPositiveStokesEvolution η γ ν T₁ (fun z ↦ g z) w ∧
              (∀ t : Icc (0 : ℝ) T₀, (fun z ↦ S g t z) = w t) ∧
              ∀ t : Icc (0 : ℝ) T₀,
                HasDerivWithinAt
                  (fun r ↦ lowerAxialOrder (Fact.out : 0 < L) hν₀.le hν₁.le
                    (IccExtend hT₀.le (S g) r))
                  (dS g t) (Icc 0 T₀) (t : ℝ)) ∧
      (∀ (K : Set (LittleHolder L 3 ν)), IsCompact K → (∀ g ∈ K, ∀ z, 0 < g z) →
        ∃ T₀ : ℝ, 0 < T₀ ∧ ∀ g ∈ K,
          ∃ w : ℝ → AddCircle L → ℝ, IsPositiveStokesEvolution η γ ν T₀ (fun z ↦ g z) w) ∧
      (∀ (j : ℕ) (h₀ : LittleHolder L (j + 3) ν), (∀ z, 0 < h₀ z) →
        ∃ (T : WithTop ℝ) (h : ℝ → AddCircle L → ℝ),
          IsUniqueMaximalPositiveEvolution η γ ν T (fun z ↦ h₀ z) h ∧
          HasHigherGraphTimeRegularity {t : ℝ | 0 ≤ t ∧ (t : WithTop ℝ) < T} j ν h)

end

end DropFormation.Manuscript.S07.Prop01Statement
