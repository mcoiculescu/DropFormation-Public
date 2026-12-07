import DropFormation.Definitions.Evolution
import DropFormation.Manuscript.AppF.Lemma03
import DropFormation.Manuscript.AppF.Lemma05BootstrapPeriod
import DropFormation.Manuscript.S02.Prop01
import DropFormation.Manuscript.S03.Prop01
import DropFormation.Manuscript.S08.BootstrapContinuation

/-!
# Statement of Lemma F.4 (Recovery of the closure bounds)

Reference manuscript: `reference/manuscript/proof-bootstrap-support.tex`, lines 179–192
(`\label{boot:closure-recovery}`).

This file provides the named predicates `ClosureEstimates`, `ForcingEnvelope`,
`RemainderHolder`, `Setting`, `conclusion`, and `statement` in normalized units
`η = γ = 1` without importing `S08/Prop01Bootstrap` or `S08/Prop01Statement`.
-/

namespace DropFormation.Manuscript.AppF.Lemma04Statement

open Set
open DropFormation.Manuscript.S02.Prop01 (VolumeLabelReduction sectionError tension)
open DropFormation.Manuscript.S03.Prop01 (deltaZero)
open DropFormation.Manuscript.AppF.Lemma03 (envelope jet naturalDistance)
open DropFormation.Manuscript.AppF.Lemma05BootstrapPeriod
  (labelHeight labelError labelRemainder labelJet)
open DropFormation.Manuscript.S08.BootstrapContinuation (lifespan)

noncomputable section

/-- `ω = 3 - δ₀`. -/
abbrev omega : ℝ := 3 - deltaZero

/-- The Hölder exponent `α_* = 1/2`. -/
abbrev alphaStar : ℝ := 1 / 2

/-- `κ = 4 + α_* = 9/2`. -/
abbrev kappa : ℝ := 4 + alphaStar

/-- The local scale `w = C_σ ε min(1, H)^ω` of Lemma F.2 (`boot:envelope`). -/
def localScale (Cσ ε H : ℝ) : ℝ := envelope (Cσ * ε) omega H

/-- The natural label derivative `D = H³ ∂_s`. -/
def naturalDerivative (H f : ℝ → ℝ) : ℝ → ℝ := fun s => H s ^ 3 * deriv f s

/-- `L_j f = H^{3j} ∂_s^j f`. -/
def labelOperator (j : ℕ) (H f : ℝ → ℝ) : ℝ → ℝ := fun s => H s ^ (3 * j) * iteratedDeriv j f s

/-- The graded jet estimate `asm:graded` (`proof-bootstrap-support.tex` line 184):
`s_{κ,10} ≤ C₅ w`, where `s_{κ,10} = max_{1 ≤ j ≤ 10} |a_j|^{1/min(j,κ)}`. -/
def GradedJets (C₅ Cσ ε : ℝ) (H : ℝ → ℝ) (a : ℕ → ℝ → ℝ) : Prop :=
  ∀ s : ℝ, ∀ j ∈ Icc (1 : ℕ) 10,
    |a j s| ^ (1 / min (j : ℝ) kappa) ≤ C₅ * localScale Cσ ε (H s)

/-- The pointwise closure estimate `boot:point` (`proof-bootstrap-support.tex` line 185):
`|e| ≤ C_{R0} (1 + sup |T/H|) w² ≤ 0.0025`, with `e = E/H`. -/
def PointClosure (CR0 Cσ ε T : ℝ) (H E : ℝ → ℝ) : Prop :=
  ∀ s : ℝ,
    |E s / H s| ≤ CR0 * (1 + sSup (range fun s' => |T / H s'|)) * localScale Cσ ε (H s) ^ 2 ∧
    CR0 * (1 + sSup (range fun s' => |T / H s'|)) * localScale Cσ ε (H s) ^ 2 ≤ 0.0025

/-- The remainder estimate `boot:r` (`proof-bootstrap-support.tex` line 186):
`|L_j r| + |D^j r| ≤ Ψ_R w^{min(4+j,κ)}` for `0 ≤ j ≤ 4`, with `r = R/H`. -/
def RemainderClosure (ΨR Cσ ε : ℝ) (H R : ℝ → ℝ) : Prop :=
  ∀ s : ℝ, ∀ j ∈ Icc (0 : ℕ) 4,
    |labelOperator j H (fun x => R x / H x) s| +
        |(naturalDerivative H)^[j] (fun x => R x / H x) s| ≤
      ΨR * localScale Cσ ε (H s) ^ min (4 + (j : ℝ)) kappa

/-- The graded jet and Stokes closure estimates (`asm:graded`, `boot:point`, `boot:r`)
at a single time slice. -/
def ClosureEstimates (C₅ CR0 ΨR Cσ ε T : ℝ) (H E R : ℝ → ℝ) (a : ℕ → ℝ → ℝ) : Prop :=
  GradedJets C₅ Cσ ε H a ∧ PointClosure CR0 Cσ ε T H E ∧ RemainderClosure ΨR Cσ ε H R

/-- The forcing-envelope bound `sup:forcing-env` (`proof-bootstrap-support.tex` line 187):
`|L_j e| + |D^j e| ≤ C_e w^{min(2+j,κ)}` for `0 ≤ j ≤ 4`, with `e = E/H`. -/
def ForcingEnvelope (Ce Cσ ε : ℝ) (H E : ℝ → ℝ) : Prop :=
  ∀ s : ℝ, ∀ j ∈ Icc (0 : ℕ) 4,
    |labelOperator j H (fun x => E x / H x) s| +
        |(naturalDerivative H)^[j] (fun x => E x / H x) s| ≤
      Ce * localScale Cσ ε (H s) ^ min (2 + (j : ℝ)) kappa

/-- Local natural `α_*`-Hölder seminorm bound on the fourth label derivative of `r = R/H`,
scaled by central `H^{12}` (`proof-bootstrap-support.tex`, lines 190–191). -/
def RemainderHolder (ΨR Cσ ε : ℝ) (h H R Z : ℝ → ℝ) : Prop :=
  ∀ s₀ s₁ s₂ : ℝ,
    |Z s₁ - Z s₀| < H s₀ / 2 → |Z s₂ - Z s₀| < H s₀ / 2 →
    |H s₀ ^ (12 : ℕ) * (iteratedDeriv 4 (fun s => R s / H s) s₂ -
        iteratedDeriv 4 (fun s => R s / H s) s₁)| ≤
      ΨR * localScale Cσ ε (H s₀) ^ kappa * naturalDistance h (Z s₁) (Z s₂) ^ alphaStar

/-- Standing data and hypotheses of Lemma F.4 (`boot:closure-recovery`, lines 179–191):
a normalized (`η = γ = 1`) positive periodic Stokes evolution from an initial datum in
`c^{10, α_*} ∩ C^{11}` satisfying the volume-label reduction, the initial jet bounds
`\eqref{boot:data-jets}` (`5 ≤ j ≤ 11`), the tension and scalar bounds `0 < T/h < 3/2` and
`|e| ≤ 3/200` on `[0, tb]`, and the envelope bounds `\eqref{boot:eone}` and `\eqref{boot:efour}`
from Lemma F.2. -/
structure Setting (L : ℝ) [Fact (0 < L)] (Bd C₄ Cσ : ℝ) where
  tb : ℝ
  ε : ℝ
  hε : 0 < ε
  T : WithTop ℝ
  tb_mem : tb ∈ lifespan T
  h₀ : LittleHolder L 10 alphaStar
  h : ℝ → AddCircle L → ℝ
  u : ℝ → Velocity L
  π : ℝ → Pressure L
  A : ℝ → ℝ → ℝ
  Z : ℝ → ℝ → ℝ
  initial : h 0 = h₀
  initial_smooth : ContDiff ℝ 11 (liftCircle L (h 0))
  positive : ∀ t ∈ lifespan T, ∀ z : AddCircle L, 0 < h t z
  regularity : HasGraphTimeRegularity (lifespan T) alphaStar h
  stokes : ∀ t ∈ lifespan T, ClassicalStokes 1 1 (h t) (u t) (π t)
  kinematic : KinematicOn (lifespan T) h u
  hRed : VolumeLabelReduction 1 1 (lifespan T) 0 h u π A Z
  tension_ratio : ∀ t ∈ Icc 0 tb, ∀ z : ℝ,
    0 < tension 1 1 h u π t / liftCircle L (h t) z ∧
      tension 1 1 h u π t / liftCircle L (h t) z < 3 / 2
  error_small : ∀ t ∈ Icc 0 tb, ∀ z : ℝ,
    |sectionError 1 1 h u π z t / liftCircle L (h t) z| ≤ 3 / 200
  envelope_jets : ∀ t ∈ Icc 0 tb, ∀ z : ℝ, ∀ j ∈ Icc (1 : ℕ) 4,
    |jet (liftCircle L (h t)) j z| ≤ localScale Cσ ε (liftCircle L (h t) z) ^ j
  envelope_holder : ∀ t ∈ Icc 0 tb, ∀ x y : ℝ,
    naturalDistance (liftCircle L (h t)) x y ≤ 1 →
    |jet (liftCircle L (h t)) 4 x - jet (liftCircle L (h t)) 4 y| ≤
      C₄ * localScale Cσ ε (liftCircle L (h t) x) ^ kappa *
        naturalDistance (liftCircle L (h t)) x y ^ alphaStar
  initial_jets : ∀ z : ℝ, ∀ j ∈ Icc (5 : ℕ) 11,
    |jet (liftCircle L (h 0)) j z| ≤
      Bd * envelope ε omega (liftCircle L (h 0) z) ^ (if j ≤ 5 then (j : ℝ) else kappa)

/-- All conclusions of Lemma F.4 across `[0, S.tb]` (`proof-bootstrap-support.tex`,
lines 183–191). -/
def conclusion {L Bd C₄ Cσ : ℝ} [Fact (0 < L)] (C₅ CR0 ΨR Ce : ℝ)
    (S : Setting L Bd C₄ Cσ) : Prop :=
  ∀ t ∈ Icc 0 S.tb,
    ClosureEstimates C₅ CR0 ΨR Cσ S.ε (tension 1 1 S.h S.u S.π t) (labelHeight S.h S.Z t)
        (labelError 1 1 S.h S.u S.π S.Z t) (labelRemainder S.h S.u S.π S.Z t)
        (fun j => labelJet S.h S.Z t j) ∧
      ForcingEnvelope Ce Cσ S.ε (labelHeight S.h S.Z t) (labelError 1 1 S.h S.u S.π S.Z t) ∧
      RemainderHolder ΨR Cσ S.ε (liftCircle L (S.h t)) (labelHeight S.h S.Z t)
        (labelRemainder S.h S.u S.π S.Z t) (fun s => S.Z s t)

/-- Lemma F.4 (`boot:closure-recovery`, `reference/manuscript/proof-bootstrap-support.tex`,
lines 179–192): closure, graded-jet, forcing-envelope, and fourth-order remainder
Hölder bounds recovered on `[0, tb]`, with `C₅, C_{R0}, Ψ_R, C_e` depending only on
`B_d, C₄` and `ε₀` depending only on `B_d, C₄, C_σ`. -/
def statement : Prop :=
  ∀ {Bd C₄ : ℝ}, 0 ≤ Bd → 0 ≤ C₄ →
    ∃ C₅ CR0 ΨR Ce : ℝ, 1 ≤ C₅ ∧ 0 < CR0 ∧ 0 < ΨR ∧ 0 < Ce ∧
      ∀ {Cσ : ℝ}, 1 ≤ Cσ → ∃ ε₀ > (0 : ℝ),
        ∀ {L : ℝ} (hL : 0 < L),
          letI : Fact (0 < L) := ⟨hL⟩
          ∀ (S : Setting L Bd C₄ Cσ), S.ε ≤ ε₀ → conclusion C₅ CR0 ΨR Ce S

end

end DropFormation.Manuscript.AppF.Lemma04Statement
