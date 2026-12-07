import DropFormation.Manuscript.AppF.Lemma04Statement
import DropFormation.Manuscript.AppF.Lemma05Statement
import DropFormation.Manuscript.AppF.Prop01
import DropFormation.Manuscript.AppF.Lemma03
import DropFormation.Manuscript.AppF.Lemma05BootstrapFields
import DropFormation.Manuscript.S08.BootstrapScalarParameters
import DropFormation.Manuscript.S08.BootstrapCoreSources

/-!
# The bootstrap setting of §8.1 (Proposition 8.1)

This file records the objects of `reference/manuscript/proof-bootstrap.tex`,
lines 1–63 (Section `hier:neck`, "The bootstrap inequalities"), in the
normalization `γ = η = 1`:

* the fixed neck `𝒵`, the closed initial sublevel arc at height `b = c₀`
  (lines 11–12), and its regularity on a bootstrap interval: a unique,
  interior, nondegenerate minimum with `H_s` of strict sign on either side
  (lines 13–14);
* the targets of `boot:bounds-scalar`, `boot:bounds-neck`,
  `boot:bounds-global`, `hier:natural` (lines 27–63), as a
  `BootstrapContinuationAssembly.Parameters`, with the fixed numbers
  `μ` (Lemma 4.1), `η₀ = 3/200`, `a = 3δ₀/20` (similarity.tex line 163),
  `γ₀`, `κ_T = 2γ_c`, `γ_c = ωχ` (line 23);
* the provisional bounds (with doubled targets) and the improved bounds of
  Proposition 8.1 (with undoubled targets), and
* the graded jet and closure estimates `asm:graded`, `boot:point`,
  `boot:r` (proof-bootstrap-support.tex lines 184–186), which are item 1 of
  Proposition 8.1.

The physical fields (`σ, p, e, M₁, H, a_j`, the signed endpoints, the
signed inverse and the normalized height) are those of
`AppF.Lemma05BootstrapFields.physicalFields`.

The predicate `ClosureEstimates` is a private copy of the conclusion of
Lemma F.4; it will be replaced by the definition in
`AppF/Lemma04Statement.lean` once that file exists.
-/

noncomputable section

namespace DropFormation.Manuscript.S08.Prop01Bootstrap

open Set
open S03.Prop01 (deltaZero two_lt_deltaZero)
open AppF.Lemma05BootstrapPeriod (labelHeight labelError labelRemainder labelJet)
open S06.Prop01Tension (labelBracket)
open BootstrapContinuationAssembly (Parameters Fields)
open BootstrapContinuationScalar (modulationIntegral)
open BootstrapContinuationPair (naturalPairQuotient)

export AppF.Lemma04Statement (omega alphaStar kappa localScale naturalDerivative
  labelOperator GradedJets PointClosure RemainderClosure ClosureEstimates)
export AppF.Lemma05Statement (RegularNeck)

/-- The exponent `q = 4ω - δ₀α_*` of `hier:natural`. -/
abbrev pairExponent : ℝ := 4 * omega - deltaZero * alphaStar

/-- The fixed neck `𝒵 = [a, b]`: the closed initial sublevel arc at height `c₀`
inside the real label lift `[origin, origin + period]`. -/
structure IsInitialSublevelNeck (H₀ : ℝ → ℝ) (c₀ origin period a b : ℝ) : Prop where
  order : a < b
  inLift : Icc a b ⊆ Icc origin (origin + period)
  leftEnd : H₀ a = c₀
  rightEnd : H₀ b = c₀
  inside : ∀ s ∈ Ioo a b, H₀ s < c₀
  outside : ∀ s ∈ Icc origin (origin + period) \ Icc a b, c₀ ≤ H₀ s

/-- The central derivative target `x_* = 4(1 + 12f''(0)² + max_{j=3,4}‖f^{(j)}‖_{∞,[-1,1]})`
(proof-hierarchy.tex line 41). -/
def xStarTarget : ℝ :=
  BootstrapCoreSources.target BootstrapCoreSources.selectedCurvature
    BootstrapCoreSources.selectedReferenceJetNorm

/-- The targets of §8.1 as continuation parameters. `η₀ = 3/200`, `a = 3δ₀/20`,
`γ₀` the linear rate, `κ_T = 2γ_c`, `μ` the weight of Lemma 4.1, and
`Λ_c = ζ_c/16` (proof-hierarchy.tex line 9). -/
def targets (ηp εM Λbar ζc V xStar ε B K : ℝ) : Parameters where
  ηp := ηp
  μ := S04.Prop02Selected.weight
  η₀ := 3 / 200
  εM := εM
  κT := 2 * BootstrapNeckDecay.gammaC
  γ₀ := Similarity.responseRate deltaZero
  a₀ := 3 * deltaZero / 20
  Λbar := Λbar
  cutoff := ζc / 16
  radius := ζc
  V := V
  xStar := xStar
  ε := ε
  δ := deltaZero
  B := B
  pairTarget := K

theorem targets_delta (ηp εM Λbar ζc V xStar ε B K : ℝ) :
    2 < (targets ηp εM Λbar ζc V xStar ε B K).δ := two_lt_deltaZero

/-- The endpoint forcing budget `a_W` of `sim:edge` for the relaxed slope
interval `[1/4, 4]`, `ε_W = ε_M`, `κ = κ_T`, `θ = θ_W` and `L_b = Λ̄`. -/
def endpointBudget (εM Λbar : ℝ) : ℝ :=
  S04.Prop02Edges.endpointForcingBudget (1 / 4) 4 εM εM (2 * BootstrapNeckDecay.gammaC)
    BootstrapScalarParameters.thetaW (Similarity.responseRate deltaZero) (3 * deltaZero / 20) Λbar

/-- The factor `Θ = (1 + 𝒦_μ)/2 < 1` of Proposition 4.2. -/
def theta : ℝ := (1 + S04.Prop02Selected.gain) / 2

/-- Item 2 of Proposition 8.1 at one time: the first, third and fourth bounds of
`boot:bounds-scalar` improved by `Θ`, `1 - e^{-κ_Tσ}` and `e^{a_W - 1} < 1`,
and `|M₀| + |M₁| ≤ ε_M e^{-κ_Tσ}`. -/
def ScalarImprovement {X : Type*} (P : Parameters) (C : Fields X) (M₀ M₁phys : ℝ → ℝ) (t : ℝ) : Prop :=
  |C.p t| ≤ theta * (P.ηp * Real.exp (-P.μ * C.σ t)) ∧
    modulationIntegral C.M₁ (C.σ t) ≤ (1 - Real.exp (-P.κT * C.σ t)) * (P.εM / P.κT) ∧
    endpointBudget P.εM P.Λbar < 1 ∧
    C.Λhat t ≤ Real.exp (endpointBudget P.εM P.Λbar - 1) *
      (Real.exp (P.γ₀ * C.σ t + P.a₀ + 1) * P.Λbar) ∧
    |M₀ t| + |M₁phys t| ≤ P.εM * Real.exp (-P.κT * C.σ t)

/-- Item 3 of Proposition 8.1 at one time: the neck bounds with the improved
slope interval `[1/2, 2]` and undoubled targets `V`, `x_*`, and the
whole-period bounds with undoubled targets `B`, `𝒦`. -/
def ImprovedBounds {X : Type*} [MetricSpace X] (P : Parameters) (C : Fields X) (t : ℝ) : Prop :=
  (∀ y ∈ Icc (C.left t) (C.right t), 1 / 2 ≤ C.Sjet 1 (t, y) ∧ C.Sjet 1 (t, y) ≤ 2) ∧
    (∀ j ∈ Icc (2 : ℕ) 4, ∀ y ∈ Icc (C.left t) (C.right t), P.cutoff ≤ |y| →
      |C.Sjet j (t, y)| ≤ P.V * labelBracket y ^ (1 - (j : ℝ))) ∧
    (∀ j ∈ Icc (3 : ℕ) 4, ∀ z ∈ Icc (-P.radius) P.radius, |C.Xjet j (t, z)| ≤ P.xStar) ∧
    (∀ j ∈ Icc (1 : ℕ) 4, ∀ s, |C.a t j s| ≤ P.B * P.ε ^ j) ∧
    ∀ x y, naturalPairQuotient P.ε kappa (4 * (3 - P.δ) - P.δ / 2) alphaStar
      (C.H t) (C.a t 4) x y ≤ P.pairTarget

end DropFormation.Manuscript.S08.Prop01Bootstrap
