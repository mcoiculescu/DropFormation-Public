import DropFormation.Manuscript.AppC.WindowSetting
import DropFormation.Manuscript.S05.Theorem02FirstContact

/-!
# Statement of Lemma C.6 (comparison at fixed axial force)

Reference manuscript, `reference/manuscript/proof-window.tex`, lines 198–216
(`\label{win:lin:localization}`), in the window coordinates of
`stokes-estimates.tex`, lines 52–64 (`\eqref{red:window}`), under the window
conditions (D1)–(D4) of Theorem 5.2 (`stokes-estimates.tex`, lines 75–83).

The evolution is the positive periodic Stokes evolution of Theorem 5.2
(`StokesEvolution`, the same fields as `Theorem02FirstContact.WindowFamily`).
At one centre `(z₀,t₀)` with characteristic `Z` (normalized time), width `M`
and parameter `ε > 0`, `CentreWindow` collects (D1)–(D4) on
`|ζ| ≤ M`, `-min(1,t₀/h₀) ≤ τ ≤ 0`, encoded exactly as in
`Theorem02WindowHypotheses.WindowData` with `u(z₀,t₀)` replaced by `ε`.

At a window time `s`, with `b = b(·,s)`, `R = b(0,s)`, `T̃ = T̃(s)`,
`b♯ = R + χ_M(b - R)` (`Lemma06Cutoff.localizedRadius`, the fixed cutoff
`χ = windowBump` supported in `(-1,1)` and equal to one on `[-1/2,1/2]`),
`u♯` the capillary velocity of `b♯` at force `πT̃`
(`WindowSetting.fixedForceVelocity`, central section mean zero), `ũ` the window
velocity (central section mean zero by the choice of frame) and `d = ũ - u♯`:

* `\eqref{win:lin:remeq}`: on `|ζ| ≤ M/4`, `b_s = G_fr(b♯) + Rem`,
  `Rem = (d_r - b' d_z)|_{r=b}`;
* `\eqref{win:lin:rem}`: for `4 ≤ m ≤ 9`, `0 < σ ≤ α`, `0 < ρ ≤ M/4 - 5`, if
  `‖b‖_{C^{m+1+σ}([-ρ-4,ρ+4])} ≤ L` then
  `‖Rem, m_d‖_{C^{m+σ}([-ρ,ρ])} ≤ C_{m,σ}(L)(1+K)(1+K_E)M^{7/2}e^{-c₁M}ε`,
  `c₁ = log(1/θ)/48`, with `θ ∈ (0,1)` the absolute constant of Lemma C.2.

A bound `‖f‖_{C^{k+σ}(I)} ≤ Q` is encoded by `HolderNormLe I k σ Q f`:
`f ∈ C^k(I)`, each derivative of order `≤ k` is bounded by `Q` on `I`, and the
`k`-th derivative has `σ`-Hölder constant `Q` on `I`. This is equivalent to the
norm bound up to the factor `k + 2`, which the constants absorb.
-/

namespace DropFormation.Manuscript.AppC.Lemma06Statement

open MeasureTheory Set
open S05.Theorem02FirstContact S05.Theorem02InductionQuantity S05.Theorem02WindowHypotheses
open WindowSetting

noncomputable section

/-- `‖f‖_{C^{k+σ}(I)} ≤ Q`, with derivatives taken within `I`. -/
def HolderNormLe (I : Set ℝ) (k : ℕ) (σ Q : ℝ) (f : ℝ → ℝ) : Prop :=
  ContDiffOn ℝ k f I ∧
    (∀ j ≤ k, ∀ x ∈ I, |iteratedDerivWithin j f I x| ≤ Q) ∧
    ∀ x ∈ I, ∀ y ∈ I,
      |iteratedDerivWithin k f I x - iteratedDerivWithin k f I y| ≤ Q * |x - y| ^ σ

/-- The positive periodic Stokes evolution of Theorem 5.2 on `[0, t_b]`, with
`h ∈ C([0,t_b]; C^{10+α})`, smooth at positive times (`η = γ = 1`). -/
structure StokesEvolution (L α tb : ℝ) (h : ℝ → HolderProfile L 10 α)
    (velocity : ℝ → Velocity L) (pressure : ℝ → Pressure L) : Prop where
  period_pos : 0 < L
  end_nonneg : 0 ≤ tb
  graph_continuous : ContinuousOn h (Icc 0 tb)
  graph_positive : ∀ t ∈ Icc 0 tb, ∀ z, 0 < graphLift h t z
  smooth_positive_time : IsSmoothPositiveTime (fun t => (h t).val) tb
  stokes : ∀ t ∈ Icc 0 tb, ClassicalStokes 1 1 (h t).val (velocity t) (pressure t)
  kinematic : KinematicOn (Icc 0 tb) (fun t => (h t).val) velocity

/-- The window conditions (D1)–(D4) at the centre `(z₀,t₀)`, for the
characteristic `Z` in normalized time, width `M` and parameter `ε`. -/
structure CentreWindow {L α : ℝ} (tb : ℝ) (h : ℝ → HolderProfile L 10 α)
    (velocity : ℝ → Velocity L) (pressure : ℝ → Pressure L) (Z : ℝ → ℝ)
    (t₀ z₀ ε K KE M : ℝ) : Prop where
  centre_time : t₀ ∈ Icc 0 tb
  scale_pos : 0 < ε
  energy_nonneg : 0 ≤ KE
  center : Z 0 = z₀
  /-- The characteristic `Z' = v̄(Z,t)` through the centre, in normalized time. -/
  trajectory : ∀ τ ∈ normalizedTimes t₀ (graphLift h t₀ z₀),
    HasDerivWithinAt Z
      (graphLift h t₀ z₀ *
        graphMeanVelocity h velocity (physicalTime t₀ (graphLift h t₀ z₀) τ) (Z τ))
      (normalizedTimes t₀ (graphLift h t₀ z₀)) τ
  /-- (D1) -/
  radius_band : ∀ τ ∈ normalizedTimes t₀ (graphLift h t₀ z₀), ∀ x, |x| ≤ M →
    windowChart (graphLift h) Z t₀ (graphLift h t₀ z₀) τ x ∈ Icc (1 / 2) 2
  /-- (D2), derivatives of orders one to four. -/
  derivatives : ∀ τ ∈ normalizedTimes t₀ (graphLift h t₀ z₀), ∀ x, |x| ≤ M →
    ∀ j : ℕ, 1 ≤ j → j ≤ 4 →
      |iteratedDeriv j (windowChart (graphLift h) Z t₀ (graphLift h t₀ z₀) τ) x| ≤ ε ^ j
  /-- (D2), the `α`-seminorm of the fourth derivative on pairs at distance at most one. -/
  fourth_modulus : ∀ τ ∈ normalizedTimes t₀ (graphLift h t₀ z₀), ∀ x y,
    |x| ≤ M → |y| ≤ M → |x - y| ≤ 1 →
      |iteratedDeriv 4 (windowChart (graphLift h) Z t₀ (graphLift h t₀ z₀) τ) x -
        iteratedDeriv 4 (windowChart (graphLift h) Z t₀ (graphLift h t₀ z₀) τ) y| ≤
          ε ^ (4 + α) * |x - y| ^ α
  /-- (D3) -/
  tension_measurable : Measurable (fun τ : normalizedTimes t₀ (graphLift h t₀ z₀) =>
    normalizedTension (graphTension h velocity pressure) t₀ (graphLift h t₀ z₀) τ)
  /-- (D3) -/
  tension_bound : ∀ τ ∈ normalizedTimes t₀ (graphLift h t₀ z₀),
    |normalizedTension (graphTension h velocity pressure) t₀ (graphLift h t₀ z₀) τ| ≤ K
  /-- (D4), the strain bound `\eqref{red:window-energy}`. -/
  strain : ∀ τ ∈ normalizedTimes t₀ (graphLift h t₀ z₀),
    AppF.Lemma03.windowEnergy (windowChart (graphLift h) Z t₀ (graphLift h t₀ z₀) τ)
      (normalizedTension (graphTension h velocity pressure) t₀ (graphLift h t₀ z₀) τ)
      (graphWindowVelocity h velocity Z t₀ z₀ τ) M ≤
        ENNReal.ofReal (KE * M ^ 3 * ε ^ 2)

/-- The window radius `b(·,s)`. -/
def windowRadius {L α : ℝ} (h : ℝ → HolderProfile L 10 α) (Z : ℝ → ℝ) (t₀ z₀ s : ℝ) : ℝ → ℝ :=
  windowChart (graphLift h) Z t₀ (graphLift h t₀ z₀) s

/-- The normalized tension `T̃(s)`. -/
def windowTension {L α : ℝ} (h : ℝ → HolderProfile L 10 α) (velocity : ℝ → Velocity L)
    (pressure : ℝ → Pressure L) (t₀ z₀ s : ℝ) : ℝ :=
  normalizedTension (graphTension h velocity pressure) t₀ (graphLift h t₀ z₀) s

/-- The comparison graph `b♯ = R + χ_M(b - R)`, `R = b(0,s)`. -/
def sharpRadius {L α : ℝ} (h : ℝ → HolderProfile L 10 α) (Z : ℝ → ℝ) (M t₀ z₀ s : ℝ) :
    ℝ → ℝ :=
  Lemma06Cutoff.localizedRadius M (windowRadius h Z t₀ z₀ s)

/-- The difference `d = ũ - u♯` of the window velocity and the capillary
velocity of `b♯` at force `πT̃`. -/
def velocityDifference {L α : ℝ} (h : ℝ → HolderProfile L 10 α) (velocity : ℝ → Velocity L)
    (pressure : ℝ → Pressure L) (Z : ℝ → ℝ) (M t₀ z₀ s : ℝ) (x : Cartesian) : Cartesian :=
  graphWindowVelocity h velocity Z t₀ z₀ s x -
    fixedForceVelocity (windowRadius h Z t₀ z₀ s 0) (windowTension h velocity pressure t₀ z₀ s)
      (sharpRadius h Z M t₀ z₀ s) x

/-- The remainder `Rem = (d_r - b' d_z)|_{r=b}` at the meridian. -/
def remainder {L α : ℝ} (h : ℝ → HolderProfile L 10 α) (velocity : ℝ → Velocity L)
    (pressure : ℝ → Pressure L) (Z : ℝ → ℝ) (M t₀ z₀ s : ℝ) : ℝ → ℝ :=
  Lemma06MovingFrame.wallKinematicVelocity (windowRadius h Z t₀ z₀ s)
    (velocityDifference h velocity pressure Z M t₀ z₀ s)

/-- Lemma C.6. The constant `θ ∈ (0,1)` is the absolute constant of Lemma C.2,
`δ₀` is the absolute smallness threshold for `εM`, and `C = C_{m,σ}(L)` depends
only on `m, σ, L`. -/
def statement : Prop :=
  ∃ θ : ℝ, 0 < θ ∧ θ < 1 ∧ ∃ δ₀ : ℝ, 0 < δ₀ ∧
    -- `\eqref{win:lin:remeq}`
    (∀ (L α tb : ℝ) (h : ℝ → HolderProfile L 10 α) (velocity : ℝ → Velocity L)
        (pressure : ℝ → Pressure L), 0 < α → α < 1 →
        StokesEvolution L α tb h velocity pressure →
      ∀ (Z : ℝ → ℝ) (t₀ z₀ ε K KE M : ℝ),
        CentreWindow tb h velocity pressure Z t₀ z₀ ε K KE M → 20 < M → ε * M ≤ δ₀ →
      ∀ s ∈ normalizedTimes t₀ (graphLift h t₀ z₀), ∀ ζ : ℝ, |ζ| ≤ M / 4 →
        HasDerivWithinAt (fun r => windowRadius h Z t₀ z₀ r ζ)
          (frameGraphOperator (windowRadius h Z t₀ z₀ s 0)
              (windowTension h velocity pressure t₀ z₀ s) (sharpRadius h Z M t₀ z₀ s) ζ +
            remainder h velocity pressure Z M t₀ z₀ s ζ)
          (normalizedTimes t₀ (graphLift h t₀ z₀)) s) ∧
    -- `\eqref{win:lin:rem}`
    (∀ (m : ℕ) (σ Lb : ℝ), 4 ≤ m → m ≤ 9 → 0 < σ → ∃ C : ℝ, 0 ≤ C ∧
      ∀ (L α tb : ℝ) (h : ℝ → HolderProfile L 10 α) (velocity : ℝ → Velocity L)
          (pressure : ℝ → Pressure L), 0 < α → α < 1 →
          StokesEvolution L α tb h velocity pressure →
        ∀ (Z : ℝ → ℝ) (t₀ z₀ ε K KE M : ℝ),
          CentreWindow tb h velocity pressure Z t₀ z₀ ε K KE M → 20 < M → ε * M ≤ δ₀ →
          σ ≤ α →
        ∀ s ∈ normalizedTimes t₀ (graphLift h t₀ z₀), ∀ ρ : ℝ, 0 < ρ → ρ ≤ M / 4 - 5 →
          HolderNormLe (Icc (-ρ - 4) (ρ + 4)) (m + 1) σ Lb (windowRadius h Z t₀ z₀ s) →
          let Q := C * (1 + K) * (1 + KE) * M ^ ((7 : ℝ) / 2) *
            Real.exp (-((1 / 48) * Real.log (1 / θ)) * M) * ε
          HolderNormLe (Icc (-ρ) ρ) m σ Q (remainder h velocity pressure Z M t₀ z₀ s) ∧
            HolderNormLe (Icc (-ρ) ρ) m σ Q
              (sectionMean (windowRadius h Z t₀ z₀ s)
                (velocityDifference h velocity pressure Z M t₀ z₀ s)))

end

end DropFormation.Manuscript.AppC.Lemma06Statement
