import DropFormation.Manuscript.AppF.Lemma03WindowEnergyForm
import DropFormation.Manuscript.S02.Prop01

/-!
# Statement of Lemma F.3 (Bounds on a time slice)

Reference manuscript: `reference/manuscript/proof-bootstrap-support.tex`, lines 154–163
(`\label{boot:frame-slice}`), using the normalized window frame `\eqref{red:window}` and
strain bound `\eqref{red:window-energy}` of `reference/manuscript/stokes-estimates.tex`,
lines 52–64, and the normalized classical Stokes problem (`η = γ = 1`).
-/

namespace DropFormation.Manuscript.AppF.Lemma03Statement

open Set
open DropFormation.Manuscript.AppF.Lemma03WindowEnergyForm

noncomputable section

/-- Standing data of a periodic classical Stokes time slice in normalized units
`η = γ = 1` (`ContDiff ℝ 4` periodic profile, positive radius, `ClassicalStokes 1 1`). -/
structure Slice (L : ℝ) [Fact (0 < L)] where
  h : AddCircle L → ℝ
  v : Velocity L
  p : Pressure L
  smooth : ContDiff ℝ 4 (liftCircle L h)
  pos : ∀ z : AddCircle L, 0 < h z
  stokes : ClassicalStokes 1 1 h v p

/-- The section tension `T = F / π` of the time slice (`η = γ = 1`). -/
def Slice.tension {L : ℝ} [Fact (0 < L)] (S : Slice L) : ℝ :=
  S02.Prop01.tension 1 1 (fun _ => S.h) (fun _ => S.v) (fun _ => S.p) 0

/-- The rescaled window velocity `ũ(x) = v(Z + ρ x) - c e_z` on the frame. -/
def windowVelocity {L : ℝ} (v : Velocity L) (Z ρ c : ℝ) (x : Cartesian) : Cartesian :=
  liftField L v (ρ • x + EuclideanSpace.single (2 : Fin 3) Z) -
    EuclideanSpace.single (2 : Fin 3) c

/-- The slice hypotheses of Lemma F.3 (`proof-bootstrap-support.tex`, lines 155–159). -/
structure SliceHypotheses {L : ℝ} [Fact (0 < L)] (S : Slice L)
    (α ω C C₄ Cσ Z ρ M ε : ℝ) : Prop where
  pos_scale : 0 < ρ
  tension_ratio : ∀ z : ℝ, 0 < S.tension / liftCircle L S.h z ∧
    S.tension / liftCircle L S.h z < 3 / 2
  first_jet : ∀ z : ℝ, |jet (liftCircle L S.h) 1 z| ≤
    envelope (Cσ * ε) ω (liftCircle L S.h z)
  jets : ∀ z : ℝ, ∀ j : ℕ, 1 ≤ j → j ≤ 4 →
    |jet (liftCircle L S.h) j z| ≤ C * envelope (Cσ * ε) ω (liftCircle L S.h z) ^ j
  fourth_modulus : ∀ x y : ℝ, naturalDistance (liftCircle L S.h) x y ≤ 1 →
    |jet (liftCircle L S.h) 4 x - jet (liftCircle L S.h) 4 y| ≤
      C₄ * envelope (Cσ * ε) ω (liftCircle L S.h x) ^ (4 + α) *
        naturalDistance (liftCircle L S.h) x y ^ α
  center_band : radiusFrame (liftCircle L S.h) Z ρ 0 ∈ Icc (3 / 4 : ℝ) (5 / 4)
  width_ge_two : 2 ≤ M
  width_small : (M + 3) * envelope (Cσ * ε) ω ρ ≤ 1 / 8

/-- Conclusions (D1), (D2), (D4) of Lemma F.3 (`proof-bootstrap-support.tex`, lines 160–162). -/
def Conclusion {L : ℝ} [Fact (0 < L)] (S : Slice L) (α ω CD KE Cσ Z ρ M ε c : ℝ) : Prop :=
  let b := radiusFrame (liftCircle L S.h) Z ρ
  let T := S02.Prop01.tension 1 1 (fun _ => S.h) (fun _ => S.v) (fun _ => S.p) 0
  let εD := CD * envelope (Cσ * ε) ω ρ
  let u := windowVelocity S.v Z ρ c
  (∀ x, |x| ≤ M → b x ∈ Icc (1 / 2 : ℝ) 2) ∧
  (∀ x, |x| ≤ M → ∀ j : ℕ, 1 ≤ j → j ≤ 4 → |iteratedDeriv j b x| ≤ εD ^ j) ∧
  (∀ x y, |x| ≤ M → |y| ≤ M → |x - y| ≤ 1 →
    |iteratedDeriv 4 b x - iteratedDeriv 4 b y| ≤ εD ^ (4 + α) * |x - y| ^ α) ∧
  windowEnergy b (T / ρ) u M ≤ ENNReal.ofReal (KE * M ^ 3 * εD ^ 2)

/-- Lemma F.3 (`boot:frame-slice`, `reference/manuscript/proof-bootstrap-support.tex`,
lines 154–163): on any periodic classical Stokes slice satisfying `0 < T/h < 3/2`,
`|a₁| ≤ w`, `|a_j| ≤ C w^j` (`1 ≤ j ≤ 4`), and `\eqref{boot:efour}` for `d ≤ 1` with
`w = C_σ ε min(1, h)^ω`, if `3/4 ≤ h(Z)/ρ ≤ 5/4`, `M ≥ 2`, and `(M+3) w_ρ ≤ 1/8`,
then `(D1)`, `(D2)`, `(D4)` hold on `|x| ≤ M` with `ε_D = C_D' w_ρ` and uniform
`C_D' ≥ 3`, `K_E > 0` for sufficiently small `ε`. -/
def statement : Prop :=
  ∀ {α ω C C₄ : ℝ},
    0 < α → α < 1 → 0 < ω → ω < 1 → 1 ≤ C → 0 ≤ C₄ →
    ∃ CD ≥ (3 : ℝ), ∃ KE > (0 : ℝ), ∀ {Cσ : ℝ}, 0 < Cσ → ∃ ε₀ > (0 : ℝ),
      ∀ {L : ℝ} (hL : 0 < L),
        letI : Fact (0 < L) := ⟨hL⟩
        ∀ (S : Slice L) (Z ρ M ε c : ℝ),
          0 < ε → ε ≤ ε₀ →
          SliceHypotheses S α ω C C₄ Cσ Z ρ M ε →
          Conclusion S α ω CD KE Cσ Z ρ M ε c

end

end DropFormation.Manuscript.AppF.Lemma03Statement
