import DropFormation.Manuscript.AppC.Lemma06Statement
import DropFormation.Manuscript.AppF.Lemma03Statement

/-!
# Single-slice statement of Lemma C.6 (`\eqref{win:lin:rem}`)

Reference manuscript, `reference/manuscript/proof-window.tex`, lines 209–215
(`\label{win:lin:rem}`), formulated on a single time slice
`AppF.Lemma03Statement.Slice L` so that Lemma D.2 (`AppD.Lemma02`) can invoke
the comparison estimate directly without a time-evolution family.

On a slice `S` with frame centre `Z`, scale radius `ρ > 0`, and axial frame
shift `c` normalizing `sectionMean b ũ 0 = 0`, under the single-slice window
hypotheses `(D1)–(D4)` on `|x| ≤ M`, for `b = radiusFrame (liftCircle L S.h) Z ρ`,
`T̃ = S.tension / ρ`, `b♯ = R + χ_M(b - R)` (`R = b 0`),
`ũ = windowVelocity S.v Z ρ c`, and `d = ũ - fixedForceVelocity R T̃ b♯`:
for `4 ≤ m ≤ 9`, `0 < σ ≤ α < 1`, `0 < ρ_I ≤ M/4 - 5`, if
`HolderNormLe (Icc (-ρ_I - 4) (ρ_I + 4)) (m + 1) σ Lb b`, then
`HolderNormLe (Icc (-ρ_I) ρ_I) m σ Q Rem` and
`HolderNormLe (Icc (-ρ_I) ρ_I) m σ Q (sectionMean b d)` with
`Q = C_{m,σ}(Lb) (1 + K) (1 + KE) M^{7/2} exp(-((1/48) log(1/θ)) M) ε`.
-/

namespace DropFormation.Manuscript.AppC.Lemma06SliceStatement

open MeasureTheory Set
open AppF.Lemma03Statement AppF.Lemma03WindowEnergyForm
open Lemma06Statement WindowSetting

noncomputable section

/-- The comparison graph `b♯ = R + χ_M(b - R)` on a single slice (`R = b 0`). -/
def sliceSharpRadius (M : ℝ) (b : ℝ → ℝ) : ℝ → ℝ :=
  Lemma06Cutoff.localizedRadius M b

/-- The difference `d = ũ - u♯` of a slice window velocity and the capillary
velocity of `b♯` at force `π T̃`. -/
def sliceVelocityDifference (b : ℝ → ℝ) (Tscaled : ℝ) (u : Cartesian → Cartesian)
    (M : ℝ) (x : Cartesian) : Cartesian :=
  u x - fixedForceVelocity (b 0) Tscaled (sliceSharpRadius M b) x

/-- The remainder `Rem = (d_r - b' d_z)|_{r=b}` on a single slice. -/
def sliceRemainder (b : ℝ → ℝ) (Tscaled : ℝ) (u : Cartesian → Cartesian) (M : ℝ) : ℝ → ℝ :=
  Lemma06MovingFrame.wallKinematicVelocity b (sliceVelocityDifference b Tscaled u M)

/-- Single-slice window hypotheses `(D1)–(D4)` on `|x| ≤ M` (`proof-window.tex`,
lines 198–215; `stokes-estimates.tex`, lines 75–83), together with `sectionMean b ũ 0 = 0`
and `0 ≤ KE`. -/
structure SliceWindow {L : ℝ} [Fact (0 < L)] (S : Slice L)
    (Z ρ c α ε K KE M : ℝ) : Prop where
  alpha_pos : 0 < α
  alpha_lt_one : α < 1
  scale_radius_pos : 0 < ρ
  scale_pos : 0 < ε
  energy_nonneg : 0 ≤ KE
  mean_zero :
    let b := radiusFrame (liftCircle L S.h) Z ρ
    let u := windowVelocity S.v Z ρ c
    sectionMean b u 0 = 0
  /-- `(D1)` -/
  radius_band :
    let b := radiusFrame (liftCircle L S.h) Z ρ
    ∀ x, |x| ≤ M → b x ∈ Icc (1 / 2 : ℝ) 2
  /-- `(D2)`, derivatives of orders one to four. -/
  derivatives :
    let b := radiusFrame (liftCircle L S.h) Z ρ
    ∀ x, |x| ≤ M → ∀ j : ℕ, 1 ≤ j → j ≤ 4 →
      |iteratedDeriv j b x| ≤ ε ^ j
  /-- `(D2)`, the `α`-seminorm of the fourth derivative on pairs at distance at most one. -/
  fourth_modulus :
    let b := radiusFrame (liftCircle L S.h) Z ρ
    ∀ x y, |x| ≤ M → |y| ≤ M → |x - y| ≤ 1 →
      |iteratedDeriv 4 b x - iteratedDeriv 4 b y| ≤ ε ^ (4 + α) * |x - y| ^ α
  /-- `(D3)` -/
  tension_bound : |S.tension / ρ| ≤ K
  /-- `(D4)`, the strain bound `\eqref{red:window-energy}`. -/
  strain :
    let b := radiusFrame (liftCircle L S.h) Z ρ
    let u := windowVelocity S.v Z ρ c
    windowEnergy b (S.tension / ρ) u M ≤ ENNReal.ofReal (KE * M ^ 3 * ε ^ 2)

/-- Single-slice form of `\eqref{win:lin:rem}` in Lemma C.6
(`reference/manuscript/proof-window.tex`, lines 209–215).
Here `θ ∈ (0,1)` is the absolute constant of Lemma C.2, `δ₀ > 0` is the absolute
smallness threshold for `ε M`, and `C = C_{m,σ}(Lb)` depends only on `m, σ, Lb`. -/
def statement : Prop :=
  ∃ θ : ℝ, 0 < θ ∧ θ < 1 ∧ ∃ δ₀ : ℝ, 0 < δ₀ ∧
    ∀ (m : ℕ) (σ Lb : ℝ), 4 ≤ m → m ≤ 9 → 0 < σ → ∃ C : ℝ, 0 ≤ C ∧
      ∀ {L : ℝ} (hL : 0 < L),
        letI : Fact (0 < L) := ⟨hL⟩
        ∀ (S : Slice L) (Z ρ c α ε K KE M : ℝ),
          SliceWindow S Z ρ c α ε K KE M → 20 < M → ε * M ≤ δ₀ → σ ≤ α →
          ∀ ρ_I : ℝ, 0 < ρ_I → ρ_I ≤ M / 4 - 5 →
            let b := radiusFrame (liftCircle L S.h) Z ρ
            let u := windowVelocity S.v Z ρ c
            let Tscaled := S.tension / ρ
            HolderNormLe (Icc (-ρ_I - 4) (ρ_I + 4)) (m + 1) σ Lb b →
            let Q := C * (1 + K) * (1 + KE) * M ^ ((7 : ℝ) / 2) *
              Real.exp (-((1 / 48) * Real.log (1 / θ)) * M) * ε
            HolderNormLe (Icc (-ρ_I) ρ_I) m σ Q (sliceRemainder b Tscaled u M) ∧
              HolderNormLe (Icc (-ρ_I) ρ_I) m σ Q
                (sectionMean b (sliceVelocityDifference b Tscaled u M))

end

end DropFormation.Manuscript.AppC.Lemma06SliceStatement
