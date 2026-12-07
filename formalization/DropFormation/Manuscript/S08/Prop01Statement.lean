import DropFormation.Definitions.Evolution
import DropFormation.Definitions.SimilarityProfile
import DropFormation.Manuscript.S08.Prop01Bootstrap

/-!
# Statement of Proposition 8.1 (Bootstrap improvement)

`reference/manuscript/proof-bootstrap.tex`, lines 64–77:

> Choose the targets and scales as in Section `boot:order`, and take initial
> data in `𝒰_ε^s`. On any bootstrap interval the following estimates hold.
> 1. The graded jet and closure estimates `asm:graded`, `boot:point` and
>    `boot:r` hold. In particular `|e| ≤ .0025`.
> 2. The first, third and fourth bounds in `boot:bounds-scalar` improve by
>    the respective factors `Θ < 1` of Proposition 4.2, `1 - e^{-κ_Tσ}`, and
>    `e^{a_W-1} < 1`. Also `|M₀| + |M₁| ≤ ε_M e^{-κ_Tσ}`.
> 3. All the neck and whole-period bounds hold with their undoubled targets.

Encoding (normalization `γ = η = 1`, period `L₁/ε`):

* "targets and scales as in `boot:order`" (proof-bootstrap-support.tex
  lines 279–306): the constants are quantified in the order of that section.
  `η_p ∈ (0, 3μ/20]` and `d_*` come from Proposition 4.2; the model constants
  `c₀, B_d, c_λ, C_λ` and the endpoint constants of Proposition F.1 are
  arbitrary; then `ζ_c` (with `Λ_c = ζ_c/16`), `V`, `B`, `𝒦` may be taken as
  any sufficiently small, resp. large, values; then the window and closure
  constants `C_σ, C₅, C_{R0}, Ψ_R`; the forcing coefficient `C_F` (any value
  above a floor which is admissible in F.1); the stage bound `m̄`; finally
  `ε` small. `x_*` is the explicit value of proof-hierarchy.tex line 41.
  The data-dependent targets are `ε_M = C_F v²` with `v = m(0)³/l(0)`
  (`boot:data-budgets`) and `Λ̄ = Z(c₀/m(0))`, the initial endpoint modulus.
* "initial data in `𝒰_ε^s`": data in the strict initial class of
  Proposition F.1 (`AppF.Prop01.InitialBounds`) with these constants.
* the evolution: a positive classical Stokes evolution (eq. (1)–(2)) from
  that datum on `[0, T_*)`, in the class `C_t c^{3,α_*} ∩ C_t^1 c^{2,α_*}`,
  with any volume-label maps of Proposition 2.1.
* "bootstrap interval" (lines 10–63): `[0, t_b] ⊆ [0, T_*)` on which the
  fixed neck (the closed initial sublevel arc at height `c₀`) has a unique,
  interior, nondegenerate minimum at `s_c(t)` with `H_s` of strict sign on
  either side, and on which the provisional bounds `boot:bounds-scalar`,
  `boot:bounds-neck`, `boot:bounds-global`, `hier:natural` hold (the neck and
  whole-period ones with doubled targets).
-/

noncomputable section

namespace DropFormation.Manuscript.S08.Prop01Statement

open Set
open S03.Prop01 (deltaZero two_lt_deltaZero)
open AppF (PositiveInitialNeckClass UniformInitialForcingCoefficient modelScalarParameters)
open AppF.Prop01 (InitialBounds)
open AppF.Lemma05BootstrapPeriod (volumePeriod labelHeight labelError labelRemainder labelJet)
open AppF.Lemma05BootstrapFields (physicalFields minimumHeight)
open AppF.Lemma05BootstrapMinimum (curvatureLength)
open BootstrapContinuation (lifespan)
open BootstrapContinuationAssembly (Bounds)
open S02.Prop01 (VolumeLabelReduction tension)
open Similarity (heightCoordinate)
open Prop01Bootstrap

/-- A positive classical Stokes evolution (`γ = η = 1`) from `h₀` on the
positive lifespan `[0, T)`, in `C_t c^{3,α_*} ∩ C_t^1 c^{2,α_*}`. -/
structure Evolution {L : ℝ} [Fact (0 < L)] (T : WithTop ℝ) (h₀ : AddCircle L → ℝ)
    (h : ℝ → AddCircle L → ℝ) (u : ℝ → Velocity L) (π : ℝ → Pressure L) : Prop where
  initial : h 0 = h₀
  positive : ∀ t ∈ lifespan T, ∀ z, 0 < h t z
  regularity : HasGraphTimeRegularity (lifespan T) alphaStar h
  stokes : ∀ t ∈ lifespan T, ClassicalStokes 1 1 (h t) (u t) (π t)
  kinematic : KinematicOn (lifespan T) h u

theorem weight_le : S04.Prop02Selected.weight ≤ 1 / 100 :=
  S04.Prop02Selected.weight_spec.2.1

/-- Proposition 8.1. -/
def statement : Prop :=
  ∀ (L₁ : ℝ) (hL₁ : 0 < L₁) (s : ℝ), 23 / 2 < s →
  ∃ ηp ∈ Ioc (0 : ℝ) (3 * S04.Prop02Selected.weight / 20), ∃ dStar > (0 : ℝ),
  ∀ c Bd cLambda CLambda bEnd BEnd : ℝ,
    0 < c → c ≤ 1 → 0 < Bd → 0 < cLambda → 0 < CLambda → 0 < bEnd → 0 < BEnd →
  ∃ ζ₀ > (0 : ℝ), ∀ ζc ∈ Ioc (0 : ℝ) ζ₀,
  ∃ V₀ : ℝ, ∀ V ≥ V₀, ∃ B₀ : ℝ, ∀ B ≥ B₀, ∃ K₀ : ℝ, ∀ K ≥ K₀,
  ∃ Cσ C₅ CR0 ΨR forcingBound forcingFloor : ℝ, 0 ≤ forcingBound ∧
  ∀ CF : ℝ, forcingFloor ≤ CF →
    (let Hout := c + Bd * L₁ / 2 + 1
     UniformInitialForcingCoefficient forcingBound c Hout (L₁ * Hout ^ (2 : ℕ)) CLambda BEnd CF) →
  ∃ stage > (0 : ℝ), ∃ ε₀ > (0 : ℝ), ∀ (ε : ℝ) (hε : 0 < ε), ε < ε₀ →
    letI : Fact (0 < L₁ / ε) := ⟨div_pos hL₁ hε⟩
    ∀ (κ b d : ℝ)
      (f : PositiveInitialNeckClass (L₁ / ε) s c κ (-((L₁ / ε) / 2)) (-b) (-d) d b ((L₁ / ε) / 2))
      (e : ℝ ≃o ℝ),
      InitialBounds (L₁ := L₁) (modelScalarParameters _ weight_le) f e ε Bd CF
        cLambda CLambda bEnd BEnd ηp stage dStar →
    ∀ (T : WithTop ℝ) (h : ℝ → AddCircle (L₁ / ε) → ℝ) (u : ℝ → Velocity (L₁ / ε))
      (π : ℝ → Pressure (L₁ / ε)),
      Evolution T f.val.val.continuousProfile h u π →
    ∀ (A Z : ℝ → ℝ → ℝ) (hRed : VolumeLabelReduction 1 1 (lifespan T) 0 h u π A Z)
      (origin a b' : ℝ) (center : ℝ → ℝ),
      IsInitialSublevelNeck (labelHeight h Z 0) c origin (volumePeriod h 0) a b' →
    let H := labelHeight h Z
    let m₀ := H 0 (center 0)
    let l₀ := curvatureLength deltaZero two_lt_deltaZero H center (minimumHeight h Z center) 0
    let P := targets ηp (CF * (m₀ ^ 3 / l₀) ^ 2) (heightCoordinate deltaZero (c / m₀))
      ζc V xStarTarget ε B K
    let C := physicalFields hRed P (targets_delta _ _ _ _ _ _ _ _ _) a b' center
    ∀ tb ∈ lifespan T, RegularNeck (Icc 0 tb) H center a b' →
      (∀ t ∈ Icc 0 tb, Bounds (· ≤ ·) P C.toFields t) →
      ∀ t ∈ Icc 0 tb,
        ClosureEstimates C₅ CR0 ΨR Cσ ε (tension 1 1 h u π t) (H t)
            (labelError 1 1 h u π Z t) (labelRemainder h u π Z t) (fun j => labelJet h Z t j) ∧
          ScalarImprovement P C.toFields C.M₀ C.physicalM₁ t ∧
          ImprovedBounds P C.toFields t

end DropFormation.Manuscript.S08.Prop01Statement
