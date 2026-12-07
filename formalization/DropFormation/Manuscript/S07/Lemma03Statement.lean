import DropFormation.Definitions.Evolution
import DropFormation.Manuscript.S07.Prop01AxialDerivative
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Topology.Order.ProjIcc

/-!
# Statement of Lemma 7.3

Lean encoding of `evo:cmr` (`reference/manuscript/proof-evolution.tex`,
lines 198–205): maximal regularity in \(C_t c^{3,\nu} \cap C_t^1 c^{2,\nu}\)
for the linearized graph evolution operator \(A = q DG(h) + b_0 \partial_z\).
-/

namespace DropFormation.Manuscript.S07.Lemma03Statement

open Set
open DropFormation.Manuscript.S07.Prop01AxialDerivative

noncomputable section

/-- A map `G : c^{3,ν} → c^{2,ν}` represents the Stokes graph velocity if on
every positive profile `g` it evaluates to the kinematic wall velocity of a
classical Stokes solution on `g`. -/
def RepresentsStokesGraphVelocity {L : ℝ} [Fact (0 < L)] (η γ ν : ℝ)
    (G : LittleHolder L 3 ν → LittleHolder L 2 ν) : Prop :=
  ∀ g : LittleHolder L 3 ν, (∀ z, 0 < g z) →
    ∃ u p, ClassicalStokes η γ (fun z ↦ g z) u p ∧
      ∀ z : ℝ, liftCircle L (G g) z = kinematicVelocity (fun z ↦ g z) u z

/-- Closed-interval solution `v ∈ C([0, T]; c^{3,ν}) ∩ C¹([0, T]; c^{2,ν})` of
the linear Cauchy problem `v_t - A v = f`, `v(0) = x`. -/
def IsLinearEvolution {L : ℝ} [Fact (0 < L)] {T ν : ℝ} (hT : 0 ≤ T)
    (hν₀ : 0 < ν) (hν₁ : ν < 1)
    (A : LittleHolder L 3 ν →L[ℝ] LittleHolder L 2 ν)
    (x : LittleHolder L 3 ν) (f : C(Icc (0 : ℝ) T, LittleHolder L 2 ν))
    (v : C(Icc (0 : ℝ) T, LittleHolder L 3 ν)) : Prop :=
  v ⟨0, left_mem_Icc.2 hT⟩ = x ∧
  ∀ t : Icc (0 : ℝ) T,
    HasDerivWithinAt
      (fun r ↦ lowerAxialOrder (Fact.out : 0 < L) hν₀.le hν₁.le (IccExtend hT v r))
      (A (v t) + f t) (Icc 0 T) (t : ℝ)

/-- Statement of Lemma 7.3 (`evo:cmr`, `reference/manuscript/proof-evolution.tex`,
lines 198–205).

Standing assumptions: `0 < L`, `0 < η`, `0 < γ`.
Hypotheses: `0 < ν < 1`, `h ∈ 𝒪^{3+ν}`, `0 < q`, `b₀ : ℝ`, and `0 < Tmax` for
uniformity on bounded time intervals `[0, T]` (`0 ≤ T ≤ Tmax`).
Conclusion: for a Stokes graph velocity operator `G : c^{3,ν} → c^{2,ν}`,
putting `A = q • DG(h) + b₀ • ∂_z`, for every `0 ≤ T ≤ Tmax`, `x ∈ c^{3,ν}`,
and `f ∈ C([0, T]; c^{2,ν})`, the linear Cauchy problem `v_t - A v = f`,
`v(0) = x` has a unique solution `v ∈ C([0, T]; c^{3,ν}) ∩ C^1([0, T]; c^{2,ν})`
with norm at most `C * (‖x‖ + ‖f‖)`. -/
def statement : Prop :=
  ∀ (L : ℝ) [Fact (0 < L)] (η γ : ℝ), 0 < η → 0 < γ →
    ∀ (ν : ℝ) (hν₀ : 0 < ν) (hν₁ : ν < 1),
      ∃ G : LittleHolder L 3 ν → LittleHolder L 2 ν,
        RepresentsStokesGraphVelocity η γ ν G ∧
        ∀ G' : LittleHolder L 3 ν → LittleHolder L 2 ν,
          RepresentsStokesGraphVelocity η γ ν G' →
          ∀ (h : LittleHolder L 3 ν), (∀ z, 0 < h z) →
            ∀ (q : ℝ), 0 < q → ∀ (b₀ : ℝ) (Tmax : ℝ), 0 < Tmax →
              let A : LittleHolder L 3 ν →L[ℝ] LittleHolder L 2 ν :=
                q • fderiv ℝ G' h + b₀ • axialDerivative
              ∃ C : ℝ, 0 < C ∧
                ∀ {T : ℝ} (hT : 0 ≤ T), T ≤ Tmax →
                  ∀ (x : LittleHolder L 3 ν)
                    (f : C(Icc (0 : ℝ) T, LittleHolder L 2 ν)),
                    ∃ v : C(Icc (0 : ℝ) T, LittleHolder L 3 ν),
                      IsLinearEvolution hT hν₀ hν₁ A x f v ∧
                      (∀ w, IsLinearEvolution hT hν₀ hν₁ A x f w → w = v) ∧
                      ‖v‖ + ‖A.compLeftContinuous ℝ (Icc (0 : ℝ) T) v + f‖ ≤
                        C * (‖x‖ + ‖f‖)

end

end DropFormation.Manuscript.S07.Lemma03Statement
