import DropFormation.Manuscript.AppA.Lemma05
import DropFormation.Manuscript.S07.Lemma03
import DropFormation.Manuscript.AppA.Lemma05Statement
import DropFormation.Manuscript.S07.Lemma02Core
import DropFormation.Manuscript.S07.Lemma03Statement
import DropFormation.Manuscript.S07.Prop01GraphVelocityAnalytic
import DropFormation.Manuscript.S07.Prop01HigherOrderPersistence
import DropFormation.Manuscript.S07.Prop01LocalAnalytic
import DropFormation.Manuscript.S07.Prop01Statement

/-!
# Proof of Proposition 7.1

Assembles `DropFormation.Manuscript.S07.Prop01Statement.statement` (`hier:lwp` in
`reference/manuscript/proof-evolution.tex`) from `AppA.Lemma05Statement` (via `S07.Lemma02`)
and `S07.Lemma03Statement`, wiring together:
- `Prop01GraphVelocityAnalytic` (representation and real-analyticity of the Stokes graph
  velocity operator `G : c^{3,ν} → c^{2,ν}`),
- `Prop01LocalAnalytic` (maximal positive solutions, local analytic dependence on initial data,
  compact-set common lifetimes, and positive-time smoothness), and
- `Prop01HigherOrderPersistence` (persistence of regularity in `C_t c^{j+3,ν} ∩ C_t^1 c^{j+2,ν}`).
-/

namespace DropFormation.Manuscript.S07.Prop01

noncomputable section

/-- Proposition 7.1 (`hier:lwp`) from Appendix A.5 (`AppA.Lemma05Statement.statement`) and
Lemma 7.3 (`S07.Lemma03Statement.statement`). -/
theorem of_inputs
    (hA5 : AppA.Lemma05Statement.statement)
    (hL3 : Lemma03Statement.statement) :
    Prop01Statement.statement := by
  intro L _ η γ hη hγ ν hν₀ hν₁
  let hL2 := Lemma02.of_inputs hA5
  let G := Prop01GraphVelocityAnalytic.stokesGraphVelocity (L := L) hL2 hη hν₀ hν₁ γ
  have hG : Lemma03Statement.RepresentsStokesGraphVelocity η γ ν G :=
    Prop01GraphVelocityAnalytic.represents_stokesGraphVelocity (L := L) hL2 hη hν₀ hν₁ γ
  have hGAn : ∀ h₀ : LittleHolder L 3 ν, (∀ z, 0 < h₀ z) → AnalyticAt ℝ G h₀ :=
    fun h₀ hh₀ => Prop01GraphVelocityAnalytic.analyticAt_stokesGraphVelocity
      (L := L) hL2 hη hν₀ hν₁ γ hh₀
  obtain ⟨h14a, h14b, h14c⟩ :=
    Prop01LocalAnalytic.clauses1to4 (L := L) hη hγ hν₀ hν₁ hL3 G hG hGAn
  exact ⟨h14a, h14b, h14c,
    Prop01HigherOrderPersistence.higherOrderPersistence (L := L) hη hγ hν₀ hν₁ hL3 G hG hGAn⟩

/-- Proposition 7.1 on the local Stokes graph evolution and continuation. -/
theorem result : Prop01Statement.statement :=
  of_inputs AppA.Lemma05.result Lemma03.result

end

end DropFormation.Manuscript.S07.Prop01
