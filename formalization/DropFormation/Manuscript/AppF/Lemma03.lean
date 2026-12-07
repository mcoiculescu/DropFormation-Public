import DropFormation.Manuscript.AppF.Lemma03WindowEnergyForm
import DropFormation.Manuscript.AppF.Lemma03Statement
import DropFormation.Manuscript.AppF.Lemma03LocalEstimates
import DropFormation.Manuscript.S05.Prop01Rate

/-!
# Bounds on a time slice (Lemma F.3)

The window-energy form of Lemma F.3 (`result_of_windowEnergy`) and its
frame definitions live in `DropFormation.Manuscript.AppF.Lemma03WindowEnergyForm`
so that Appendix B can share the definitions without an import cycle.
They are re-exported here under `DropFormation.Manuscript.AppF.Lemma03`,
together with `result : Lemma03Statement.statement`, proved by discharging
`WindowEnergyEstimate` via `Lemma03LocalEstimates.windowEnergyEstimate_of_classicalStokes`.
-/

namespace DropFormation.Manuscript.AppF.Lemma03

open Set
open DropFormation.Manuscript.AppF.Lemma03WindowEnergyForm
open DropFormation.Manuscript.AppF.Lemma03Statement
open DropFormation.Manuscript.AppF.Lemma03LocalEstimates
open DropFormation.Manuscript.S05.Prop01Rate

export DropFormation.Manuscript.AppF.Lemma03WindowEnergyForm
  (jet naturalDistance radiusFrame envelope
   frame_jet frame_distance frame_height
   gradedSize gradedSize_nonneg
   windowDomain windowEnergy localSize screenedSize
   WindowEnergyEstimate absorb_energy result_of_windowEnergy)

/-- Lemma F.3 (`boot:frame-slice`, `reference/manuscript/proof-bootstrap-support.tex`,
lines 154–163): on any periodic classical Stokes slice satisfying the bootstrap frame
hypotheses, `(D1)`, `(D2)`, and `(D4)` hold on `|x| ≤ M` for sufficiently small `ε`. -/
theorem result : Lemma03Statement.statement := by
  intro α ω C C₄ hα hα1 hω hω1 hC hC₄
  obtain ⟨CD, hCD, KE, hKE, A₀, hA₀, hMain⟩ :=
    result_of_windowEnergy hα hα1 hω hω1 μC_pos hC hC₄ energyConstant_nonneg
  refine ⟨CD, hCD, KE, hKE, ?_⟩
  intro Cσ hCσ
  refine ⟨A₀ / Cσ, div_pos hA₀ hCσ, ?_⟩
  intro L hL S Z ρ M ε c hε hε0 hHyp
  let _ : Fact (0 < L) := ⟨hL⟩
  have hA : 0 < Cσ * ε := mul_pos hCσ hε
  have hAsmall : Cσ * ε ≤ A₀ := by
    calc Cσ * ε ≤ Cσ * (A₀ / Cσ) := mul_le_mul_of_nonneg_left hε0 hCσ.le
      _ = A₀ := mul_div_cancel₀ A₀ hCσ.ne'
  have hPosLift : ∀ z : ℝ, 0 < liftCircle L S.h z := fun z => S.pos (z : AddCircle L)
  have hM1 : 1 ≤ M := by linarith [hHyp.width_ge_two]
  have hEst := windowEnergyEstimate_of_classicalStokes (Z := Z) (c := c) S.smooth S.pos S.stokes
    hHyp.pos_scale hM1 μC_pos (le_refl μC)
  exact hMain (liftCircle L S.h) (Lemma03Statement.windowVelocity S.v Z ρ c) (Cσ * ε) Z ρ M
    S.tension S.smooth hPosLift hA hAsmall hHyp.pos_scale hHyp.tension_ratio hHyp.first_jet
    hHyp.jets hHyp.fourth_modulus hHyp.center_band hHyp.width_ge_two hHyp.width_small hEst

end DropFormation.Manuscript.AppF.Lemma03
