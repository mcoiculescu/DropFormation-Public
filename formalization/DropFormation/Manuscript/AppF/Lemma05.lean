import DropFormation.Manuscript.S07.Lemma02
import DropFormation.Manuscript.AppF.Lemma05EvolutionContinuity
import DropFormation.Manuscript.AppF.Lemma05FixedCylinder

/-!
# Proof of Lemma F.5 (`boot:tc`)

Assembling the fixed-cylinder perturbation estimate (`Lemma05FixedCylinder`) and the
evolution continuity, minimizer persistence, and prefix regularity results
(`Lemma05EvolutionContinuity`) proves `AppF.Lemma05Statement.statement` from
`S07.Lemma02Statement.statement`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace DropFormation.Manuscript.AppF.Lemma05

open DropFormation.Manuscript.AppF.Lemma05BootstrapFields
open DropFormation.Manuscript.AppF.Lemma05BootstrapPeriod
open DropFormation.Manuscript.AppF.Lemma05EvolutionContinuity
open DropFormation.Manuscript.AppF.Lemma05FixedCylinder

/-- Lemma F.5 (`boot:tc`): time continuity of the fixed-cylinder, whole-period,
and neck fields along any positive classical Stokes–kinematic evolution with volume-label
reduction, assuming the perturbative Stokes/pressure regularity theorem `Lemma 7.2`. -/
theorem of_inputs (hS07 : S07.Lemma02Statement.statement) :
    AppF.Lemma05Statement.statement := by
  intro L hL S
  have : Fact (0 < L) := ⟨hL⟩
  have : Fact (0 < volumePeriod S.h 0) := fact_volumePeriod_pos S
  have hFix := fixedCylinderData_of_setting hS07 S
  have hLab := physicalLabelJets S.hRed hFix
  exact
    { fixedCylinder := hFix
      tension_cont := hLab.1
      labelZ_jets := hLab.2.1
      height_jets := hLab.2.2.1
      error_jets := hLab.2.2.2.1
      remainder_jets := hLab.2.2.2.2
      height_time_jets := evolution_height_time_jets S hFix
      periodContinuity := fun P hε hδ a b center =>
        periodContinuity_physicalFields S.hRed hFix hε hδ a b center
      persistence := evolution_persistence S hFix
      prefixConclusion := evolution_prefixConclusion S hFix }

/-- Lemma F.5 on time continuity for the local Stokes evolution. -/
theorem result : Lemma05Statement.statement :=
  of_inputs S07.Lemma02.result

end DropFormation.Manuscript.AppF.Lemma05
