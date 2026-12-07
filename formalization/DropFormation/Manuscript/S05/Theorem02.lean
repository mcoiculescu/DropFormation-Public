import DropFormation.Manuscript.AppB.Lemma01
import DropFormation.Manuscript.AppC.Prop01
import DropFormation.Manuscript.AppC.Lemma06
import DropFormation.Manuscript.S05.WindowDuhamelBounds
import DropFormation.Manuscript.S05.Theorem02WindowInterpolation
import DropFormation.Manuscript.S05.Theorem02Statement

/-!
# Theorem 5.2 (`DropFormation.Manuscript.S05.Theorem02`)

This file proves Theorem 5.2 (`DropFormation.Manuscript.S05.Theorem02Statement.statement`)
from `WindowDuhamelBounds.exists_windowTenthEstimate` and
`Theorem02WindowInterpolation.window_center_bounds_of_tenth_estimate`.
-/

namespace DropFormation.Manuscript.S05.Theorem02

open DropFormation.Manuscript.S05.WindowDuhamelBounds
open DropFormation.Manuscript.S05.Theorem02WindowInterpolation

/-- Proof of Theorem 5.2 parameterized over `AppB.Lemma01Statement.statement`,
`AppC.Prop01Statement.statement`, and `AppC.Lemma06Statement.statement`. -/
theorem of_inputs_of_C6
    (hB1 : DropFormation.Manuscript.AppB.Lemma01Statement.statement)
    (hC1 : DropFormation.Manuscript.AppC.Prop01Statement.statement)
    (hC6 : DropFormation.Manuscript.AppC.Lemma06Statement.statement) :
    DropFormation.Manuscript.S05.Theorem02Statement.statement := by
  intro α hα hα₁ A K BD hA hK hBD
  obtain ⟨M₂, CT, hM₂, hCT, hEst⟩ :=
    exists_windowTenthEstimate hα hα₁ hA hK (zero_le_one.trans hBD) hB1 hC1 hC6
  exact ⟨M₂, zero_lt_one.trans_le hM₂,
    window_center_bounds_of_tenth_estimate hα hα₁ hA hBD hM₂ hCT hEst⟩

/-- Proof of Theorem 5.2 parameterized over `AppB.Lemma01Statement.statement` and
`AppC.Prop01Statement.statement`, discharging `AppC.Lemma06Statement.statement` via
`DropFormation.Manuscript.AppC.Lemma06.of_inputs`. -/
theorem of_inputs
    (hB1 : DropFormation.Manuscript.AppB.Lemma01Statement.statement)
    (hC1 : DropFormation.Manuscript.AppC.Prop01Statement.statement) :
    DropFormation.Manuscript.S05.Theorem02Statement.statement :=
  of_inputs_of_C6 hB1 hC1 (DropFormation.Manuscript.AppC.Lemma06.of_inputs hB1)

/-- Theorem 5.2 on moving-window Stokes estimates. -/
theorem result : Theorem02Statement.statement :=
  of_inputs_of_C6 AppB.Lemma01.result AppC.Prop01.result AppC.Lemma06.result

end DropFormation.Manuscript.S05.Theorem02
