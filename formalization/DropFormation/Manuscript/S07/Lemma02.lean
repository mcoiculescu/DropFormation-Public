import DropFormation.Manuscript.AppA.Lemma05
import DropFormation.Manuscript.S07.Lemma02Core

/-! Lemma 7.2 follows from the local and fixed-tube Stokes estimates of A.5. -/

namespace DropFormation.Manuscript.S07.Lemma02

/-- Lemma 7.2 on the augmented periodic Stokes inverse. -/
theorem result : Lemma02Statement.statement :=
  of_inputs AppA.Lemma05.result

end DropFormation.Manuscript.S07.Lemma02
