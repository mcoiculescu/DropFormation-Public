import DropFormation.Manuscript.S01.Theorem01
import DropFormation.Manuscript.S08.PhysicalPinchOff

/-!
# Parameter normalization of Theorem 1.1
-/

namespace DropFormation.Manuscript.S01.Theorem01

open S03.Prop01 (deltaZero two_lt_deltaZero)
open S08.PhysicalPinchOff

/-- The normalized result at each Sobolev order gives the prescribed physical theorem. -/
theorem statement_of_normalizedAt
    (hn : ∀ s : ℝ, 12 ≤ s → ∃ (P : ℝ) (hP : 0 < P),
      @PinchOffAtRegularity P ⟨hP⟩ 1 1 deltaZero
        (Similarity.eulerianProfile deltaZero two_lt_deltaZero) s) : Theorem11Statement := by
  intro L hL η γ hη hγ
  let : Fact (0 < L) := ⟨hL⟩
  exact pinchOffConclusion_of_normalizedAt hη hγ hn

end DropFormation.Manuscript.S01.Theorem01
