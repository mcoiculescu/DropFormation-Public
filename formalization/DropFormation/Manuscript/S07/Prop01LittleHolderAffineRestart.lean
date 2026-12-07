import DropFormation.Manuscript.S07.Prop01AffineRestartCandidate
import DropFormation.Manuscript.S07.Prop01AxialTranslationContinuity

/-!
# The little Hölder affine restart

The translation isometries and continuity of their orbits supply the
shift of the continuous candidate path from Proposition 7.1.
-/

namespace DropFormation.Manuscript.S07.Prop01LittleHolderAffineRestart

open Filter Set
open scoped Topology
open Prop01AffineRestartCandidate Prop01AxialTranslation Prop01AxialTranslationContinuity

/-- The actual periodic little Hölder translations produce the continuous
affine restart candidate on the full local time interval. -/
theorem exists_continuous_littleHolder_affine_restart_candidate
    {L α T t₀ ℓ : ℝ} [Fact (0 < L)] {h : ℝ → AddCircle L → ℝ}
    (hα : α ∈ Ioo (0 : ℝ) 1) (hReg : HasGraphTimeRegularity (Ico 0 T) α h)
    (ht₀ : 0 ≤ t₀) (hℓ : 0 < ℓ) (hRoom : t₀ + ℓ < T) :
    ∃ W : (ℝ × ℝ) → C(Icc (0 : ℝ) ℓ, LittleHolder L 3 α), Continuous W ∧
      ∀ᶠ qb in 𝓝 ((1, 0) : ℝ × ℝ), ∀ (τ : Icc (0 : ℝ) ℓ) (z : ℝ),
        liftCircle L (W qb τ) z =
          liftCircle L (h (t₀ + qb.1 * (τ : ℝ))) (z + qb.2 * (τ : ℝ)) := by
  let shift (s : ℝ) (v : LittleHolder L 3 α) := translateLittleHolder s v
  have hL : 0 < L := Fact.out
  refine exists_continuous_affine_restart_candidate hReg ht₀ hℓ hRoom shift ?_ ?_
  · exact continuous_uncurry_of_isometry
      (fun s ↦ (translateLittleHolder (L := L) (k := 3) (α := α) s).isometry)
      (continuous_translateLittleHolder hL hα.1.le hα.2.le)
  · intro a v z
    simp only [shift, liftCircle, translateLittleHolder_apply, AddCircle.coe_add]

end DropFormation.Manuscript.S07.Prop01LittleHolderAffineRestart
