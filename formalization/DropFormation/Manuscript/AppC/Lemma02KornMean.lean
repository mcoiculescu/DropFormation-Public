import DropFormation.Manuscript.AppA.Lemma02SlabSymmetry
import DropFormation.Manuscript.AppB.Lemma01MeanSubtraction

/-!
# Axial mean subtraction for a symmetric slab velocity
-/

open Filter MeasureTheory

namespace DropFormation.Manuscript.AppC.Lemma02RadiusSlab

open AppA.Lemma02SlabSymmetry AppB.Lemma01MeanSubtraction AppB.Lemma01OrthogonalAction
open AppB.ScreenedPressureSlab

/-- Removing the axial slab mean preserves both weak velocity symmetries. -/
theorem slabSymmetric_subtractSlabAxialMean {h : ℝ → ℝ} {a : ℝ} {w : Cartesian → Cartesian}
    (hs : SlabSymmetric h a w) : SlabSymmetric h a (subtractSlabAxialMean h a w) := by
  let m := slabAxialMean h a w
  constructor
  · intro θ
    let R := rotation (θ : Real.Angle)
    have hAxis : R axialUnit = axialUnit := by
      change rotateCartesian θ axialUnit = axialUnit
      ext i
      fin_cases i <;> simp [rotateCartesian, axialUnit]
    have hR (x : Cartesian) : R x = rotateCartesian θ x := rfl
    filter_upwards [hs.1 θ] with x hx
    change w (rotateCartesian θ x) - m • axialUnit = R (w x - m • axialUnit)
    rw [map_sub, map_smul, hAxis, hR, hx]
  · filter_upwards [hs.2] with x hx
    change -x 1 * (w x - m • axialUnit) 0 + x 0 * (w x - m • axialUnit) 1 = 0
    simpa [axialUnit, PiLp.sub_apply, PiLp.smul_apply] using hx

end DropFormation.Manuscript.AppC.Lemma02RadiusSlab
