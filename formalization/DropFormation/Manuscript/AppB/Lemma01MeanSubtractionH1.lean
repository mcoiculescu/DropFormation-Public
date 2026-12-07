import DropFormation.Manuscript.AppA.Lemma03PhysicalH1
import DropFormation.Manuscript.AppB.Lemma01MeanSubtraction

/-!
# Axial mean subtraction in the weak H¹ space

A constant axial translation has zero weak derivative. Adding it to the
velocity leaves the first derivative in the weak traction identity intact.
-/

namespace DropFormation.Manuscript.AppB.Lemma01MeanSubtraction

open MeasureTheory AppA.Lemma03LocalMollify AppA.Lemma03PhysicalH1 AppA.Lemma03WeakClosure
open ScreenedPressureSlab
open scoped ENNReal

/-- Subtracting the axial mean preserves the weak H¹ derivative. -/
theorem weakDerivative_subtractSlabAxialMean {h : ℝ → ℝ} {a : ℝ}
    {W : Cartesian → Cartesian} {A : Cartesian → Cartesian →L[ℝ] Cartesian}
    (hFinite : volume (unitSlab h a) < ∞)
    (hW : MemLp W 2 (volume.restrict (unitSlab h a)))
    (hA : MemLp A 2 (volume.restrict (unitSlab h a)))
    (hWeak : WeakDerivative volume (unitSlab h a) W A) :
    MemLp (subtractSlabAxialMean h a W) 2 (volume.restrict (unitSlab h a)) ∧
      WeakDerivative volume (unitSlab h a) (subtractSlabAxialMean h a W) A := by
  let _ : IsFiniteMeasure (volume.restrict (unitSlab h a)) :=
    isFiniteMeasure_restrict.mpr hFinite.ne
  let b : Cartesian := -(slabAxialMean h a W • axialUnit)
  let c : Cartesian → Cartesian := fun _ => b
  have hc₀ : WeakDerivative volume (unitSlab h a) c 0 := by
    have hc : ContDiff ℝ 1 c := contDiff_const
    have hcDeriv : fderiv ℝ c = 0 := fderiv_fun_const b
    rw [← hcDeriv]
    exact weakDerivative_fderiv (μ := volume) (Ω := unitSlab h a) hc
  have hc₂ : MemLp c 2 (volume.restrict (unitSlab h a)) := memLp_const b
  have hZero : MemLp (0 : Cartesian → Cartesian →L[ℝ] Cartesian) 2
      (volume.restrict (unitSlab h a)) := memLp_const (0 : Cartesian →L[ℝ] Cartesian)
  have hMean : W + c = subtractSlabAxialMean h a W := by
    funext x
    simp only [Pi.add_apply, c, b, subtractSlabAxialMean, sub_eq_add_neg]
  refine ⟨hMean ▸ hW.add hc₂, ?_⟩
  simpa only [hMean, add_zero] using weakDerivative_add hWeak hc₀ hW hc₂ hA hZero

end DropFormation.Manuscript.AppB.Lemma01MeanSubtraction
