import DropFormation.Manuscript.AppA.Lemma03AffineTransport
import DropFormation.Manuscript.AppA.Lemma03GraphChart
import DropFormation.Manuscript.AppB.Lemma01SideFlattening
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Volume in the flattened side coordinates

The rigid coordinate change preserves Cartesian volume. In the resulting
product coordinates the graph shear is a translation on each last-coordinate
fibre, so it also preserves volume for measurable heights.
-/

namespace DropFormation.Manuscript.AppB.Lemma01SideVolume

open MeasureTheory Set ScreenedPressureSlab Lemma01SideChart Lemma01SideFlattening
  AppA.Lemma03AffineTransport AppA.Lemma03GraphChart AppA.Lemma05NormalShear

noncomputable section

theorem measurable_sideHeight {h : ℝ → ℝ} (hh : Measurable h) : Measurable (sideHeight h) := by
  let p₀ : Transverse →L[ℝ] ℝ := EuclideanSpace.proj 0
  let p₁ : Transverse →L[ℝ] ℝ := EuclideanSpace.proj 1
  change Measurable (fun b => -Real.sqrt (h (p₁ b) ^ 2 - (p₀ b) ^ 2))
  exact (Real.continuous_sqrt.measurable.comp
    (((hh.comp p₁.continuous.measurable).pow_const 2).sub (p₀.continuous.measurable.pow_const 2))).neg

/-- The side chart as a measurable equivalence of Cartesian space. -/
def sideVolumeEquiv {h : ℝ → ℝ} (hh : Measurable h) : Cartesian ≃ᵐ Cartesian :=
  let B := (cartesianSplit (Fin.last 2)).toHomeomorph.toMeasurableEquiv
  ((sideCoordinates.toHomeomorph.toMeasurableEquiv.trans B).trans
    (graphShear (measurable_sideHeight hh)).symm).trans B.symm

private theorem cartesianSplit_last_fst (x : Cartesian) :
    (cartesianSplit (Fin.last 2) x).1 = horizontal x := by
  ext i
  rw [cartesianSplit_fst_apply, horizontal_apply, Fin.succAbove_last]

theorem sideVolumeEquiv_apply {h : ℝ → ℝ} (hh : Measurable h) (x : Cartesian) :
    sideVolumeEquiv hh x = flattenSide h x := by
  let B := cartesianSplit (Fin.last 2)
  let y := sideCoordinates x
  apply B.injective
  change B (B.symm ((graphShear (measurable_sideHeight hh)).symm (B y))) =
    B (unshear (sideHeight h) y)
  rw [B.apply_symm_apply]
  apply Prod.ext
  · change (B y).1 = (B (unshear (sideHeight h) y)).1
    simp only [B, cartesianSplit_last_fst, horizontal_unshear]
  · change (B y).2 - sideHeight h (B y).1 = (B (unshear (sideHeight h) y)).2
    rw [cartesianSplit_last_fst]
    simp [B, unshear, axis]

theorem sideVolumeEquiv_symm_apply {h : ℝ → ℝ} (hh : Measurable h) (q : Cartesian) :
    (sideVolumeEquiv hh).symm q = unflattenSide h q := by
  apply (sideVolumeEquiv hh).injective
  rw [MeasurableEquiv.apply_symm_apply, sideVolumeEquiv_apply, flattenSide_unflattenSide]

theorem measurePreserving_sideVolumeEquiv {h : ℝ → ℝ} (hh : Measurable h) :
    MeasurePreserving (sideVolumeEquiv hh) (volume : Measure Cartesian) volume := by
  let B := (cartesianSplit (Fin.last 2)).toHomeomorph.toMeasurableEquiv
  let G := graphShear (measurable_sideHeight hh)
  have hB := measurePreserving_cartesianSplit (Fin.last 2)
  have hG := graphShear_measurePreserving (volume : Measure Transverse) (measurable_sideHeight hh)
  exact (hB.symm B).comp ((hG.symm G).comp (hB.comp sideCoordinates.measurePreserving))

theorem measurePreserving_flattenSide {h : ℝ → ℝ} (hh : Measurable h) :
    MeasurePreserving (flattenSide h) (volume : Measure Cartesian) volume := by
  have hEq : (sideVolumeEquiv hh : Cartesian → Cartesian) = flattenSide h :=
    funext (sideVolumeEquiv_apply hh)
  rw [← hEq]
  exact measurePreserving_sideVolumeEquiv hh

theorem measurePreserving_unflattenSide {h : ℝ → ℝ} (hh : Measurable h) :
    MeasurePreserving (unflattenSide h) (volume : Measure Cartesian) volume := by
  have hEq : ((sideVolumeEquiv hh).symm : Cartesian → Cartesian) = unflattenSide h :=
    funext (sideVolumeEquiv_symm_apply hh)
  rw [← hEq]
  exact (measurePreserving_sideVolumeEquiv hh).symm (sideVolumeEquiv hh)

theorem preimage_flattenedSidePatch_inter_pos {h : ℝ → ℝ}
    (hLower : ∀ z ∈ Ioo (-1 : ℝ) 1, (9 / 10 : ℝ) ≤ h z) :
    flattenSide h ⁻¹' (flattenedSidePatch h ∩ {q | 0 < q 2}) = positiveSidePatch ∩ unitSlab h 1 := by
  ext x
  change (flattenSide h x ∈ flattenedSidePatch h ∧ 0 < flattenSide h x 2) ↔
    x ∈ positiveSidePatch ∧ x ∈ unitSlab h 1
  have hPatch : flattenSide h x ∈ flattenedSidePatch h ↔ x ∈ positiveSidePatch := by
    simpa only [unflattenSide_flattenSide] using
      (unflattenSide_mem_positiveSidePatch (h := h) (q := flattenSide h x)).symm
  rw [hPatch]
  exact and_congr_right fun hx => (mem_unitSlab_iff_flattenSide_pos hLower hx).symm

private theorem measurePreserving_sideVolumeEquiv_fluid {h : ℝ → ℝ} (hh : Measurable h)
    (hLower : ∀ z ∈ Ioo (-1 : ℝ) 1, (9 / 10 : ℝ) ≤ h z) :
    MeasurePreserving (sideVolumeEquiv hh)
      (volume.restrict (positiveSidePatch ∩ unitSlab h 1))
      (volume.restrict (flattenedSidePatch h ∩ {q | 0 < q 2})) := by
  have hPreimage : sideVolumeEquiv hh ⁻¹' (flattenedSidePatch h ∩ {q | 0 < q 2}) =
      positiveSidePatch ∩ unitSlab h 1 := by
    have hEq : (sideVolumeEquiv hh : Cartesian → Cartesian) = flattenSide h :=
      funext (sideVolumeEquiv_apply hh)
    rw [hEq, preimage_flattenedSidePatch_inter_pos hLower]
  rw [← hPreimage]
  exact (measurePreserving_sideVolumeEquiv hh).restrict_preimage_emb
    (sideVolumeEquiv hh).measurableEmbedding _

/-- Flattening transports the physical fluid volume to the restricted
volume on the positive side of the flat boundary. -/
theorem measurePreserving_flattenSide_fluid {h : ℝ → ℝ} (hh : Measurable h)
    (hLower : ∀ z ∈ Ioo (-1 : ℝ) 1, (9 / 10 : ℝ) ≤ h z) :
    MeasurePreserving (flattenSide h)
      (volume.restrict (positiveSidePatch ∩ unitSlab h 1))
      (volume.restrict (flattenedSidePatch h ∩ {q | 0 < q 2})) := by
  have hEq : (sideVolumeEquiv hh : Cartesian → Cartesian) = flattenSide h :=
    funext (sideVolumeEquiv_apply hh)
  rw [← hEq]
  exact measurePreserving_sideVolumeEquiv_fluid hh hLower

theorem measurePreserving_unflattenSide_fluid {h : ℝ → ℝ} (hh : Measurable h)
    (hLower : ∀ z ∈ Ioo (-1 : ℝ) 1, (9 / 10 : ℝ) ≤ h z) :
    MeasurePreserving (unflattenSide h)
      (volume.restrict (flattenedSidePatch h ∩ {q | 0 < q 2}))
      (volume.restrict (positiveSidePatch ∩ unitSlab h 1)) := by
  have hEq : ((sideVolumeEquiv hh).symm : Cartesian → Cartesian) = unflattenSide h :=
    funext (sideVolumeEquiv_symm_apply hh)
  rw [← hEq]
  exact (measurePreserving_sideVolumeEquiv_fluid hh hLower).symm (sideVolumeEquiv hh)

end

end DropFormation.Manuscript.AppB.Lemma01SideVolume
