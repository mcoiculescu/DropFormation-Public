import DropFormation.Manuscript.AppC.Lemma02RadiusSlab
import DropFormation.Manuscript.AppC.Lemma03SlabLiftGlue
import DropFormation.Manuscript.AppC.Prop01GraphChange

/-!
# Translating the unit-width slabs to the integer partition

The end planes have zero three-dimensional volume. Each disjoint
integer slab can therefore use the lift on its translated open slab.
-/

namespace DropFormation.Manuscript.AppC.Lemma03SlabTranslate

open Filter MeasureTheory Set
open AppB.ScreenedPressureSlab (transversePart unitSlab isOpen_unitSlab)
open Lemma02RadiusSlab (axialShift)
open Lemma02RampCancellation (ae_axial_ne)
open Lemma03SlabLiftGlue
open Prop01GraphChange (graphTube isOpen_graphTube)
open scoped ContDiff

noncomputable section

def slabCenter (i : ℤ) : ℝ := (i : ℝ) + 1 / 2

def translateSlab (i : ℤ) (x : Cartesian) : Cartesian := axialShift (slabCenter i) + x

def translatedHeight (h : ℝ → ℝ) (i : ℤ) (z : ℝ) : ℝ := h (slabCenter i + z)

def openIntegerSlab (h : ℝ → ℝ) (i : ℤ) : Set Cartesian :=
  {x ∈ graphTube h | x 2 ∈ Ioo (i : ℝ) ((i : ℝ) + 1)}

theorem contDiff_translatedHeight {n : ℕ∞ω} {h : ℝ → ℝ} (hh : ContDiff ℝ n h) (i : ℤ) :
    ContDiff ℝ n (translatedHeight h i) := hh.comp (contDiff_const.add contDiff_id)

theorem deriv_translatedHeight {h : ℝ → ℝ} (hh : Differentiable ℝ h) (i : ℤ) (z : ℝ) :
    deriv (translatedHeight h i) z = deriv h (slabCenter i + z) := by
  have ht : HasDerivAt (fun z => slabCenter i + z) 1 z := (hasDerivAt_id z).const_add _
  change deriv (h ∘ fun x => slabCenter i + x) z = _
  simpa only [mul_one] using ((hh (slabCenter i + z)).hasDerivAt.comp z ht).deriv

theorem translateSlab_preimage (h : ℝ → ℝ) (i : ℤ) :
    translateSlab i ⁻¹' openIntegerSlab h i = unitSlab (translatedHeight h i) (1 / 2) := by
  ext x
  have hz : translateSlab i x 2 = slabCenter i + x 2 := by
    simp [translateSlab, axialShift, PiLp.add_apply, PiLp.smul_apply]
  have hr : transversePart (translateSlab i x) = transversePart x := by
    ext j
    fin_cases j <;> simp [transversePart, translateSlab, axialShift, PiLp.add_apply, PiLp.smul_apply]
  change (‖transversePart (translateSlab i x)‖ < h (translateSlab i x 2) ∧
      translateSlab i x 2 ∈ Ioo (i : ℝ) ((i : ℝ) + 1)) ↔
    (|x 2| < 1 / 2 ∧ ‖transversePart x‖ < translatedHeight h i (x 2))
  rw [hz, hr, abs_lt, translatedHeight]
  constructor
  · rintro ⟨hRad, hAx⟩
    exact ⟨⟨by dsimp [slabCenter] at hAx; linarith only [hAx.1],
      by dsimp [slabCenter] at hAx; linarith only [hAx.2]⟩, hRad⟩
  · rintro ⟨hAx, hRad⟩
    exact ⟨hRad, ⟨by dsimp [slabCenter]; linarith only [hAx.1],
      by dsimp [slabCenter]; linarith only [hAx.2]⟩⟩

theorem openIntegerSlab_ae_eq (h : ℝ → ℝ) (i : ℤ) :
    openIntegerSlab h i =ᵐ[(volume : Measure Cartesian)] integerSlab (graphTube h) i := by
  filter_upwards [ae_axial_ne (i : ℝ)] with x hx
  change (x ∈ graphTube h ∧ x 2 ∈ Ioo (i : ℝ) ((i : ℝ) + 1)) =
    (x ∈ graphTube h ∧ ⌊x 2⌋ = i)
  rw [Int.floor_eq_iff]
  apply propext
  constructor
  · exact fun ⟨hr, hz⟩ => ⟨hr, hz.1.le, hz.2⟩
  · exact fun ⟨hr, hl, hu⟩ => ⟨hr, lt_of_le_of_ne hl (Ne.symm hx), hu⟩

theorem measurePreserving_translateSlab {h : ℝ → ℝ} (hh : Continuous h) (i : ℤ) :
    MeasurePreserving (translateSlab i) (volume.restrict (unitSlab (translatedHeight h i) (1 / 2)))
      (volume.restrict (integerSlab (graphTube h) i)) := by
  have hOpen : IsOpen (openIntegerSlab h i) := (isOpen_graphTube hh).inter
    (isOpen_Ioo.preimage (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 2).continuous)
  have hPres : MeasurePreserving (translateSlab i) volume volume := measurePreserving_add_left volume _
  have hs := hPres.restrict_preimage hOpen.measurableSet
  rw [translateSlab_preimage h i, Measure.restrict_congr_set (openIntegerSlab_ae_eq h i)] at hs
  exact hs

end

end DropFormation.Manuscript.AppC.Lemma03SlabTranslate
