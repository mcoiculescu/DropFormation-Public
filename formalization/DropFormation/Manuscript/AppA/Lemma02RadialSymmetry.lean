import DropFormation.Manuscript.AppA.Lemma01PiolaDensity
import DropFormation.Manuscript.AppA.Lemma02SlabSymmetry
import DropFormation.Manuscript.AppC.Lemma02GraphChartBounds

/-!
# The radial chart transports the slab symmetries

The chart commutes with axial rotations and scales the azimuthal direction
by the radial factor. The chart and its inverse transport both almost-
everywhere conditions between the reference cylinder and the graph slab.
-/

open Filter Function MeasureTheory Set

namespace DropFormation.Manuscript.AppA.Lemma02RadialSymmetry

open AppB.ScreenedPressureSlab AppC.Lemma02RadiusSlab AppC.Prop01GraphChange
  Lemma01PiolaDensity Lemma02SlabSymmetry

theorem radialMap_rotateCartesian (b : ℝ → ℝ) (θ : ℝ) (x : Cartesian) :
    radialMap b (rotateCartesian θ x) = rotateCartesian θ (radialMap b x) := by
  ext i
  fin_cases i <;> simp [rotateCartesian] <;> ring

private theorem radialMap_azimuthal (b : ℝ → ℝ) (x v : Cartesian) :
    -(radialMap b x) 1 * v 0 + (radialMap b x) 0 * v 1 =
      b (x 2) * (-x 1 * v 0 + x 0 * v 1) := by
  simp only [radialMap_zero, radialMap_one]
  ring

private theorem slabSymmetric_comp_radial {h₁ h₂ b : ℝ → ℝ} {a : ℝ}
    {u : Cartesian → Cartesian} (hb : ∀ z, b z ≠ 0)
    (hQ : Measure.QuasiMeasurePreserving (radialMap b)
      (volume.restrict (unitSlab h₁ a)) (volume.restrict (unitSlab h₂ a)))
    (hu : SlabSymmetric h₂ a u) : SlabSymmetric h₁ a (u ∘ radialMap b) := by
  constructor
  · intro θ
    filter_upwards [hQ.ae (hu.1 θ)] with x hx
    change u (radialMap b (rotateCartesian θ x)) = rotateCartesian θ (u (radialMap b x))
    rw [radialMap_rotateCartesian]
    exact hx
  · filter_upwards [hQ.ae hu.2] with x hx
    change -x 1 * u (radialMap b x) 0 + x 0 * u (radialMap b x) 1 = 0
    exact (mul_eq_zero.mp ((radialMap_azimuthal b x (u (radialMap b x))).symm.trans hx)).resolve_left
      (hb (x 2))

/-- A physical velocity is axisymmetric and swirl-free almost everywhere if
and only if its ordinary reference pullback is. -/
theorem slabSymmetric_graphChart_iff {R a : ℝ} (hR : 0 < R) {h : ℝ → ℝ}
    (hc : ContDiff ℝ 1 h) (hp : ∀ z, 0 < h z) {u : Cartesian → Cartesian} :
    SlabSymmetric (fun _ => R) a (u ∘ graphChart hR hc.continuous hp) ↔ SlabSymmetric h a u := by
  let F := graphChart hR hc.continuous hp
  let U := unitSlab (fun _ => R) a
  let V := unitSlab h a
  have hU : IsOpen U := isOpen_unitSlab (fun _ _ => continuousAt_const)
  have hV : IsOpen V := isOpen_unitSlab (fun _ _ => hc.continuous.continuousAt)
  have hPre : F ⁻¹' V = U := graphChart_preimage_unitSlab hR hc.continuous hp
  have hIm : F '' U = V := by
    rw [← hPre, image_preimage_eq _ F.surjective]
  have hImInv : F.symm '' V = U := (F.toEquiv.image_symm_eq_preimage V).trans hPre
  have hF : ContDiff ℝ 1 F := graphChart_contDiff hR hc hp
  have hFinv : ContDiff ℝ 1 F.symm := graphChart_symm_contDiff hR hc hp
  constructor
  · intro hPull
    have hQ : Measure.QuasiMeasurePreserving F.symm (volume.restrict V) (volume.restrict U) := by
      rw [← hImInv]
      exact quasiMeasurePreserving_chart F.symm hFinv hF hV.measurableSet
    have hSym : SlabSymmetric h a ((u ∘ F) ∘ F.symm) := slabSymmetric_comp_radial
      (b := fun z => (h z / R)⁻¹) (fun z => inv_ne_zero (div_pos (hp z) hR).ne') hQ hPull
    rwa [show (u ∘ F) ∘ F.symm = u from funext fun x => by
      simp only [Function.comp_apply, F.apply_symm_apply]] at hSym
  · intro hPhysical
    have hQ : Measure.QuasiMeasurePreserving F (volume.restrict U) (volume.restrict V) := by
      rw [← hIm]
      exact quasiMeasurePreserving_chart F hF hFinv hU.measurableSet
    exact slabSymmetric_comp_radial (b := fun z => h z / R)
      (fun z => (div_pos (hp z) hR).ne') hQ hPhysical

end DropFormation.Manuscript.AppA.Lemma02RadialSymmetry
