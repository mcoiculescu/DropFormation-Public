import DropFormation.Definitions.Stokes
import DropFormation.Manuscript.AppB.ScreenedOverlap

/-!
# Slabs over the variable-radius tiling

Taking the inverse image under the axial coordinate transfers the partition
and overlap bounds to the liquid tube and the wall.
-/

namespace DropFormation.Manuscript.AppB.ScreenedTiling

open MeasureTheory Set

def innerSlab {X : Type*} {h : ℝ → ℝ} (T : RadiusTiling h) (axial : X → ℝ) (D : Set X)
    (j : ℤ) : Set X := D ∩ axial ⁻¹' innerTile h (T.centre j)

def doubledSlab {X : Type*} {h : ℝ → ℝ} (T : RadiusTiling h) (axial : X → ℝ) (D : Set X)
    (j : ℤ) : Set X := D ∩ axial ⁻¹' doubledTile h (T.centre j)

theorem measurableSet_innerSlab {X : Type*} [MeasurableSpace X] {h : ℝ → ℝ}
    (T : RadiusTiling h) {axial : X → ℝ} (hAxial : Measurable axial) {D : Set X}
    (hD : MeasurableSet D) (j : ℤ) : MeasurableSet (innerSlab T axial D j) :=
  hD.inter (hAxial measurableSet_Ico)

theorem measurableSet_doubledSlab {X : Type*} [MeasurableSpace X] {h : ℝ → ℝ}
    (T : RadiusTiling h) {axial : X → ℝ} (hAxial : Measurable axial) {D : Set X}
    (hD : MeasurableSet D) (j : ℤ) : MeasurableSet (doubledSlab T axial D j) :=
  hD.inter (hAxial measurableSet_Ioo)

theorem pairwise_disjoint_innerSlab {X : Type*} {h : ℝ → ℝ} (T : RadiusTiling h)
    (axial : X → ℝ) (D : Set X) : Pairwise (fun i j => Disjoint (innerSlab T axial D i)
      (innerSlab T axial D j)) := by
  intro i j hij
  exact Set.disjoint_left.mpr fun _ hx hy => Set.disjoint_left.mp (T.disjoint hij) hx.2 hy.2

theorem iUnion_innerSlab_eq {X : Type*} {h : ℝ → ℝ} (T : RadiusTiling h)
    (axial : X → ℝ) (D : Set X) : (⋃ j, innerSlab T axial D j) = D := by
  ext x
  rw [mem_iUnion]
  refine ⟨fun ⟨_, hj⟩ => hj.1, fun hx => ?_⟩
  obtain ⟨j, hj⟩ := T.covers (axial x)
  exact ⟨j, hx, hj⟩

theorem doubledSlab_overlap {X : Type*} {h : ℝ → ℝ} {δ : ℝ} (T : RadiusTiling h)
    (axial : X → ℝ) (D : Set X) (hδ₀ : 0 ≤ δ) (hδ : δ ≤ 1 / 40) (hpos : ∀ z, 0 < h z)
    (hLip : ∀ x y, |h x - h y| ≤ δ * |x - y|) (x : X) (J : Finset ℤ)
    (hJ : ∀ j ∈ J, x ∈ doubledSlab T axial D j) : J.card ≤ 12 :=
  doubledTile_overlap T hδ₀ hδ hpos hLip (axial x) J (fun j hj => (hJ j hj).2)

theorem measurableSet_liftedTube_doubledSlab {L : ℝ} {h : AddCircle L → ℝ}
    (hh : Continuous h) (T : RadiusTiling (fun z : ℝ => h (z : AddCircle L))) (j : ℤ) :
    MeasurableSet (doubledSlab T (fun x : Cartesian => x 2) (liftedTube h) j) :=
  measurableSet_doubledSlab T (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 2).measurable
    (isOpen_liftedTube hh).measurableSet j

end DropFormation.Manuscript.AppB.ScreenedTiling
