import DropFormation.Manuscript.AppA.Lemma02FixedDomainCompactDilationLimit
import DropFormation.Manuscript.AppA.Lemma02FixedDomainCompactRadialWeak
import Mathlib.Analysis.Convex.Topology

/-!
# Rellich compactness on the reference unit cylinder
-/

open MeasureTheory Set

namespace DropFormation.Manuscript.AppA.Lemma02FixedDomainCompactDilationCylinder

open Lemma02FixedDomainCompact (valueProjection)
open Lemma02FixedDomainCompactDilationLimit
open Lemma02FixedDomainCompactRadialWeak (eLpNorm_radial_sub_le)

/-- The weak `H¹` value projection is compact on any bounded open star-convex
cut whose closed domain moves into its interior under inward dilation. -/
theorem isCompactOperator_starConvex_valueProjection {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] [FiniteDimensional ℝ F]
    {Ω : Set Cartesian} (hΩ : IsOpen Ω) (hBound : Bornology.IsBounded Ω)
    (hStar : StarConvex ℝ (0 : Cartesian) Ω)
    (hInward : ∀ r ∈ Ioo (0 : ℝ) 1, closure Ω ⊆ (fun x : Cartesian => r • x) ⁻¹' Ω) :
    IsCompactOperator (valueProjection volume Ω (F := F)) := by
  obtain ⟨R, hR⟩ := hBound.exists_norm_le
  refine isCompactOperator_valueProjection_of_radial_estimate hΩ hBound (le_max_right R 0)
    hInward fun r hr v => ?_
  exact eLpNorm_radial_sub_le hΩ hStar (le_max_right R 0) hr.1 hr.2.le
    (fun x hx => (hR x hx).trans (le_max_left R 0))
    (Lp.memLp v.val.1) (Lp.memLp v.val.2) v.prop

/-- Weak `H¹` embeds compactly into `L²` on bounded open convex cuts
centered at an interior point. -/
theorem isCompactOperator_convex_valueProjection {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] [FiniteDimensional ℝ F]
    {Ω : Set Cartesian} (hΩ : IsOpen Ω) (hBound : Bornology.IsBounded Ω)
    (hConvex : Convex ℝ Ω) (hZero : (0 : Cartesian) ∈ Ω) :
    IsCompactOperator (valueProjection volume Ω (F := F)) := by
  refine isCompactOperator_starConvex_valueProjection hΩ hBound (hConvex.starConvex hZero) ?_
  intro r hr x hx
  have hSeg : r • x ∈ openSegment ℝ (0 : Cartesian) x :=
    ⟨1 - r, r, sub_pos.mpr hr.2, hr.1, by ring, by simp⟩
  have hZeroInterior : (0 : Cartesian) ∈ interior Ω := by simpa only [hΩ.interior_eq] using hZero
  have hMem := hConvex.openSegment_interior_closure_subset_interior hZeroInterior hx hSeg
  change r • x ∈ Ω
  simpa only [hΩ.interior_eq] using hMem

/-- The value projection of the weak `H¹` jets on the fixed reference cylinder
is compact into `L²`. -/
theorem isCompactOperator_unitCylinder_valueProjection {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] [FiniteDimensional ℝ F] :
    IsCompactOperator (valueProjection volume unitCylinder (F := F)) := by
  exact isCompactOperator_starConvex_valueProjection isOpen_unitCylinder isBounded_unitCylinder
    starConvex_unitCylinder
    (fun _ hr => image_subset_iff.mp (homothety_closure_unitCylinder_subset hr.1 hr.2))

end DropFormation.Manuscript.AppA.Lemma02FixedDomainCompactDilationCylinder
