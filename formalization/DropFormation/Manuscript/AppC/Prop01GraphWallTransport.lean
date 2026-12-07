import DropFormation.Manuscript.AppC.Prop01GraphBoundary
import DropFormation.Manuscript.AppC.Prop01GraphChange

/-!
# Wall test pairings in the fixed-cylinder coordinates

The reference wall uses the angular parametrization with measure `R dθ dz`.
-/

namespace DropFormation.Manuscript.AppC.Prop01GraphWallTransport

open Prop01GraphChange Prop01GraphBoundary
open MeasureTheory
open scoped InnerProductSpace

noncomputable section

theorem graphChart_wallParam {R : ℝ} (hR : 0 < R) {h : ℝ → ℝ}
    (hc : Continuous h) (hh : ∀ z, 0 < h z) (θ z : ℝ) :
    graphChart hR hc hh (wallParam (fun _ => R) θ z) = wallParam h θ z := by
  change radialMap (fun z => h z / R) (wallParam (fun _ => R) θ z) = wallParam h θ z
  ext i
  fin_cases i
  · change h z / R * (R * Real.cos θ) = h z * Real.cos θ
    rw [← mul_assoc, div_mul_cancel₀ _ hR.ne']
  · change h z / R * (R * Real.sin θ) = h z * Real.sin θ
    rw [← mul_assoc, div_mul_cancel₀ _ hR.ne']
  · rfl

/-- After pulling the test field back, the wall pairing has the reference
measure and the coefficient `h N / R` in the load. -/
theorem wallPairing_pullback {R : ℝ} (hR : 0 < R) {h : ℝ → ℝ}
    (hc : Continuous h) (hh : ∀ z, 0 < h z) (e θ z : ℝ) (v : Cartesian → Cartesian) :
    ⟪wallDensity h θ z •
      ((-graphCurvature h z) • wallNormal h θ z - stretchStress R e (wallNormal h θ z)),
      v (wallParam h θ z)⟫_ℝ =
    R * ⟪wallLoad R e h θ z, (v ∘ graphChart hR hc hh) (wallParam (fun _ => R) θ z)⟫_ℝ := by
  have hRwall : wallDensity (fun _ => R) θ z = R := by
    rw [wallDensity_eq hR.le θ]
    simp [normalFactor]
  rw [← wallDensity_smul_wallLoad hR e (hh z).le θ, hRwall, real_inner_smul_left,
    Function.comp_apply, graphChart_wallParam hR hc hh θ z]

/-- The lateral weak load on an axial slab in the two wall parametrizations. -/
theorem integral_wallPairing_pullback {R : ℝ} (hR : 0 < R) {h : ℝ → ℝ}
    (hc : Continuous h) (hh : ∀ z, 0 < h z) (e a b : ℝ) (v : Cartesian → Cartesian) :
    (∫ z in a..b, ∫ θ in (0 : ℝ)..(2 * Real.pi),
      ⟪wallDensity h θ z •
          ((-graphCurvature h z) • wallNormal h θ z - stretchStress R e (wallNormal h θ z)),
        v (wallParam h θ z)⟫_ℝ) =
    ∫ z in a..b, ∫ θ in (0 : ℝ)..(2 * Real.pi),
      R * ⟪wallLoad R e h θ z, (v ∘ graphChart hR hc hh) (wallParam (fun _ => R) θ z)⟫_ℝ := by
  apply intervalIntegral.integral_congr
  intro z _
  apply intervalIntegral.integral_congr
  intro θ _
  exact wallPairing_pullback hR hc hh e θ z v

end

end DropFormation.Manuscript.AppC.Prop01GraphWallTransport
