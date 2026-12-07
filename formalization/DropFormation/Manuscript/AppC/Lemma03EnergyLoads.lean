import DropFormation.Manuscript.AppC.Lemma03StrainHilbert

/-!
# The body, wall, and flux functional for the energy inverse

The compact body and wall loads pair with the centrally normalized
velocity and its trace on their support. The flux load pairs with the
global gradient and carries no cut-length cost.
-/

namespace DropFormation.Manuscript.AppC.Lemma03EnergyLoads

open ContinuousLinearMap MeasureTheory
open Lemma03StrainHilbert (Columns)
open scoped InnerProductSpace

noncomputable section

private theorem norm_inner_comp_le {V H : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] (f : H) (A : V →L[ℝ] H) :
    ‖(innerSL ℝ f).comp A‖ ≤ ‖f‖ * ‖A‖ := by
  simpa only [innerSL_apply_norm] using (innerSL ℝ f).opNorm_comp_le A

variable {V X Y Z : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
  {μBody : Measure X} {μWall : Measure Y} {μFlux : Measure Z}

def energyLoad (bulk : V →L[ℝ] Lp Cartesian 2 μBody) (wall : V →L[ℝ] Lp Cartesian 2 μWall)
    (gradient : V →L[ℝ] Lp Columns 2 μFlux)
    (F : Lp Cartesian 2 μBody) (G : Lp Cartesian 2 μWall) (Ψ : Lp Columns 2 μFlux) : V →L[ℝ] ℝ :=
  (innerSL ℝ F).comp bulk + (innerSL ℝ G).comp wall - (innerSL ℝ Ψ).comp gradient

theorem energyLoad_apply (bulk : V →L[ℝ] Lp Cartesian 2 μBody) (wall : V →L[ℝ] Lp Cartesian 2 μWall)
    (gradient : V →L[ℝ] Lp Columns 2 μFlux)
    (F : Lp Cartesian 2 μBody) (G : Lp Cartesian 2 μWall) (Ψ : Lp Columns 2 μFlux) (v : V) :
    energyLoad bulk wall gradient F G Ψ v =
      ⟪F, bulk v⟫_ℝ + ⟪G, wall v⟫_ℝ - ⟪Ψ, gradient v⟫_ℝ := rfl

theorem norm_energyLoad_le (bulk : V →L[ℝ] Lp Cartesian 2 μBody) (wall : V →L[ℝ] Lp Cartesian 2 μWall)
    (gradient : V →L[ℝ] Lp Columns 2 μFlux)
    (F : Lp Cartesian 2 μBody) (G : Lp Cartesian 2 μWall) (Ψ : Lp Columns 2 μFlux)
    {M K L : ℝ} (hBody : ‖bulk‖ ≤ K * (1 + M)) (hWall : ‖wall‖ ≤ K * (1 + M))
    (hFlux : ‖gradient‖ ≤ L) :
    ‖energyLoad bulk wall gradient F G Ψ‖ ≤ K * (1 + M) * (‖F‖ + ‖G‖) + L * ‖Ψ‖ := by
  let u := (innerSL ℝ F).comp bulk
  let w := (innerSL ℝ G).comp wall
  let g := (innerSL ℝ Ψ).comp gradient
  have hu := (norm_inner_comp_le F bulk).trans (mul_le_mul_of_nonneg_left hBody (norm_nonneg F))
  have hw := (norm_inner_comp_le G wall).trans (mul_le_mul_of_nonneg_left hWall (norm_nonneg G))
  have hg := (norm_inner_comp_le Ψ gradient).trans (mul_le_mul_of_nonneg_left hFlux (norm_nonneg Ψ))
  change ‖u + w - g‖ ≤ _
  calc
    _ ≤ ‖u + w‖ + ‖g‖ := norm_sub_le _ _
    _ ≤ (‖u‖ + ‖w‖) + ‖g‖ := add_le_add (norm_add_le _ _) le_rfl
    _ ≤ (‖F‖ * (K * (1 + M)) + ‖G‖ * (K * (1 + M))) + ‖Ψ‖ * L :=
      add_le_add (add_le_add hu hw) hg
    _ = _ := by ring

end

end DropFormation.Manuscript.AppC.Lemma03EnergyLoads
