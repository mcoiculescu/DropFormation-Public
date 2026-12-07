import DropFormation.Manuscript.AppC.Lemma03EnergyLoads
import DropFormation.Manuscript.AppC.Lemma03InvariantPressure
import DropFormation.Manuscript.AppC.Lemma03VariationalBounds

/-!
# Quantitative physical energy solve

The pressure and strain solve uses the invariant pressure space. The
three load terms enter through the body, trace and gradient observations
of the actual weak velocity, with a common cut-length cost for the body
and wall loads.
-/

namespace DropFormation.Manuscript.AppC.Lemma03BoundedMixedSolve

open MeasureTheory Set
open AppA.Lemma02ZeroTrace (ScalarLp divergenceLp)
open Lemma03EnergyLoads Lemma03InvariantPressure Lemma03PhysicalStrainSpace
open Lemma03StrainHilbert (Columns)
open Lemma03StrainRange Lemma03VariationalBounds Lemma03VariationalInverse
open Prop01GraphChange (graphTube)
open scoped InnerProductSpace

noncomputable section

set_option maxHeartbeats 1200000 in
theorem exists_bounded_invariant_energy_solution {h : ℝ → ℝ} (hc : Continuous h)
    {K : Constraint (graphTube h)}
    (hClosed : IsClosed (strainSubmodule (graphTube h) K : Set (StrainLp (graphTube h))))
    (hDiv : ∀ s : strainSubmodule (graphTube h) K, energyDivergence (graphTube h) K s ∈ invariantScalars hc)
    (E : invariantScalars hc →L[ℝ] strainSubmodule (graphTube h) K)
    (hE : Function.RightInverse E (invariantDivergence hc hDiv)) {C₀ : ℝ} (hE₀ : ‖E‖ ≤ C₀)
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {μBody : Measure X} {μWall : Measure Y}
    (bulk : strainSubmodule (graphTube h) K →L[ℝ] Lp Cartesian 2 μBody)
    (wall : strainSubmodule (graphTube h) K →L[ℝ] Lp Cartesian 2 μWall)
    (gradient : strainSubmodule (graphTube h) K →L[ℝ] Lp Columns 2 (volume.restrict (graphTube h)))
    {M C₁ C₂ : ℝ} (hBody : ‖bulk‖ ≤ C₁ * (1 + M)) (hWall : ‖wall‖ ≤ C₁ * (1 + M))
    (hGrad : ‖gradient‖ ≤ C₂)
    (F : Lp Cartesian 2 μBody) (G : Lp Cartesian 2 μWall)
    (Ψ : Lp Columns 2 (volume.restrict (graphTube h))) (d : invariantScalars hc) :
    ∃ u : EnergyRep (graphTube h) K, ∃ p : invariantScalars hc,
      divergenceLp (graphTube h) u.gradient = (d : ScalarLp (graphTube h)) ∧
      (∀ v : EnergyRep (graphTube h) K,
        2 * ⟪strainCoordinates (graphTube h) u.gradient, strainCoordinates (graphTube h) v.gradient⟫_ℝ -
          ⟪(p : ScalarLp (graphTube h)), divergenceLp (graphTube h) v.gradient⟫_ℝ =
            ⟪F, bulk (energyStrain v)⟫_ℝ + ⟪G, wall (energyStrain v)⟫_ℝ - ⟪Ψ, gradient (energyStrain v)⟫_ℝ) ∧
      ‖gradient (energyStrain u)‖ + ‖p‖ ≤
        (C₂ / 2 + 2 * C₀) * (C₁ * (1 + M) * (‖F‖ + ‖G‖) + C₂ * ‖Ψ‖) +
          (2 * C₂ * C₀ + 4 * C₀ ^ 2) * ‖d‖ := by
  let L := energyLoad bulk wall gradient F G Ψ
  obtain ⟨u, p, hU, hWeak⟩ := exists_invariant_mixed_solution hc hClosed hDiv E hE L d
  have hL : ‖L‖ ≤ C₁ * (1 + M) * (‖F‖ + ‖G‖) + C₂ * ‖Ψ‖ :=
    norm_energyLoad_le bulk wall gradient F G Ψ hBody hWall hGrad
  have hC₂ : 0 ≤ C₂ := (norm_nonneg gradient).trans hGrad
  have hC₀ : 0 ≤ C₀ := (norm_nonneg E).trans hE₀
  refine ⟨u, p, hU, fun v => (hWeak v).trans (energyLoad_apply bulk wall gradient F G Ψ _), ?_⟩
  let B := invariantDivergence hc hDiv
  let : CompleteSpace (strainSubmodule (graphTube h) K) := hClosed.completeSpace_coe
  have hData : B (energyStrain u) = d := by
    apply Subtype.ext
    change energyDivergence (graphTube h) K (energyStrain u) = (d : ScalarLp (graphTube h))
    rw [energyDivergence_energyStrain, hU]
  have hEq (s : strainSubmodule (graphTube h) K) :
      strainForm (energyStrain u) s - ⟪p, B s⟫_ℝ = L s := by
    obtain ⟨v, hv⟩ := s.property
    have hs : energyStrain v = s := Subtype.ext hv
    rw [← hs, strainForm_apply]
    change 2 * ⟪strainCoordinates (graphTube h) u.gradient, strainCoordinates (graphTube h) v.gradient⟫_ℝ -
      ⟪(p : ScalarLp (graphTube h)), energyDivergence (graphTube h) K (energyStrain v)⟫_ℝ = L (energyStrain v)
    rw [energyDivergence_energyStrain]
    exact hWeak v
  have hGradNorm : ‖gradient (energyStrain u)‖ ≤ C₂ * ‖energyStrain u‖ :=
    (gradient.le_opNorm _).trans (mul_le_mul_of_nonneg_right hGrad (norm_nonneg _))
  refine (norm_gradient_add_pressure_le B E hE hC₂ hE₀ hData hEq hGradNorm).trans ?_
  have hCoefficient : 0 ≤ C₂ / 2 + 2 * C₀ := by positivity
  exact add_le_add (mul_le_mul_of_nonneg_left hL hCoefficient) le_rfl

end

end DropFormation.Manuscript.AppC.Lemma03BoundedMixedSolve
