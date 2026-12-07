import DropFormation.Manuscript.AppC.Lemma03EnergyLoads

/-!
# Independence of the axial normalization

Adding the same constant axial velocity to the bulk field and its trace
changes their pairings by the sum of the two axial resultants. The
gradient pairing is unaffected.
-/

namespace DropFormation.Manuscript.AppC.Lemma03LoadCompatibility

open MeasureTheory
open Lemma03StrainHilbert (Columns)
open scoped InnerProductSpace

noncomputable section

def axialTranslationLp {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ] :
    Lp Cartesian 2 μ := (memLp_const (EuclideanSpace.single 2 (1 : ℝ))).toLp
      (fun _ : X => EuclideanSpace.single 2 (1 : ℝ))

theorem inner_axialTranslationLp {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] (F : Lp Cartesian 2 μ) :
    ⟪F, axialTranslationLp μ⟫_ℝ = ∫ x, F x 2 ∂μ := by
  rw [MeasureTheory.L2.inner_def]
  have hRep : axialTranslationLp μ =ᵐ[μ] fun _ : X => EuclideanSpace.single 2 (1 : ℝ) :=
    (memLp_const (EuclideanSpace.single 2 (1 : ℝ))).coeFn_toLp
  apply integral_congr_ae
  filter_upwards [hRep] with x hx
  simp only [hx, EuclideanSpace.inner_single_right, RCLike.conj_to_real, one_mul]

theorem bulk_wall_flux_pairing_add_axialTranslation {X Y Z : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    {μ : Measure X} {ν : Measure Y} {ρ : Measure Z} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (F f : Lp Cartesian 2 μ) (G g : Lp Cartesian 2 ν) (Ψ D : Lp Columns 2 ρ) (c : ℝ)
    (hCompatible : (∫ x, F x 2 ∂μ) + (∫ y, G y 2 ∂ν) = 0) :
    ⟪F, f + c • axialTranslationLp μ⟫_ℝ + ⟪G, g + c • axialTranslationLp ν⟫_ℝ - ⟪Ψ, D⟫_ℝ =
      ⟪F, f⟫_ℝ + ⟪G, g⟫_ℝ - ⟪Ψ, D⟫_ℝ := by
  simp only [inner_add_right, real_inner_smul_right, inner_axialTranslationLp]
  linarith only [congrArg (fun x : ℝ => c * x) hCompatible]

end

end DropFormation.Manuscript.AppC.Lemma03LoadCompatibility
