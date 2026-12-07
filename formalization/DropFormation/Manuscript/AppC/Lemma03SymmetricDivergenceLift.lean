import DropFormation.Manuscript.AppC.Lemma03PhysicalDivergenceLift
import DropFormation.Manuscript.AppC.Lemma03TubeAverage

/-!
# The divergence right inverse on the strain space

The unit-slab lifts give an ordinary weak derivative on the tube.
Orthogonal averaging preserves the invariant divergence, and subtracting
the central translation places the lift in the prescribed strain space.
-/

namespace DropFormation.Manuscript.AppC.Lemma03SymmetricDivergenceLift

open Filter MeasureTheory Set ContinuousLinearMap
open AppA.Lemma02ZeroTrace (GradientLp ScalarLp divergenceLp divergenceLp_ae strainLp strainLp_ae)
open AppA.Lemma03LocalMollify (WeakDerivative)
open AppA.Lemma03PhysicalH1 (weakDerivative_congr)
open AppA.Lemma03PhysicalGradient (cartesianFrobenius)
open AppB.Lemma01MeanSubtraction (unitSlab_volume_pos_lt_top)
open AppB.Lemma01TensorAverage (orthogonalTensorAverage)
open AppB.Lemma01VectorAverage
open AppB.ScreenedPressureSlab (unitSlab)
open Lemma03EnergyGauge Lemma03InvariantPressure Lemma03PhysicalDivergenceLift
open Lemma03PhysicalStrainSpace Lemma03StrainHilbert Lemma03StrainRange
open Lemma03TubeAverage Lemma03VariationalInverse
open Prop01GraphChange (graphTube)
open scoped ENNReal

noncomputable section

private theorem norm_strain_le (D : Cartesian →L[ℝ] Cartesian) : ‖strain D‖ ≤ ‖D‖ := by
  rw [strain, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  calc
    _ ≤ (1 / 2 : ℝ) * (‖D‖ + ‖D.adjoint‖) :=
      mul_le_mul_of_nonneg_left (norm_add_le _ _) (by norm_num)
    _ = ‖D‖ := by rw [ContinuousLinearMap.adjoint.norm_map]; ring

theorem norm_strainCoordinates_le (Ω : Set Cartesian) : ‖strainCoordinates Ω‖ ≤ ‖columns‖ := by
  have hStrain : ‖strainLp Ω‖ ≤ 1 := by
    apply opNorm_le_bound _ zero_le_one
    intro D
    rw [one_mul, Lp.norm_def, Lp.norm_def]
    apply ENNReal.toReal_mono (Lp.eLpNorm_ne_top D)
    apply eLpNorm_mono_ae
    exact (strainLp_ae Ω D).mono fun _ hx => by rw [hx]; exact norm_strain_le _
  calc
    _ ≤ ‖columns.compLpL 2 (volume.restrict Ω)‖ * ‖strainLp Ω‖ := opNorm_comp_le _ _
    _ ≤ ‖columns‖ * 1 := mul_le_mul (columns.norm_compLpL_le (p := 2) (μ := volume.restrict Ω)) hStrain
      (norm_nonneg (strainLp Ω)) (norm_nonneg columns)
    _ = ‖columns‖ := mul_one _

theorem norm_strainCoordinates_le_gradientCoordinates (Ω : Set Cartesian) (D : GradientLp Ω) :
    ‖strainCoordinates Ω D‖ ≤ (‖columns‖ * ‖cartesianFrobenius.symm.toContinuousLinearMap‖) *
      ‖columns.compLpL 2 (volume.restrict Ω) D‖ := by
  let μ := volume.restrict Ω
  let A := cartesianFrobenius.symm.toContinuousLinearMap
  let F := columns.compLpL 2 μ
  have hInv : A.compLpL 2 μ (F D) = D := by
    apply Lp.ext
    filter_upwards [A.coeFn_compLpL (p := 2) (F D), columns.coeFn_compLpL (p := 2) D] with x hA hF
    change A.compLpL 2 μ (F D) x = D x
    rw [hA, show F D x = columns (D x) from hF]
    exact cartesianFrobenius.symm_apply_apply (D x)
  have hD : ‖D‖ ≤ ‖A‖ * ‖F D‖ := by
    calc
      ‖D‖ = ‖A.compLpL 2 μ (F D)‖ := congrArg norm hInv.symm
      _ ≤ _ := A.norm_compLp_le (F D)
  calc
    _ ≤ ‖strainCoordinates Ω‖ * ‖D‖ := (strainCoordinates Ω).le_opNorm _
    _ ≤ ‖columns‖ * (‖A‖ * ‖F D‖) :=
      mul_le_mul (norm_strainCoordinates_le Ω) hD (norm_nonneg D) (norm_nonneg columns)
    _ = _ := (mul_assoc _ _ _).symm

set_option maxHeartbeats 1200000 in
theorem exists_uniform_invariantDivergenceLift : ∃ C : ℝ, 0 ≤ C ∧
    ∀ {h : ℝ → ℝ} (hh : ContDiff ℝ 1 h), (∀ z, (9 / 10 : ℝ) ≤ h z ∧ h z ≤ 11 / 10) →
    (∀ z, |deriv h z| ≤ 1 / 40) →
    ∀ (hFinite : volume (unitSlab h 1) < ∞)
      (hDiv : ∀ s : strainSubmodule (graphTube h) (tubeConstraints h hh.continuous hFinite),
        energyDivergence (graphTube h) (tubeConstraints h hh.continuous hFinite) s ∈ invariantScalars hh.continuous),
    ∃ E : invariantScalars hh.continuous →L[ℝ]
        strainSubmodule (graphTube h) (tubeConstraints h hh.continuous hFinite),
      Function.RightInverse E (invariantDivergence hh.continuous hDiv) ∧ ‖E‖ ≤ C := by
  obtain ⟨K, hK, hLift⟩ := exists_uniform_physicalDivergenceLift
  refine ⟨‖columns‖ * K, mul_nonneg (norm_nonneg columns) hK, ?_⟩
  intro h hh hRadius hSlope hFinite hDiv
  obtain ⟨U, G, _, hG, hW⟩ := hLift hh hRadius hSlope
  let Ω := graphTube h
  let hc := hh.continuous
  let S := strainSubmodule Ω (tubeConstraints h hc hFinite)
  let Q := invariantScalars hc
  have hPos : 0 < volume (unitSlab h 1) :=
    (unitSlab_volume_pos_lt_top (by norm_num) (by norm_num)
      (fun z _ => (hRadius z).1) (fun z _ => (hRadius z).2)).1
  have hAll (n : ℕ) : volume (unitSlab h ((n : ℝ) + 1)) < ∞ :=
    unitSlab_measure_lt_top_of_bounded_height (by positivity) (show (0 : ℝ) ≤ 11 / 10 by norm_num)
      (fun z => (hRadius z).2)
  have hCuts (n : ℕ) : volume (Lemma03Exhaustion.centeredCut Ω n) < ∞ := by
    rw [show Ω = graphTube h from rfl, centeredCut_graphTube]
    exact hAll n
  let A := tensorAverageCLM hc hAll
  let L := (strainCoordinates Ω).comp (A.comp (G.comp Q.subtypeL))
  have hRep (d : Q) : ∃ w : EnergyRep Ω (tubeConstraints h hc hFinite),
      w.gradient = A (G (d : ScalarLp Ω)) ∧ divergenceLp Ω w.gradient = (d : ScalarLp Ω) := by
    let v := U (d : ScalarLp Ω)
    let D := G (d : ScalarLp Ω)
    have hv : MemLp v 2 (volume.restrict Ω) := Lp.memLp v
    have hAD : A D =ᵐ[volume.restrict Ω] orthogonalTensorAverage D := tensorAverageCLM_ae hc hAll D
    have hWeak : WeakDerivative volume Ω (orthogonalAverage v) (A D) :=
      weakDerivative_congr (weakDerivative_orthogonalAverage_tube hc hAll hv (hW _).1)
        EventuallyEq.rfl hAD.symm
    obtain ⟨w, hw, _⟩ := exists_energyRep_of_equivariant_weakDerivative hc hFinite hPos hCuts
      (memLp_orthogonalAverage_tube hc hv) hWeak
      (fun θ => Eventually.of_forall (orthogonalAverage_rotation v θ))
      (Eventually.of_forall (orthogonalAverage_reflection v))
    refine ⟨w, hw, ?_⟩
    rw [hw]
    refine Lp.ext ?_
    filter_upwards [divergenceLp_ae Ω (A D), hAD,
      divergenceOf_orthogonalTensorAverage_tube hc hAll D d (hW _).2] with x h1 h2 h3
    change (divergenceLp Ω (A D) : Cartesian → ℝ) x = ((d : ScalarLp Ω) : Cartesian → ℝ) x
    rw [h1, h2]
    exact h3
  have hMem (d : Q) : L d ∈ S := by
    obtain ⟨w, hw, _⟩ := hRep d
    exact ⟨w, congrArg (strainCoordinates Ω) hw⟩
  let E := L.codRestrict S hMem
  refine ⟨E, ?_, ?_⟩
  · intro d
    obtain ⟨w, hw, hRight⟩ := hRep d
    have hE : E d = energyStrain w := Subtype.ext ((congrArg (strainCoordinates Ω) hw).symm)
    apply Subtype.ext
    change energyDivergence Ω (tubeConstraints h hc hFinite) (E d) = _
    rw [hE, energyDivergence_energyStrain, hRight]
  · apply opNorm_le_bound _ (mul_nonneg (norm_nonneg columns) hK)
    intro d
    change ‖strainCoordinates Ω (A (G (d : ScalarLp Ω)))‖ ≤ _
    have hAG : ‖A (G (d : ScalarLp Ω))‖ ≤ K * ‖d‖ := calc
      _ ≤ ‖A‖ * ‖G (d : ScalarLp Ω)‖ := A.le_opNorm _
      _ ≤ 1 * (K * ‖d‖) := mul_le_mul (norm_tensorAverageCLM_le_one hc hAll)
        ((G.le_opNorm _).trans (mul_le_mul_of_nonneg_right hG (norm_nonneg (d : ScalarLp Ω))))
        (norm_nonneg (G (d : ScalarLp Ω))) zero_le_one
      _ = _ := one_mul _
    calc
      _ ≤ ‖strainCoordinates Ω‖ * ‖A (G (d : ScalarLp Ω))‖ := (strainCoordinates Ω).le_opNorm _
      _ ≤ ‖columns‖ * (K * ‖d‖) :=
        mul_le_mul (norm_strainCoordinates_le Ω) hAG (norm_nonneg (A (G (d : ScalarLp Ω)))) (norm_nonneg columns)
      _ = _ := (mul_assoc _ _ _).symm

end

end DropFormation.Manuscript.AppC.Lemma03SymmetricDivergenceLift
