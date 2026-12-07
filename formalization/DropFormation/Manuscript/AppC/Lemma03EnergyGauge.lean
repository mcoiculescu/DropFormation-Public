import DropFormation.Manuscript.AppA.Lemma03WeakClosure
import DropFormation.Manuscript.AppC.Lemma03PhysicalStrainSpace

/-!
# Fixing the axial translation of a weak velocity

Subtract the central slab volume mean from an equivariant weak velocity.
The gradient is unchanged and the resulting representative belongs to
the closed strain space's prescribed symmetry and gauge.
-/

namespace DropFormation.Manuscript.AppC.Lemma03EnergyGauge

open Filter MeasureTheory Set
open AppA.Lemma02ZeroTrace (GradientLp)
open AppA.Lemma03EndExtension (weakDerivative_restrict)
open AppA.Lemma03LocalMollify (WeakDerivative)
open AppA.Lemma03PhysicalH1 (weakDerivative_add)
open AppA.Lemma03WeakClosure (weakDerivative_fderiv)
open AppB.Lemma01MeanSubtraction
open AppB.Lemma01OrthogonalAction
open AppB.ScreenedPressureSlab
open Lemma03Exhaustion Lemma03PhysicalStrainSpace Lemma03SlabSymmetry Lemma03StrainRange
open Prop01GraphChange (graphTube)
open scoped ENNReal

noncomputable section

theorem unitSlab_measure_lt_top_of_bounded_height {h : ℝ → ℝ} {a B : ℝ}
    (ha : 0 ≤ a) (hB : 0 ≤ B) (hh : ∀ z, h z ≤ B) : volume (unitSlab h a) < ∞ := by
  apply Bornology.IsBounded.measure_lt_top
  apply (Metric.isBounded_closedBall (x := (0 : Cartesian)) (r := a + B)).subset
  intro x hx
  have hr : ‖transversePart x‖ ≤ B := hx.2.le.trans (hh (x 2))
  have hz : |x 2| ≤ a := hx.1.le
  have hr₂ := (sq_le_sq₀ (norm_nonneg _) hB).2 hr
  have hz₂ := (sq_le_sq₀ (abs_nonneg _) ha).2 hz
  have hCoord : ‖x‖ ^ 2 = ‖transversePart x‖ ^ 2 + (x 2) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
    simp [Fin.sum_univ_three, Fin.sum_univ_two, transversePart]
  rw [Metric.mem_closedBall, dist_zero_right, ← sq_le_sq₀ (norm_nonneg _) (add_nonneg ha hB), hCoord]
  rw [sq_abs] at hz₂
  nlinarith only [hr₂, hz₂, mul_nonneg ha hB]

private theorem rotation_axialUnit (θ : Real.Angle) : rotation θ axialUnit = axialUnit := by
  ext i
  fin_cases i <;> simp [rotation_apply, axialUnit]

private theorem reflection_axialUnit : reflection axialUnit = axialUnit := by
  ext i
  fin_cases i <;> simp [reflection_apply, axialUnit]

private theorem mem_orthogonal_of_equivariant {U : Set Cartesian} {h : ℝ → ℝ} {a : ℝ}
    (hU : U = unitSlab h a) (hM : MeasurableSet (unitSlab h a))
    {v : Cartesian → Cartesian} (hv : MemLp v 2 (volume.restrict U))
    (hRot : ∀ θ : Real.Angle, ∀ᵐ x ∂volume.restrict U, v (rotation θ x) = rotation θ (v x))
    (hRef : ∀ᵐ x ∂volume.restrict U, v (reflection x) = reflection (v x)) :
    hv.toLp v ∈ (hU.symm ▸ orthogonalSlabVelocities hM : Submodule ℝ (VelocityLp U)) := by
  subst U
  exact (mem_orthogonalSlabVelocities_iff_representative hM (hv.toLp v) hv.coeFn_toLp).2 ⟨hRot, hRef⟩

private theorem mem_normalized_of_equivariant {U : Set Cartesian} {h : ℝ → ℝ} {a : ℝ}
    (hU : U = unitSlab h a) (hM : MeasurableSet (unitSlab h a))
    (hFinite : volume (unitSlab h a) < ∞) {v : Cartesian → Cartesian}
    (hv : MemLp v 2 (volume.restrict U))
    (hRot : ∀ θ : Real.Angle, ∀ᵐ x ∂volume.restrict U, v (rotation θ x) = rotation θ (v x))
    (hRef : ∀ᵐ x ∂volume.restrict U, v (reflection x) = reflection (v x))
    (hMean : slabAxialMean h a v = 0) :
    hv.toLp v ∈ (hU.symm ▸ normalizedSlabVelocities hM hFinite : Submodule ℝ (VelocityLp U)) := by
  subst U
  rw [normalizedSlabVelocities, Submodule.mem_inf]
  refine ⟨(mem_orthogonalSlabVelocities_iff_representative hM (hv.toLp v) hv.coeFn_toLp).2 ⟨hRot, hRef⟩, ?_⟩
  change axialMeanCLM hFinite (hv.toLp v) = 0
  exact (axialMeanCLM_apply_of_ae_eq hFinite (hv.toLp v) hv.coeFn_toLp).trans hMean

set_option maxHeartbeats 1200000 in
theorem exists_energyRep_of_equivariant_weakDerivative {h : ℝ → ℝ} (hc : Continuous h)
    (hFinite : volume (unitSlab h 1) < ∞) (hPos : 0 < volume (unitSlab h 1))
    (hCuts : ∀ n : ℕ, volume (centeredCut (graphTube h) n) < ∞)
    {v : Cartesian → Cartesian} {D : GradientLp (graphTube h)}
    (hv : MemLp v 2 (volume.restrict (graphTube h))) (hWeak : WeakDerivative volume (graphTube h) v D)
    (hRot : ∀ θ : Real.Angle, ∀ᵐ x ∂volume.restrict (graphTube h), v (rotation θ x) = rotation θ (v x))
    (hRef : ∀ᵐ x ∂volume.restrict (graphTube h), v (reflection x) = reflection (v x)) :
    ∃ u : EnergyRep (graphTube h) (tubeConstraints h hc hFinite),
      u.gradient = D ∧ u.velocity = subtractSlabAxialMean h 1 v := by
  let w := subtractSlabAxialMean h 1 v
  let c := -(slabAxialMean h 1 v • axialUnit)
  have hw : w = fun x => v x + c := by
    funext x
    exact sub_eq_add_neg _ _
  have hSet (n : ℕ) : centeredCut (graphTube h) n ⊆ graphTube h := fun _ hx => hx.1
  have hMeas (n : ℕ) : volume.restrict (centeredCut (graphTube h) n) ≤ volume.restrict (graphTube h) :=
    Measure.restrict_mono_set volume (hSet n)
  have hC (n : ℕ) : MemLp (fun _ : Cartesian => c) 2 (volume.restrict (centeredCut (graphTube h) n)) := by
    let _ : IsFiniteMeasure (volume.restrict (centeredCut (graphTube h) n)) :=
      isFiniteMeasure_restrict.mpr (hCuts n).ne
    exact memLp_const c
  have hV (n : ℕ) : MemLp w 2 (volume.restrict (centeredCut (graphTube h) n)) := by
    rw [hw]
    exact (hv.mono_measure (hMeas n)).add (hC n)
  have hW (n : ℕ) : WeakDerivative volume (centeredCut (graphTube h) n) w D := by
    have hConstant : WeakDerivative volume (centeredCut (graphTube h) n) (fun _ => c) 0 := by
      simpa only [show fderiv ℝ (fun _ : Cartesian => c) = 0 from fderiv_const c] using
        (weakDerivative_fderiv (Ω := centeredCut (graphTube h) n)
          (contDiff_const : ContDiff ℝ 1 (fun _ : Cartesian => c)))
    have hZero : MemLp (0 : Cartesian → Cartesian →L[ℝ] Cartesian) 2
        (volume.restrict (centeredCut (graphTube h) n)) :=
      MemLp.zero (α := Cartesian) (ε := Cartesian →L[ℝ] Cartesian) (p := 2)
        (μ := volume.restrict (centeredCut (graphTube h) n))
    rw [hw]
    change WeakDerivative volume (centeredCut (graphTube h) n) (v + fun _ => c) D
    simpa only [add_zero] using weakDerivative_add (weakDerivative_restrict (hSet n) hWeak) hConstant
      (hv.mono_measure (hMeas n)) (hC n) ((Lp.memLp D).mono_measure (hMeas n)) hZero
  have hR (n : ℕ) (θ : Real.Angle) : ∀ᵐ x ∂volume.restrict (centeredCut (graphTube h) n),
      w (rotation θ x) = rotation θ (w x) := by
    filter_upwards [(hRot θ).filter_mono (ae_mono (hMeas n))] with x hx
    simp only [w, subtractSlabAxialMean, hx, map_sub, map_smul, rotation_axialUnit]
  have hF (n : ℕ) : ∀ᵐ x ∂volume.restrict (centeredCut (graphTube h) n),
      w (reflection x) = reflection (w x) := by
    filter_upwards [hRef.filter_mono (ae_mono (hMeas n))] with x hx
    simp only [w, subtractSlabAxialMean, hx, map_sub, map_smul, reflection_axialUnit]
  let u : EnergyRep (graphTube h) (tubeConstraints h hc hFinite) := {
    velocity := w
    gradient := D
    memVelocity := hV
    weak := hW
    constraint := by
      intro n
      cases n with
      | zero =>
        have hSet₀ : centeredCut (graphTube h) 0 = unitSlab h 1 := by
          rw [centeredCut_graphTube, Nat.cast_zero, zero_add]
        have hM : MeasurableSet (unitSlab h 1) := (isOpen_unitSlab fun _ _ => hc.continuousAt).measurableSet
        have hv₀ : MemLp v 2 (volume.restrict (unitSlab h 1)) := hSet₀ ▸ hv.mono_measure (hMeas 0)
        have hMean : slabAxialMean h 1 w = 0 := by
          unfold slabAxialMean
          rw [integral_axialComponent_subtractSlabAxialMean hPos hFinite hv₀, zero_div]
        exact mem_normalized_of_equivariant hSet₀ hM hFinite (hV 0) (hR 0) (hF 0) hMean
      | succ n =>
        have hM : MeasurableSet (unitSlab h ((↑(n + 1) : ℝ) + 1)) :=
          (isOpen_unitSlab fun _ _ => hc.continuousAt).measurableSet
        exact mem_orthogonal_of_equivariant (centeredCut_graphTube h (n + 1)) hM
          (hV (n + 1)) (hR (n + 1)) (hF (n + 1)) }
  exact ⟨u, rfl, rfl⟩

end

end DropFormation.Manuscript.AppC.Lemma03EnergyGauge
