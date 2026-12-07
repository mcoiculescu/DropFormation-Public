import DropFormation.Manuscript.AppB.Lemma01OrthogonalJetAverage
import DropFormation.Manuscript.AppB.Lemma01PolarAverage

/-!
# Closed axial jets of the averaged lateral polar components

The polar mean is the half-sum of the circle average and its meridian
reflection. The same suprema and axial Hölder bound apply to that half-sum.
-/

namespace DropFormation.Manuscript.AppB.Lemma01PolarJets

open MeasureTheory Set
open Lemma01JetAverage Lemma01OrthogonalAction Lemma01OrthogonalJetAverage
open Lemma01PolarAverage Lemma01TensorJets

private theorem continuous_angle_of_closedJets {I : Set ℝ} {f : Real.Angle → ℝ → Cartesian} {k : ℕ}
    (J : ∀ θ, ClosedPatchJets I (f θ) k)
    (hJoint : ∀ j ≤ k, ContinuousOn (fun p : ℝ × Real.Angle => (J p.2).jet j p.1)
      (closure I ×ˢ (univ : Set Real.Angle))) {z : ℝ} (hz : z ∈ I) :
    Continuous (fun θ => f θ z) := by
  let C := continuousMultilinearCurryFin0 ℝ ℝ Cartesian
  have hCont := C.continuous.comp (continuous_jet_parameter J hJoint (Nat.zero_le k) (subset_closure hz))
  change Continuous (fun θ => C ((J θ).jet 0 z)) at hCont
  have hEq : (fun θ => C ((J θ).jet 0 z)) = fun θ => f θ z := by
    funext θ
    change (J θ).jet 0 z 0 = f θ z
    rw [show (0 : Fin 0 → ℝ) = Fin.elim0 from Subsingleton.elim _ _]
    exact (J θ).value_eq hz
  rwa [hEq] at hCont

private theorem polarMean_eq_halfSum {f : Real.Angle → ℝ → Cartesian} {z : ℝ}
    (hf : Continuous (fun θ => f θ z)) :
    polarMean f z = (1 / 2 : ℝ) • (fieldAverage angleHaar f z + reflection (fieldAverage angleHaar f z)) := by
  have hI : Integrable (fun θ => f θ z) angleHaar :=
    hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hR : Integrable (fun θ => reflection (f θ z)) angleHaar :=
    reflection.toLinearIsometry.toContinuousLinearMap.integrable_comp hI
  have hMove : (∫ θ, reflection (f θ z) ∂angleHaar) = reflection (∫ θ, f θ z ∂angleHaar) :=
    reflection.toLinearIsometry.integral_comp_comm _
  simp only [polarMean, polarProjection, fieldAverage, integral_smul, integral_add hI hR, hMove]

set_option maxHeartbeats 850000 in
/-- Averaging the polar data preserves the complete closed axial jet budgets. -/
theorem exists_holderBound_polarMean {I : Set ℝ} {f : Real.Angle → ℝ → Cartesian} {k : ℕ}
    (J : ∀ θ, ClosedPatchJets I (f θ) k)
    (hJoint : ∀ j ≤ k, ContinuousOn (fun p : ℝ × Real.Angle => (J p.2).jet j p.1)
      (closure I ×ˢ (univ : Set Real.Angle))) {β H : ℝ} {M : ℕ → ℝ}
    (hBound : ∀ θ, (J θ).HolderBound β M H) :
    ∃ K : ClosedPatchJets I (polarMean f) k, K.HolderBound β M H := by
  let hOpen : IsOpen I := (J 0).isOpen
  let A := closedPatchJetsAverage (μ := angleHaar) J hJoint (fun θ => (hBound θ).jet_le) hOpen
  have hA : A.HolderBound β M H :=
    holderBound_closedPatchJetsAverage (μ := angleHaar) J hJoint (fun θ => (hBound θ).jet_le) hOpen
      (hBound 0).M_nonneg (hBound 0).H_nonneg (fun θ => (hBound θ).increment_le)
  let R := closedPatchJetsPullback A (LinearIsometryEquiv.refl ℝ ℝ) reflection (fun _ => Iff.rfl)
  have hR : R.HolderBound β M H :=
    holderBound_closedPatchJetsPullback hA (LinearIsometryEquiv.refl ℝ ℝ) reflection (fun _ => Iff.rfl)
  let B := halfSumJets A R
  have hEq : EqOn (fun z => (1 / 2 : ℝ) • (fieldAverage angleHaar f z + reflection (fieldAverage angleHaar f z)))
      (polarMean f) I := fun _ hz => (polarMean_eq_halfSum (continuous_angle_of_closedJets J hJoint hz)).symm
  let K := B.transfer hEq
  have hB := holderBound_halfSumJets hA hR
  exact ⟨K, ⟨hB.M_nonneg, hB.H_nonneg, hB.jet_le, hB.increment_le⟩⟩

/-- The wall orbit mean has precisely these polar jets in every lateral frame. -/
theorem exists_holderBound_wallOrbitMean_polar {h : ℝ → ℝ} {g : Cartesian → Cartesian} {I : Set ℝ} {k : ℕ}
    (J : ∀ θ, ClosedPatchJets I (polarPullback h g θ) k)
    (hJoint : ∀ j ≤ k, ContinuousOn (fun p : ℝ × Real.Angle => (J p.2).jet j p.1)
      (closure I ×ˢ (univ : Set Real.Angle))) {β H : ℝ} {M : ℕ → ℝ}
    (hBound : ∀ θ, (J θ).HolderBound β M H) :
    ∃ K : ClosedPatchJets I (polarMean (polarPullback h g)) k, K.HolderBound β M H ∧
      ∀ θ, EqOn (wallOrbitMean h g θ) (fun z => rotation θ (K.value z)) I := by
  obtain ⟨K, hK⟩ := exists_holderBound_polarMean J hJoint hBound
  refine ⟨K, hK, fun θ z hz => ?_⟩
  have hPolar := continuous_angle_of_closedJets J hJoint hz
  have hFrame : Continuous (fun φ => rotation φ (polarPullback h g φ z)) :=
    continuous_rotation_uncurry.comp (continuous_id.prodMk hPolar)
  have hEq : (fun φ => rotation φ (polarPullback h g φ z)) = fun φ => g (wallPoint h φ z) := by
    funext φ
    rw [polarPullback, ← rotation_add, add_neg_cancel, rotation_zero]
  rw [hEq] at hFrame
  exact (wallOrbitMean_eq θ hFrame).trans (congrArg (rotation θ) (K.value_eq hz).symm)

end DropFormation.Manuscript.AppB.Lemma01PolarJets
