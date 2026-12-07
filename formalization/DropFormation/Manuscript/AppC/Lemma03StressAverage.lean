import DropFormation.Manuscript.AppB.Lemma01StressAction
import DropFormation.Manuscript.AppC.Lemma03DivergenceInvariance
import DropFormation.Manuscript.AppC.Lemma03TubeAverage

/-!
# Orthogonal averaging in the weak stress pairing

Pairing an invariant stress with a square-integrable test derivative is
unchanged by orthogonal averaging of the derivative. The slab identity
extends to the tube by monotone exhaustion of the integrable pairings.
-/

namespace DropFormation.Manuscript.AppC.Lemma03StressAverage

open Filter MeasureTheory Set
open AppA.Lemma02ZeroTrace (GradientLp ScalarLp)
open AppB.Lemma01OrbitMeasure
open AppB.Lemma01OrthogonalAction
open AppB.Lemma01Pressure (integrable_frobeniusPairing)
open AppB.Lemma01StressAction (memLp_stress tensorConjugation_stress)
open AppB.Lemma01TensorAverage AppB.Lemma01TensorPairing AppB.Lemma01VectorPairing
open AppB.Lemma01WeakDerivativeAction (tensorPull_ae_eq_of_ae_equivariant)
open AppB.ScreenedPressureSlab (isOpen_unitSlab unitSlab)
open Lemma02Stress (frobeniusPairing)
open Lemma03DivergenceInvariance Lemma03Exhaustion Lemma03InvariantPressure
open Lemma03PhysicalStrainSpace Lemma03StrainRange Lemma03TubeAverage
open Prop01GraphChange (graphTube)
open scoped ENNReal Topology

noncomputable section

/-- The slab pairing identity for square-integrable tensors and an invariant stress. -/
theorem integral_pairing_orthogonalTensorAverage_eq_on_slab {h : ℝ → ℝ} {a : ℝ}
    (hD : MeasurableSet (unitSlab h a)) [IsFiniteMeasure (volume.restrict (unitSlab h a))]
    {B S : Cartesian → Tensor} (hB : MemLp B 2 (volume.restrict (unitSlab h a)))
    (hS : MemLp S 2 (volume.restrict (unitSlab h a)))
    (hRot : ∀ θ : Real.Angle, (fun x => tensorConjugation (rotation θ) (S (rotation θ x)))
      =ᵐ[volume.restrict (unitSlab h a)] S)
    (hRef : (fun x => tensorConjugation reflection (S (reflection x)))
      =ᵐ[volume.restrict (unitSlab h a)] S) :
    (∫ x in unitSlab h a, frobeniusPairing (orthogonalTensorAverage B x) (S x)) =
      ∫ x in unitSlab h a, frobeniusPairing (B x) (S x) := by
  let μ := (volume : Measure Cartesian).restrict (unitSlab h a)
  let f (x : Cartesian) := frobeniusPairing (rotationalTensorAverage B x) (S x)
  have hOrbit : ∀ᵐ x ∂μ, Integrable
      (fun θ : Real.Angle => tensorConjugation (rotation θ) (B (rotation θ x))) angleHaar :=
    (MemLp.integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2) (memLp_tensorPull_rotation hD hB)).prod_left_ae
  have hJoint := integrable_rotatedTensorPairing_of_memLp hD hB hS
  have hFibre : f =ᵐ[μ] fun x => ∫ θ, rotatedTensorPairing B S θ x ∂angleHaar := by
    filter_upwards [hOrbit] with x hx
    simpa only [f, frobeniusPairingFunctional_apply, rotatedTensorPairing, rotationalTensorAverage] using
      ((frobeniusPairingFunctional (S x)).integral_comp_comm hx).symm
  have hf : Integrable f μ := hJoint.integral_prod_right.congr hFibre.symm
  have hAngle (θ : Real.Angle) :
      (∫ x, rotatedTensorPairing B S θ x ∂μ) = ∫ x, frobeniusPairing (B x) (S x) ∂μ := by
    calc
      _ = ∫ x, frobeniusPairing (B (rotation θ x)) (S (rotation θ x)) ∂μ := by
        apply integral_congr_ae
        filter_upwards [hRot θ] with x hx
        change tensorConjugation (rotation θ) (S (rotation θ x)) = S x at hx
        rw [rotatedTensorPairing, ← hx, frobeniusPairing_tensorConjugation]
      _ = _ := integral_unitSlab_precomp_eq (rotation θ) hD (rotation_mem_unitSlab θ h a)
        (fun x => frobeniusPairing (B x) (S x))
  have hIntegral : (∫ x, f x ∂μ) = ∫ x, frobeniusPairing (B x) (S x) ∂μ := by
    calc
      _ = ∫ x, (∫ θ, rotatedTensorPairing B S θ x ∂angleHaar) ∂μ := integral_congr_ae hFibre
      _ = ∫ θ, (∫ x, rotatedTensorPairing B S θ x ∂μ) ∂angleHaar :=
        (integral_integral_swap (f := rotatedTensorPairing B S) hJoint).symm
      _ = _ := integral_eq_const (Eventually.of_forall hAngle)
  have hfRef : Integrable (fun x => f (reflection x)) μ :=
    integrable_unitSlab_precomp reflection hD (reflection_mem_unitSlab h a) hf
  calc
    _ = ∫ x, (1 / 2 : ℝ) * (f x + f (reflection x)) ∂μ := by
      apply integral_congr_ae
      filter_upwards [hRef] with x hx
      change tensorConjugation reflection (S (reflection x)) = S x at hx
      have hPair : frobeniusPairing (tensorConjugation reflection
          (rotationalTensorAverage B (reflection x))) (S x) = f (reflection x) := by
        rw [← hx, frobeniusPairing_tensorConjugation]
      have hExpand : frobeniusPairing (orthogonalTensorAverage B x) (S x) =
          (1 / 2 : ℝ) * (f x + frobeniusPairing (tensorConjugation reflection
            (rotationalTensorAverage B (reflection x))) (S x)) := by
        simp only [f, ← frobeniusPairingFunctional_apply, orthogonalTensorAverage, map_smul, map_add,
          smul_eq_mul]
      rw [hExpand, hPair]
    _ = (1 / 2 : ℝ) * ((∫ x, f x ∂μ) + ∫ x, f (reflection x) ∂μ) := by
      rw [integral_const_mul, integral_add hf hfRef]
    _ = _ := by
      rw [integral_unitSlab_precomp_eq reflection hD (reflection_mem_unitSlab h a) f, hIntegral]
      ring

/-- Testing by the orthogonally averaged gradient preserves the invariant stress pairing. -/
theorem integral_pairing_tensorAverageCLM_eq {h : ℝ → ℝ} (hc : Continuous h)
    (hCuts : ∀ n : ℕ, volume (unitSlab h ((n : ℝ) + 1)) < ∞)
    (D : GradientLp (graphTube h)) {S : Cartesian → Tensor}
    (hS : MemLp S 2 (volume.restrict (graphTube h)))
    (hRot : ∀ θ : Real.Angle, (fun x => tensorConjugation (rotation θ) (S (rotation θ x)))
      =ᵐ[volume.restrict (graphTube h)] S)
    (hRef : (fun x => tensorConjugation reflection (S (reflection x)))
      =ᵐ[volume.restrict (graphTube h)] S) :
    (∫ x in graphTube h, frobeniusPairing (S x) (tensorAverageCLM hc hCuts D x)) =
      ∫ x in graphTube h, frobeniusPairing (S x) (D x) := by
  let U (n : ℕ) := centeredCut (graphTube h) n
  let f (x : Cartesian) := frobeniusPairing (orthogonalTensorAverage D x) (S x)
  let g (x : Cartesian) := frobeniusPairing (D x) (S x)
  have hUnion : (⋃ n, U n) = graphTube h := iUnion_centeredCut (graphTube h)
  have hMon : Monotone U := fun _ _ hnm => centeredCut_mono hnm
  have hMeas (n : ℕ) : MeasurableSet (U n) := by
    rw [show U n = unitSlab h ((n : ℝ) + 1) from centeredCut_graphTube h n]
    exact (isOpen_unitSlab fun _ _ => hc.continuousAt).measurableSet
  have hf : IntegrableOn f (graphTube h) :=
    integrable_frobeniusPairing (memLp_orthogonalTensorAverage_tube hc D).1 hS
  have hg : IntegrableOn g (graphTube h) := integrable_frobeniusPairing (Lp.memLp D) hS
  have hfi : IntegrableOn f (⋃ n, U n) := by rwa [hUnion]
  have hgi : IntegrableOn g (⋃ n, U n) := by rwa [hUnion]
  have hEq (n : ℕ) : (∫ x in U n, f x) = ∫ x in U n, g x := by
    rw [show U n = unitSlab h ((n : ℝ) + 1) from centeredCut_graphTube h n]
    let a := (n : ℝ) + 1
    have : IsFiniteMeasure (volume.restrict (unitSlab h a)) :=
      isFiniteMeasure_restrict.mpr (hCuts n).ne
    have hSlab := (isOpen_unitSlab (h := h) (a := a) fun _ _ => hc.continuousAt).measurableSet
    have hMeasure : volume.restrict (unitSlab h a) ≤ volume.restrict (graphTube h) :=
      Measure.restrict_mono_set volume fun _ hx => hx.2
    exact integral_pairing_orthogonalTensorAverage_eq_on_slab hSlab ((Lp.memLp D).mono_measure hMeasure)
      (hS.mono_measure hMeasure) (fun θ => (hRot θ).filter_mono (ae_mono hMeasure))
      (hRef.filter_mono (ae_mono hMeasure))
  have hlimF := tendsto_setIntegral_of_monotone hMeas hMon hfi
  have hlimG := tendsto_setIntegral_of_monotone hMeas hMon hgi
  have hlimG' := hlimG.congr' (Eventually.of_forall fun n => (hEq n).symm)
  have hIntegral : (∫ x in graphTube h, f x) = ∫ x in graphTube h, g x := by
    simpa only [hUnion] using tendsto_nhds_unique hlimF hlimG'
  have hComm (A B : Tensor) : frobeniusPairing A B = frobeniusPairing B A := by
    unfold frobeniusPairing
    exact Finset.sum_congr rfl fun _ _ => real_inner_comm _ _
  calc
    _ = ∫ x in graphTube h, f x := by
      apply integral_congr_ae
      filter_upwards [tensorAverageCLM_ae hc hCuts D] with x hx
      exact (congrArg (frobeniusPairing (S x)) hx).trans (hComm _ _)
    _ = ∫ x in graphTube h, g x := hIntegral
    _ = _ := integral_congr_ae (Eventually.of_forall fun _ => hComm _ _)

/-- The weak stress of an energy representative with invariant pressure is itself invariant. -/
theorem stress_tensorPull_ae_eq_of_energyRep {h : ℝ → ℝ} (hc : Continuous h)
    (hFinite : volume (unitSlab h 1) < ∞) (u : EnergyRep (graphTube h) (tubeConstraints h hc hFinite))
    (p : ScalarLp (graphTube h)) (A : Cartesian ≃ₗᵢ[ℝ] Cartesian) (hAxial : ∀ x, A x 2 = x 2)
    (hu : ∀ᵐ x ∂volume.restrict (graphTube h), u.velocity (A x) = A (u.velocity x))
    (hp : ∀ᵐ x ∂volume.restrict (graphTube h), p (A x) = p x) :
    (fun x => tensorConjugation A (stress 1 (p (A x)) (u.gradient (A x))))
      =ᵐ[volume.restrict (graphTube h)] fun x => stress 1 (p x) (u.gradient x) := by
  let S (x : Cartesian) := stress 1 (p x) (u.gradient x)
  have hLocal (n : ℕ) : (fun x => tensorConjugation A (S (A x)))
      =ᵐ[volume.restrict (centeredCut (graphTube h) n)] S := by
    have hSub : centeredCut (graphTube h) n ⊆ graphTube h := fun _ hx => hx.1
    have hMeasure := Measure.restrict_mono_set volume hSub
    have huCut := hu.filter_mono (ae_mono hMeasure)
    have hpCut := hp.filter_mono (ae_mono hMeasure)
    have hWeak := u.weak n
    have hD := (Lp.memLp u.gradient).mono_measure hMeasure
    rw [centeredCut_graphTube] at huCut hpCut hWeak hD ⊢
    have hInv := tensorPull_ae_eq_of_ae_equivariant A (isOpen_unitSlab fun _ _ => hc.continuousAt)
      (mem_unitSlab_iff_of_axial_isometry A hAxial h _) hWeak hD huCut
    filter_upwards [hInv, hpCut] with x hx hpA
    change tensorConjugation A (u.gradient (A x)) = u.gradient x at hx
    change tensorConjugation A (stress 1 (p (A x)) (u.gradient (A x))) = stress 1 (p x) (u.gradient x)
    rw [tensorConjugation_stress, hx, hpA]
  have hWhole := (ae_restrict_iUnion_iff (centeredCut (graphTube h))
    (fun x => tensorConjugation A (S (A x)) = S x)).2 hLocal
  rwa [iUnion_centeredCut] at hWhole

/-- The physical Cauchy stress pairs with an arbitrary test as it does with its average. -/
theorem integral_stress_tensorAverageCLM_eq {h : ℝ → ℝ} (hc : Continuous h)
    (hFinite : volume (unitSlab h 1) < ∞)
    (hCuts : ∀ n : ℕ, volume (unitSlab h ((n : ℝ) + 1)) < ∞)
    (u : EnergyRep (graphTube h) (tubeConstraints h hc hFinite))
    (p : invariantScalars hc) (D : GradientLp (graphTube h)) :
    (∫ x in graphTube h, frobeniusPairing (stress 1 ((p : ScalarLp (graphTube h)) x) (u.gradient x))
      (tensorAverageCLM hc hCuts D x)) =
    ∫ x in graphTube h, frobeniusPairing (stress 1 ((p : ScalarLp (graphTube h)) x) (u.gradient x)) (D x) := by
  obtain ⟨huRot, huRef⟩ := energyVelocity_ae_equivariant hc hFinite u
  obtain ⟨hpRot, hpRef⟩ := (mem_invariantScalars_iff hc (p : ScalarLp (graphTube h))).1 p.property
  exact integral_pairing_tensorAverageCLM_eq hc hCuts D
    (memLp_stress (η := 1) (Lp.memLp u.gradient) (Lp.memLp (p : ScalarLp (graphTube h))))
    (fun θ => stress_tensorPull_ae_eq_of_energyRep hc hFinite u p (rotation θ) (rotation_axial θ)
      (huRot θ) (hpRot θ))
    (stress_tensorPull_ae_eq_of_energyRep hc hFinite u p reflection reflection_axial huRef hpRef)

end

end DropFormation.Manuscript.AppC.Lemma03StressAverage
