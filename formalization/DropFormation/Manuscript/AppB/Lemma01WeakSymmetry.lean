import DropFormation.Manuscript.AppB.Lemma01AverageDerivative
import DropFormation.Manuscript.AppB.Lemma01AverageL2
import DropFormation.Manuscript.AppB.Lemma01OrbitMeasure
import DropFormation.Manuscript.AppB.Lemma01PolarAverage
import DropFormation.Manuscript.AppB.Lemma01StressAction
import DropFormation.Manuscript.AppB.Lemma01TensorPairing

/-!
# Extending the symmetric weak traction identity to all tests

The volume pairings use invariance of Cartesian slab measure. The lateral
pairing uses the radial, angular and axial basis on each section and the
actual lateral area density.
-/

namespace DropFormation.Manuscript.AppB.Lemma01WeakSymmetry

open Filter MeasureTheory Set AppC.Lemma02Stress
open Lemma01OrthogonalAction Lemma01VectorAverage Lemma01TensorAverage
open Lemma01TensorPairing Lemma01VectorPairing Lemma01AverageDerivative Lemma01PolarAverage
open Lemma01AverageL2 Lemma01OrbitMeasure Lemma01StressAction
open AppA.Lemma03LocalMollify
open ScreenedPressureSlab (unitSlab)
open scoped InnerProductSpace

noncomputable section

def lateralAreaDensity (h : ℝ → ℝ) (z : ℝ) : ℝ :=
  2 * Real.pi * h z * Real.sqrt (1 + deriv h z ^ 2)

def lateralPairing (h : ℝ → ℝ) (a : ℝ) (v : Cartesian → Cartesian)
    (G : Real.Angle → ℝ → Cartesian) : ℝ :=
  ∫ z in Ioo (-a) a, lateralAreaDensity h z *
    ∫ θ : Real.Angle, ⟪v (wallPoint h θ z), G θ z⟫_ℝ ∂angleHaar

private theorem continuous_vectorPull (f : Cartesian → Cartesian) (hf : Continuous f) (x : Cartesian) :
    Continuous (fun θ : Real.Angle => vectorPull (rotation θ) f x) := by
  have h : Continuous (fun θ : Real.Angle => rotation θ x) :=
    continuous_rotation_uncurry.comp (continuous_id.prodMk continuous_const)
  unfold vectorPull
  simp only [rotation_symm]
  exact continuous_rotation_uncurry.comp (continuous_neg.prodMk (hf.comp h))

theorem orthogonalAverage_wall_eq {h : ℝ → ℝ} {f : Cartesian → Cartesian}
    (hf : Continuous f) (θ : Real.Angle) (z : ℝ) :
    orthogonalAverage f (wallPoint h θ z) = wallOrbitMean h f θ z := by
  let x := wallPoint h θ z
  have hI (y : Cartesian) : Integrable (fun φ => vectorPull (rotation φ) f y) angleHaar :=
    (continuous_vectorPull f hf y).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hRef : Integrable (fun φ : Real.Angle => reflection (vectorPull (rotation φ) f (reflection x)))
      angleHaar := reflection.toLinearIsometry.toContinuousLinearMap.integrable_comp (hI (reflection x))
  have hMove : (∫ φ : Real.Angle, reflection (vectorPull (rotation φ) f (reflection x)) ∂angleHaar) =
      reflection (∫ φ : Real.Angle, vectorPull (rotation φ) f (reflection x) ∂angleHaar) :=
    reflection.toLinearIsometry.integral_comp_comm _
  change _ = ∫ φ : Real.Angle, (1 / 2 : ℝ) •
    (vectorPull (rotation φ) f x + reflection (vectorPull (rotation φ) f (reflection x))) ∂angleHaar
  rw [integral_smul, integral_add (hI x) hRef, hMove]
  rfl

theorem lateralPairing_adjoint {h : ℝ → ℝ} {a : ℝ} {v g : Cartesian → Cartesian}
    (hv : Continuous v) (hg : ∀ z ∈ Ioo (-a) a, Continuous (fun θ => g (wallPoint h θ z))) :
    lateralPairing h a v (wallOrbitMean h g) =
      lateralPairing h a (orthogonalAverage v) (fun θ z => g (wallPoint h θ z)) := by
  unfold lateralPairing
  apply setIntegral_congr_fun measurableSet_Ioo
  intro z hz
  simp_rw [orthogonalAverage_wall_eq hv]
  have hWall : Continuous (fun θ : Real.Angle => wallPoint h θ z) :=
    continuous_rotation_uncurry.comp (continuous_id.prodMk continuous_const)
  rw [integral_wallOrbitMean_adjoint (hv.comp hWall) (hg z hz)]

private theorem frobeniusPairing_comm (A B : Tensor) : frobeniusPairing A B = frobeniusPairing B A := by
  unfold frobeniusPairing
  apply Finset.sum_congr rfl
  intro _ _
  exact real_inner_comm _ _

private theorem derivative_eq_average {v : Cartesian → Cartesian} (hv : ContDiff ℝ 1 v) :
    fderiv ℝ (orthogonalAverage v) = orthogonalTensorAverage (fderiv ℝ v) := by
  funext x
  exact (hasFDerivAt_orthogonalAverage hv x).fderiv

/-- The stress is given as its original symmetric part and its prescribed auxiliary flux.
The split is equivalent to testing their sum whenever both pairings are integrable. -/
def SlabWeakIdentity (h : ℝ → ℝ) (a : ℝ) (S Φ : Cartesian → Tensor)
    (F : Cartesian → Cartesian) (G : Real.Angle → ℝ → Cartesian) (v : Cartesian → Cartesian) : Prop :=
  (∫ x in unitSlab h a, frobeniusPairing (S x) (fderiv ℝ v x)) +
    (∫ x in unitSlab h a, frobeniusPairing (Φ x) (fderiv ℝ v x)) =
      (∫ x in unitSlab h a, ⟪F x, v x⟫_ℝ) + lateralPairing h a v G

/-- The weak identity for an averaged test gives the full identity for the averaged data. -/
theorem weakIdentity_of_averaged_test {h : ℝ → ℝ} {a : ℝ} {S Φ : Cartesian → Tensor}
    {F g v : Cartesian → Cartesian} (hD : MeasurableSet (unitSlab h a))
    (hv : ContDiff ℝ 1 v) (hΦ : ContinuousOn Φ (unitSlab h a))
    (hg : ∀ z ∈ Ioo (-a) a, Continuous (fun θ => g (wallPoint h θ z)))
    (hSRot : ∀ θ, (fun x => tensorConjugation (rotation θ) (S (rotation θ x))) =ᵐ[
      volume.restrict (unitSlab h a)] S)
    (hSRef : (fun x => tensorConjugation reflection (S (reflection x))) =ᵐ[
      volume.restrict (unitSlab h a)] S)
    (hStressJoint : Integrable (fun p : Real.Angle × Cartesian => rotatedTensorPairing (fderiv ℝ v) S p.1 p.2)
      (angleHaar.prod (volume.restrict (unitSlab h a))))
    (hFluxJoint₁ : Integrable (fun p : Real.Angle × Cartesian =>
      rotatedTensorPairing Φ (orthogonalTensorAverage (fderiv ℝ v)) p.1 p.2)
      (angleHaar.prod (volume.restrict (unitSlab h a))))
    (hFluxJoint₂ : Integrable (fun p : Real.Angle × Cartesian =>
      rotatedTensorPairing (fderiv ℝ v) (orthogonalTensorAverage Φ) p.1 p.2)
      (angleHaar.prod (volume.restrict (unitSlab h a))))
    (hForceAngle : ∀ᵐ x ∂volume.restrict (unitSlab h a),
      Integrable (fun θ => vectorPull (rotation θ) F x) angleHaar)
    (hForceJoint₁ : Integrable (fun p : Cartesian × Real.Angle =>
      ⟪vectorPull (rotation p.2) F p.1, orthogonalAverage v p.1⟫_ℝ)
      ((volume.restrict (unitSlab h a)).prod angleHaar))
    (hForceJoint₂ : Integrable (fun p : Cartesian × Real.Angle =>
      ⟪vectorPull (rotation p.2) v p.1, orthogonalAverage F p.1⟫_ℝ)
      ((volume.restrict (unitSlab h a)).prod angleHaar))
    (hSymm : SlabWeakIdentity h a S Φ F (fun θ z => g (wallPoint h θ z)) (orthogonalAverage v)) :
    SlabWeakIdentity h a S (orthogonalTensorAverage Φ) (orthogonalAverage F) (wallOrbitMean h g) v := by
  have hV : ContinuousOn (fderiv ℝ v) (unitSlab h a) := (contDiff_one_iff_fderiv.mp hv).2.continuousOn
  have hCov {B : Cartesian → Tensor} (hB : ContinuousOn B (unitSlab h a))
      (x : Cartesian) (hx : x ∈ unitSlab h a) (θ : Real.Angle) :
      orthogonalTensorAverage B (rotation θ x) =
        tensorConjugation (rotation θ).symm (orthogonalTensorAverage B x) := by
    rw [rotation_symm]
    exact orthogonalTensorAverage_rotate hB hx θ
  have hRef (B : Cartesian → Tensor) (x : Cartesian) :
      orthogonalTensorAverage B (reflection x) =
        tensorConjugation reflection.symm (orthogonalTensorAverage B x) := by
    rw [reflection_symm]
    exact orthogonalTensorAverage_reflect B x
  have hS := integral_frobeniusPairing_orthogonalTensorAverage_eq_ae hD hV hSRot hSRef hStressJoint
  have hP₁ := integral_frobeniusPairing_orthogonalTensorAverage_eq hD hΦ
    (hCov hV) (fun x _ => hRef _ x) hFluxJoint₁
  have hP₂ := integral_frobeniusPairing_orthogonalTensorAverage_eq hD hV
    (hCov hΦ) (fun x _ => hRef _ x) hFluxJoint₂
  have hFi₁ := integral_inner_orthogonalAverage_eq hD
    (fun θ x _ => orthogonalAverage_rotation v θ x)
    (fun x _ => orthogonalAverage_reflection v x) hForceAngle hForceJoint₁
  have hVi (x : Cartesian) : Integrable (fun θ => vectorPull (rotation θ) v x) angleHaar :=
    (continuous_vectorPull v hv.continuous x).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hFi₂ := integral_inner_orthogonalAverage_eq hD
    (fun θ x _ => orthogonalAverage_rotation F θ x)
    (fun x _ => orthogonalAverage_reflection F x) (Eventually.of_forall hVi) hForceJoint₂
  have hG := lateralPairing_adjoint (h := h) (a := a) hv.continuous hg
  unfold SlabWeakIdentity at hSymm ⊢
  rw [derivative_eq_average hv] at hSymm
  simp_rw [frobeniusPairing_comm (S _)] at hSymm ⊢
  rw [hS] at hSymm
  rw [← hP₁] at hSymm
  simp_rw [frobeniusPairing_comm (orthogonalTensorAverage Φ _)] at hSymm ⊢
  rw [hP₂, ← hFi₁, ← hG] at hSymm
  have hForce : (∫ x in unitSlab h a, ⟪orthogonalAverage F x, orthogonalAverage v x⟫_ℝ) =
      ∫ x in unitSlab h a, ⟪orthogonalAverage F x, v x⟫_ℝ := by
    simpa only [real_inner_comm _ (orthogonalAverage F _)] using hFi₂
  rwa [hForce] at hSymm

private theorem memLp_unitSlab_of_continuous {h : ℝ → ℝ} {a : ℝ} {E : Type*}
    [NormedAddCommGroup E] {f : Cartesian → E} (hf : Continuous f)
    (hD : MeasurableSet (unitSlab h a)) (hB : Bornology.IsBounded (unitSlab h a)) :
    MemLp f 2 (volume.restrict (unitSlab h a)) := by
  let _ : IsFiniteMeasure (volume.restrict (unitSlab h a)) :=
    isFiniteMeasure_restrict.mpr hB.measure_lt_top.ne
  have hCompact : IsCompact (closure (unitSlab h a)) :=
    Metric.isCompact_of_isClosed_isBounded isClosed_closure hB.closure
  obtain ⟨C, hC⟩ := hCompact.exists_bound_of_continuousOn hf.continuousOn
  exact MemLp.of_bound hf.aestronglyMeasurable C
    ((ae_restrict_mem hD).mono fun x hx => hC x (subset_closure hx))

set_option maxHeartbeats 800000 in
/-- The symmetry extension for the original weak velocity derivative and pressure. -/
theorem weakIdentity_of_axisymmetric_stokes {h : ℝ → ℝ} {a : ℝ}
    {u F g v : Cartesian → Cartesian} {D Φ : Cartesian → Tensor} {p : Cartesian → ℝ}
    (hOpen : IsOpen (unitSlab h a)) (hBounded : Bornology.IsBounded (unitSlab h a))
    (hu : WeakDerivative volume (unitSlab h a) u D)
    (hD : MemLp D 2 (volume.restrict (unitSlab h a)))
    (hp : MemLp p 2 (volume.restrict (unitSlab h a)))
    (hURot : CartesianAxisymmetricOn (unitSlab h a) u)
    (hUSwirl : ∀ x ∈ unitSlab h a, -x 1 * u x 0 + x 0 * u x 1 = 0)
    (hpRot : ∀ θ, ∀ᵐ x ∂volume.restrict (unitSlab h a), p (rotation θ x) = p x)
    (hpRef : ∀ᵐ x ∂volume.restrict (unitSlab h a), p (reflection x) = p x)
    (hv : ContDiff ℝ 1 v) (hΦ : ContinuousOn Φ (unitSlab h a))
    (hΦ₂ : MemLp Φ 2 (volume.restrict (unitSlab h a)))
    (hF₂ : MemLp F 2 (volume.restrict (unitSlab h a)))
    (hg : ∀ z ∈ Ioo (-a) a, Continuous (fun θ => g (wallPoint h θ z)))
    (hSymm : SlabWeakIdentity h a (fun x => stress 1 (p x) (D x)) Φ F
      (fun θ z => g (wallPoint h θ z)) (orthogonalAverage v)) :
    SlabWeakIdentity h a (fun x => stress 1 (p x) (D x)) (orthogonalTensorAverage Φ)
      (orthogonalAverage F) (wallOrbitMean h g) v := by
  let _ : IsFiniteMeasure (volume.restrict (unitSlab h a)) :=
    isFiniteMeasure_restrict.mpr hBounded.measure_lt_top.ne
  have hMeas := hOpen.measurableSet
  have hRot (θ : Real.Angle) : ∀ x ∈ unitSlab h a, u (rotation θ x) = rotation θ (u x) := by
    induction θ using Real.Angle.induction_on with
    | _ θ => exact fun x hx => hURot x hx θ
  have hRef (x : Cartesian) (hx : x ∈ unitSlab h a) : u (reflection x) = reflection (u x) :=
    reflection_equivariant_of_axisymmetric_swirlFree hURot hUSwirl hx
  have hStress := memLp_stress (η := 1) hD hp
  have hV := memLp_unitSlab_of_continuous hv.continuous hMeas hBounded
  have hVavgDiff := contDiff_one_orthogonalAverage hv
  have hVavg := memLp_unitSlab_of_continuous hVavgDiff.continuous hMeas hBounded
  have hDV := memLp_unitSlab_of_continuous (contDiff_one_iff_fderiv.mp hv).2 hMeas hBounded
  have hDVavg := memLp_unitSlab_of_continuous (contDiff_one_iff_fderiv.mp hVavgDiff).2 hMeas hBounded
  have hΦavg₂ := (orthogonalTensorAverage_memLp_sq_le hMeas hΦ₂).1
  have hFavg₂ := (orthogonalAverage_memLp_sq_le hMeas hF₂).1
  rw [derivative_eq_average hv] at hDVavg
  exact weakIdentity_of_averaged_test hMeas hv hΦ hg
    (fun θ => stress_tensorPull_ae_eq (rotation θ) hOpen (rotation_mem_unitSlab θ h a) hu hD (hRot θ) (hpRot θ))
    (stress_tensorPull_ae_eq reflection hOpen (reflection_mem_unitSlab h a) hu hD hRef hpRef)
    (integrable_rotatedTensorPairing_of_memLp hMeas hDV hStress)
    (integrable_rotatedTensorPairing_of_memLp hMeas hΦ₂ hDVavg)
    (integrable_rotatedTensorPairing_of_memLp hMeas hDV hΦavg₂)
    (ae_integrable_angle_of_memLp hMeas hF₂)
    (integrable_rotatedVectorPairing_of_memLp hMeas hF₂ hVavg)
    (integrable_rotatedVectorPairing_of_memLp hMeas hV hFavg₂) hSymm

end

end DropFormation.Manuscript.AppB.Lemma01WeakSymmetry
