import DropFormation.Manuscript.AppB.Lemma01TensorAverage
import DropFormation.Manuscript.AppB.Lemma01VectorPairing
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Tensor pairings in the symmetry reduction of Lemma B.1

An equivariant test derivative pairs in the same way with the original
flux and its orthogonal average. The change of variables uses physical
volume on the same radius slab for both components of the group.
-/

namespace DropFormation.Manuscript.AppB.Lemma01TensorPairing

open Filter MeasureTheory Set
open Lemma01OrthogonalAction Lemma01TensorAverage Lemma01VectorPairing
open ScreenedPressureSlab (unitSlab isBounded_unitSlab)
open AppC.Lemma02Stress (frobeniusPairing)
open scoped InnerProductSpace

noncomputable section

def rotatedTensorPairing (Φ S : Cartesian → Tensor) (θ : Real.Angle) (x : Cartesian) : ℝ :=
  frobeniusPairing (tensorConjugation (rotation θ) (Φ (rotation θ x))) (S x)

set_option maxHeartbeats 500000 in
private theorem continuousOn_frobeniusPairing {X : Type*} [TopologicalSpace X]
    {D : Set X} {F G : X → Tensor} (hF : ContinuousOn F D) (hG : ContinuousOn G D) :
    ContinuousOn (fun x => frobeniusPairing (F x) (G x)) D := by
  change ContinuousOn (fun x => ∑ j : Fin 3,
    ⟪F x (EuclideanSpace.single j 1), G x (EuclideanSpace.single j 1)⟫_ℝ) D
  apply continuousOn_finsetSum
  intro j _
  let e : Cartesian := EuclideanSpace.single j 1
  let L : Tensor →L[ℝ] Cartesian := ContinuousLinearMap.apply ℝ Cartesian e
  have hFL : ContinuousOn (fun x => F x e) D := L.continuous.comp_continuousOn hF
  have hGL : ContinuousOn (fun x => G x e) D := L.continuous.comp_continuousOn hG
  exact hFL.inner hGL

private theorem norm_frobeniusPairing_le (T S : Tensor) :
    ‖frobeniusPairing T S‖ ≤ 3 * ‖T‖ * ‖S‖ := by
  change ‖∑ j : Fin 3, ⟪T (EuclideanSpace.single j 1), S (EuclideanSpace.single j 1)⟫_ℝ‖ ≤ _
  calc
    _ ≤ ∑ _j : Fin 3, ‖T‖ * ‖S‖ := by
      apply norm_sum_le_of_le
      intro j _
      let e : Cartesian := EuclideanSpace.single j 1
      have he : ‖e‖ = 1 := by simp [e, PiLp.norm_single]
      have heT : ‖T e‖ ≤ ‖T‖ := by simpa only [he, mul_one] using T.le_opNorm e
      have heS : ‖S e‖ ≤ ‖S‖ := by simpa only [he, mul_one] using S.le_opNorm e
      exact (norm_inner_le_norm (T e) (S e)).trans
        (mul_le_mul heT heS (norm_nonneg _) (norm_nonneg _))
    _ = _ := by simp [nsmul_eq_mul, mul_assoc]

theorem isFiniteMeasure_unitSlab_restrict {h : ℝ → ℝ} {a : ℝ} (ha : a ≤ 3 / 2)
    (hUpper : ∀ z ∈ Ioo (-a) a, h z ≤ (11 / 10 : ℝ)) :
    IsFiniteMeasure ((volume : Measure Cartesian).restrict (unitSlab h a)) :=
  isFiniteMeasure_restrict.mpr (isBounded_unitSlab ha hUpper).measure_lt_top.ne

set_option maxHeartbeats 1200000 in
private theorem continuousOn_rotatedTensorPairing {h : ℝ → ℝ} {a : ℝ}
    {Φ S : Cartesian → Tensor} (hΦ : ContinuousOn Φ (unitSlab h a))
    (hS : ContinuousOn S (unitSlab h a)) :
    ContinuousOn (fun p : Real.Angle × Cartesian => rotatedTensorPairing Φ S p.1 p.2)
      ((univ : Set Real.Angle) ×ˢ unitSlab h a) := by
  let U : Set (Real.Angle × Cartesian) := univ ×ˢ unitSlab h a
  have hΦ' : ContinuousOn (fun p : Real.Angle × Cartesian => Φ (rotation p.1 p.2)) U :=
    hΦ.comp continuous_rotation_uncurry.continuousOn
      (fun p hp => (rotation_mem_unitSlab p.1 h a p.2).2 hp.2)
  have hPair : ContinuousOn (fun p : Real.Angle × Cartesian => (p.1, Φ (rotation p.1 p.2))) U :=
    continuous_fst.continuousOn.prodMk hΦ'
  have hPull : ContinuousOn
      (fun p : Real.Angle × Cartesian => tensorConjugation (rotation p.1) (Φ (rotation p.1 p.2))) U :=
    Continuous.comp_continuousOn'
      (f := fun p : Real.Angle × Cartesian => (p.1, Φ (rotation p.1 p.2)))
      (g := fun p : Real.Angle × Tensor => tensorConjugation (rotation p.1) p.2)
      continuous_rotation_tensorConjugation hPair
  have hS' : ContinuousOn (fun p : Real.Angle × Cartesian => S p.2) U :=
    hS.comp continuous_snd.continuousOn (fun p hp => hp.2)
  exact continuousOn_frobeniusPairing hPull hS'

set_option maxHeartbeats 1200000 in
/-- Bounded continuous data on a finite-volume slab give an integrable joint pairing. -/
theorem integrable_rotatedTensorPairing_of_continuousOn {h : ℝ → ℝ} {a KΦ KS : ℝ}
    [IsFiniteMeasure ((volume : Measure Cartesian).restrict (unitSlab h a))]
    {Φ S : Cartesian → Tensor} (hD : MeasurableSet (unitSlab h a))
    (hΦ : ContinuousOn Φ (unitSlab h a)) (hS : ContinuousOn S (unitSlab h a))
    (hBoundΦ : ∀ x ∈ unitSlab h a, ‖Φ x‖ ≤ KΦ) (hBoundS : ∀ x ∈ unitSlab h a, ‖S x‖ ≤ KS) :
    Integrable (fun p : Real.Angle × Cartesian => rotatedTensorPairing Φ S p.1 p.2)
      (angleHaar.prod (volume.restrict (unitSlab h a))) := by
  let U : Set (Real.Angle × Cartesian) := univ ×ˢ unitSlab h a
  let ν := angleHaar.prod ((volume : Measure Cartesian).restrict (unitSlab h a))
  have hU : MeasurableSet U := MeasurableSet.univ.prod hD
  have hμ : ν = (angleHaar.prod volume).restrict U := by
    simpa only [ν, U, Measure.restrict_univ] using
      (Measure.prod_restrict (μ := angleHaar) (ν := (volume : Measure Cartesian))
        (univ : Set Real.Angle) (unitSlab h a))
  let _ : IsFiniteMeasure ν := by dsimp only [ν]; infer_instance
  have hConst : Integrable (fun _ : Real.Angle × Cartesian => 3 * KΦ * KS) ν := integrable_const _
  change Integrable (fun p : Real.Angle × Cartesian => rotatedTensorPairing Φ S p.1 p.2) ν
  refine hConst.mono' ?_ ?_
  · rw [hμ]
    exact (continuousOn_rotatedTensorPairing hΦ hS).aestronglyMeasurable hU
  · rw [hμ]
    filter_upwards [ae_restrict_mem hU] with p hp
    have hBΦ := hBoundΦ _ ((rotation_mem_unitSlab p.1 h a p.2).2 hp.2)
    have hBS := hBoundS p.2 hp.2
    calc
      _ ≤ 3 * ‖Φ (rotation p.1 p.2)‖ * ‖S p.2‖ := by
        simpa only [rotatedTensorPairing, norm_tensorConjugation] using
          norm_frobeniusPairing_le (tensorConjugation (rotation p.1) (Φ (rotation p.1 p.2))) (S p.2)
      _ ≤ _ := by
        simpa only [mul_assoc] using mul_le_mul_of_nonneg_left
          (mul_le_mul hBΦ hBS (norm_nonneg _) ((norm_nonneg _).trans hBΦ)) (by norm_num : (0 : ℝ) ≤ 3)

theorem rotatedTensorPairing_eq_precomp {h : ℝ → ℝ} {a : ℝ} (Φ : Cartesian → Tensor)
    {S : Cartesian → Tensor}
    (hS : ∀ x ∈ unitSlab h a, ∀ θ, S (rotation θ x) = tensorConjugation (rotation θ).symm (S x))
    (θ : Real.Angle) {x : Cartesian} (hx : x ∈ unitSlab h a) :
    rotatedTensorPairing Φ S θ x = frobeniusPairing (Φ (rotation θ x)) (S (rotation θ x)) := by
  rw [rotatedTensorPairing, frobeniusPairing_tensorConjugation_left, hS x hx θ]

private theorem tensorConjugation_precomp_ae_eq_of_eqOn {h : ℝ → ℝ} {a : ℝ}
    {S : Cartesian → Tensor} (hD : MeasurableSet (unitSlab h a))
    (A : Cartesian ≃ₗᵢ[ℝ] Cartesian)
    (hS : ∀ x ∈ unitSlab h a, S (A x) = tensorConjugation A.symm (S x)) :
    (fun x => tensorConjugation A (S (A x))) =ᵐ[volume.restrict (unitSlab h a)] S := by
  filter_upwards [ae_restrict_mem hD] with x hx
  rw [hS x hx, ← tensorConjugation_symm, ContinuousLinearEquiv.apply_symm_apply]

/-- Each fixed rotation may have its own exceptional null set for the tensor test. -/
theorem integral_frobeniusPairing_rotationalTensorAverage_eq_ae {h : ℝ → ℝ} {a : ℝ}
    {Φ S : Cartesian → Tensor} (hD : MeasurableSet (unitSlab h a))
    (hΦ : ContinuousOn Φ (unitSlab h a))
    (hS : ∀ θ : Real.Angle, (fun x => tensorConjugation (rotation θ) (S (rotation θ x)))
      =ᵐ[volume.restrict (unitSlab h a)] S)
    (hJoint : Integrable (fun p : Real.Angle × Cartesian => rotatedTensorPairing Φ S p.1 p.2)
      (angleHaar.prod (volume.restrict (unitSlab h a)))) :
    (∫ x in unitSlab h a, frobeniusPairing (rotationalTensorAverage Φ x) (S x)) =
      ∫ x in unitSlab h a, frobeniusPairing (Φ x) (S x) := by
  have hAngle (θ : Real.Angle) :
      (∫ x in unitSlab h a, rotatedTensorPairing Φ S θ x) =
        ∫ x in unitSlab h a, frobeniusPairing (Φ x) (S x) := by
    calc
      _ = ∫ x in unitSlab h a, frobeniusPairing (Φ (rotation θ x)) (S (rotation θ x)) := by
        apply integral_congr_ae
        filter_upwards [hS θ] with x hx
        change tensorConjugation (rotation θ) (S (rotation θ x)) = S x at hx
        rw [rotatedTensorPairing, ← hx, frobeniusPairing_tensorConjugation]
      _ = _ := integral_unitSlab_precomp_eq (rotation θ) hD (rotation_mem_unitSlab θ h a)
        (fun y => frobeniusPairing (Φ y) (S y))
  calc
    _ = ∫ x in unitSlab h a, ∫ θ : Real.Angle, rotatedTensorPairing Φ S θ x ∂angleHaar :=
      setIntegral_congr_fun hD (fun x hx => frobeniusPairing_rotationalTensorAverage hΦ hx (S x))
    _ = ∫ θ : Real.Angle, (∫ x in unitSlab h a, rotatedTensorPairing Φ S θ x) ∂angleHaar :=
      (integral_integral_swap (f := rotatedTensorPairing Φ S) hJoint).symm
    _ = _ := integral_eq_const (Eventually.of_forall hAngle)

/-- Fubini and rotation invariance of slab volume give the rotational pairing identity. -/
theorem integral_frobeniusPairing_rotationalTensorAverage_eq {h : ℝ → ℝ} {a : ℝ}
    {Φ S : Cartesian → Tensor} (hD : MeasurableSet (unitSlab h a))
    (hΦ : ContinuousOn Φ (unitSlab h a))
    (hS : ∀ x ∈ unitSlab h a, ∀ θ, S (rotation θ x) = tensorConjugation (rotation θ).symm (S x))
    (hJoint : Integrable (fun p : Real.Angle × Cartesian => rotatedTensorPairing Φ S p.1 p.2)
      (angleHaar.prod (volume.restrict (unitSlab h a)))) :
    (∫ x in unitSlab h a, frobeniusPairing (rotationalTensorAverage Φ x) (S x)) =
      ∫ x in unitSlab h a, frobeniusPairing (Φ x) (S x) :=
  integral_frobeniusPairing_rotationalTensorAverage_eq_ae hD hΦ
    (fun θ => tensorConjugation_precomp_ae_eq_of_eqOn hD (rotation θ) (fun x hx => hS x hx θ))
    hJoint

theorem integrableOn_frobeniusPairing_rotationalTensorAverage {h : ℝ → ℝ} {a : ℝ}
    {Φ S : Cartesian → Tensor} (hD : MeasurableSet (unitSlab h a))
    (hΦ : ContinuousOn Φ (unitSlab h a))
    (hJoint : Integrable (fun p : Real.Angle × Cartesian => rotatedTensorPairing Φ S p.1 p.2)
      (angleHaar.prod (volume.restrict (unitSlab h a)))) :
    IntegrableOn (fun x => frobeniusPairing (rotationalTensorAverage Φ x) (S x)) (unitSlab h a) := by
  have hSlices : IntegrableOn (fun x => ∫ θ : Real.Angle, rotatedTensorPairing Φ S θ x ∂angleHaar)
      (unitSlab h a) := hJoint.integral_prod_right
  exact hSlices.congr_fun (fun x hx => (frobeniusPairing_rotationalTensorAverage hΦ hx (S x)).symm) hD

private theorem frobeniusPairing_orthogonalTensorAverage_expand (Φ : Cartesian → Tensor)
    (x : Cartesian) (T : Tensor) :
    frobeniusPairing (orthogonalTensorAverage Φ x) T = (1 / 2 : ℝ) *
      (frobeniusPairing (rotationalTensorAverage Φ x) T +
        frobeniusPairing (tensorConjugation reflection (rotationalTensorAverage Φ (reflection x))) T) := by
  simp only [← frobeniusPairingFunctional_apply, orthogonalTensorAverage, map_smul, map_add,
    smul_eq_mul]

/-- The full pairing identity for almost-everywhere equivariant weak test derivatives. -/
theorem integral_frobeniusPairing_orthogonalTensorAverage_eq_ae {h : ℝ → ℝ} {a : ℝ}
    {Φ S : Cartesian → Tensor} (hD : MeasurableSet (unitSlab h a))
    (hΦ : ContinuousOn Φ (unitSlab h a))
    (hRot : ∀ θ : Real.Angle, (fun x => tensorConjugation (rotation θ) (S (rotation θ x)))
      =ᵐ[volume.restrict (unitSlab h a)] S)
    (hRef : (fun x => tensorConjugation reflection (S (reflection x)))
      =ᵐ[volume.restrict (unitSlab h a)] S)
    (hJoint : Integrable (fun p : Real.Angle × Cartesian => rotatedTensorPairing Φ S p.1 p.2)
      (angleHaar.prod (volume.restrict (unitSlab h a)))) :
    (∫ x in unitSlab h a, frobeniusPairing (orthogonalTensorAverage Φ x) (S x)) =
      ∫ x in unitSlab h a, frobeniusPairing (Φ x) (S x) := by
  let f (x : Cartesian) := frobeniusPairing (rotationalTensorAverage Φ x) (S x)
  have hf : IntegrableOn f (unitSlab h a) := integrableOn_frobeniusPairing_rotationalTensorAverage
    hD hΦ hJoint
  have hfRef : IntegrableOn (fun x => f (reflection x)) (unitSlab h a) :=
    integrable_unitSlab_precomp reflection hD (reflection_mem_unitSlab h a) hf
  have hIntegral := integral_frobeniusPairing_rotationalTensorAverage_eq_ae hD hΦ hRot hJoint
  have hRefIntegral := integral_unitSlab_precomp_eq reflection hD (reflection_mem_unitSlab h a) f
  calc
    _ = ∫ x in unitSlab h a, (1 / 2 : ℝ) * (f x + f (reflection x)) := by
      apply integral_congr_ae
      filter_upwards [hRef] with x hx
      change tensorConjugation reflection (S (reflection x)) = S x at hx
      have hPair : frobeniusPairing (tensorConjugation reflection
          (rotationalTensorAverage Φ (reflection x))) (S x) = f (reflection x) := by
        calc
          _ = frobeniusPairing (tensorConjugation reflection (rotationalTensorAverage Φ (reflection x)))
                (tensorConjugation reflection (S (reflection x))) := by rw [hx]
          _ = _ := frobeniusPairing_tensorConjugation reflection _ _
      simp only [frobeniusPairing_orthogonalTensorAverage_expand, hPair, f]
    _ = (1 / 2 : ℝ) * ((∫ x in unitSlab h a, f x) + ∫ x in unitSlab h a, f (reflection x)) := by
      rw [integral_const_mul, integral_add hf hfRef]
    _ = _ := by
      rw [hRefIntegral]
      unfold f
      rw [hIntegral]
      ring

/-- A tensor flux and its full orthogonal average have identical weak pairings on equivariant tests. -/
theorem integral_frobeniusPairing_orthogonalTensorAverage_eq {h : ℝ → ℝ} {a : ℝ}
    {Φ S : Cartesian → Tensor} (hD : MeasurableSet (unitSlab h a))
    (hΦ : ContinuousOn Φ (unitSlab h a))
    (hRot : ∀ x ∈ unitSlab h a, ∀ θ, S (rotation θ x) = tensorConjugation (rotation θ).symm (S x))
    (hRef : ∀ x ∈ unitSlab h a, S (reflection x) = tensorConjugation reflection.symm (S x))
    (hJoint : Integrable (fun p : Real.Angle × Cartesian => rotatedTensorPairing Φ S p.1 p.2)
      (angleHaar.prod (volume.restrict (unitSlab h a)))) :
    (∫ x in unitSlab h a, frobeniusPairing (orthogonalTensorAverage Φ x) (S x)) =
      ∫ x in unitSlab h a, frobeniusPairing (Φ x) (S x) :=
  integral_frobeniusPairing_orthogonalTensorAverage_eq_ae hD hΦ
    (fun θ => tensorConjugation_precomp_ae_eq_of_eqOn hD (rotation θ) (fun x hx => hRot x hx θ))
    (tensorConjugation_precomp_ae_eq_of_eqOn hD reflection hRef) hJoint

end

end DropFormation.Manuscript.AppB.Lemma01TensorPairing
