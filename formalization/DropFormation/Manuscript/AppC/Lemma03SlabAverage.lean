import DropFormation.Manuscript.AppB.Lemma01AverageDerivative
import DropFormation.Manuscript.AppB.Lemma01AverageL2
import DropFormation.Manuscript.AppB.Lemma01WeakDerivativeAction
import DropFormation.Manuscript.AppC.Lemma03StrainHilbert

/-!
# Orthogonal averaging of the slab divergence lift

Normalized angular Haar measure and the reflection average preserve the weak
derivative and contract the square-integrable fields on the physical slab.
-/

namespace DropFormation.Manuscript.AppC.Lemma03SlabAverage

open Filter MeasureTheory Set
open AppA.Lemma03LocalMollify AppA.Lemma03PhysicalH1
open AppB.Lemma01OrthogonalAction AppB.Lemma01VectorAverage AppB.Lemma01VectorPairing
open AppB.Lemma01TensorAverage AppB.Lemma01OrbitMeasure AppB.Lemma01WeakDerivativeAction
open AppB.Lemma01AverageL2
open AppB.ScreenedPressureSlab (unitSlab)
open Lemma02Stress (frobeniusPairing gradientDensity)
open Lemma03StrainHilbert (columns norm_columns_sq)
open scoped ContDiff ENNReal InnerProductSpace

noncomputable section

private theorem gradientDensity_eq_frobeniusPairing (D : Tensor) :
    gradientDensity D = frobeniusPairing D D := by
  simp only [gradientDensity, frobeniusPairing, real_inner_self_eq_norm_sq]

private theorem norm_columns_tensorConjugation (A : Cartesian ≃ₗᵢ[ℝ] Cartesian) (D : Tensor) :
    ‖columns (tensorConjugation A D)‖ = ‖columns D‖ := by
  have hs : ‖columns (tensorConjugation A D)‖ ^ 2 = ‖columns D‖ ^ 2 := by
    simp only [norm_columns_sq, gradientDensity_eq_frobeniusPairing,
      frobeniusPairing_tensorConjugation]
  have hI := sq_le_sq₀ (norm_nonneg (columns (tensorConjugation A D))) (norm_nonneg (columns D))
  have hJ := sq_le_sq₀ (norm_nonneg (columns D)) (norm_nonneg (columns (tensorConjugation A D)))
  exact le_antisymm (hI.mp hs.le) (hJ.mp hs.ge)

private theorem integral_gradientDensity_rotationalTensorAverage_le {h : ℝ → ℝ} {a : ℝ}
    (hD : MeasurableSet (unitSlab h a)) (hFinite : volume (unitSlab h a) < ⊤)
    {D : Cartesian → Tensor} (hD₂ : MemLp D 2 (volume.restrict (unitSlab h a))) :
    (∫ x in unitSlab h a, gradientDensity (rotationalTensorAverage D x)) ≤
      ∫ x in unitSlab h a, gradientDensity (D x) := by
  let μ := volume.restrict (unitSlab h a)
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hFinite.ne
  let J (q : Real.Angle × Cartesian) := tensorConjugation (rotation q.1) (D (rotation q.1 q.2))
  have hJ : MemLp J 2 (angleHaar.prod μ) := memLp_tensorPull_rotation hD hD₂
  obtain ⟨_, hBound⟩ := angular_rotation_contraction hD (columns.comp_memLp' hD₂)
    (columns.comp_memLp' hJ) (fun q => norm_columns_tensorConjugation (rotation q.1) (D (rotation q.1 q.2)))
  have hEq : ∀ᵐ x ∂μ, columns (rotationalTensorAverage D x) =
      ∫ θ : Real.Angle, columns (J (θ, x)) ∂angleHaar := by
    filter_upwards [(hJ.integrable (by norm_num)).prod_left_ae] with x hx
    exact (columns.integral_comp_comm hx).symm
  simp only [← norm_columns_sq]
  exact (integral_congr_ae (hEq.mono fun _ hx => congrArg (fun v => ‖v‖ ^ 2) hx)).trans_le hBound

/-- The matrix energy here is the Cartesian Frobenius energy used in the strain and gradient bounds. -/
theorem integral_gradientDensity_orthogonalTensorAverage_le {h : ℝ → ℝ} {a : ℝ}
    (hD : MeasurableSet (unitSlab h a)) (hFinite : volume (unitSlab h a) < ⊤)
    {D : Cartesian → Tensor} (hD₂ : MemLp D 2 (volume.restrict (unitSlab h a))) :
    (∫ x in unitSlab h a, gradientDensity (orthogonalTensorAverage D x)) ≤
      ∫ x in unitSlab h a, gradientDensity (D x) := by
  let μ := volume.restrict (unitSlab h a)
  let U (x : Cartesian) := columns (rotationalTensorAverage D x)
  let V (x : Cartesian) := columns (tensorConjugation reflection (rotationalTensorAverage D (reflection x)))
  let W (x : Cartesian) := columns (orthogonalTensorAverage D x)
  have hR : MemLp (rotationalTensorAverage D) 2 μ := (rotationalTensorAverage_memLp_sq_le hD hD₂).1
  have hU : MemLp U 2 μ := columns.comp_memLp' hR
  have hRef := measurePreserving_unitSlab_restrict reflection hD (reflection_mem_unitSlab h a)
  have hV : MemLp V 2 μ := columns.comp_memLp'
    ((tensorConjugation reflection).toContinuousLinearMap.comp_memLp' (hR.comp_measurePreserving hRef))
  have hW : MemLp W 2 μ := columns.comp_memLp' (orthogonalTensorAverage_memLp_sq_le hD hD₂).1
  have hI := (memLp_two_iff_integrable_sq_norm hU.aestronglyMeasurable).mp hU
  have hVI := (memLp_two_iff_integrable_sq_norm hV.aestronglyMeasurable).mp hV
  have hWI := (memLp_two_iff_integrable_sq_norm hW.aestronglyMeasurable).mp hW
  have hEq : (∫ x, ‖V x‖ ^ 2 ∂μ) = ∫ x, ‖U x‖ ^ 2 ∂μ := by
    simp_rw [V, norm_columns_tensorConjugation]
    exact integral_unitSlab_precomp_eq reflection hD (reflection_mem_unitSlab h a) (fun x => ‖U x‖ ^ 2)
  have hPoint (x : Cartesian) : ‖W x‖ ^ 2 ≤ (1 / 2 : ℝ) * (‖U x‖ ^ 2 + ‖V x‖ ^ 2) := by
    simpa only [W, U, V, orthogonalTensorAverage, map_smul, map_add] using
      norm_half_add_sq (U x) (V x)
  calc
    _ = ∫ x, ‖W x‖ ^ 2 ∂μ := by simp only [μ, W, norm_columns_sq]
    _ ≤ ∫ x, (1 / 2 : ℝ) * (‖U x‖ ^ 2 + ‖V x‖ ^ 2) ∂μ :=
      integral_mono hWI ((hI.add hVI).const_mul _) hPoint
    _ = ∫ x, ‖U x‖ ^ 2 ∂μ := by rw [integral_const_mul, integral_add hI hVI, hEq]; ring
    _ ≤ _ := by
      simpa only [μ, U, norm_columns_sq] using integral_gradientDensity_rotationalTensorAverage_le hD hFinite hD₂

private theorem divergenceOf_rotationalTensorAverage_ae_eq {h : ℝ → ℝ} {a : ℝ}
    (hD : MeasurableSet (unitSlab h a)) (hFinite : volume (unitSlab h a) < ⊤)
    {D : Cartesian → Tensor} {d : Cartesian → ℝ} (hD₂ : MemLp D 2 (volume.restrict (unitSlab h a)))
    (hDiv : (fun x => divergenceOf (D x)) =ᵐ[volume.restrict (unitSlab h a)] d)
    (hRot : ∀ᵐ q : Real.Angle × Cartesian ∂angleHaar.prod (volume.restrict (unitSlab h a)),
      d (rotation q.1 q.2) = d q.2) :
    (fun x => divergenceOf (rotationalTensorAverage D x)) =ᵐ[volume.restrict (unitSlab h a)] d := by
  let μ := volume.restrict (unitSlab h a)
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hFinite.ne
  let J (q : Real.Angle × Cartesian) := tensorConjugation (rotation q.1) (D (rotation q.1 q.2))
  have hJ : MemLp J 2 (angleHaar.prod μ) := memLp_tensorPull_rotation hD hD₂
  have hMP := measurePreserving_rotatedPoint hD
  have hPull := hMP.quasiMeasurePreserving.ae hDiv
  have hJoint : ∀ᵐ q ∂angleHaar.prod μ, divergenceFunctional (J q) = d q.2 := by
    filter_upwards [hPull, hRot] with q hq hqRot
    simp only [divergenceFunctional_apply, J, divergenceOf_tensorConjugation]
    exact hq.trans hqRot
  have hSwap : ∀ᵐ p : Cartesian × Real.Angle ∂μ.prod angleHaar,
      divergenceFunctional (J (p.2, p.1)) = d p.1 :=
    Measure.measurePreserving_swap.quasiMeasurePreserving.ae hJoint
  filter_upwards [(hJ.integrable (by norm_num)).prod_left_ae, Measure.ae_ae_of_ae_prod hSwap] with x hx hEq
  calc
    _ = divergenceFunctional (rotationalTensorAverage D x) := (divergenceFunctional_apply _).symm
    _ = ∫ θ : Real.Angle, divergenceFunctional (J (θ, x)) ∂angleHaar :=
      (divergenceFunctional.integral_comp_comm hx).symm
    _ = d x := integral_eq_const hEq

/-- Averaging the lifted derivative preserves its prescribed orthogonally invariant divergence. -/
theorem divergenceOf_orthogonalTensorAverage_ae_eq_of_ae {h : ℝ → ℝ} {a : ℝ}
    (hD : MeasurableSet (unitSlab h a)) (hFinite : volume (unitSlab h a) < ⊤)
    {D : Cartesian → Tensor} {d : Cartesian → ℝ} (hD₂ : MemLp D 2 (volume.restrict (unitSlab h a)))
    (hDiv : (fun x => divergenceOf (D x)) =ᵐ[volume.restrict (unitSlab h a)] d)
    (hRot : ∀ᵐ q : Real.Angle × Cartesian ∂angleHaar.prod (volume.restrict (unitSlab h a)),
      d (rotation q.1 q.2) = d q.2)
    (hRef : ∀ᵐ x ∂volume.restrict (unitSlab h a), d (reflection x) = d x) :
    (fun x => divergenceOf (orthogonalTensorAverage D x)) =ᵐ[volume.restrict (unitSlab h a)] d := by
  have hRotAE := divergenceOf_rotationalTensorAverage_ae_eq hD hFinite hD₂ hDiv hRot
  have hRefMP := measurePreserving_unitSlab_restrict reflection hD (reflection_mem_unitSlab h a)
  filter_upwards [hRotAE, hRefMP.quasiMeasurePreserving.ae hRotAE, hRef] with x hx hxr hxRef
  calc
    _ = (1 / 2 : ℝ) * (divergenceOf (rotationalTensorAverage D x) +
        divergenceOf (rotationalTensorAverage D (reflection x))) := by
      simp only [orthogonalTensorAverage, ← divergenceFunctional_apply, map_smul, map_add, smul_eq_mul]
      rw [divergenceFunctional_apply (tensorConjugation reflection (rotationalTensorAverage D (reflection x))),
        divergenceOf_tensorConjugation, ← divergenceFunctional_apply (rotationalTensorAverage D (reflection x))]
    _ = d x := by rw [hx, hxr, hxRef]; ring

theorem divergenceOf_orthogonalTensorAverage_ae_eq {h : ℝ → ℝ} {a : ℝ}
    (hD : MeasurableSet (unitSlab h a)) (hFinite : volume (unitSlab h a) < ⊤)
    {D : Cartesian → Tensor} {d : Cartesian → ℝ} (hD₂ : MemLp D 2 (volume.restrict (unitSlab h a)))
    (hDiv : (fun x => divergenceOf (D x)) =ᵐ[volume.restrict (unitSlab h a)] d)
    (hRot : ∀ θ x, x ∈ unitSlab h a → d (rotation θ x) = d x)
    (hRef : ∀ x, x ∈ unitSlab h a → d (reflection x) = d x) :
    (fun x => divergenceOf (orthogonalTensorAverage D x)) =ᵐ[volume.restrict (unitSlab h a)] d :=
  divergenceOf_orthogonalTensorAverage_ae_eq_of_ae hD hFinite hD₂ hDiv
    ((measurePreserving_snd.quasiMeasurePreserving.ae (ae_restrict_mem hD)).mono
      fun q hq => hRot q.1 q.2 hq) ((ae_restrict_mem hD).mono hRef)

/-- Integrating the anglewise weak identities commutes with the weak derivative. -/
theorem weakDerivative_rotationAverage {h : ℝ → ℝ} {a : ℝ}
    (hD : MeasurableSet (unitSlab h a)) (hFinite : volume (unitSlab h a) < ⊤)
    {u : Cartesian → Cartesian} {D : Cartesian → Tensor}
    (hu : MemLp u 2 (volume.restrict (unitSlab h a))) (hD₂ : MemLp D 2 (volume.restrict (unitSlab h a)))
    (hWeak : WeakDerivative volume (unitSlab h a) u D) :
    WeakDerivative volume (unitSlab h a) (rotationAverage u) (rotationalTensorAverage D) := by
  intro e φ hφ hφK hφS
  let μ := volume.restrict (unitSlab h a)
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hFinite.ne
  let U (q : Real.Angle × Cartesian) := vectorPull (rotation q.1) u q.2
  let A (q : Real.Angle × Cartesian) := tensorConjugation (rotation q.1) (D (rotation q.1 q.2))
  let L (q : Real.Angle × Cartesian) := fderiv ℝ φ q.2 e • U q
  let R (q : Real.Angle × Cartesian) := φ q.2 • A q e
  have hU : MemLp U 2 (angleHaar.prod μ) := memLp_vectorPull_rotation hD hu
  have hA : MemLp A 2 (angleHaar.prod μ) := memLp_tensorPull_rotation hD hD₂
  have hφ₂ : MemLp φ 2 μ := hφ.continuous.memLp_of_hasCompactSupport hφK
  have hφd₂ : MemLp (fun x => fderiv ℝ φ x e) 2 μ :=
    ((hφ.continuous_fderiv (by simp)).clm_apply continuous_const).memLp_of_hasCompactSupport
      (hφK.fderiv_apply ℝ e)
  have hL : Integrable L (angleHaar.prod μ) :=
    memLp_one_iff_integrable.mp (hU.smul (hφd₂.comp_measurePreserving measurePreserving_snd))
  have hAe := (ContinuousLinearMap.apply ℝ Cartesian e).comp_memLp' hA
  have hR : Integrable R (angleHaar.prod μ) :=
    memLp_one_iff_integrable.mp (hAe.smul (hφ₂.comp_measurePreserving measurePreserving_snd))
  have hθ (θ : Real.Angle) :
      (∫ x, L (θ, x) ∂μ) = -(∫ x, R (θ, x) ∂μ) :=
    weakDerivative_vectorPull (rotation θ) hD (rotation_mem_unitSlab θ h a) hWeak e φ hφ hφK hφS
  calc
    _ = ∫ x, ∫ θ : Real.Angle, L (θ, x) ∂angleHaar ∂μ := by
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      simp only [L, U, rotationAverage, integral_smul]
    _ = ∫ θ : Real.Angle, ∫ x, L (θ, x) ∂μ ∂angleHaar := integral_integral_swap hL.swap
    _ = ∫ θ : Real.Angle, -(∫ x, R (θ, x) ∂μ) ∂angleHaar := integral_congr_ae (Eventually.of_forall hθ)
    _ = -(∫ x, ∫ θ : Real.Angle, R (θ, x) ∂angleHaar ∂μ) := by
      rw [integral_neg, integral_integral_swap hR]
    _ = _ := by
      congr 1
      apply integral_congr_ae
      filter_upwards [(hA.integrable (by norm_num)).prod_left_ae] with x hx
      change (∫ θ : Real.Angle, φ x • A (θ, x) e ∂angleHaar) = φ x • rotationalTensorAverage D x e
      rw [integral_smul]
      exact congrArg (fun v : Cartesian => φ x • v)
        ((ContinuousLinearMap.apply ℝ Cartesian e).integral_comp_comm hx)

theorem weakDerivative_orthogonalAverage {h : ℝ → ℝ} {a : ℝ}
    (hD : MeasurableSet (unitSlab h a)) (hFinite : volume (unitSlab h a) < ⊤)
    {u : Cartesian → Cartesian} {D : Cartesian → Tensor}
    (hu : MemLp u 2 (volume.restrict (unitSlab h a))) (hD₂ : MemLp D 2 (volume.restrict (unitSlab h a)))
    (hWeak : WeakDerivative volume (unitSlab h a) u D) :
    WeakDerivative volume (unitSlab h a) (orthogonalAverage u) (orthogonalTensorAverage D) := by
  have hRotWeak := weakDerivative_rotationAverage hD hFinite hu hD₂ hWeak
  have hRotV := (rotationAverage_memLp_sq_le hD hu).1
  have hRotD := (rotationalTensorAverage_memLp_sq_le hD hD₂).1
  have hRef := measurePreserving_unitSlab_restrict reflection hD (reflection_mem_unitSlab h a)
  have hRefV : MemLp (vectorPull reflection (rotationAverage u)) 2
      (volume.restrict (unitSlab h a)) :=
    reflection.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp_memLp'
      (hRotV.comp_measurePreserving hRef)
  have hRefD : MemLp (fun x => tensorConjugation reflection (rotationalTensorAverage D (reflection x))) 2
      (volume.restrict (unitSlab h a)) :=
    (tensorConjugation reflection).toContinuousLinearMap.comp_memLp' (hRotD.comp_measurePreserving hRef)
  have hRefWeak := weakDerivative_vectorPull reflection hD (reflection_mem_unitSlab h a) hRotWeak
  have hHalf := weakDerivative_const_smul (weakDerivative_add hRotWeak hRefWeak hRotV hRefV hRotD hRefD)
    (1 / 2 : ℝ)
  change WeakDerivative volume (unitSlab h a)
    (fun x => (1 / 2 : ℝ) • (rotationAverage u x + vectorPull reflection (rotationAverage u) x))
    (orthogonalTensorAverage D) at hHalf
  have hAverage : (fun x => (1 / 2 : ℝ) • (rotationAverage u x + vectorPull reflection (rotationAverage u) x)) =
      orthogonalAverage u := by
    funext x
    unfold vectorPull orthogonalAverage
    rw [reflection_symm]
  rwa [hAverage] at hHalf

/-- On smooth inputs the weak formula is the classical averaged derivative. -/
theorem fderiv_orthogonalAverage {u : Cartesian → Cartesian} (hu : ContDiff ℝ 1 u) :
    fderiv ℝ (orthogonalAverage u) = orthogonalTensorAverage (fderiv ℝ u) := by
  funext x
  exact (AppB.Lemma01AverageDerivative.hasFDerivAt_orthogonalAverage hu x).fderiv

/-- The same axial end strip vanishes before and after averaging. -/
theorem orthogonalAverage_vanishes_on_endStrips {u : Cartesian → Cartesian} {a : ℝ}
    (hu : ∀ x, a ≤ |x 2| → u x = 0) :
    ∀ x, a ≤ |x 2| → orthogonalAverage u x = 0 :=
  fun _ hx => AppB.Lemma01AverageDerivative.orthogonalAverage_zero_of_axial hu hx

end

end DropFormation.Manuscript.AppC.Lemma03SlabAverage
