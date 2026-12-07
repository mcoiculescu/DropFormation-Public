import DropFormation.Manuscript.AppA.Lemma01Dilation
import DropFormation.Manuscript.AppA.Lemma01PiolaDensity
import DropFormation.Manuscript.AppA.Lemma02ChartMeasure
import DropFormation.Manuscript.AppA.Lemma03AffineTransport

/-!
# Weak derivative in radius coordinates on a measurable tube
-/

open MeasureTheory Set

namespace DropFormation.Manuscript.AppC.Lemma02Dilation

open AppA.Lemma01Dilation AppA.Lemma03AffineTransport AppA.Lemma03LocalMollify
open AppA.Lemma01Piola AppA.Lemma01PiolaDensity AppA.Lemma02ChartMeasure

theorem memLp_comp_dilation {E : Type*} [NormedAddCommGroup E]
    (c : Cartesian) {R : ℝ} (hR : 0 < R) {Ω : Set Cartesian} (hΩ : MeasurableSet Ω)
    {f : Cartesian → E} (hf : MemLp f 2 (volume.restrict Ω)) :
    MemLp (f ∘ dilation c R hR.ne') 2 (volume.restrict (normalizedDomain c R hR.ne' Ω)) := by
  have hJ (x : Cartesian) (_ : x ∈ Ω) : jacobian (dilation c R hR.ne').symm x ≤ (R⁻¹) ^ 3 := by
    rw [jacobian, (hasFDerivAt_dilation_symm c R hR.ne' x).fderiv]
    change |LinearMap.det (R⁻¹ • (LinearMap.id : Cartesian →ₗ[ℝ] Cartesian))| ≤ (R⁻¹) ^ 3
    rw [LinearMap.det_smul, LinearMap.det_id, mul_one, finrank_euclideanSpace_fin,
      abs_of_pos (pow_pos (inv_pos.mpr hR) 3)]
  exact (memLp_comp_chart (dilation c R hR.ne') (contDiff_dilation_symm c R hR.ne') hΩ hJ hf).1

theorem dilation_quasiMeasurePreserving (c : Cartesian) {R : ℝ} (hR : 0 < R)
    {Ω : Set Cartesian} (hΩ : MeasurableSet Ω) :
    Measure.QuasiMeasurePreserving (dilation c R hR.ne')
      (volume.restrict (normalizedDomain c R hR.ne' Ω)) (volume.restrict Ω) := by
  let F := dilation c R hR.ne'
  have hDom : MeasurableSet (F ⁻¹' Ω) := F.continuous.measurable hΩ
  have h := quasiMeasurePreserving_chart F (contDiff_dilation c R hR.ne')
    (contDiff_dilation_symm c R hR.ne') hDom
  rwa [Set.image_preimage_eq Ω F.surjective] at h

/-- An affine radius normalization pulls back the weak velocity and multiplies
its gradient by the radius. The weak identity is valid on the closed axial band
as well as on open slabs. -/
theorem weakDerivative_dilation {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (c : Cartesian) {R : ℝ} (hR : 0 < R) {Ω : Set Cartesian} (hΩ : MeasurableSet Ω)
    {w : Cartesian → E} {A : Cartesian → Cartesian →L[ℝ] E}
    (hWeak : WeakDerivative volume Ω w A) :
    WeakDerivative volume (normalizedDomain c R hR.ne' Ω) (w ∘ dilation c R hR.ne')
      (fun x => R • A (dilation c R hR.ne' x)) := by
  let F := dilation c R hR.ne'
  let B : Cartesian ≃L[ℝ] Cartesian := ContinuousLinearEquiv.equivOfInverse
    (R • ContinuousLinearMap.id ℝ Cartesian) (R⁻¹ • ContinuousLinearMap.id ℝ Cartesian)
    (fun x => by simp [smul_smul, mul_inv_cancel₀ hR.ne'])
    (fun x => by simp [smul_smul, inv_mul_cancel₀ hR.ne'])
  have hChart : affineChart B c = F := by
    ext x
    rfl
  let k := ENNReal.ofReal (R ^ 3)
  have hPresSymm : MeasurePreserving F.symm (volume : Measure Cartesian) (k • volume) :=
    ⟨F.symm.continuous.measurable, map_volume_dilation_symm c hR⟩
  have hPres : MeasurePreserving (affineChart B c) (k • volume) (volume : Measure Cartesian) := by
    rw [hChart]
    exact hPresSymm.symm F.symm.toMeasurableEquiv
  have hDerivative : affinePullbackDerivative B c A = fun x => R • A (F x) := by
    funext x
    apply ContinuousLinearMap.ext
    intro e
    change A (affineChart B c x) (R • e) = R • A (F x) e
    rw [hChart, map_smul]
  have hPull := weakDerivative_affinePullback B c hPres hΩ hWeak
  rw [hDerivative, hChart] at hPull
  intro e φ hφ hφc hφs
  have h := hPull e φ hφ hφc hφs
  simp only [Measure.restrict_smul, integral_smul_measure] at h
  rw [← smul_neg] at h
  have hk : k.toReal ≠ 0 := by
    change (ENNReal.ofReal (R ^ 3)).toReal ≠ 0
    rw [ENNReal.toReal_ofReal (pow_nonneg hR.le 3)]
    exact pow_ne_zero _ hR.ne'
  exact (smul_right_injective E hk) h

end DropFormation.Manuscript.AppC.Lemma02Dilation
