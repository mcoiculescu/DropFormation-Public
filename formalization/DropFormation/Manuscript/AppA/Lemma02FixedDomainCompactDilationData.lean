import DropFormation.Manuscript.AppA.Lemma01Dilation
import DropFormation.Manuscript.AppA.Lemma03AffineTransport
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul

/-!
# Homothety in the interior approximation for Rellich compactness

Pulling a field back by multiplication by a positive scalar changes its
Cartesian volume by the inverse cube of that scalar. The weak derivative
has one additional factor from the differential of the homothety.
-/

open MeasureTheory Set
open scoped ENNReal

namespace DropFormation.Manuscript.AppA.Lemma02FixedDomainCompactDilationData

open Lemma03AffineTransport Lemma03LocalMollify

private theorem measurePreserving_homothety {r : ℝ} (hr : 0 < r) :
    MeasurePreserving (fun x : Cartesian ↦ r • x) volume
      (ENNReal.ofReal ((r ^ (3 : ℕ))⁻¹) • volume) := by
  refine ⟨(continuous_const_smul r).measurable, ?_⟩
  rw [Measure.map_addHaar_smul (volume : Measure Cartesian) hr.ne',
    finrank_euclideanSpace_fin, abs_of_pos (inv_pos.mpr (pow_pos hr 3))]

/-- A.e. equality on the original set is preserved by pullback to its preimage. -/
theorem quasiMeasurePreserving_homothety_restrict {r : ℝ} (hr : 0 < r)
    {Ω : Set Cartesian} (hΩ : MeasurableSet Ω) :
    Measure.QuasiMeasurePreserving (fun x : Cartesian ↦ r • x)
      (volume.restrict ((fun x : Cartesian ↦ r • x) ⁻¹' Ω)) (volume.restrict Ω) := by
  have h := (measurePreserving_homothety hr).restrict_preimage hΩ
  refine ⟨h.measurable, ?_⟩
  rw [h.map_eq, Measure.restrict_smul]
  exact Measure.smul_absolutelyContinuous

variable {E : Type*} [NormedAddCommGroup E]

/-- Pullback to the preimage of a measurable set preserves square integrability. -/
theorem memLp_comp_homothety {r : ℝ} (hr : 0 < r)
    {Ω : Set Cartesian} (hΩ : MeasurableSet Ω) {f : Cartesian → E}
    (hf : MemLp f 2 (volume.restrict Ω)) :
    MemLp (fun x ↦ f (r • x)) 2 (volume.restrict ((fun x : Cartesian ↦ r • x) ⁻¹' Ω)) := by
  have hf' : MemLp f 2 ((ENNReal.ofReal ((r ^ (3 : ℕ))⁻¹) • volume).restrict Ω) := by
    rw [Measure.restrict_smul]
    exact hf.smul_measure ENNReal.ofReal_ne_top
  exact hf'.comp_measurePreserving ((measurePreserving_homothety hr).restrict_preimage hΩ)

private theorem homothety_half_jacobian {r : ℝ} (hr : 0 < r) :
    ENNReal.ofReal ((r ^ (3 : ℕ))⁻¹) ^ (1 / 2 : ℝ) =
      ENNReal.ofReal (r ^ (-(3 / 2 : ℝ))) := by
  rw [ENNReal.ofReal_rpow_of_nonneg (inv_nonneg.mpr (pow_nonneg hr.le 3)) (by norm_num)]
  have hPow : ((r ^ (3 : ℕ))⁻¹) ^ (1 / 2 : ℝ) = r ^ (-(3 / 2 : ℝ)) := by
    rw [← Real.rpow_natCast r 3, ← Real.rpow_neg hr.le, ← Real.rpow_mul hr.le]
    congr 1
    norm_num
  rw [hPow]

/-- The exact Cartesian L² scaling for pullback by multiplication by `r`. -/
theorem eLpNorm_comp_homothety {r : ℝ} (hr : 0 < r)
    {Ω : Set Cartesian} (hΩ : MeasurableSet Ω) {f : Cartesian → E}
    (hf : MemLp f 2 (volume.restrict Ω)) :
    eLpNorm (fun x ↦ f (r • x)) 2 (volume.restrict ((fun x : Cartesian ↦ r • x) ⁻¹' Ω)) =
      ENNReal.ofReal (r ^ (-(3 / 2 : ℝ))) * eLpNorm f 2 (volume.restrict Ω) := by
  have hf' : MemLp f 2 ((ENNReal.ofReal ((r ^ (3 : ℕ))⁻¹) • volume).restrict Ω) := by
    rw [Measure.restrict_smul]
    exact hf.smul_measure ENNReal.ofReal_ne_top
  change eLpNorm (f ∘ (fun x : Cartesian ↦ r • x)) 2 _ = _
  rw [eLpNorm_comp_measurePreserving (p := 2) hf'.aestronglyMeasurable
    ((measurePreserving_homothety hr).restrict_preimage hΩ), Measure.restrict_smul,
    eLpNorm_smul_measure_of_ne_top (by norm_num : (2 : ℝ≥0∞) ≠ ∞)]
  have hHalf : (1 / (2 : ℝ≥0∞)).toReal = (1 / 2 : ℝ) := by simp [one_div]
  rw [hHalf, homothety_half_jacobian hr, smul_eq_mul]

/-- If the scaled set lies in `Ω`, its pullback has the same L² upper bound. -/
theorem eLpNorm_comp_homothety_le {r : ℝ} (hr : 0 < r)
    {Ω U : Set Cartesian} (hΩ : MeasurableSet Ω)
    (hU : U ⊆ (fun x : Cartesian ↦ r • x) ⁻¹' Ω)
    {f : Cartesian → E} (hf : MemLp f 2 (volume.restrict Ω)) :
    eLpNorm (fun x ↦ f (r • x)) 2 (volume.restrict U) ≤
      ENNReal.ofReal (r ^ (-(3 / 2 : ℝ))) * eLpNorm f 2 (volume.restrict Ω) :=
  (eLpNorm_mono_measure _ (Measure.restrict_mono_set volume hU)).trans_eq
    (eLpNorm_comp_homothety hr hΩ hf)

variable [NormedSpace ℝ E]

/-- Integrating the pulled-back field over the preimage multiplies the
integral by the inverse Cartesian volume factor. -/
theorem setIntegral_comp_homothety {r : ℝ} (hr : 0 < r)
    {Ω : Set Cartesian} (hΩ : MeasurableSet Ω) (f : Cartesian → E) :
    (∫ x in (fun x : Cartesian ↦ r • x) ⁻¹' Ω, f (r • x)) =
      ((r ^ (3 : ℕ))⁻¹) • ∫ y in Ω, f y := by
  have hEmb : MeasurableEmbedding (fun x : Cartesian ↦ r • x) :=
    (Homeomorph.smulOfNeZero r hr.ne').measurableEmbedding
  rw [((measurePreserving_homothety hr).restrict_preimage hΩ).integral_comp hEmb f,
    Measure.restrict_smul, integral_smul_measure,
    ENNReal.toReal_ofReal (inv_nonneg.mpr (pow_nonneg hr.le 3))]

/-- The derivative of the pullback is the pulled-back derivative multiplied by `r`. -/
theorem weakDerivative_comp_homothety {r : ℝ} (hr : 0 < r)
    {Ω : Set Cartesian} (hΩ : MeasurableSet Ω) {u : Cartesian → E}
    {D : Cartesian → Cartesian →L[ℝ] E} (hWeak : WeakDerivative volume Ω u D) :
    WeakDerivative volume ((fun x : Cartesian ↦ r • x) ⁻¹' Ω)
      (fun x ↦ u (r • x)) (fun x ↦ r • D (r • x)) := by
  let B := (LinearEquiv.smulOfNeZero ℝ Cartesian r hr.ne').toContinuousLinearEquiv
  let c := ENNReal.ofReal ((r ^ (3 : ℕ))⁻¹)
  have hAffine : (affineChart B (0 : Cartesian) : Cartesian → Cartesian) =
      (fun x : Cartesian ↦ r • x) := by
    funext x
    change r • x + 0 = r • x
    rw [add_zero]
  have hDerivative : affinePullbackDerivative B (0 : Cartesian) D =
      (fun x : Cartesian ↦ r • D (r • x)) := by
    funext x
    apply ContinuousLinearMap.ext
    intro e
    change D (affineChart B 0 x) (r • e) = r • D (r • x) e
    rw [congrFun hAffine x, map_smul]
  have hAffinePreserving : MeasurePreserving (affineChart B (0 : Cartesian)) volume
      (c • volume) := by
    rw [hAffine]
    exact measurePreserving_homothety hr
  have hScaled : WeakDerivative (c • volume) Ω u D := by
    intro e ψ hψ hψc hψΩ
    simpa only [Measure.restrict_smul, integral_smul_measure, smul_neg] using
      congrArg (fun z : E ↦ c.toReal • z) (hWeak e ψ hψ hψc hψΩ)
  simpa only [hAffine, hDerivative, Function.comp_def] using
    weakDerivative_affinePullback B (0 : Cartesian) hAffinePreserving hΩ hScaled

/-- The derivative has L² scaling `r^(-1/2)` in Cartesian dimension three. -/
theorem eLpNorm_scaled_gradient_homothety {r : ℝ} (hr : 0 < r)
    {Ω : Set Cartesian} (hΩ : MeasurableSet Ω) {D : Cartesian → Cartesian →L[ℝ] E}
    (hD : MemLp D 2 (volume.restrict Ω)) :
    eLpNorm (fun x ↦ r • D (r • x)) 2 (volume.restrict ((fun x : Cartesian ↦ r • x) ⁻¹' Ω)) =
      ENNReal.ofReal (r ^ (-(1 / 2 : ℝ))) * eLpNorm D 2 (volume.restrict Ω) := by
  have hPower : r * r ^ (-(3 / 2 : ℝ)) = r ^ (-(1 / 2 : ℝ)) := by
    calc
      _ = r ^ (1 : ℝ) * r ^ (-(3 / 2 : ℝ)) := by rw [Real.rpow_one]
      _ = _ := by rw [← Real.rpow_add hr]; norm_num
  let f : Cartesian → Cartesian →L[ℝ] E := fun x => D (r • x)
  let ν : Measure Cartesian := volume.restrict ((fun x : Cartesian => r • x) ⁻¹' Ω)
  have hf : eLpNorm f 2 ν = ENNReal.ofReal (r ^ (-(3 / 2 : ℝ))) *
      eLpNorm D 2 (volume.restrict Ω) := eLpNorm_comp_homothety hr hΩ hD
  change eLpNorm (r • f) 2 ν = _
  calc
    _ = ‖r‖ₑ * eLpNorm f 2 ν := eLpNorm_const_smul r f 2 ν
    _ = _ := by
      rw [hf, ← ofReal_norm, Real.norm_of_nonneg hr.le, ← mul_assoc,
        ← ENNReal.ofReal_mul hr.le, hPower]

/-- The scaled derivative is square integrable on the full preimage. -/
theorem memLp_scaled_gradient_homothety {r : ℝ} (hr : 0 < r)
    {Ω : Set Cartesian} (hΩ : MeasurableSet Ω) {D : Cartesian → Cartesian →L[ℝ] E}
    (hD : MemLp D 2 (volume.restrict Ω)) :
    MemLp (fun x ↦ r • D (r • x)) 2 (volume.restrict ((fun x : Cartesian ↦ r • x) ⁻¹' Ω)) :=
  (memLp_comp_homothety hr hΩ hD).const_smul r

end DropFormation.Manuscript.AppA.Lemma02FixedDomainCompactDilationData
