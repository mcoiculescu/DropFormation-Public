import DropFormation.Manuscript.AppA.Lemma03WeakCutoff
import DropFormation.Manuscript.AppC.Lemma02Stress
import Mathlib.Analysis.Calculus.Deriv.Support

/-!
# Smooth axial tests in the weak traction pairing

The product rule supplies the weak gradient of the velocity times an
axial cutoff. An end-supported test leaves the lateral wall unrestricted.
-/

open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace Topology

namespace DropFormation.Manuscript.AppC.Lemma02WeakTest

open AppA.Lemma03LocalMollify AppA.Lemma03WeakCutoff Lemma02Stress

private theorem exists_bound_of_compactSupport {g : ℝ → ℝ} (hg : Continuous g)
    (hK : HasCompactSupport g) : ∃ B : ℝ, 0 ≤ B ∧ ∀ x, ‖g x‖ ≤ B := by
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn hg.continuousOn
  refine ⟨max B 0, le_max_right _ _, fun x => ?_⟩
  by_cases hx : x ∈ tsupport g
  · exact (hB x hx).trans (le_max_left _ _)
  · rw [image_eq_zero_of_notMem_tsupport hx, norm_zero]
    exact le_max_right _ _

/-- The homogeneous weak traction law applied to a smooth, end-supported
multiple of the velocity. -/
theorem stress_identity_of_smooth_axial_cutoff {Ω : Set Cartesian} {a b : ℝ}
    {w : Cartesian → Cartesian} {p : Cartesian → ℝ} {A : Cartesian → Cartesian →L[ℝ] Cartesian}
    (hwA : WeakDerivative volume Ω w A) (hw : MemLp w 2 (volume.restrict Ω))
    (hA : MemLp A 2 (volume.restrict Ω))
    (hDiv : ∀ᵐ x ∂(volume.restrict Ω), divergenceOf (A x) = 0)
    (hf : IntegrableOn (fun x => strainDensity (A x)) Ω)
    (hG : IntegrableOn (fun x => ⟪stress 1 (p x) (A x) (EuclideanSpace.single 2 1), w x⟫_ℝ) Ω)
    (hWeak : ∀ (φ : Cartesian → Cartesian) (B : Cartesian → Cartesian →L[ℝ] Cartesian),
      WeakDerivative volume Ω φ B → MemLp φ 2 (volume.restrict Ω) → MemLp B 2 (volume.restrict Ω) →
      (∃ K : Set ℝ, IsCompact K ∧ K ⊆ Ioo a b ∧ ∀ x, x 2 ∉ K → φ x = 0 ∧ B x = 0) →
      (∫ x in Ω, frobeniusPairing (stress 1 (p x) (A x)) (B x)) = 0)
    {χ : ℝ → ℝ} (hχ : ContDiff ℝ (⊤ : ℕ∞) χ) (hχSupp : tsupport χ ⊆ Ioo a b) :
    2 * (∫ x in Ω, χ (x 2) * strainDensity (A x)) +
      (∫ x in Ω, deriv χ (x 2) * ⟪stress 1 (p x) (A x) (EuclideanSpace.single 2 1), w x⟫_ℝ) = 0 := by
  let ν := volume.restrict Ω
  let axial : Cartesian →L[ℝ] ℝ := EuclideanSpace.proj (2 : Fin 3)
  let ψ : Cartesian → ℝ := χ ∘ axial
  let φ : Cartesian → Cartesian := fun x => ψ x • w x
  let B := cutoffDerivative ψ w A
  have hψ : ContDiff ℝ (⊤ : ℕ∞) ψ := hχ.comp axial.contDiff
  have hCompact : HasCompactSupport χ := isCompact_Icc.of_isClosed_subset isClosed_closure
    (hχSupp.trans Ioo_subset_Icc_self)
  have hψDiff (x : Cartesian) : fderiv ℝ ψ x = (deriv χ (x 2)) • axial := by
    have hDχ := ((hχ.differentiable (by simp)) (x 2)).hasDerivAt
    have hd := hDχ.comp_hasFDerivAt x axial.hasFDerivAt
    rw [hd.fderiv]
  have hψSupp : tsupport ψ ⊆ axial ⁻¹' tsupport χ :=
    closure_minimal (fun _ hx => subset_tsupport χ hx)
      (isClosed_closure.preimage axial.continuous)
  obtain ⟨M, _, hM⟩ := exists_bound_of_compactSupport hχ.continuous hCompact
  have hDerivCont := hχ.continuous_deriv (by norm_num)
  obtain ⟨D, _, hD⟩ := exists_bound_of_compactSupport hDerivCont hCompact.deriv
  have hψLp : MemLp ψ ∞ ν := memLp_top_of_bound hψ.continuous.aestronglyMeasurable M
    (Eventually.of_forall fun x => hM (x 2))
  have hψDLp : MemLp (fderiv ℝ ψ) ∞ ν := memLp_top_of_bound
    (hψ.continuous_fderiv (by simp)).aestronglyMeasurable (D * ‖axial‖) (Eventually.of_forall fun x => by
      rw [hψDiff, norm_smul]
      exact mul_le_mul_of_nonneg_right (hD (x 2)) (norm_nonneg _))
  have hφLp : MemLp φ 2 ν := hw.smul hψLp
  have hBLp : MemLp B 2 ν := by
    let L : (Cartesian →L[ℝ] ℝ) →L[ℝ] Cartesian →L[ℝ] (Cartesian →L[ℝ] Cartesian) :=
      ContinuousLinearMap.smulRightL ℝ Cartesian Cartesian
    refine ⟨(hψLp.aestronglyMeasurable.smul hA.aestronglyMeasurable).add
      (L.aestronglyMeasurable_comp₂ hψDLp.aestronglyMeasurable hw.aestronglyMeasurable), ?_⟩
    exact (eLpNorm_cutoffDerivative_le (hψ.of_le (by norm_num))
      hw.aestronglyMeasurable hA.aestronglyMeasurable).trans_lt
      (ENNReal.add_lt_top.2 ⟨ENNReal.mul_lt_top hψLp.eLpNorm_lt_top hA.eLpNorm_lt_top,
        ENNReal.mul_lt_top hψDLp.eLpNorm_lt_top hw.eLpNorm_lt_top⟩)
  have hTest := hWeak φ B (weakDerivative_smul hψ hwA hw hA) hφLp hBLp
    ⟨tsupport χ, hCompact, hχSupp, fun x hx => by
      have hNot : x ∉ tsupport ψ := fun h => hx (hψSupp h)
      exact ⟨by simp [φ, image_eq_zero_of_notMem_tsupport hNot],
        cutoffDerivative_eq_zero_of_notMem_tsupport w A hNot⟩⟩
  have hRamp (x : Cartesian) : B x = rampTestGradient (χ (x 2)) (deriv χ (x 2)) (w x) (A x) := by
    change cutoffDerivative ψ w A x = _
    unfold cutoffDerivative
    rw [hψDiff]
    ext y i
    simp [rampTestGradient, ψ, axial, smul_smul]
  have hStressEq : (fun x => frobeniusPairing (stress 1 (p x) (A x)) (B x)) =ᵐ[ν]
      fun x => 2 * (χ (x 2) * strainDensity (A x)) +
        deriv χ (x 2) * ⟪stress 1 (p x) (A x) (EuclideanSpace.single 2 1), w x⟫_ℝ := by
    filter_upwards [hDiv] with x hx
    rw [hRamp, stress_pairing_rampTestGradient _ _ _ _ _ hx]
  have hValI : Integrable (fun x => χ (x 2) * strainDensity (A x)) ν :=
    hf.bdd_mul hψ.continuous.aestronglyMeasurable (Eventually.of_forall fun x => hM (x 2))
  have hCrossI : Integrable (fun x =>
      deriv χ (x 2) * ⟪stress 1 (p x) (A x) (EuclideanSpace.single 2 1), w x⟫_ℝ) ν :=
    hG.bdd_mul (hDerivCont.comp axial.continuous).aestronglyMeasurable
      (Eventually.of_forall fun x => hD (x 2))
  have hSum := integral_add (hValI.const_mul 2) hCrossI
  rw [integral_const_mul] at hSum
  exact hSum.symm.trans ((integral_congr_ae hStressEq.symm).trans hTest)

end DropFormation.Manuscript.AppC.Lemma02WeakTest
