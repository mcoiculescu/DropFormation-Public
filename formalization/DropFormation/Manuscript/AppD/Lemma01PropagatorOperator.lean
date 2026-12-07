import DropFormation.Manuscript.AppD.Lemma01ConvolutionPairing
import DropFormation.Manuscript.AppD.Lemma01FourierScaling
import DropFormation.Manuscript.AppD.Lemma01NormalizedKernel
import DropFormation.Manuscript.AppD.Lemma01PropagatorNormalize
import Mathlib.Analysis.Fourier.Inversion

/-!
# Fourier realization of the propagator in Lemma D.1

The multiplier defined by the time integral of the exact cylinder phase
gives a uniformly bounded operator on L∞. Positive time mass gives an L¹
convolution kernel. Zero time mass gives the identity.
-/

set_option autoImplicit false

open MeasureTheory Set
open scoped FourierTransform SchwartzMap

namespace DropFormation.Manuscript.AppD.Lemma01

open DropFormation.Manuscript.AppD.Lemma01Convolution
open DropFormation.Manuscript.AppD.Lemma01ConvolutionPairing
open DropFormation.Manuscript.AppD.Lemma01FourierScaling
open DropFormation.Manuscript.AppD.Lemma01NormalizedKernel
open DropFormation.Manuscript.AppD.Lemma01PropagatorPhase

noncomputable section

variable {T : Type*} [MeasurableSpace T] {μ : Measure T}
    {a r θ : T → ℝ} {R : ℝ}

private theorem evolutionMultiplier_continuous (h : PhaseCoefficients μ a r θ R) :
    Continuous (evolutionMultiplier μ a r θ) :=
  continuous_iff_continuousAt.2 fun x => by
    simpa only [one_mul] using (rescaledEvolutionMultiplier_hasDerivAt h 1 x).continuousAt

theorem uniform_evolution_fourier_kernels :
    ∃ M : ℝ, 1 ≤ M ∧
      ∀ (μ : Measure T) (a r θ : T → ℝ) (R : ℝ), PhaseCoefficients μ a r θ R →
        0 < (∫ t, a t ∂μ) →
        let m := evolutionMultiplier μ a r θ
        let K := 𝓕⁻ m
        Integrable m volume ∧ Integrable K volume ∧ 𝓕 K = m ∧
          (∫ x : ℝ, ‖K x‖) ≤ M := by
  obtain ⟨c, hc, C, hC, hnormalize⟩ :=
    (exists_evolutionMultiplier_normalization (T := T))
  obtain ⟨M, _, hkernel⟩ := uniform_inverseFourier_kernel_L1 hc hC.le
  obtain ⟨_, _, hHone⟩ := uniform_normalized_multiplier_h1 hc hC.le
  refine ⟨max 1 M, le_max_left _ _, fun μ a r θ R h hmass => ?_⟩
  obtain ⟨k₀, hk₀, _, hn_diff, hn_value, hn_deriv⟩ := hnormalize μ a r θ R h hmass
  intro m K
  let n := fun y : ℝ => m (k₀ * y)
  obtain ⟨hn, _, _, _, _⟩ := hHone n hn_diff hn_value hn_deriv
  obtain ⟨hKn, hKbound⟩ := hkernel n hn_diff hn_value hn_deriv
  have hm : Integrable m volume :=
    (integrable_comp_mul_left_iff m hk₀.ne').mp hn
  have hK : Integrable K volume :=
    (integrable_inverseFourier_dilate_iff m hk₀).mp hKn
  have hF : Integrable (𝓕 m) volume := by
    have hreflection : (fun x : ℝ => 𝓕⁻ m (-x)) = 𝓕 m := by
      funext x
      simp only [Real.fourierInv_eq_fourier_neg, neg_neg]
    rw [← hreflection]
    exact hK.comp_neg
  refine ⟨hm, hK, (evolutionMultiplier_continuous h).fourier_fourierInv_eq hm hF, ?_⟩
  rw [← integral_norm_inverseFourier_dilate m hk₀]
  exact hKbound.trans (le_max_right _ _)

theorem evolutionInverseKernel_integrable (h : PhaseCoefficients μ a r θ R)
    (hmass : 0 < ∫ t, a t ∂μ) :
    Integrable (𝓕⁻ (evolutionMultiplier μ a r θ)) volume := by
  obtain ⟨_, _, hb⟩ := uniform_evolution_fourier_kernels (T := T)
  exact (hb μ a r θ R h hmass).2.1

private theorem mass_pos_of_ne_zero (h : PhaseCoefficients μ a r θ R)
    (hn : (∫ t, a t ∂μ) ≠ 0) : 0 < ∫ t, a t ∂μ :=
  (integral_nonneg_of_ae h.weight_nonneg).lt_of_ne hn.symm

/-- The evolution operator on a specified pair of times with the interval measure μ. -/
def cylinderPropagator (h : PhaseCoefficients μ a r θ R) : LInf →L[ℂ] LInf :=
  if hzero : (∫ t, a t ∂μ) = 0 then ContinuousLinearMap.id ℂ LInf else
    convolveLInf (𝓕⁻ (evolutionMultiplier μ a r θ))
      (evolutionInverseKernel_integrable h (mass_pos_of_ne_zero h hzero))

theorem cylinderPropagator_of_mass_zero (h : PhaseCoefficients μ a r θ R)
    (hzero : (∫ t, a t ∂μ) = 0) :
    cylinderPropagator h = ContinuousLinearMap.id ℂ LInf := by
  simp [cylinderPropagator, hzero]

theorem cylinderPropagator_of_mass_pos (h : PhaseCoefficients μ a r θ R)
    (hmass : 0 < ∫ t, a t ∂μ) :
    cylinderPropagator h =
      convolveLInf (𝓕⁻ (evolutionMultiplier μ a r θ)) (evolutionInverseKernel_integrable h hmass) := by
  simp [cylinderPropagator, hmass.ne']

/-- The Fourier evolution formula tested against Schwartz data. -/
theorem cylinderPropagator_fourier_pairing (h : PhaseCoefficients μ a r θ R)
    (f : LInf) (φ : 𝓢(ℝ, ℂ)) :
    (∫ x : ℝ, (cylinderPropagator h f) x * 𝓕 (φ : ℝ → ℂ) x) =
      ∫ x : ℝ, f x * 𝓕 (fun ξ : ℝ => evolutionMultiplier μ a r θ ξ * φ ξ) x := by
  by_cases hz : (∫ t, a t ∂μ) = 0
  · rw [cylinderPropagator_of_mass_zero h hz,
      evolutionMultiplier_eq_one_of_mass_zero h.weight_integrable h.weight_nonneg hz]
    simp only [ContinuousLinearMap.id_apply, one_mul]
  · have hp := mass_pos_of_ne_zero h hz
    obtain ⟨_, _, hb⟩ := uniform_evolution_fourier_kernels (T := T)
    obtain ⟨hm, hK, _, _⟩ := hb μ a r θ R h hp
    rw [cylinderPropagator_of_mass_pos h hp]
    exact integral_convolveLInf_inverseMultiplier (evolutionMultiplier_continuous h) hm hK f φ

theorem cylinderPropagator_uniform_bound :
    ∃ M : ℝ, 1 ≤ M ∧
      ∀ (μ : Measure T) (a r θ : T → ℝ) (R : ℝ) (h : PhaseCoefficients μ a r θ R),
        ‖cylinderPropagator h‖ ≤ M := by
  obtain ⟨M, hM, hb⟩ := uniform_evolution_fourier_kernels (T := T)
  refine ⟨M, hM, fun μ a r θ R h => ?_⟩
  by_cases hz : (∫ t, a t ∂μ) = 0
  · rw [cylinderPropagator_of_mass_zero h hz]
    exact ContinuousLinearMap.norm_id_le.trans hM
  · have hp := mass_pos_of_ne_zero h hz
    rw [cylinderPropagator_of_mass_pos h hp]
    exact (norm_convolveLInf_le _ _).trans (hb μ a r θ R h hp).2.2.2

/-- The uniform L∞ bound on the frozen-cylinder evolution over every finite interval. -/
theorem result_ordinary_frequency :
    ∃ M : ℝ, 0 < M ∧
      ∀ (s t : ℝ) (a r θ : ℝ → ℝ) (R : ℝ)
        (h : PhaseCoefficients (volume.restrict (Ioc s t)) a r θ R),
        ‖cylinderPropagator h‖ ≤ M := by
  obtain ⟨M, hM, hb⟩ := cylinderPropagator_uniform_bound (T := ℝ)
  exact ⟨M, zero_lt_one.trans_le hM, fun _ _ _ _ _ _ h => hb _ _ _ _ _ h⟩

end

end DropFormation.Manuscript.AppD.Lemma01
