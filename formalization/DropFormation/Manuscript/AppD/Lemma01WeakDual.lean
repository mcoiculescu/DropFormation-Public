import DropFormation.Manuscript.AppD.Lemma01WeakTestNorm
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic

/-!
# The bounded physical Fourier pairing in Lemma D.1

Dividing the physical function by the spatial weight makes its Fourier
transform continuous. This represents the original pairing using the zeroth
and second entries of the compact frequency jet.
-/

set_option autoImplicit false

open MeasureTheory

namespace DropFormation.Manuscript.AppD.Lemma01WeakDual

noncomputable section

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]

private def jetIntegrand (c : ℝ) (g : C(X, ℂ)) (j : C(X, ℂ × ℂ × ℂ)) (x : X) : ℂ :=
  g x * ((j x).1 - c • (j x).2.2)

private theorem jetIntegrand_integrable (μ : Measure X) [IsFiniteMeasure μ]
    (c : ℝ) (g : C(X, ℂ)) (j : C(X, ℂ × ℂ × ℂ)) :
    Integrable (jetIntegrand c g j) μ := by
  apply Continuous.integrable_of_hasCompactSupport
  · unfold jetIntegrand
    exact g.continuous.mul (j.continuous.fst.sub (j.continuous.snd.snd.const_smul c))
  · exact HasCompactSupport.of_compactSpace _

/-- The compact-frequency second-jet pairing, as a continuous bilinear map over the reals. -/
def ambientJetPairing (μ : Measure X) [IsFiniteMeasure μ] (c : ℝ) :
    C(X, ℂ) →L[ℝ] C(X, ℂ × ℂ × ℂ) →L[ℝ] ℂ := by
  refine LinearMap.mkContinuous₂ (LinearMap.mk₂ ℝ
      (fun g j => ∫ x, jetIntegrand c g j x ∂μ) ?_ ?_ ?_ ?_)
    (μ.real Set.univ * (1 + |c|)) ?_
  · intro g₁ g₂ j
    rw [← integral_add (jetIntegrand_integrable μ c g₁ j) (jetIntegrand_integrable μ c g₂ j)]
    apply integral_congr_ae
    filter_upwards with x
    simp only [jetIntegrand, ContinuousMap.add_apply, add_mul]
  · intro r g j
    rw [← integral_smul]
    apply integral_congr_ae
    filter_upwards with x
    simp only [jetIntegrand, ContinuousMap.smul_apply, Complex.real_smul]
    ring
  · intro g j₁ j₂
    rw [← integral_add (jetIntegrand_integrable μ c g j₁) (jetIntegrand_integrable μ c g j₂)]
    apply integral_congr_ae
    filter_upwards with x
    simp only [jetIntegrand, ContinuousMap.add_apply, Prod.fst_add, Prod.snd_add,
      Complex.real_smul]
    ring
  · intro r g j
    rw [← integral_smul]
    apply integral_congr_ae
    filter_upwards with x
    simp only [jetIntegrand, ContinuousMap.smul_apply, Prod.smul_fst, Prod.smul_snd,
      Complex.real_smul]
    ring
  · intro g j
    change ‖∫ x, jetIntegrand c g j x ∂μ‖ ≤ μ.real Set.univ * (1 + |c|) * ‖g‖ * ‖j‖
    have hp (x : X) : ‖jetIntegrand c g j x‖ ≤ (1 + |c|) * ‖g‖ * ‖j‖ := by
      have hg := g.norm_coe_le_norm x
      have hj := j.norm_coe_le_norm x
      have h₀ : ‖(j x).1‖ ≤ ‖j‖ := (norm_fst_le (j x)).trans hj
      have h₂ : ‖(j x).2.2‖ ≤ ‖j‖ :=
        (norm_snd_le (j x).2).trans ((norm_snd_le (j x)).trans hj)
      rw [jetIntegrand, norm_mul]
      calc
        ‖g x‖ * ‖(j x).1 - c • (j x).2.2‖ ≤ ‖g x‖ * (‖(j x).1‖ + ‖c • (j x).2.2‖) :=
          mul_le_mul_of_nonneg_left (norm_sub_le _ _) (norm_nonneg _)
        _ ≤ ‖g‖ * (‖j‖ + |c| * ‖j‖) := by
          rw [norm_smul, Real.norm_eq_abs]
          exact mul_le_mul hg (add_le_add h₀ (mul_le_mul_of_nonneg_left h₂ (abs_nonneg _)))
            (by positivity) (norm_nonneg _)
        _ = _ := by ring
    refine (norm_integral_le_integral_norm _).trans ?_
    refine (integral_mono (jetIntegrand_integrable μ c g j).norm (integrable_const _) hp).trans_eq ?_
    rw [integral_const, smul_eq_mul]
    ring

@[simp]
theorem ambientJetPairing_apply (μ : Measure X) [IsFiniteMeasure μ] (c : ℝ)
    (g : C(X, ℂ)) (j : C(X, ℂ × ℂ × ℂ)) :
    ambientJetPairing μ c g j = ∫ x, g x * ((j x).1 - c • (j x).2.2) ∂μ := rfl

end

end DropFormation.Manuscript.AppD.Lemma01WeakDual


set_option autoImplicit false

open MeasureTheory Set Filter
open scoped ENNReal FourierTransform BoundedContinuousFunction

namespace DropFormation.Manuscript.AppD.Lemma01WeakDual

open DropFormation.Manuscript.AppD.Lemma01WeakTestNorm

noncomputable section

/-- Weighting a bounded spatial function gives an integrable function. -/
def weightedSpatialFunction (f : ℝ → ℂ) (x : ℝ) : ℂ := (1 + x ^ 2)⁻¹ • f x

theorem integrable_weightedSpatialFunction {f : ℝ → ℂ} {M : ℝ}
    (hf : AEStronglyMeasurable f volume) (hM : ∀ᵐ x : ℝ, ‖f x‖ ≤ M) :
    Integrable (weightedSpatialFunction f) := by
  have hpos (x : ℝ) : 0 < 1 + x ^ 2 := by positivity
  have hcont : Continuous (fun x : ℝ => (1 + x ^ 2)⁻¹) :=
    (continuous_const.add (continuous_id.pow 2)).inv₀ (fun x => (hpos x).ne')
  refine (integrable_inv_one_add_sq.const_mul M).mono'
    (hcont.aestronglyMeasurable.smul hf) ?_
  filter_upwards [hM] with x hx
  rw [weightedSpatialFunction, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hpos x).le), mul_comm M]
  exact mul_le_mul_of_nonneg_left hx (inv_nonneg.mpr (hpos x).le)

theorem norm_weightedSpatialFunction_toLp_le {f : ℝ → ℂ} {M : ℝ}
    (hM : ∀ᵐ x : ℝ, ‖f x‖ ≤ M) (hg : MemLp (weightedSpatialFunction f) 1 volume) :
    ‖hg.toLp‖ ≤ M * fourierTestWeightMass := by
  rw [L1.norm_eq_integral_norm,
    integral_congr_ae (hg.coeFn_toLp.mono fun x hx => congrArg norm hx)]
  have hpoint : ∀ᵐ x : ℝ, ‖weightedSpatialFunction f x‖ ≤ M * (1 + x ^ 2)⁻¹ := by
    filter_upwards [hM] with x hx
    have hn : 0 ≤ (1 + x ^ 2)⁻¹ := by positivity
    rw [weightedSpatialFunction, norm_smul, Real.norm_of_nonneg hn, mul_comm M]
    exact mul_le_mul_of_nonneg_left hx hn
  exact (integral_mono_ae (memLp_one_iff_integrable.mp hg).norm
    (integrable_inv_one_add_sq.const_mul M) hpoint).trans_eq (integral_const_mul _ _)

def correctedFrequencyTest (φ : ℝ → ℂ) (ξ : ℝ) : ℂ :=
  φ ξ - fourierTestDerivativeConstant • deriv (deriv φ) ξ

private theorem correctedFrequencyTest_fourier {φ : ℝ → ℂ}
    (hφ : ContDiff ℝ 2 φ) (hf : Integrable φ) (hf₁ : Integrable (deriv φ))
    (hf₂ : Integrable (deriv (deriv φ))) (x : ℝ) :
    𝓕 (correctedFrequencyTest φ) x = (1 + x ^ 2) • 𝓕 φ x := by
  have hphase {v : ℝ → ℂ} (hv : Integrable v) :
      Integrable (fun ξ : ℝ => Real.fourierChar (-(ξ * x)) • v ξ) := by
    simpa only [Real.inner_apply] using (Real.fourierIntegral_convergent_iff x).2 hv
  have hlin : 𝓕 (correctedFrequencyTest φ) x =
      𝓕 φ x - fourierTestDerivativeConstant • 𝓕 (deriv (deriv φ)) x := by
    simp only [Real.fourier_real_eq, correctedFrequencyTest, smul_sub]
    simp_rw [smul_comm (Real.fourierChar _) fourierTestDerivativeConstant]
    have hscaled : Integrable (fun ξ : ℝ =>
        fourierTestDerivativeConstant • Real.fourierChar (-(ξ * x)) • deriv (deriv φ) ξ) :=
      (hphase hf₂).smul fourierTestDerivativeConstant
    rw [integral_sub (hphase hf) hscaled, integral_smul]
  have hprod :
      (fourierTestDerivativeConstant : ℂ) * (2 * (Real.pi : ℂ) * Complex.I * (x : ℂ)) ^ 2 =
        -(x : ℂ) ^ 2 := by
    unfold fourierTestDerivativeConstant
    push_cast
    rw [mul_pow, mul_pow, mul_pow, Complex.I_sq]
    field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero]
  rw [hlin, fourier_second_derivative_at hφ hf hf₁ hf₂ x]
  simp only [Complex.real_smul, smul_eq_mul, ← mul_assoc, hprod]
  push_cast
  ring

theorem bounded_fourier_pairing_as_weighted {f φ : ℝ → ℂ} {M : ℝ}
    (hf : AEStronglyMeasurable f volume) (hM : ∀ᵐ x : ℝ, ‖f x‖ ≤ M)
    (hφ : ContDiff ℝ 2 φ) (hcompact : HasCompactSupport φ) :
    (∫ ξ : ℝ, 𝓕 (weightedSpatialFunction f) ξ * correctedFrequencyTest φ ξ) =
      ∫ x : ℝ, f x * 𝓕 φ x := by
  have hφ₁ : ContDiff ℝ 1 (deriv φ) := hφ.deriv'
  have hφ₂ : ContDiff ℝ 0 (deriv (deriv φ)) := hφ₁.deriv'
  have h₀ : Integrable φ := hφ.continuous.integrable_of_hasCompactSupport hcompact
  have h₁ : Integrable (deriv φ) := hφ₁.continuous.integrable_of_hasCompactSupport hcompact.deriv
  have h₂ : Integrable (deriv (deriv φ)) :=
    hφ₂.continuous.integrable_of_hasCompactSupport hcompact.deriv.deriv
  have hcorrected : Integrable (correctedFrequencyTest φ) :=
    h₀.sub (h₂.smul fourierTestDerivativeConstant)
  let L := (innerSL ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ).toLinearMap₁₂
  have hsymm : L.flip = L := by
    apply LinearMap.ext
    intro p
    apply LinearMap.ext
    intro q
    change inner ℝ q p = inner ℝ p q
    exact real_inner_comm _ _
  have hswap := VectorFourier.integral_fourierIntegral_smul_eq_flip (L := L)
    Real.continuous_fourierChar (innerSL ℝ).continuous₂
      (integrable_weightedSpatialFunction hf hM) hcorrected
  rw [hsymm] at hswap
  change (∫ ξ : ℝ, 𝓕 (weightedSpatialFunction f) ξ * correctedFrequencyTest φ ξ) =
    ∫ x : ℝ, weightedSpatialFunction f x * 𝓕 (correctedFrequencyTest φ) x at hswap
  rw [hswap]
  apply integral_congr_ae
  filter_upwards with x
  rw [correctedFrequencyTest_fourier hφ h₀ h₁ h₂, weightedSpatialFunction,
    smul_mul_assoc, mul_smul_comm, smul_smul, inv_mul_cancel₀ (by positivity), one_smul]

/-- Restriction of a bounded continuous function to the compact frequency set. -/
def restrictBoundedContinuousCLM (K : Set ℝ) [CompactSpace K] :
    (ℝ →ᵇ ℂ) →L[ℝ] C(K, ℂ) := by
  refine LinearMap.mkContinuous {
    toFun := fun f => ⟨fun x => f x, f.continuous.comp continuous_subtype_val⟩
    map_add' := fun f g => ContinuousMap.ext (fun _ => rfl)
    map_smul' := fun c f => ContinuousMap.ext (fun _ => rfl)
  } 1 ?_
  intro f
  rw [one_mul]
  exact (ContinuousMap.norm_le _ (norm_nonneg f)).2 (fun x => f.norm_coe_le_norm x)

/-- The Fourier transform of an integrable function restricted to compact frequencies. -/
def compactFrequencyFourierCLM (K : Set ℝ) [CompactSpace K] :
    Lp ℂ 1 (volume : Measure ℝ) →L[ℝ] C(K, ℂ) :=
  (restrictBoundedContinuousCLM K).comp ((Real.Lp.fourierTransformCLM ℝ ℂ).restrictScalars ℝ)

@[simp]
theorem compactFrequencyFourierCLM_toLp {K : Set ℝ} [CompactSpace K] {f : ℝ → ℂ}
    (hf : MemLp f 1 volume) (x : K) :
    compactFrequencyFourierCLM K hf.toLp x = 𝓕 f (x : ℝ) := by
  change Real.Lp.fourierTransform hf.toLp (x : ℝ) = _
  exact congr_fun (Real.fourierTransform_toLp hf) (x : ℝ)

/-- The compact frequency dual, applied to an integrable weighted spatial function. -/
def compactFrequencyJetDualCLM (K : Set ℝ) (hK : IsCompact K) [CompactSpace K] :
    Lp ℂ 1 (volume : Measure ℝ) →L[ℝ] C(K, ℂ × ℂ × ℂ) →L[ℝ] ℂ := by
  let μ : Measure K := Measure.comap Subtype.val volume
  letI : IsFiniteMeasureOnCompacts μ := IsFiniteMeasureOnCompacts.comap' volume
    continuous_subtype_val (MeasurableEmbedding.subtype_coe hK.measurableSet)
  exact (ambientJetPairing μ fourierTestDerivativeConstant).comp (compactFrequencyFourierCLM K)

theorem compactFrequencyJetDualCLM_weighted_pairing {K : Set ℝ} (hK : IsCompact K) [CompactSpace K]
    {f φ : ℝ → ℂ} {M : ℝ}
    (hf : AEStronglyMeasurable f volume) (hM : ∀ᵐ x : ℝ, ‖f x‖ ≤ M)
    (hg : MemLp (weightedSpatialFunction f) 1 volume)
    (hφ : ContDiff ℝ 2 φ) (hs : tsupport φ ⊆ K)
    (j : C(K, ℂ × ℂ × ℂ)) (hj : ∀ ξ : K,
      j ξ = (φ ξ, deriv φ ξ, deriv (deriv φ) ξ)) :
    compactFrequencyJetDualCLM K hK hg.toLp j = ∫ x : ℝ, f x * 𝓕 φ x := by
  have hcompact : HasCompactSupport φ := hK.of_isClosed_subset isClosed_closure hs
  have hder₂s : Function.support (deriv (deriv φ)) ⊆ K :=
    support_deriv_subset.trans (tsupport_deriv_subset.trans hs)
  let p := fun ξ : ℝ => 𝓕 (weightedSpatialFunction f) ξ * correctedFrequencyTest φ ξ
  have hfold : K.indicator p = p := by
    funext x
    by_cases hx : x ∈ K
    · simp [hx]
    · have hφ₀ := Function.notMem_support.mp (fun h => hx (hs (subset_tsupport φ h)))
      have hφ₂ := Function.notMem_support.mp (fun h => hx (hder₂s h))
      simp [p, hx, correctedFrequencyTest, hφ₀, hφ₂]
  calc
    _ = ∫ ξ in K, p ξ := by
      simp only [compactFrequencyJetDualCLM, ContinuousLinearMap.comp_apply,
        ambientJetPairing_apply, compactFrequencyFourierCLM_toLp]
      simp_rw [hj]
      exact integral_subtype_comap hK.measurableSet p
    _ = ∫ ξ : ℝ, p ξ := by rw [← integral_indicator hK.measurableSet, hfold]
    _ = _ := bounded_fourier_pairing_as_weighted hf hM hφ hcompact

end

end DropFormation.Manuscript.AppD.Lemma01WeakDual
