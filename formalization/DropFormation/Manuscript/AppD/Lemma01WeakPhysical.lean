import DropFormation.Manuscript.AppD.Lemma01Convolution
import DropFormation.Manuscript.AppD.Lemma01CylinderTesting
import DropFormation.Manuscript.AppD.Lemma01WeakDualBounds

/-!
# Bounded cylinder solutions with fixed-test time traces

For bounded spatial values the weak formulation pairs against the Fourier
transform of each fixed smooth compactly supported frequency test. The weighted
L¹ realization of this pairing is used only to test the evolution backward.
-/

set_option autoImplicit false

open Filter MeasureTheory Set
open scoped Interval Topology ContDiff FourierTransform SchwartzMap ENNReal

namespace DropFormation.Manuscript.AppD.Lemma01WeakPhysical

open DropFormation.Manuscript.AppD.Lemma01Convolution
open DropFormation.Manuscript.AppD.Lemma01PropagatorPhase
open DropFormation.Manuscript.AppD.Lemma01PropagatorAnalytic
open DropFormation.Manuscript.AppD.Lemma01WeakJets
open DropFormation.Manuscript.AppD.Lemma01WeakDual
open DropFormation.Manuscript.AppD.Lemma01WeakTestNorm

noncomputable local instance (K : ℝ) : NormedAddCommGroup (JetSpace K →L[ℝ] ℂ) := inferInstance
noncomputable local instance (K : ℝ) : NormedAddCommGroup (JetSpace K →L[ℝ] JetSpace K) := inferInstance

theorem LInf_ae_norm_le (f : LInf) : ∀ᵐ x : ℝ, ‖f x‖ ≤ ‖f‖ := by
  have h := ae_le_eLpNormEssSup (f := (f : ℝ → ℂ)) (μ := volume)
  simpa only [← eLpNorm_exponent_top, ← Lp.enorm_def, enorm_le_iff_norm_le] using h

private theorem memLp_weightedLInf (f : LInf) :
    MemLp (weightedSpatialFunction f) 1 volume :=
  memLp_one_iff_integrable.mpr
    (integrable_weightedSpatialFunction (Lp.aestronglyMeasurable f) (LInf_ae_norm_le f))

noncomputable def weightedLInf (f : LInf) : Lp ℂ 1 (volume : Measure ℝ) :=
  (memLp_weightedLInf f).toLp

noncomputable def physicalJetDual (K : ℝ) (f : LInf) : JetSpace K →L[ℝ] ℂ :=
  compactFrequencyJetDualCLM (Icc (-K) K) isCompact_Icc (weightedLInf f)

theorem physicalJetDual_pairing (K : ℝ) (f : LInf) {φ : ℝ → ℂ} (hφ : ContDiff ℝ 2 φ)
    (hsup : tsupport φ ⊆ Icc (-K) K) :
    physicalJetDual K f (jetEmbedding K φ hφ) = ∫ x : ℝ, f x * 𝓕 φ x :=
  compactFrequencyJetDualCLM_weighted_pairing isCompact_Icc (Lp.aestronglyMeasurable f)
    (LInf_ae_norm_le f) (memLp_weightedLInf f) hφ hsup (jetEmbedding K φ hφ)
    (jetEmbedding_apply K φ hφ)

private theorem physicalJetDual_norm_le (K : ℝ) :
    ∃ C > (0 : ℝ), ∀ f : LInf,
      ‖physicalJetDual K f‖ ≤ C * (‖f‖ * fourierTestWeightMass) := by
  obtain ⟨C, hC, hbound⟩ := compactFrequencyJetDualCLM_bound (K := Icc (-K) K) isCompact_Icc
  exact ⟨C, hC, fun f => (hbound (weightedLInf f)).trans (mul_le_mul_of_nonneg_left
    (norm_weightedSpatialFunction_toLp_le (LInf_ae_norm_le f) (memLp_weightedLInf f)) hC.le)⟩

/-- The fixed Fourier-test integrated identity of the weak solution. The
values appearing at the endpoints are its weak time traces. -/
def SatisfiesFixedFourierTests (a r θ : ℝ → ℝ) (s t : ℝ) (f : ℝ → LInf) : Prop :=
  ∀ u ∈ Icc s t, ∀ φ : ℝ → ℂ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
    (∫ x : ℝ, f u x * 𝓕 φ x) = (∫ x : ℝ, f s x * 𝓕 φ x) -
      ∫ b in s..u, ∫ x : ℝ, f b x * 𝓕 (generatorSymbol a r θ b * φ) x

private theorem generator_jetDual_eq (K : ℝ) (a r θ : ℝ → ℝ) (u : ℝ) (f : LInf)
    {φ : ℝ → ℂ} (hφ : ContDiff ℝ 2 φ) (hsup : tsupport φ ⊆ Icc (-K) K) :
    physicalJetDual K f
        (multiplierOnJets K (cylinderGeneratorJets K a r θ u) (jetEmbedding K φ hφ)) =
      ∫ x : ℝ, f x * 𝓕 (generatorSymbol a r θ u * φ) x := by
  rw [cylinderGeneratorJets_apply_embedding]
  exact physicalJetDual_pairing K f ((contDiff_generatorSymbol a r θ u 2).mul hφ)
    (tsupport_mul_subset_right.trans hsup)

private theorem SatisfiesFixedFourierTests.to_fixedJetTests {a r θ : ℝ → ℝ} {s t : ℝ}
    {f : ℝ → LInf} (h : SatisfiesFixedFourierTests a r θ s t f) (K : ℝ) :
    SatisfiesFixedJetTests K a r θ s t (fun u => physicalJetDual K (f u)) := by
  intro u hu φ hφ hsup
  have hc : HasCompactSupport φ := isCompact_Icc.of_isClosed_subset isClosed_closure hsup
  have hφ₂ : ContDiff ℝ 2 φ := hφ.of_le (by norm_num)
  change physicalJetDual K (f u) (jetEmbedding K φ hφ₂) =
    physicalJetDual K (f s) (jetEmbedding K φ hφ₂) -
      ∫ b in s..u, physicalJetDual K (f b)
        (multiplierOnJets K (cylinderGeneratorJets K a r θ b) (jetEmbedding K φ hφ₂))
  simp_rw [physicalJetDual_pairing K _ hφ₂ hsup, generator_jetDual_eq K a r θ _ _ hφ₂ hsup]
  exact h u hu φ hφ hc

private theorem integrable_multiplierOnJets {μ : Measure ℝ} (K : ℝ)
    {G : ℝ → JetSpace K} (hG : Integrable G μ) :
    Integrable (fun u => multiplierOnJets K (G u)) μ := by
  obtain ⟨c, hc, hprod⟩ := (boundedBilinear_mulJets K).bound
  have hmeas : AEStronglyMeasurable (fun u => multiplierOnJets K (G u)) μ :=
    (multiplierOnJets K).continuous.comp_aestronglyMeasurable hG.aestronglyMeasurable
  refine (hG.norm.const_mul c).mono' hmeas ?_
  filter_upwards with u
  apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hc.le (norm_nonneg _))
  intro v
  rw [multiplierOnJets_apply]
  exact hprod (G u) v

private theorem intervalIntegrable_neg_comp_with_bound {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {s t C : ℝ} {L : ℝ → X →L[ℝ] Y} {A : ℝ → X →L[ℝ] X}
    (hst : s ≤ t) (hA : Integrable A (volume.restrict (Ioc s t)))
    (hL : AEStronglyMeasurable L (volume.restrict (Ioc s t)))
    (hbound : ∀ᵐ u ∂volume.restrict (Ioc s t), ‖L u‖ ≤ C) :
    IntervalIntegrable (fun u => -(L u).comp (A u)) volume s t := by
  have hc : Continuous (fun p : (X →L[ℝ] Y) × (X →L[ℝ] X) => -p.1.comp p.2) :=
    (isBoundedBilinearMap_comp (𝕜 := ℝ) (E := X) (F := X) (G := Y)).continuous.neg
  have hmeas : AEStronglyMeasurable (fun u => -(L u).comp (A u)) (volume.restrict (Ioc s t)) :=
    hc.comp_aestronglyMeasurable (hL.prodMk hA.aestronglyMeasurable)
  apply (intervalIntegrable_iff_integrableOn_Ioc_of_le hst).mpr
  refine (hA.norm.const_mul C).mono' hmeas ?_
  filter_upwards [hbound] with u hu
  rw [norm_neg]
  exact ((L u).opNorm_comp_le (A u)).trans (mul_le_mul_of_nonneg_right hu (norm_nonneg _))

private theorem intervalIntegrable_physicalDual_generator {a r θ : ℝ → ℝ} {s t R : ℝ}
    {f : ℝ → LInf} (hst : s ≤ t) (h : PhaseCoefficients (volume.restrict (Ioc s t)) a r θ R)
    (K : ℝ) (hf : ∃ M : ℝ, ∀ u ∈ Icc s t, ‖f u‖ ≤ M)
    (hf_meas : AEStronglyMeasurable (fun u => weightedLInf (f u)) (volume.restrict (Ioc s t))) :
    IntervalIntegrable (fun u => -(physicalJetDual K (f u)).comp
      (multiplierOnJets K (cylinderGeneratorJets K a r θ u))) volume s t := by
  obtain ⟨M, hM⟩ := hf
  let L := fun u => physicalJetDual K (f u)
  let A := fun u => multiplierOnJets K (cylinderGeneratorJets K a r θ u)
  have hL_meas : AEStronglyMeasurable L (volume.restrict (Ioc s t)) :=
    (compactFrequencyJetDualCLM (Icc (-K) K) isCompact_Icc).continuous.comp_aestronglyMeasurable hf_meas
  have hG : Integrable (cylinderGeneratorJets K a r θ) (volume.restrict (Ioc s t)) :=
    (intervalIntegrable_cylinderGeneratorJets hst h K).1
  have hA : Integrable A (volume.restrict (Ioc s t)) := integrable_multiplierOnJets K hG
  obtain ⟨D, hD, hbound⟩ := physicalJetDual_norm_le K
  let C := D * (M * fourierTestWeightMass)
  have hb : ∀ᵐ u ∂volume.restrict (Ioc s t), ‖L u‖ ≤ C := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    exact (hbound (f u)).trans
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hM u (Ioc_subset_Icc_self hu))
        fourierTestWeightMass_nonneg) hD.le)
  exact intervalIntegrable_neg_comp_with_bound hst hA hL_meas hb

theorem intervalIntegrable_generator_fourier_pairing_of_weighted_measurable {a r θ : ℝ → ℝ}
    {s t R : ℝ} {f : ℝ → LInf} (hst : s ≤ t)
    (h : PhaseCoefficients (volume.restrict (Ioc s t)) a r θ R)
    (hb : ∃ M : ℝ, ∀ u ∈ Icc s t, ‖f u‖ ≤ M)
    (hf_meas : AEStronglyMeasurable (fun u => weightedLInf (f u)) (volume.restrict (Ioc s t)))
    (φ : ℝ → ℂ) (hφ : ContDiff ℝ 2 φ) (hφsup : HasCompactSupport φ) :
    IntervalIntegrable (fun u => ∫ x : ℝ, f u x * 𝓕 (generatorSymbol a r θ u * φ) x)
      volume s t := by
  obtain ⟨K, hK⟩ := (show IsCompact (tsupport φ) from hφsup).exists_bound_of_continuousOn
    (continuous_id.continuousOn : ContinuousOn (fun x : ℝ => x) (tsupport φ))
  have hloc : tsupport φ ⊆ Icc (-K) K := fun x hx =>
    abs_le.mp (by simpa only [id_eq, Real.norm_eq_abs] using hK x hx)
  have hL := (intervalIntegrable_physicalDual_generator hst h K hb hf_meas).neg
  let J := jetEmbedding K φ hφ
  let P := fun u => (physicalJetDual K (f u)).comp
    (multiplierOnJets K (cylinderGeneratorJets K a r θ u))
  have hneg : -(fun u => -P u) = P := by
    funext u
    exact neg_neg (P u)
  have hP : IntegrableOn P (uIoc s t) volume := by
    have hi : IntegrableOn (-(fun u => -P u)) (uIoc s t) volume := hL.def'
    rwa [hneg] at hi
  have h_eval : IntervalIntegrable (fun u => P u J) volume s t :=
    intervalIntegrable_iff.mpr (hP.integrable.apply_continuousLinearMap J)
  simpa only [P, ContinuousLinearMap.comp_apply, J, generator_jetDual_eq K a r θ _ _ hφ hloc]
    using h_eval

/-- The backwards characteristic formula for the weak solution, paired with a
smooth compactly supported Fourier test. -/
theorem weak_solution_fourier_formula_of_weighted_measurable {a r θ : ℝ → ℝ} {s t R : ℝ}
    {f : ℝ → LInf} (hst : s ≤ t) (h : PhaseCoefficients (volume.restrict (Ioc s t)) a r θ R)
    (hb : ∃ M : ℝ, ∀ u ∈ Icc s t, ‖f u‖ ≤ M)
    (hf_meas : AEStronglyMeasurable (fun u => weightedLInf (f u)) (volume.restrict (Ioc s t)))
    (hweak : SatisfiesFixedFourierTests a r θ s t f) (φ : 𝓢(ℝ, ℂ))
    (hsup : HasCompactSupport (φ : ℝ → ℂ)) :
    (∫ x : ℝ, f t x * 𝓕 (φ : ℝ → ℂ) x) =
      ∫ x : ℝ, f s x * 𝓕 (evolutionMultiplier (volume.restrict (Ioc s t)) a r θ * (φ : ℝ → ℂ)) x := by
  obtain ⟨K, hK⟩ := (show IsCompact (tsupport (φ : ℝ → ℂ)) from hsup).exists_bound_of_continuousOn
    (continuous_id.continuousOn : ContinuousOn (fun x : ℝ => x) (tsupport (φ : ℝ → ℂ)))
  have hloc : tsupport (φ : ℝ → ℂ) ⊆ Icc (-K) K := fun x hx =>
    abs_le.mp (by simpa only [id_eq, Real.norm_eq_abs] using hK x hx)
  have hp := cylinder_backward_jet_pairing hst h
    (intervalIntegrable_physicalDual_generator hst h K hb hf_meas)
    (hweak.to_fixedJetTests K) φ (φ.smooth ⊤) hloc
  have hprod : tsupport (evolutionMultiplier (volume.restrict (Ioc s t)) a r θ * (φ : ℝ → ℂ)) ⊆
      Icc (-K) K := tsupport_mul_subset_right.trans hloc
  rw [physicalJetDual_pairing K _ _ hloc, physicalJetDual_pairing K _ _ hprod] at hp
  exact hp

end DropFormation.Manuscript.AppD.Lemma01WeakPhysical
