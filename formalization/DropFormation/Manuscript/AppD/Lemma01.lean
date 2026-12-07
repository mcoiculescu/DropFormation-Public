import DropFormation.Manuscript.AppD.Lemma01EvolutionLaw
import DropFormation.Manuscript.AppD.Lemma01TimeDistribution
import DropFormation.Manuscript.AppD.Lemma01TimeDistributionForward
import DropFormation.Manuscript.AppD.Lemma01WeakJoint
import DropFormation.Manuscript.AppD.Lemma01ForwardJets
import DropFormation.Manuscript.AppD.Lemma01PropagatorTrajectory

/-!
# Lemma D.1

The angular-frequency propagator for the time-dependent cylinder equation
has a uniform operator bound on L∞. The canonical family gives a bounded
distributional evolution with continuous weak time traces. Smooth compactly
supported time and frequency tests identify the terminal trace of any such
evolution as the image of its initial trace under the propagator.
-/

set_option autoImplicit false

open MeasureTheory Set
open scoped FourierTransform SchwartzMap ContDiff

namespace DropFormation.Manuscript.AppD.Lemma01

open DropFormation.Manuscript.AppD.Lemma01Convolution
open DropFormation.Manuscript.AppD.Lemma01FrequencyTestInjective
open DropFormation.Manuscript.AppD.Lemma01PropagatorPhase
open DropFormation.Manuscript.AppD.Lemma01PropagatorAnalytic
open DropFormation.Manuscript.AppD.Lemma01TimeDistribution
open DropFormation.Manuscript.AppD.Lemma01TimeDistributionForward
open DropFormation.Manuscript.AppD.Lemma01WeakPhysical
open DropFormation.Manuscript.AppD.Lemma01WeakJets

theorem result :
    ∃ C : ℝ, 0 < C ∧
      ∀ (s t : ℝ) (a r θ : ℝ → ℝ) (R : ℝ)
        (h : PhaseCoefficients (volume.restrict (Ioc s t)) a r θ R),
        ‖angularFrequencyPropagator h‖ ≤ C :=
  result_angular_frequency

private theorem forward_pairing_eq {a r θ : ℝ → ℝ} {s t R : ℝ}
    (h : PhaseCoefficients (volume.restrict (Ioc s t)) a r θ R)
    (f₀ : LInf) (K : ℝ) {φ : ℝ → ℂ} (hφ : ContDiff ℝ ∞ φ)
    (hsup : tsupport φ ⊆ Icc (-K) K) {u : ℝ} (hu : u ∈ Icc s t) :
    (∫ x : ℝ, cylinderPropagatorTrajectory h f₀ u x * 𝓕 φ x) =
      physicalJetDual K f₀
        (forwardJets (cylinderGeneratorJets K a r θ) s (jetEmbedding K φ (hφ.of_le (by norm_num))) u) := by
  have hc : HasCompactSupport φ := isCompact_Icc.of_isClosed_subset isClosed_closure hsup
  let ψ : 𝓢(ℝ, ℂ) := hc.toSchwartzMap hφ
  have huval := h.restrict_interval (u := s) (v := u) le_rfl hu.2
  have hm : tsupport (evolutionMultiplier (volume.restrict (Ioc s u)) a r θ * φ) ⊆ Icc (-K) K :=
    tsupport_mul_subset_right.trans hsup
  rw [forwardJets_eq_cylinderMultiplier hu.1 huval, physicalJetDual_pairing K _ _ hm,
    cylinderPropagatorTrajectory_of_mem h f₀ hu]
  exact cylinderPropagator_fourier_pairing huval f₀ ψ

/-- The canonical trajectory has continuous compact-test time traces. Each
trace obeys the time integral of the Fourier equation. -/
theorem cylinderPropagatorTrajectory_forward_tests {a r θ : ℝ → ℝ} {s t R : ℝ}
    (hst : s ≤ t) (h : PhaseCoefficients (volume.restrict (Ioc s t)) a r θ R)
    (f₀ : LInf) {φ : ℝ → ℂ} (hφ : ContDiff ℝ ∞ φ) (hφsup : HasCompactSupport φ) :
    let f := cylinderPropagatorTrajectory h f₀
    let p := fun u : ℝ => ∫ x : ℝ, f u x * 𝓕 φ x
    let q := fun u : ℝ => ∫ x : ℝ, f u x * 𝓕 (generatorSymbol a r θ u * φ) x
    ContinuousOn p (Icc s t) ∧ IntervalIntegrable q volume s t ∧
      ∀ u ∈ Icc s t, p u = p s - ∫ v in s..u, q v := by
  intro f p q
  obtain ⟨K, hK⟩ := hφsup.exists_bound_of_continuousOn
    (continuous_id.continuousOn : ContinuousOn (fun x : ℝ => x) (tsupport φ))
  have hsup : tsupport φ ⊆ Icc (-K) K := by
    intro x hx
    have hxnorm := hK x hx
    change ‖x‖ ≤ K at hxnorm
    rw [Real.norm_eq_abs] at hxnorm
    exact abs_le.mp hxnorm
  let A := cylinderGeneratorJets K a r θ
  let L := physicalJetDual K f₀
  let φ₂ := jetEmbedding K φ (hφ.of_le (by norm_num) : ContDiff ℝ 2 φ)
  let W := forwardJets A s φ₂
  have hA : IntervalIntegrable A volume s t := intervalIntegrable_cylinderGeneratorJets hst h K
  have hp (u : ℝ) (hu : u ∈ Icc s t) : p u = L (W u) :=
    forward_pairing_eq h f₀ K hφ hsup hu
  have hq (u : ℝ) (hu : u ∈ Icc s t) : q u = L (mulJets (A u) (W u)) := by
    let g := generatorSymbol a r θ u
    have hψ : ContDiff ℝ ∞ (g * φ) := (contDiff_generatorSymbol a r θ u ∞).mul hφ
    have hψsup : tsupport (g * φ) ⊆ Icc (-K) K := tsupport_mul_subset_right.trans hsup
    change (∫ x : ℝ, f u x * 𝓕 (g * φ) x) = _
    rw [forward_pairing_eq h f₀ K hψ hψsup hu]
    have huval := h.restrict_interval (u := s) (v := u) le_rfl hu.2
    have hfun :
        evolutionMultiplier (volume.restrict (Ioc s u)) a r θ * (g * φ) =
          generatorSymbol a r θ u * (evolutionMultiplier (volume.restrict (Ioc s u)) a r θ * φ) := by
      funext k
      change evolutionMultiplier (volume.restrict (Ioc s u)) a r θ k * (g k * φ k) =
        g k * (evolutionMultiplier (volume.restrict (Ioc s u)) a r θ k * φ k)
      ring
    congr 1
    change forwardJets (cylinderGeneratorJets K a r θ) s
        (jetEmbedding K (g * φ) (hψ.of_le (by norm_num))) u =
      mulJets (cylinderGeneratorJets K a r θ u)
        (forwardJets (cylinderGeneratorJets K a r θ) s φ₂ u)
    rw [forwardJets_eq_cylinderMultiplier hu.1 huval,
      forwardJets_eq_cylinderMultiplier hu.1 huval, ← multiplierOnJets_apply,
      cylinderGeneratorJets_apply_embedding]
    apply ContinuousMap.ext
    intro k
    simp only [jetEmbedding_apply, hfun]
  have hWcont : ContinuousOn W (Icc s t) := by
    simpa only [uIcc_of_le hst] using continuousOn_forwardJets φ₂ hA
  have hVint : IntervalIntegrable (fun v => mulJets (A v) (W v)) volume s t :=
    intervalIntegrable_mul_forwardJets φ₂ hA
  have hLInt : IntervalIntegrable (fun v => L (mulJets (A v) (W v))) volume s t :=
    ⟨L.integrable_comp hVint.1, L.integrable_comp hVint.2⟩
  have hqint : IntervalIntegrable q volume s t :=
    hLInt.congr fun v hv => (hq v ((uIcc_of_le hst) ▸ uIoc_subset_uIcc hv)).symm
  refine ⟨(L.continuous.comp_continuousOn hWcont).congr hp, hqint, ?_⟩
  intro u hu
  have hu' : u ∈ uIcc s t := (uIcc_of_le hst).symm ▸ hu
  have hset : uIcc s u ⊆ uIcc s t := uIcc_subset_uIcc left_mem_uIcc hu'
  have hEq : (∫ v in s..u, L (mulJets (A v) (W v))) = ∫ v in s..u, q v :=
    intervalIntegral.integral_congr fun v hv => (hq v ((uIcc_of_le hst) ▸ hset hv)).symm
  calc
    p u = L (W u) := hp u hu
    _ = L (φ₂ - ∫ v in s..u, mulJets (A v) (W v)) := congrArg L (forwardJets_integral_eq φ₂ hA u hu')
    _ = L φ₂ - ∫ v in s..u, q v := by
      rw [map_sub, ← L.intervalIntegral_comp_comm (hVint.mono_set hset), hEq]
    _ = p s - ∫ v in s..u, q v := by
      rw [hp s (left_mem_Icc.mpr hst)]
      simp only [W, forwardJets_initial]

theorem cylinderPropagatorTrajectory_satisfiesFixedFourierTests
    {a r θ : ℝ → ℝ} {s t R : ℝ} (hst : s ≤ t)
    (h : PhaseCoefficients (volume.restrict (Ioc s t)) a r θ R) (f₀ : LInf) :
    SatisfiesFixedFourierTests a r θ s t (cylinderPropagatorTrajectory h f₀) := by
  intro u hu φ hφ hφsup
  exact (cylinderPropagatorTrajectory_forward_tests hst h f₀ hφ hφsup).2.2 u hu

/-- A jointly measurable representative of the spatial classes at almost
every time. The endpoint trace values are kept separate from this choice. -/
def HasMeasurableSpacetimeRepresentative (μ : Measure ℝ) (f : ℝ → LInf) : Prop :=
  ∃ F : ℝ × ℝ → ℂ, AEStronglyMeasurable F (μ.prod volume) ∧
    ∀ᵐ u ∂μ, (fun x => F (u, x)) =ᵐ[volume] (f u : ℝ → ℂ)

theorem HasMeasurableSpacetimeRepresentative.weightedLInf {μ : Measure ℝ} {f : ℝ → LInf}
    (h : HasMeasurableSpacetimeRepresentative μ f) :
    AEStronglyMeasurable (fun u => weightedLInf (f u)) μ := by
  obtain ⟨F, hF, hf⟩ := h
  exact aestronglyMeasurable_weightedLInf_of_representative hF hf

/-- The time-distribution identity tested with compactly supported smooth
time and frequency data. The values at individual times are the continuous
weak traces against those frequency tests. -/
def SatisfiesDistributionalFourierTests (a r θ : ℝ → ℝ) (s t : ℝ) (f : ℝ → LInf) : Prop :=
  ∀ φ : ℝ → ℂ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
    let p := fun u : ℝ => ∫ x : ℝ, f u x * 𝓕 φ x
    let q := fun u : ℝ => ∫ x : ℝ, f u x * 𝓕 (generatorSymbol a r θ u * φ) x
    ContinuousOn p (Icc s t) ∧
      ∀ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ Ioo s t →
        (∫ u : ℝ, deriv ψ u • p u) = ∫ u : ℝ, ψ u • q u

theorem fixedFourierTests_of_distributional {a r θ : ℝ → ℝ} {s t R : ℝ} {f : ℝ → LInf}
    (hst : s ≤ t) (h : PhaseCoefficients (volume.restrict (Ioc s t)) a r θ R)
    (hb : ∃ M : ℝ, ∀ u ∈ Icc s t, ‖f u‖ ≤ M)
    (hrep : HasMeasurableSpacetimeRepresentative (volume.restrict (Ioc s t)) f)
    (hweak : SatisfiesDistributionalFourierTests a r θ s t f) :
    SatisfiesFixedFourierTests a r θ s t f := by
  intro v hv φ hφ hφsup
  obtain ⟨hp, htest⟩ := hweak φ hφ hφsup
  let p := fun u : ℝ => ∫ x : ℝ, f u x * 𝓕 φ x
  let q := fun u : ℝ => ∫ x : ℝ, f u x * 𝓕 (generatorSymbol a r θ u * φ) x
  have hq : IntervalIntegrable q volume s t :=
    intervalIntegrable_generator_fourier_pairing_of_weighted_measurable hst h hb hrep.weightedLInf
      φ (hφ.of_le (by norm_num)) hφsup
  have hd : ∀ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ Ioo s t →
      (∫ u : ℝ, deriv ψ u • p u) = -(∫ u : ℝ, ψ u • (-q u)) := by
    intro ψ hψ hψsup hψloc
    simpa only [smul_neg, integral_neg, neg_neg] using htest ψ hψ hψsup hψloc
  have heq : p v = p s + ∫ u in s..v, -q u :=
    trace_of_distributional_derivative hst hp hq.neg hd v hv
  simpa only [p, q, intervalIntegral.integral_neg, sub_eq_add_neg] using heq

theorem cylinderPropagator_eq_of_fixedFourierTests
    {a r θ : ℝ → ℝ} {s t R : ℝ} {f : ℝ → LInf}
    (hst : s ≤ t) (h : PhaseCoefficients (volume.restrict (Ioc s t)) a r θ R)
    (hb : ∃ M : ℝ, ∀ u ∈ Icc s t, ‖f u‖ ≤ M)
    (hrep : HasMeasurableSpacetimeRepresentative (volume.restrict (Ioc s t)) f)
    (hweak : SatisfiesFixedFourierTests a r θ s t f) :
    f t = cylinderPropagator h (f s) := by
  apply eq_of_compact_frequency_tests
  intro φ hφ
  exact (weak_solution_fourier_formula_of_weighted_measurable hst h hb hrep.weightedLInf
    hweak φ hφ).trans
    (cylinderPropagator_fourier_pairing h (f s) φ).symm

/-- Distributional time testing for the generator (Psi_	heta(rD)). -/
def SatisfiesCylinderDistributionalTests (a r θ : ℝ → ℝ) (s t : ℝ) (f : ℝ → LInf) : Prop :=
  SatisfiesDistributionalFourierTests a (fun u => (2 * Real.pi) * r u) θ s t f

theorem cylinderAngularGenerator_symbol (a r θ : ℝ → ℝ) (u ξ : ℝ) :
    generatorSymbol a (fun v => (2 * Real.pi) * r v) θ u ξ =
      (a u * DropFormation.Manuscript.AppD.Lemma01FrequencyBounds.extendedCylinderPsi
        (θ u) (r u * (2 * Real.pi * ξ)) : ℝ) := by
  have hξ : (2 * Real.pi * r u) * ξ = r u * (2 * Real.pi * ξ) := by ring
  simp only [generatorSymbol, scaledCylinderSymbol, Pi.smul_apply, Complex.real_smul,
    hξ, Complex.ofReal_mul]

/-- Bounded distributional solutions with weak time traces are obtained from
the angular-frequency cylinder propagator. -/
theorem angularFrequencyPropagator_eq_of_distributional
    {a r θ : ℝ → ℝ} {s t R : ℝ} {f : ℝ → LInf}
    (hst : s ≤ t) (h : PhaseCoefficients (volume.restrict (Ioc s t)) a r θ R)
    (hb : ∃ M : ℝ, ∀ u ∈ Icc s t, ‖f u‖ ≤ M)
    (hrep : HasMeasurableSpacetimeRepresentative (volume.restrict (Ioc s t)) f)
    (hweak : SatisfiesCylinderDistributionalTests a r θ s t f) :
    f t = angularFrequencyPropagator h (f s) := by
  have hscaled := h.scale_radius (mul_pos (by norm_num : (0 : ℝ) < 2) Real.pi_pos)
  exact cylinderPropagator_eq_of_fixedFourierTests hst hscaled hb hrep
    (fixedFourierTests_of_distributional hst hscaled hb hrep hweak)

theorem result_for_bounded_distributional_solutions :
    ∃ C : ℝ, 0 < C ∧
      ∀ (s t : ℝ) (a r θ : ℝ → ℝ) (R : ℝ) (f : ℝ → LInf), s ≤ t →
        PhaseCoefficients (volume.restrict (Ioc s t)) a r θ R →
        (∃ M : ℝ, ∀ u ∈ Icc s t, ‖f u‖ ≤ M) →
        HasMeasurableSpacetimeRepresentative (volume.restrict (Ioc s t)) f →
        SatisfiesCylinderDistributionalTests a r θ s t f →
        ‖f t‖ ≤ C * ‖f s‖ := by
  obtain ⟨C, hC, hbound⟩ := result_angular_frequency
  refine ⟨C, hC, fun s t a r θ R f hst h hb hrep hweak => ?_⟩
  rw [angularFrequencyPropagator_eq_of_distributional hst h hb hrep hweak]
  exact (ContinuousLinearMap.le_opNorm _ _).trans
    (mul_le_mul_of_nonneg_right (hbound s t a r θ R h) (norm_nonneg (f s)))

noncomputable def angularFrequencyPropagatorTrajectory
    {a r θ : ℝ → ℝ} {s t R : ℝ}
    (h : PhaseCoefficients (volume.restrict (Ioc s t)) a r θ R) (f₀ : LInf) : ℝ → LInf :=
  cylinderPropagatorTrajectory
    (h.scale_radius (mul_pos (by norm_num : (0 : ℝ) < 2) Real.pi_pos)) f₀

theorem angularFrequencyPropagatorTrajectory_of_mem
    {a r θ : ℝ → ℝ} {s t R : ℝ}
    (h : PhaseCoefficients (volume.restrict (Ioc s t)) a r θ R) (f₀ : LInf)
    {u : ℝ} (hu : u ∈ Icc s t) :
    angularFrequencyPropagatorTrajectory h f₀ u =
      angularFrequencyPropagator (h.restrict_interval (u := s) (v := u) le_rfl hu.2) f₀ :=
  cylinderPropagatorTrajectory_of_mem
    (h.scale_radius (mul_pos (by norm_num : (0 : ℝ) < 2) Real.pi_pos)) f₀ hu

/-- The canonical propagator trajectory satisfies the distributional equation
with continuous weak time traces. -/
theorem angularFrequencyPropagatorTrajectory_distributional
    {a r θ : ℝ → ℝ} {s t R : ℝ} (hst : s ≤ t)
    (h : PhaseCoefficients (volume.restrict (Ioc s t)) a r θ R) (f₀ : LInf) :
    SatisfiesCylinderDistributionalTests a r θ s t (angularFrequencyPropagatorTrajectory h f₀) := by
  intro φ hφ hφsup
  let r' := fun u => (2 * Real.pi) * r u
  let f := angularFrequencyPropagatorTrajectory h f₀
  let p := fun u : ℝ => ∫ x : ℝ, f u x * 𝓕 φ x
  let q := fun u : ℝ => ∫ x : ℝ, f u x * 𝓕 (generatorSymbol a r' θ u * φ) x
  have hs := h.scale_radius (mul_pos (by norm_num : (0 : ℝ) < 2) Real.pi_pos)
  obtain ⟨hp, hq, htrace⟩ := cylinderPropagatorTrajectory_forward_tests hst hs f₀ hφ hφsup
  have ht : ∀ v ∈ Icc s t, p v = p s + ∫ u in s..v, -q u := by
    intro v hv
    simpa only [p, q, f, r', angularFrequencyPropagatorTrajectory, intervalIntegral.integral_neg,
      sub_eq_add_neg] using htrace v hv
  refine ⟨hp, ?_⟩
  intro ψ hψ hψsup hψloc
  have hq' : IntervalIntegrable (fun u => -q u) volume s t := hq.neg
  simpa only [smul_neg, integral_neg, neg_neg] using
    distributional_derivative_of_trace (p := p) (q := fun u => -q u)
      hst hq' ht ψ hψ hψsup hψloc

theorem exists_bounded_distributional_cylinder_evolution
    {a r θ : ℝ → ℝ} {s t R : ℝ} (hst : s ≤ t)
    (h : PhaseCoefficients (volume.restrict (Ioc s t)) a r θ R) (f₀ : LInf) :
    ∃ f : ℝ → LInf, f s = f₀ ∧ f t = angularFrequencyPropagator h f₀ ∧
      (∃ M : ℝ, ∀ u ∈ Icc s t, ‖f u‖ ≤ M) ∧
      HasMeasurableSpacetimeRepresentative (volume.restrict (Ioc s t)) f ∧
      SatisfiesCylinderDistributionalTests a r θ s t f := by
  let f := angularFrequencyPropagatorTrajectory h f₀
  obtain ⟨C, _, hbound⟩ := result_angular_frequency
  refine ⟨f, ?_, ?_, ⟨C * ‖f₀‖, ?_⟩, ?_, angularFrequencyPropagatorTrajectory_distributional hst h f₀⟩
  · change angularFrequencyPropagatorTrajectory h f₀ s = f₀
    rw [angularFrequencyPropagatorTrajectory_of_mem h f₀ (left_mem_Icc.mpr hst),
      angularFrequencyPropagator_diagonal, ContinuousLinearMap.id_apply]
  · exact angularFrequencyPropagatorTrajectory_of_mem h f₀ (right_mem_Icc.mpr hst)
  · intro u hu
    change ‖angularFrequencyPropagatorTrajectory h f₀ u‖ ≤ C * ‖f₀‖
    rw [angularFrequencyPropagatorTrajectory_of_mem h f₀ hu]
    exact (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right (hbound s u a r θ R _) (norm_nonneg f₀))
  · exact exists_spacetime_cylinderPropagatorTrajectory
      (h.scale_radius (mul_pos (by norm_num : (0 : ℝ) < 2) Real.pi_pos)) f₀

end DropFormation.Manuscript.AppD.Lemma01
