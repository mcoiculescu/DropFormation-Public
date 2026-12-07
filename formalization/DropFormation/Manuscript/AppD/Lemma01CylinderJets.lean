import DropFormation.Manuscript.AppD.Lemma01BackwardJets
import DropFormation.Manuscript.AppD.Lemma01PropagatorAnalytic
import DropFormation.Manuscript.AppD.Lemma01PropagatorInterval
import Mathlib.Analysis.Complex.RealDeriv

/-!
# The cylinder generator on compact-frequency tests

The coefficient acts by ordinary multiplication of the compactly supported
Fourier test. Its frequency derivatives through order two provide the norms
needed for differentiation and integration in time.
-/

set_option autoImplicit false

open Filter MeasureTheory Set
open scoped Interval Topology ContDiff

namespace DropFormation.Manuscript.AppD.Lemma01WeakJets

open DropFormation.Manuscript.AppD.Lemma01FrequencyBounds
open DropFormation.Manuscript.AppD.Lemma01PropagatorPhase
open DropFormation.Manuscript.AppD.Lemma01PropagatorAnalytic

noncomputable def scaledCylinderSymbol (r θ x : ℝ) : ℂ :=
  (extendedCylinderPsi θ (r * x) : ℂ)

theorem contDiff_scaledCylinderSymbol (r θ : ℝ) (n : ℕ∞ω) :
    ContDiff ℝ n (scaledCylinderSymbol r θ) := by
  have h : ContDiff ℝ n (extendedCylinderPsi θ) :=
    contDiff_iff_contDiffAt.mpr fun x => (analyticAt_extendedCylinderPsi θ x).contDiffAt
  exact Complex.ofRealCLM.contDiff.comp (h.comp (contDiff_const.mul contDiff_id))

theorem deriv_scaledCylinderSymbol (r θ x : ℝ) :
    deriv (scaledCylinderSymbol r θ) x = ((r * deriv (extendedCylinderPsi θ) (r * x) : ℝ) : ℂ) := by
  have hψ := (analyticAt_extendedCylinderPsi θ (r * x)).differentiableAt.hasDerivAt
  have h := (hψ.comp x ((hasDerivAt_id x).const_mul r)).ofReal_comp
  change deriv (fun y : ℝ => ((extendedCylinderPsi θ ∘ HMul.hMul r) y : ℂ)) x = _
  rw [h.deriv]
  push_cast
  ring

theorem deriv₂_scaledCylinderSymbol (r θ x : ℝ) :
    deriv (deriv (scaledCylinderSymbol r θ)) x =
      ((r ^ 2 * deriv (deriv (extendedCylinderPsi θ)) (r * x) : ℝ) : ℂ) := by
  have hc : ContDiff ℝ 2 (extendedCylinderPsi θ) :=
    contDiff_iff_contDiffAt.mpr fun x => (analyticAt_extendedCylinderPsi θ x).contDiffAt
  have hψ : ContDiff ℝ 1 (deriv (extendedCylinderPsi θ)) := hc.deriv'
  have h := ((((hψ.differentiable_one (r * x)).hasDerivAt).comp x
    ((hasDerivAt_id x).const_mul r)).const_mul r).ofReal_comp
  rw [funext (deriv_scaledCylinderSymbol r θ)]
  change deriv (fun t : ℝ => ((r * (deriv (extendedCylinderPsi θ) ∘ HMul.hMul r) t : ℝ) : ℂ)) x = _
  rw [h.deriv]
  push_cast
  ring

noncomputable def cylinderGeneratorBaseJets (R : ℝ) (r θ : ℝ) : JetSpace R :=
  jetEmbedding R (scaledCylinderSymbol r θ) (contDiff_scaledCylinderSymbol r θ 2)

@[simp]
theorem cylinderGeneratorBaseJets_apply (R : ℝ) (r θ : ℝ) (x : Icc (-R) R) :
    cylinderGeneratorBaseJets R r θ x =
      (scaledCylinderSymbol r θ x.1, ((r * deriv (extendedCylinderPsi θ) (r * x.1) : ℝ) : ℂ),
        ((r ^ 2 * deriv (deriv (extendedCylinderPsi θ)) (r * x.1) : ℝ) : ℂ)) := by
  rw [cylinderGeneratorBaseJets, jetEmbedding_apply, deriv_scaledCylinderSymbol,
    deriv₂_scaledCylinderSymbol]

theorem continuous_cylinderGeneratorBaseJets (R : ℝ) :
    Continuous (fun p : ℝ × ℝ => cylinderGeneratorBaseJets R p.1 p.2) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  simp only [Function.uncurry_def, cylinderGeneratorBaseJets_apply, scaledCylinderSymbol]
  have hp : Continuous (fun p : (ℝ × ℝ) × Icc (-R) R => (p.1.2, p.1.1 * p.2.1)) := by
    fun_prop
  have h₀ := continuous_extendedCylinderPsi.comp hp
  have h₁ := continuous_deriv_extendedCylinderPsi.comp hp
  have h₂ := continuous_deriv₂_extendedCylinderPsi.comp hp
  have hr : Continuous (fun p : (ℝ × ℝ) × Icc (-R) R => p.1.1) := by fun_prop
  exact (Complex.continuous_ofReal.comp h₀).prodMk
    ((Complex.continuous_ofReal.comp (hr.mul h₁)).prodMk
      (Complex.continuous_ofReal.comp ((hr.pow 2).mul h₂)))

noncomputable def cylinderGeneratorJets (K : ℝ) (a r θ : ℝ → ℝ) (t : ℝ) : JetSpace K :=
  a t • cylinderGeneratorBaseJets K (r t) (θ t)

theorem intervalIntegrable_cylinderGeneratorJets {a r θ : ℝ → ℝ} {s t R : ℝ} (hst : s ≤ t)
    (h : PhaseCoefficients (volume.restrict (Ioc s t)) a r θ R) (K : ℝ) :
    IntervalIntegrable (cylinderGeneratorJets K a r θ) volume s t := by
  let μ : Measure ℝ := volume.restrict (Ioc s t)
  let C : Set (ℝ × ℝ) := Icc (0 : ℝ) R ×ˢ Icc (0 : ℝ) (3 / 2)
  let F : ℝ × ℝ → JetSpace K := fun p => cylinderGeneratorBaseJets K p.1 p.2
  let G : ℝ → ℝ × ℝ := fun u => (r u, θ u)
  have hF : Continuous F := continuous_cylinderGeneratorBaseJets K
  have hG : AEMeasurable G μ := h.radius_measurable.prodMk h.tension_measurable
  have hmeas : AEStronglyMeasurable (F ∘ G) μ :=
    hF.comp_aestronglyMeasurable hG.aestronglyMeasurable
  have ha : Integrable a μ := h.weight_integrable
  have hC : IsCompact C := isCompact_Icc.prod isCompact_Icc
  obtain ⟨D, hD⟩ : ∃ D : ℝ, ∀ p ∈ C, ‖F p‖ ≤ D :=
    hC.exists_bound_of_continuousOn hF.continuousOn
  have hdom : (fun u : ℝ => ‖a u • F (G u)‖) ≤ᵐ[μ] fun u => ‖a u‖ * D := by
    filter_upwards [h.radius_pos, h.radius_le, h.tension_mem] with u hru₀ hru₁ hθu
    have hu : G u ∈ C := ⟨⟨hru₀.le, hru₁⟩, hθu⟩
    change ‖a u • F (G u)‖ ≤ ‖a u‖ * D
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_left (hD (G u) hu) (norm_nonneg _)
  have hmeasJets : AEStronglyMeasurable (fun u : ℝ => a u • F (G u)) μ :=
    ha.aestronglyMeasurable.smul hmeas
  have hJets : Integrable (fun u : ℝ => a u • F (G u)) μ :=
    (ha.norm.mul_const D).mono' hmeasJets hdom
  exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hst).2 hJets

private theorem contDiff_phaseComplex {a r θ : ℝ → ℝ} {s t R : ℝ}
    (h : PhaseCoefficients (volume.restrict (Ioc s t)) a r θ R) :
    ContDiff ℝ 2 (fun x => (integratedCylinderPhase (volume.restrict (Ioc s t)) a r θ x : ℂ)) := by
  exact Complex.ofRealCLM.contDiff.comp
    (contDiff_iff_contDiffAt.mpr fun x => (analyticAt_integratedCylinderPhase h x).contDiffAt)

theorem integrated_cylinderGeneratorJets_eq {a r θ : ℝ → ℝ} {s t R : ℝ} (hst : s ≤ t)
    (h : PhaseCoefficients (volume.restrict (Ioc s t)) a r θ R) (K : ℝ) :
    (∫ u in s..t, cylinderGeneratorJets K a r θ u) =
      jetEmbedding K (fun x => (integratedCylinderPhase (volume.restrict (Ioc s t)) a r θ x : ℂ))
        (contDiff_phaseComplex h) := by
  let μ : Measure ℝ := volume.restrict (Ioc s t)
  let f : ℝ → ℝ := integratedCylinderPhase μ a r θ
  let G : ℝ → JetSpace K := cylinderGeneratorJets K a r θ
  have hi : Integrable G μ :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hst).1
      (intervalIntegrable_cylinderGeneratorJets hst h K)
  apply ContinuousMap.ext
  intro x
  rw [intervalIntegral.integral_of_le hst, ContinuousMap.integral_apply hi, jetEmbedding_apply]
  let T : ℝ → Jet := fun u => G u x
  have hT : Integrable T μ := (ContinuousMap.evalCLM ℝ x).integrable_comp hi
  let L₀ : ℝ → ℝ := fun u => a u * extendedCylinderPsi (θ u) (r u * x.1)
  let L₁ : ℝ → ℝ := fun u => a u * (r u * deriv (extendedCylinderPsi (θ u)) (r u * x.1))
  let L₂ : ℝ → ℝ := fun u =>
    a u * (r u ^ 2 * deriv (deriv (extendedCylinderPsi (θ u))) (r u * x.1))
  have hjet (u : ℝ) : T u = ((L₀ u : ℂ), (L₁ u : ℂ), (L₂ u : ℂ)) := by
    simp only [T, G, cylinderGeneratorJets, ContinuousMap.smul_apply, cylinderGeneratorBaseJets_apply,
      scaledCylinderSymbol, Prod.smul_mk, Complex.real_smul, ← Complex.ofReal_mul, L₀, L₁, L₂]
  have h₀ : (∫ u, T u ∂μ).1 = (f x.1 : ℂ) := by
    rw [fst_integral hT]
    simp only [hjet, integral_complex_ofReal, f, L₀, integratedCylinderPhase]
  have h₁ : (∫ u, T u ∂μ).2.1 = ((deriv f x.1 : ℝ) : ℂ) := by
    rw [snd_integral hT, fst_integral hT.snd]
    simp only [hjet, integral_complex_ofReal, L₁,
      show deriv f x.1 = ∫ u, L₁ u ∂μ from (integratedCylinderPhase_hasDerivAt h x.1).2.deriv]
  have h₂ : (∫ u, T u ∂μ).2.2 = ((deriv (deriv f) x.1 : ℝ) : ℂ) := by
    rw [snd_integral hT, snd_integral hT.snd]
    simp only [hjet, integral_complex_ofReal, L₂,
      show deriv (deriv f) x.1 = ∫ u, L₂ u ∂μ from integratedCylinderPhase_secondDeriv_eq h x.1]
  have hd₁ : deriv (fun y => (f y : ℂ)) = fun y => ((deriv f y : ℝ) : ℂ) :=
    funext fun y => ((analyticAt_integratedCylinderPhase h y).differentiableAt.hasDerivAt.ofReal_comp).deriv
  have hd₂ : deriv (fun y => ((deriv f y : ℝ) : ℂ)) x.1 = ((deriv (deriv f) x.1 : ℝ) : ℂ) :=
    ((analyticAt_integratedCylinderPhase h x.1).deriv.differentiableAt.hasDerivAt.ofReal_comp).deriv
  change (∫ u, T u ∂μ) = ((f x.1 : ℂ), deriv (fun y => (f y : ℂ)) x.1,
    deriv (deriv (fun y => (f y : ℂ))) x.1)
  rw [hd₁, hd₂]
  exact Prod.ext h₀ (Prod.ext h₁ h₂)

private theorem jetEmbedding_neg (K : ℝ) (f : ℝ → ℂ) (hf : ContDiff ℝ 2 f) :
    jetEmbedding K (-f) hf.neg = -jetEmbedding K f hf := by
  ext x <;> simp [deriv.neg]

/-- On every time subinterval the backward cylinder jet is the jet of the
exact Fourier multiplier times the terminal test. -/
theorem backwardJets_eq_cylinderMultiplier {a r θ : ℝ → ℝ} {u t R : ℝ} (hut : u ≤ t)
    (h : PhaseCoefficients (volume.restrict (Ioc u t)) a r θ R) (K : ℝ)
    (φ : ℝ → ℂ) (hφ : ContDiff ℝ 2 φ) :
    backwardJets (cylinderGeneratorJets K a r θ) t (jetEmbedding K φ hφ) u =
      jetEmbedding K (evolutionMultiplier (volume.restrict (Ioc u t)) a r θ * φ)
        ((contDiff_evolutionMultiplier h 2).mul hφ) := by
  let f := fun x => (integratedCylinderPhase (volume.restrict (Ioc u t)) a r θ x : ℂ)
  have hf : ContDiff ℝ 2 f := contDiff_phaseComplex h
  have hphase : (∫ s in u..t, cylinderGeneratorJets K a r θ s) = jetEmbedding K f hf :=
    integrated_cylinderGeneratorJets_eq hut h K
  unfold backwardJets
  rw [intervalIntegral.integral_symm, hphase, ← jetEmbedding_neg, expJets_jetEmbedding,
    jetEmbedding_mul]
  have hfunc : (fun x => Complex.exp ((-f) x)) = evolutionMultiplier (volume.restrict (Ioc u t)) a r θ := by
    funext x
    simp only [f, Pi.neg_apply, evolutionMultiplier, Complex.ofReal_exp, Complex.ofReal_neg]
  dsimp only [f] at hfunc ⊢
  apply ContinuousMap.ext
  intro x
  simp only [jetEmbedding_apply, hfunc]

end DropFormation.Manuscript.AppD.Lemma01WeakJets
