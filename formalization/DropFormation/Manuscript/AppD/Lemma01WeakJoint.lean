import DropFormation.Manuscript.AppD.Lemma01WeakPhysical
import DropFormation.Manuscript.AppD.Lemma01WeakTimeMeasurability

/-!
# Jointly measurable representatives in the D.1 weak evolution

Strong measurability in the weighted L¹ space follows from spacetime
measurability of the bounded solution, without measurability of its
trajectory in the L∞ norm.
-/

set_option autoImplicit false

open Filter MeasureTheory Set
open scoped FourierTransform SchwartzMap ContDiff

namespace DropFormation.Manuscript.AppD.Lemma01WeakPhysical

open DropFormation.Manuscript.AppD.Lemma01Convolution
open DropFormation.Manuscript.AppD.Lemma01PropagatorPhase
open DropFormation.Manuscript.AppD.Lemma01WeakJets
open DropFormation.Manuscript.AppD.Lemma01WeakDual
open DropFormation.Manuscript.AppD.Lemma01WeakTestNorm

theorem aestronglyMeasurable_weightedLInf_of_representative {μ : Measure ℝ} {f : ℝ → LInf}
    {F : ℝ × ℝ → ℂ} (hF : AEStronglyMeasurable F (μ.prod volume))
    (hsections : ∀ᵐ u ∂μ, (fun x => F (u, x)) =ᵐ[volume] (f u : ℝ → ℂ)) :
    AEStronglyMeasurable (fun u => weightedLInf (f u)) μ := by
  have hw : Measurable (fun p : ℝ × ℝ => (1 + p.2 ^ 2)⁻¹) := by fun_prop
  have hg : AEStronglyMeasurable (fun p : ℝ × ℝ => (1 + p.2 ^ 2)⁻¹ • F p)
      (μ.prod volume) := hw.aestronglyMeasurable.smul hF
  refine (aestronglyMeasurable_l1SlicesOrZero hg).congr ?_
  filter_upwards [hsections] with u hu
  have heq : (fun x : ℝ => (1 + x ^ 2)⁻¹ • F (u, x)) =ᵐ[volume] weightedSpatialFunction (f u) :=
    hu.mono fun x hx => congrArg (fun z : ℂ => (1 + x ^ 2)⁻¹ • z) hx
  have hmem := memLp_one_iff_integrable.mpr
    (integrable_weightedSpatialFunction (Lp.aestronglyMeasurable (f u)) (LInf_ae_norm_le (f u)))
  exact (l1ClassOrZero_congr heq).trans (l1ClassOrZero_of_memLp hmem)

theorem aestronglyMeasurable_weightedLInf_of_joint {μ : Measure ℝ} {f : ℝ → LInf}
    (h : AEStronglyMeasurable (fun p : ℝ × ℝ => f p.1 p.2) (μ.prod volume)) :
    AEStronglyMeasurable (fun u => weightedLInf (f u)) μ :=
  aestronglyMeasurable_weightedLInf_of_representative h (Eventually.of_forall fun _ => EventuallyEq.rfl)

theorem intervalIntegrable_generator_fourier_pairing {a r θ : ℝ → ℝ} {s t R : ℝ} {f : ℝ → LInf}
    (hst : s ≤ t) (h : PhaseCoefficients (volume.restrict (Ioc s t)) a r θ R)
    (hb : ∃ M : ℝ, ∀ u ∈ Icc s t, ‖f u‖ ≤ M)
    (hf_joint : AEStronglyMeasurable (fun p : ℝ × ℝ => f p.1 p.2)
      ((volume.restrict (Ioc s t)).prod volume))
    (φ : ℝ → ℂ) (hφ : ContDiff ℝ ∞ φ) (hφsup : HasCompactSupport φ) :
    IntervalIntegrable (fun u => ∫ x : ℝ, f u x * 𝓕 (generatorSymbol a r θ u * φ) x)
      volume s t :=
  intervalIntegrable_generator_fourier_pairing_of_weighted_measurable hst h hb
    (aestronglyMeasurable_weightedLInf_of_joint hf_joint) φ (hφ.of_le (by norm_num)) hφsup

/-- The compact-frequency backwards test for bounded weak solutions with
fixed-test time traces, using a jointly measurable physical representative. -/
theorem weak_solution_fourier_formula {a r θ : ℝ → ℝ} {s t R : ℝ} {f : ℝ → LInf}
    (hst : s ≤ t) (h : PhaseCoefficients (volume.restrict (Ioc s t)) a r θ R)
    (hb : ∃ M : ℝ, ∀ u ∈ Icc s t, ‖f u‖ ≤ M)
    (hf_joint : AEStronglyMeasurable (fun p : ℝ × ℝ => f p.1 p.2)
      ((volume.restrict (Ioc s t)).prod volume))
    (hweak : SatisfiesFixedFourierTests a r θ s t f) (φ : 𝓢(ℝ, ℂ))
    (hsup : HasCompactSupport (φ : ℝ → ℂ)) :
    (∫ x : ℝ, f t x * 𝓕 (φ : ℝ → ℂ) x) =
      ∫ x : ℝ, f s x * 𝓕 (evolutionMultiplier (volume.restrict (Ioc s t)) a r θ * (φ : ℝ → ℂ)) x :=
  weak_solution_fourier_formula_of_weighted_measurable hst h hb
    (aestronglyMeasurable_weightedLInf_of_joint hf_joint) hweak φ hsup

end DropFormation.Manuscript.AppD.Lemma01WeakPhysical
