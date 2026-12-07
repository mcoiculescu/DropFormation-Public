import DropFormation.Manuscript.AppD.Lemma01CylinderJets
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic

/-!
# Fixed and moving compact-frequency tests for the cylinder evolution

The forward weak formulation uses only fixed smooth tests. For the backward
test the explicit cylinder multiplier preserves the compact frequency support.
-/

set_option autoImplicit false

open Filter MeasureTheory Set
open scoped Interval Topology ContDiff

namespace DropFormation.Manuscript.AppD.Lemma01WeakJets

open DropFormation.Manuscript.AppD.Lemma01WeakEvolution
open DropFormation.Manuscript.AppD.Lemma01FrequencyBounds
open DropFormation.Manuscript.AppD.Lemma01PropagatorPhase
open DropFormation.Manuscript.AppD.Lemma01PropagatorAnalytic

noncomputable local instance (K : ℝ) : NormedAddCommGroup (JetSpace K →L[ℝ] ℂ) := inferInstance

noncomputable def generatorSymbol (a r θ : ℝ → ℝ) (u : ℝ) : ℝ → ℂ :=
  a u • scaledCylinderSymbol (r u) (θ u)

theorem contDiff_generatorSymbol (a r θ : ℝ → ℝ) (u : ℝ) (n : ℕ∞ω) :
    ContDiff ℝ n (generatorSymbol a r θ u) := by
  unfold generatorSymbol
  exact (contDiff_scaledCylinderSymbol (r u) (θ u) n).const_smul (a u)

theorem cylinderGeneratorJets_eq_embedding (K : ℝ) (a r θ : ℝ → ℝ) (u : ℝ) :
    cylinderGeneratorJets K a r θ u =
      jetEmbedding K (generatorSymbol a r θ u) (contDiff_generatorSymbol a r θ u 2) := by
  let f := scaledCylinderSymbol (r u) (θ u)
  have hf : ContDiff ℝ 2 f := contDiff_scaledCylinderSymbol _ _ _
  have hd : deriv (a u • f) = a u • deriv f :=
    funext fun x => deriv_const_smul (a u) (hf.differentiable (by norm_num) x)
  have hf' : ContDiff ℝ 1 (deriv f) := hf.deriv'
  have hd₂ : deriv (a u • deriv f) = a u • deriv (deriv f) :=
    funext fun x => deriv_const_smul (a u) (hf'.differentiable_one x)
  apply ContinuousMap.ext
  intro x
  change (a u • jetEmbedding K f hf) x = jetEmbedding K (a u • f) _ x
  change (a u • f x.1, a u • deriv f x.1, a u • deriv (deriv f) x.1) =
    ((a u • f) x.1, deriv (a u • f) x.1, deriv (deriv (a u • f)) x.1)
  rw [hd, hd₂]
  rfl

theorem cylinderGeneratorJets_apply_embedding (K : ℝ) (a r θ : ℝ → ℝ) (u : ℝ)
    (φ : ℝ → ℂ) (hφ : ContDiff ℝ 2 φ) :
    multiplierOnJets K (cylinderGeneratorJets K a r θ u) (jetEmbedding K φ hφ) =
      jetEmbedding K (generatorSymbol a r θ u * φ) ((contDiff_generatorSymbol a r θ u 2).mul hφ) := by
  rw [multiplierOnJets_apply, cylinderGeneratorJets_eq_embedding, jetEmbedding_mul]

/-- The fixed-test weak evolution on an interval, retaining the prescribed endpoint
traces. It suffices to test with smooth functions supported in the chosen compact
frequency interval. -/
def SatisfiesFixedJetTests (K : ℝ) (a r θ : ℝ → ℝ) (s t : ℝ)
    (L : ℝ → JetSpace K →L[ℝ] ℂ) : Prop :=
  ∀ u ∈ Icc s t, ∀ (φ : ℝ → ℂ) (hφ : ContDiff ℝ ∞ φ), tsupport φ ⊆ Icc (-K) K →
    let v := jetEmbedding K φ (hφ.of_le (by norm_num))
    L u v = L s v - ∫ b in s..u, L b (multiplierOnJets K (cylinderGeneratorJets K a r θ b) v)

/-- Testing a fixed-test weak evolution against the actual exponential cylinder test. -/
theorem cylinder_backward_jet_pairing {K s t R : ℝ} {a r θ : ℝ → ℝ} (hst : s ≤ t)
    (h : PhaseCoefficients (volume.restrict (Ioc s t)) a r θ R)
    {L : ℝ → JetSpace K →L[ℝ] ℂ}
    (hL_int : IntervalIntegrable
      (fun u => -(L u).comp (multiplierOnJets K (cylinderGeneratorJets K a r θ u))) volume s t)
    (hfixed : SatisfiesFixedJetTests K a r θ s t L)
    (φ : ℝ → ℂ) (hφ : ContDiff ℝ ∞ φ) (hφsup : tsupport φ ⊆ Icc (-K) K) :
    L t (jetEmbedding K φ (hφ.of_le (by norm_num))) =
      L s (jetEmbedding K (evolutionMultiplier (volume.restrict (Ioc s t)) a r θ * φ)
        ((contDiff_evolutionMultiplier h 2).mul (hφ.of_le (by norm_num)))) := by
  let G := cylinderGeneratorJets K a r θ
  let v := jetEmbedding K φ (hφ.of_le (by norm_num))
  let W := backwardJets G t v
  let admitted := fun q : JetSpace K =>
    ∃ (ψ : ℝ → ℂ) (hψ : ContDiff ℝ ∞ ψ), tsupport ψ ⊆ Icc (-K) K ∧
      q = jetEmbedding K ψ (hψ.of_le (by norm_num))
  have hG : IntervalIntegrable G volume s t := intervalIntegrable_cylinderGeneratorJets hst h K
  have hW (u : ℝ) (hu : u ∈ uIcc s t) :
      admitted (W u) ∧ admitted (multiplierOnJets K (G u) (W u)) := by
    have hu' : u ∈ Icc s t := uIcc_of_le hst ▸ hu
    have hcut := h.restrict_interval hu'.1 le_rfl
    let F := evolutionMultiplier (volume.restrict (Ioc u t)) a r θ * φ
    have hF := (contDiff_evolutionMultiplier hcut ∞).mul hφ
    have hFS : tsupport F ⊆ Icc (-K) K := tsupport_mul_subset_right.trans hφsup
    have hjet : W u = jetEmbedding K F (hF.of_le (by norm_num)) :=
      backwardJets_eq_cylinderMultiplier hu'.2 hcut K φ _
    refine ⟨⟨F, hF, hFS, hjet⟩, generatorSymbol a r θ u * F,
      (contDiff_generatorSymbol a r θ u ∞).mul hF, tsupport_mul_subset_right.trans hFS, ?_⟩
    rw [hjet, cylinderGeneratorJets_apply_embedding]
  have hStatic : ∀ u ∈ uIcc s t, ∀ q, admitted q →
      L u q = L s q - ∫ b in s..u, L b (multiplierOnJets K (G b) q) := by
    intro u hu q hq
    obtain ⟨ψ, hψ, hψsup, rfl⟩ := hq
    exact hfixed u (uIcc_of_le hst ▸ hu) ψ hψ hψsup
  have hpair := backward_pairing_of_integral_equations (admissible := admitted) hL_int
    (intervalIntegrable_mul_backwardJets v hG) hStatic hW (backwardJets_integral_eq v hG) t right_mem_uIcc
  change L t (backwardJets G t v t) = L s (backwardJets G t v s) at hpair
  rw [backwardJets_terminal G t v] at hpair
  have hStart := backwardJets_eq_cylinderMultiplier hst h K φ (hφ.of_le (by norm_num))
  change backwardJets G t v s = _ at hStart
  rw [hStart] at hpair
  exact hpair

end DropFormation.Manuscript.AppD.Lemma01WeakJets
