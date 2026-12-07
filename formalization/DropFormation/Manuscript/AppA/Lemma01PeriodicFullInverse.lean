import DropFormation.Manuscript.AppA.Lemma01PeriodicH1Graph
import DropFormation.Manuscript.AppA.Lemma01PeriodicInverse

/-!
# The full divergence inverse on the periodic tube

Subtract the mean from the scalar source and solve with the mean-zero
lift. Restore its mean with the transverse affine field.
-/

namespace DropFormation.Manuscript.AppA.Lemma01PeriodicFullInverse

open Function MeasureTheory Set
open Lemma01JetIdentity Lemma01MeanZeroDensity Lemma01PeriodicGraph Lemma01PeriodicH1Graph
open Lemma01PeriodicInverse Lemma01PeriodicMeanField Lemma01Piola Lemma01ZeroTraceGraph
open scoped ContDiff ENNReal

noncomputable section

variable {L : ℝ} [Fact (0 < L)] {h : AddCircle L → ℝ}

private abbrev tubeMeasure (h : AddCircle L → ℝ) : Measure (PeriodicSpace L) :=
  volume.restrict (tube h)

/-- The scalar source space for the full periodic divergence inverse. -/
abbrev PeriodicSourceLp (h : AddCircle L → ℝ) := Lp ℝ 2 (volume.restrict (tube h))

private theorem gradientTrace_eq_operator_divergence (A : FrobeniusGradient) :
    gradientTrace A = divergenceOf (gradientOperator A) := by
  rw [gradientTrace_apply, divergenceOf_gradientOperator]

theorem periodicDivergence_periodicAffineMeanJet_ae (hc : Continuous h) (c : ℝ) :
    ⇑(periodicDivergence h (periodicAffineMeanJet hc c)) =ᵐ[tubeMeasure h]
      fun _ ↦ c := by
  have hD := gradientTrace.coeFn_compLpL (p := 2) (periodicAffineMeanJet hc c).snd
  filter_upwards [hD, periodicAffineMeanJet_gradientOperator_ae hc c] with x hx hxG
  change (gradientTrace.compLpL 2 (tubeMeasure h) (periodicAffineMeanJet hc c).snd) x = _
  exact hx.trans ((gradientTrace_eq_operator_divergence _).trans
    ((congrArg divergenceOf hxG).trans (divergenceOf_periodicMeanField c)))

/-- The quotient divergence agrees with the operator trace of the
physical derivative on every compact part of the covering tube. -/
theorem liftField_periodicDivergence_ae_compact (hc : Continuous h)
    {K : Set Cartesian} (hK : IsCompact K) (hKU : K ⊆ liftedTube h)
    (w : PeriodicSobolevJet h) :
    liftField L (periodicDivergence h w) =ᵐ[volume.restrict K]
      fun x ↦ divergenceOf (gradientOperator (liftField L w.snd x)) := by
  let hP := quasiMeasurePreserving_periodicProjection_compact hc hK hKU
  have hD := hP.ae_eq_comp (gradientTrace.coeFn_compLpL (p := 2) w.snd)
  filter_upwards [hD] with x hx
  exact hx.trans (gradientTrace_eq_operator_divergence _)

/-- The fixed positive C² periodic tube has a bounded linear divergence
right inverse on the whole scalar L² space. -/
theorem exists_periodic_divergenceLift (hc : Continuous h) (hp : ∀ z, 0 < h z)
    (h₂ : ContDiff ℝ 2 (liftCircle L h)) :
    ∃ B : PeriodicSourceLp h →L[ℝ] periodicH1Graph hc,
      ∀ q, periodicDivergence h (B q) = q := by
  obtain ⟨hFinite, B₀, hB₀⟩ := exists_periodic_meanZeroDivergenceLift hc hp h₂
  let : IsFiniteMeasure (tubeMeasure h) := hFinite
  let μ := l2IntegralCLM (tubeMeasure h)
  let c := ((tubeMeasure h).real univ)⁻¹
  let hQ : MemLp (fun _ : PeriodicSpace L ↦ c) 2 (tubeMeasure h) := memLp_const c
  let q₁ : PeriodicSourceLp h := hQ.toLp (fun _ ↦ c)
  have hq₁ : μ q₁ = 1 := by
    change l2IntegralCLM (tubeMeasure h) q₁ = 1
    rw [l2IntegralCLM_apply, integral_congr_ae hQ.coeFn_toLp, integral_const, smul_eq_mul]
    exact mul_inv_cancel₀ (periodicTubeVolume_pos hc hp).ne'
  let mode := periodicAffineMeanJet hc c
  have hMode : periodicDivergence h mode = q₁ := by
    apply Lp.ext
    exact (periodicDivergence_periodicAffineMeanJet_ae hc c).trans hQ.coeFn_toLp.symm
  let E₀ : μ.ker →L[ℝ] PeriodicSobolevJet h := (periodicZeroTraceGraph hc).subtypeL.comp B₀
  have hE₀ (q : μ.ker) : periodicDivergence h (E₀ q) = q := by
    change periodicDivergence h (B₀ q : PeriodicSobolevJet h) = (q : PeriodicSourceLp h)
    exact hB₀ q
  let E := fullDivergenceLift μ q₁ hq₁ E₀ mode
  have hE (q : PeriodicSourceLp h) : E q ∈ periodicH1Graph hc := by
    unfold E fullDivergenceLift
    change E₀ _ + μ q • mode ∈ periodicH1Graph hc
    apply (periodicH1Graph hc).add_mem
    · exact periodicZeroTraceGraph_le_periodicH1Graph hc (B₀ _).property
    · exact (periodicH1Graph hc).smul_mem (μ q) (periodicAffineMeanJet_mem_periodicH1Graph hc c)
  refine ⟨E.codRestrict (periodicH1Graph hc) hE, ?_⟩
  intro q
  change periodicDivergence h (E q) = q
  exact fullDivergenceLift_rightInverse (periodicDivergence h) μ q₁ hq₁ E₀ hE₀ mode hMode q

end

end DropFormation.Manuscript.AppA.Lemma01PeriodicFullInverse
