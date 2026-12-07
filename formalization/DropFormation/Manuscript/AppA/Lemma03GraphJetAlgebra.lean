import DropFormation.Manuscript.AppA.Lemma03GraphTransport

/-!
Representative independence and linearity of the transported derivative
graph in Lemma A.3.
-/

open Filter MeasureTheory Set

namespace DropFormation.Manuscript.AppA.Lemma03GraphJetAlgebra

open Lemma03GraphChart Lemma03GraphTransport Lemma03TraceCompletion

/-- Almost-everywhere equality on a restricted domain passes to its zero
extensions for the full measure. -/
theorem aeEq_indicator_of_restrict {Y V : Type*} [MeasurableSpace Y] [Zero V]
    {ν : Measure Y} {Ω : Set Y} {u v : Y → V}
    (h : u =ᵐ[ν.restrict Ω] v) : Ω.indicator u =ᵐ[ν] Ω.indicator v := by
  filter_upwards [ae_imp_of_ae_restrict h] with x hx
  by_cases hΩ : x ∈ Ω
  · simpa only [indicator_of_mem hΩ] using hx hΩ
  · simp only [indicator_of_notMem hΩ]

variable {X F : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
variable [NormedAddCommGroup F] [InnerProductSpace ℝ F]
variable [MeasurableSpace X] [OpensMeasurableSpace X] [SecondCountableTopology X]
variable {g : X → ℝ} (hg : Measurable g) (μ : Measure X) [SFinite μ] (L : ℝ)
variable {A : X → X →L[ℝ] ℝ} (hA : Continuous A) {M : ℝ} (hM : ∀ x, ‖A x‖ ≤ M)

theorem graphPullbackJet_congr {u v : (X × ℝ) → F}
    {D E : (X × ℝ) → (X × ℝ) →L[ℝ] F}
    (hu : MemLp u 2 ((μ.prod volume).restrict (graphCollar g L)))
    (hv : MemLp v 2 ((μ.prod volume).restrict (graphCollar g L)))
    (hD : MemLp D 2 ((μ.prod volume).restrict (graphCollar g L)))
    (hE : MemLp E 2 ((μ.prod volume).restrict (graphCollar g L)))
    (huv : u =ᵐ[(μ.prod volume).restrict (graphCollar g L)] v)
    (hDE : D =ᵐ[(μ.prod volume).restrict (graphCollar g L)] E) :
    graphPullbackJet hg μ L hA hM hu hD = graphPullbackJet hg μ L hA hM hv hE := by
  have hpres := (graphShear_collar_measurePreserving μ hg L).quasiMeasurePreserving.tendsto_ae
  apply Prod.ext
  · exact (memLp_graphPullback hg μ L hu).toLp_congr (memLp_graphPullback hg μ L hv)
      (huv.comp_tendsto hpres)
  · exact (memLp_pullbackDerivative hg μ L hA hM hD).toLp_congr
      (memLp_pullbackDerivative hg μ L hA hM hE)
      ((hDE.comp_tendsto hpres).mono fun x hx =>
        congrArg (fun B : (X × ℝ) →L[ℝ] F => B.comp (graphShearDifferential (A x.1))) hx)

set_option maxHeartbeats 1000000 in
theorem graphPullbackJet_add {u v : (X × ℝ) → F}
    {D E : (X × ℝ) → (X × ℝ) →L[ℝ] F}
    (hu : MemLp u 2 ((μ.prod volume).restrict (graphCollar g L)))
    (hv : MemLp v 2 ((μ.prod volume).restrict (graphCollar g L)))
    (hD : MemLp D 2 ((μ.prod volume).restrict (graphCollar g L)))
    (hE : MemLp E 2 ((μ.prod volume).restrict (graphCollar g L))) :
    graphPullbackJet hg μ L (u := u + v) hA hM (hu.add hv) (D := D + E)
      (MemLp.add (f := D) (g := E) hD hE) =
      graphPullbackJet hg μ L hA hM hu hD + graphPullbackJet hg μ L hA hM hv hE := by
  apply Prod.ext
  · exact MemLp.toLp_add (memLp_graphPullback hg μ L hu) (memLp_graphPullback hg μ L hv)
  · have hD' := memLp_pullbackDerivative hg μ L hA hM hD
    have hE' := memLp_pullbackDerivative hg μ L hA hM hE
    have hsum : pullbackDerivative hg A (D + E) =ᵐ[collarVolume μ L]
        pullbackDerivative hg A D + pullbackDerivative hg A E := by
      refine Eventually.of_forall fun x => ?_
      apply ContinuousLinearMap.ext
      intro w
      simp only [pullbackDerivative, Pi.add_apply, add_apply, ContinuousLinearMap.comp_apply]
    have hDE' := memLp_pullbackDerivative hg μ L hA (D := D + E) hM
      (MemLp.add (f := D) (g := E) hD hE)
    change hDE'.toLp (pullbackDerivative hg A (D + E)) =
      hD'.toLp (pullbackDerivative hg A D) + hE'.toLp (pullbackDerivative hg A E)
    apply Lp.ext
    filter_upwards [hDE'.coeFn_toLp, hD'.coeFn_toLp, hE'.coeFn_toLp, hsum,
      Lp.coeFn_add (hD'.toLp (pullbackDerivative hg A D))
        (hE'.toLp (pullbackDerivative hg A E))] with x hDEval hDval hEval hval hLp
    rw [hDEval, hval, hLp]
    simp only [Pi.add_apply, hDval, hEval]

theorem graphPullbackJet_smul (c : ℝ) {u : (X × ℝ) → F}
    {D : (X × ℝ) → (X × ℝ) →L[ℝ] F}
    (hu : MemLp u 2 ((μ.prod volume).restrict (graphCollar g L)))
    (hD : MemLp D 2 ((μ.prod volume).restrict (graphCollar g L))) :
    graphPullbackJet hg μ L hA hM (hu.const_smul c) (hD.const_smul c) =
      c • graphPullbackJet hg μ L hA hM hu hD := by
  apply Prod.ext
  · exact MemLp.toLp_const_smul c (memLp_graphPullback hg μ L hu)
  · have hD' := memLp_pullbackDerivative hg μ L hA hM hD
    have hsmul : pullbackDerivative hg A (c • D) =ᵐ[collarVolume μ L]
        c • pullbackDerivative hg A D := by
      refine Eventually.of_forall fun x => ?_
      apply ContinuousLinearMap.ext
      intro w
      simp only [pullbackDerivative, Pi.smul_apply, smul_apply, ContinuousLinearMap.comp_apply]
    exact ((memLp_pullbackDerivative hg μ L hA hM (hD.const_smul c)).toLp_congr
      (hD'.const_smul c) hsmul).trans (MemLp.toLp_const_smul c hD')

end DropFormation.Manuscript.AppA.Lemma03GraphJetAlgebra
