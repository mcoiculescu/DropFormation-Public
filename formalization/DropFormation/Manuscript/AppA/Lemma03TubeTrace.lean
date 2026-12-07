import DropFormation.Manuscript.AppA.Lemma03AffineTransport
import DropFormation.Manuscript.AppA.Lemma03EndExtension
import DropFormation.Manuscript.AppA.Lemma03WeakGraphTrace

/-!
Application of the graph trace to periodic tube charts that cross the
ends of the cut period.
-/

open MeasureTheory Set
open scoped ENNReal

namespace DropFormation.Manuscript.AppA.Lemma03TubeTrace

open Lemma03AffineTransport Lemma03EndExtension Lemma03GraphChart Lemma03GraphTransport
open Lemma03LocalMollify Lemma03SurfaceTrace Lemma03TraceCompletion Lemma03WeakCutoff
open Lemma03WeakGraphTrace

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

/-- The periodic weak pair extends across the two cuts, so its localization
in a physical Cartesian graph chart has bounded surface trace. -/
theorem periodic_cutoff_trace_sq_le {L : ℝ} {h : AddCircle L → ℝ} (hh : Continuous h)
    {u : PeriodicSpace L → F} {D : PeriodicSpace L → Cartesian →L[ℝ] F}
    (hWeak : WeakDerivative volume (liftedTube h) (liftField L u) (liftField L D))
    (hu : MemLp (liftField L u) 2 (volume.restrict (fundamentalTube h)))
    (hD : MemLp (liftField L D) 2 (volume.restrict (fundamentalTube h)))
    (B : (Transverse × ℝ) ≃L[ℝ] Cartesian) (b : Cartesian)
    (hμ : MeasurePreserving (affineChart B b)
      ((volume : Measure Transverse).prod (volume : Measure ℝ)) (volume : Measure Cartesian))
    {g : Transverse → ℝ} (hg : ContDiff ℝ 1 g)
    {R M : ℝ} (hR : 0 ≤ R) (hM0 : 0 ≤ M) (hM : ∀ x, ‖fderiv ℝ g x‖ ≤ M)
    {P : Set (Transverse × ℝ)} (hP : IsOpen P) (hPb : Bornology.IsBounded P)
    (hPinner : ∀ x ∈ P, x.2 < g x.1 + R)
    (hChart : graphPatch g P =
      P ∩ (affineChart B b) ⁻¹' endExtendedTube h)
    {χ : (Transverse × ℝ) → ℝ} (hχ : ContDiff ℝ (⊤ : ℕ∞) χ) (hχc : HasCompactSupport χ)
    (hχP : tsupport χ ⊆ P) :
    let v := liftField L u ∘ affineChart B b
    let E := affinePullbackDerivative B b (liftField L D)
    let U := (graphPatch g P).indicator (fun x => χ x • v x)
    let J := (graphPatch g P).indicator (cutoffDerivative χ v E)
    let μ := (volume : Measure Transverse)
    let σ := (μ.prod volume).restrict (graphCollar g R)
    ∃ hU : MemLp U 2 σ, ∃ hJ : MemLp J 2 σ,
    ∃ hj : graphPullbackJet hg.continuous.measurable μ R (hg.continuous_fderiv (by simp))
        hM hU hJ ∈ collarCompletion (F := F) μ R,
      ‖surfaceTrace μ (fderiv ℝ g) hM0 hM hR ⟨_, hj⟩‖ ^ 2 ≤
        2 * Real.sqrt (1 + M ^ 2) * ‖hU.toLp U‖ * ((1 + M) * ‖hJ.toLp J‖) := by
  obtain ⟨hWeak', hu', hD'⟩ := periodicWeakPair_endExtension hWeak hu hD
  let Φ := affineChart B b
  have hΩ : MeasurableSet (endExtendedTube h) := (isOpen_endExtendedTube hh).measurableSet
  have hV : graphPatch g P ⊆ Φ ⁻¹' endExtendedTube h := by
    rw [hChart]
    exact inter_subset_right
  have hVWeak := weakDerivative_restrict hV (weakDerivative_affinePullback B b hμ hΩ hWeak')
  have hVmem := (memLp_affinePullback B b hμ hΩ hu').mono_measure (Measure.restrict_mono_set _ hV)
  have hJmem :=
    (memLp_affinePullbackDerivative B b hμ hΩ hD').mono_measure (Measure.restrict_mono_set _ hV)
  exact cutoff_trace_sq_le volume hg hR hM0 hM hP hPb hPinner hχ hχc hχP hVWeak hVmem hJmem

end DropFormation.Manuscript.AppA.Lemma03TubeTrace
