import DropFormation.Manuscript.AppA.Lemma03AffineTransport
import DropFormation.Manuscript.AppA.Lemma03EndExtension
import DropFormation.Manuscript.AppA.Lemma03EndReflection
import DropFormation.Manuscript.AppA.Lemma03WeakGraphTrace

/-!
Application of the graph trace at a nonperiodic end of a tube segment,
using even reflection in a finite-volume symmetric end chart.
-/

open MeasureTheory Set
open scoped ENNReal

namespace DropFormation.Manuscript.AppA.Lemma03ReflectedTrace

open Lemma03AffineTransport Lemma03EndExtension Lemma03EndReflection
open Lemma03GraphChart Lemma03GraphTransport Lemma03LocalMollify
open Lemma03SurfaceTrace Lemma03TraceCompletion Lemma03WeakCutoff Lemma03WeakGraphTrace

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

/-- A weak pair on one side of an end face has bounded graph trace after
reflection and localization in a chart of the extended domain. -/
theorem reflected_cutoff_trace_sq_le {A : Set (Transverse × ℝ)} (hA : MeasurableSet A)
    [IsFiniteMeasure (((volume : Measure Transverse).prod volume).restrict A)]
    (hSym : ∀ x, endReflection x ∈ A ↔ x ∈ A)
    {u : Transverse × ℝ → F} {D : Transverse × ℝ → (Transverse × ℝ) →L[ℝ] F}
    (hWeak : WeakDerivative ((volume : Measure Transverse).prod volume) (positiveHalf A) u D)
    (hu : MemLp u 2 (((volume : Measure Transverse).prod volume).restrict (positiveHalf A)))
    (hD : MemLp D 2 (((volume : Measure Transverse).prod volume).restrict (positiveHalf A)))
    (B : (Transverse × ℝ) ≃L[ℝ] (Transverse × ℝ)) (b : Transverse × ℝ)
    (hμ : MeasurePreserving (affineChart B b)
      ((volume : Measure Transverse).prod volume) ((volume : Measure Transverse).prod volume))
    {g : Transverse → ℝ} (hg : ContDiff ℝ 1 g) {R M : ℝ} (hR : 0 ≤ R)
    (hM0 : 0 ≤ M) (hM : ∀ x, ‖fderiv ℝ g x‖ ≤ M)
    {P : Set (Transverse × ℝ)} (hP : IsOpen P) (hPb : Bornology.IsBounded P)
    (hPinner : ∀ x ∈ P, x.2 < g x.1 + R) (hChart : graphPatch g P = P ∩ (affineChart B b) ⁻¹' A)
    {χ : (Transverse × ℝ) → ℝ} (hχ : ContDiff ℝ (⊤ : ℕ∞) χ) (hχc : HasCompactSupport χ)
    (hχP : tsupport χ ⊆ P) :
    let v := evenEndValue u ∘ affineChart B b
    let E := affinePullbackDerivative B b (evenEndDerivative D)
    let U := (graphPatch g P).indicator (fun x => χ x • v x)
    let J := (graphPatch g P).indicator (cutoffDerivative χ v E)
    let μ := (volume : Measure Transverse)
    let σ := (μ.prod volume).restrict (graphCollar g R)
    ∃ hU : MemLp U 2 σ, ∃ hJ : MemLp J 2 σ,
    ∃ hj : graphPullbackJet hg.continuous.measurable μ R (hg.continuous_fderiv (by simp))
        hM hU hJ ∈ collarCompletion (F := F) μ R,
      ‖surfaceTrace μ (fderiv ℝ g) hM0 hM hR ⟨_, hj⟩‖ ^ 2 ≤
        2 * Real.sqrt (1 + M ^ 2) * ‖hU.toLp U‖ * ((1 + M) * ‖hJ.toLp J‖) := by
  have hWeak' := weakDerivative_evenEndPair (volume : Measure Transverse) hA hSym hu hD hWeak
  obtain ⟨hu', hD'⟩ := memLp_evenEndPair (volume : Measure Transverse) hA hSym hu hD
  have hV : graphPatch g P ⊆ (affineChart B b) ⁻¹' A := by
    rw [hChart]
    exact inter_subset_right
  have hVWeak := weakDerivative_restrict hV (weakDerivative_affinePullback B b hμ hA hWeak')
  have hVmem := (memLp_affinePullback B b hμ hA hu').mono_measure (Measure.restrict_mono_set _ hV)
  have hJmem :=
    (memLp_affinePullbackDerivative B b hμ hA hD').mono_measure (Measure.restrict_mono_set _ hV)
  exact cutoff_trace_sq_le volume hg hR hM0 hM hP hPb hPinner hχ hχc hχP hVWeak hVmem hJmem

end DropFormation.Manuscript.AppA.Lemma03ReflectedTrace
