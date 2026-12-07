import DropFormation.Manuscript.AppA.Lemma03PhysicalH1
import DropFormation.Manuscript.AppA.Lemma03WeakClosure
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.Topology.Sequences

/-!
# Local completeness of velocity and gradient jets

Convergence on a slab in the two `L²` spaces preserves the weak derivative.
The normalized local space retains this property after imposing its
continuous axial-mean constraint.
-/

namespace DropFormation.Manuscript.AppC.Lemma03LocalCompleteness

open Filter MeasureTheory Set
open AppA.Lemma03LocalMollify (WeakDerivative)
open AppA.Lemma03PhysicalH1 (weakH1Jets)
open AppA.Lemma03WeakClosure (weakDerivative_of_tendsto_L2)
open scoped Topology

variable {G F : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
  [MeasurableSpace G] [OpensMeasurableSpace G]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

private abbrev JetPair (μ : Measure G) (Ω : Set G) :=
  Lp F 2 (μ.restrict Ω) × Lp (G →L[ℝ] F) 2 (μ.restrict Ω)

theorem isClosed_weakH1Jets (μ : Measure G) [IsFiniteMeasureOnCompacts μ] (Ω : Set G) :
    IsClosed (weakH1Jets (F := F) μ Ω : Set (JetPair (F := F) μ Ω)) := by
  apply isSeqClosed_iff_isClosed.mp
  intro J u hJ hJu
  change WeakDerivative μ Ω u.1 u.2
  exact weakDerivative_of_tendsto_L2 (Lp.memLp u.1) (Lp.memLp u.2)
    (fun i => Lp.memLp (J i).1) (fun i => Lp.memLp (J i).2) hJ
    ((Lp.tendsto_Lp_iff_tendsto_eLpNorm' (fun i => (J i).1) u.1).mp
      ((continuous_fst.tendsto u).comp hJu))
    ((Lp.tendsto_Lp_iff_tendsto_eLpNorm' (fun i => (J i).2) u.2).mp
      ((continuous_snd.tendsto u).comp hJu))

theorem isClosed_normalizedWeakH1Jets (μ : Measure G) [IsFiniteMeasureOnCompacts μ] (Ω : Set G)
    (mean : (Lp F 2 (μ.restrict Ω) × Lp (G →L[ℝ] F) 2 (μ.restrict Ω)) →L[ℝ] ℝ) :
    IsClosed ((weakH1Jets μ Ω ⊓ mean.ker : Submodule ℝ _) : Set (JetPair (F := F) μ Ω)) :=
  (isClosed_weakH1Jets μ Ω).inter mean.isClosed_ker

theorem completeSpace_normalizedWeakH1Jets [CompleteSpace F]
    (μ : Measure G) [IsFiniteMeasureOnCompacts μ] (Ω : Set G)
    (mean : (Lp F 2 (μ.restrict Ω) × Lp (G →L[ℝ] F) 2 (μ.restrict Ω)) →L[ℝ] ℝ) :
    CompleteSpace (weakH1Jets μ Ω ⊓ mean.ker : Submodule ℝ _) :=
  (isClosed_normalizedWeakH1Jets μ Ω mean).completeSpace_coe

end DropFormation.Manuscript.AppC.Lemma03LocalCompleteness
