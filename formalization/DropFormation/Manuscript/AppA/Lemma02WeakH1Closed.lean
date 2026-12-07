import DropFormation.Manuscript.AppA.Lemma03PhysicalH1
import DropFormation.Definitions.Geometry
import Mathlib.Analysis.Normed.Operator.Prod
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.Topology.Sequences

/-!
# Completeness of the weak derivative graph

The weak derivative graph is closed in the product of the two L² spaces by
passing to the limit in the distribution tests.
-/

namespace DropFormation.Manuscript.AppA.Lemma02WeakH1Closed

open Filter MeasureTheory Set
open Lemma03PhysicalH1 Lemma03WeakClosure
open scoped Topology

variable {G F : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [MeasurableSpace G]
  [OpensMeasurableSpace G] [NormedAddCommGroup F] [NormedSpace ℝ F]

set_option maxHeartbeats 500000 in
theorem isClosed_weakH1Jets (μ : Measure G) [IsFiniteMeasureOnCompacts μ] (Ω : Set G) :
    IsClosed (weakH1Jets (F := F) μ Ω : Set
      (Lp F 2 (μ.restrict Ω) × Lp (G →L[ℝ] F) 2 (μ.restrict Ω))) := by
  apply IsSeqClosed.isClosed
  intro w j hw hlim
  have hWeak (n : ℕ) : Lemma03LocalMollify.WeakDerivative μ Ω (w n).1 (w n).2 := hw n
  exact weakDerivative_of_tendsto_L2 (Lp.memLp j.1) (Lp.memLp j.2)
    (fun n => Lp.memLp (w n).1) (fun n => Lp.memLp (w n).2) hWeak
    ((Lp.tendsto_Lp_iff_tendsto_eLpNorm' (fun n => (w n).1) j.1).mp
      (continuous_fst.continuousAt.tendsto.comp hlim))
    ((Lp.tendsto_Lp_iff_tendsto_eLpNorm' (fun n => (w n).2) j.2).mp
      (continuous_snd.continuousAt.tendsto.comp hlim))

instance completeSpace_weakH1Jets [CompleteSpace F] (μ : Measure G)
    [IsFiniteMeasureOnCompacts μ] (Ω : Set G) : CompleteSpace (weakH1Jets (F := F) μ Ω) :=
  (isClosed_weakH1Jets (F := F) μ Ω).isComplete.completeSpace_coe

noncomputable abbrev VelocityLp (Ω : Set Cartesian) := Lp Cartesian 2 (volume.restrict Ω)

noncomputable abbrev VelocityJets (Ω : Set Cartesian) := weakH1Jets (F := Cartesian) volume Ω

/-- The L² part of a physical weak H¹ velocity jet. -/
noncomputable def velocityProjection (Ω : Set Cartesian) : VelocityJets Ω →L[ℝ] VelocityLp Ω :=
  (ContinuousLinearMap.fst ℝ (VelocityLp Ω)
    (Lp (Cartesian →L[ℝ] Cartesian) 2 (volume.restrict Ω))).domRestrict (weakH1Jets volume Ω)

end DropFormation.Manuscript.AppA.Lemma02WeakH1Closed
