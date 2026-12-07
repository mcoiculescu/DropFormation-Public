import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
import Mathlib.MeasureTheory.Group.Measure

/-!
Continuity of inward translations in the density argument of Lemma A.3.
The estimates can be applied separately to a field and its weak gradient
after their zero extensions have been placed in the whole-space L² spaces.
-/

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace DropFormation.Manuscript.AppA.Lemma03Translation

variable {G F : Type*} [NormedAddCommGroup G] [NormedAddCommGroup F]

private def translation (t : G) : C(G, G) :=
  ⟨fun x => x + t, continuous_id.add continuous_const⟩

private theorem continuous_translation : Continuous (translation : G → C(G, G)) :=
  ContinuousMap.continuous_of_continuous_uncurry _ (continuous_snd.add continuous_fst)

variable [MeasurableSpace G] [BorelSpace G]
variable (μ : Measure G) [μ.IsAddRightInvariant] {p : ℝ≥0∞}

/-- Translation of the argument as a map on whole-space Lᵖ. -/
noncomputable def translateLp (t : G) (u : Lp F p μ) : Lp F p μ :=
  Lp.compMeasurePreserving (fun x => x + t) (measurePreserving_add_right μ t) u

@[simp] theorem translateLp_zero (u : Lp F p μ) : translateLp μ 0 u = u := by
  have h : (fun x : G => x + 0) = id := funext add_zero
  simp only [translateLp, h, Lp.compMeasurePreserving_id_apply]

variable [μ.InnerRegularCompactLTTop] [IsLocallyFiniteMeasure μ] [Fact (1 ≤ p)]

theorem continuous_translateLp (hp : p ≠ ∞) (u : Lp F p μ) :
    Continuous (fun t : G => translateLp μ t u) :=
  (continuous_const (y := u)).compMeasurePreservingLp continuous_translation
    (measurePreserving_add_right μ) hp

theorem tendsto_eLpNorm_translate_sub (hp : p ≠ ∞) {f : G → F} (hf : MemLp f p μ) :
    Tendsto (fun t : G => eLpNorm (fun x => f (x + t) - f x) p μ) (𝓝 0) (𝓝 0) := by
  have hShift (t : G) : MemLp (fun x => f (x + t)) p μ :=
    hf.comp_measurePreserving (measurePreserving_add_right μ t)
  have h : Tendsto (fun t : G => translateLp μ t (hf.toLp f)) (𝓝 0) (𝓝 (hf.toLp f)) := by
    simpa only [translateLp_zero] using (continuous_translateLp μ hp (hf.toLp f)).tendsto (0 : G)
  refine (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' (fun t x => f (x + t)) hShift f hf).1 ?_
  simpa only [translateLp, Lp.toLp_compMeasurePreserving, Function.comp_def] using h

/-- The one-sided limit along any fixed inward direction. -/
theorem tendsto_eLpNorm_inward_sub [NormedSpace ℝ G] (hp : p ≠ ∞)
    {f : G → F} (hf : MemLp f p μ) (e : G) :
    Tendsto (fun s : ℝ => eLpNorm (fun x => f (x + s • e) - f x) p μ)
      (𝓝[>] 0) (𝓝 0) := by
  have hc : Continuous (fun s : ℝ => s • e) := continuous_id.smul continuous_const
  have h : Tendsto (fun s : ℝ => s • e) (𝓝 0) (𝓝 0) := by
    simpa only [zero_smul] using hc.tendsto 0
  exact ((tendsto_eLpNorm_translate_sub μ hp hf).comp h).mono_left nhdsWithin_le_nhds

end DropFormation.Manuscript.AppA.Lemma03Translation
