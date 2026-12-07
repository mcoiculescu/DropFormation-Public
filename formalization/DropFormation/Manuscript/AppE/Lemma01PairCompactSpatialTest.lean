import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic

/-!
# Compact spatial pairings on the time support

Joint continuity on the compact time and spatial supports gives a
continuous spatial pairing and an integrable compact time test.
-/

namespace DropFormation.Manuscript.AppE.Lemma01PairCompactSpatialTest

open Filter MeasureTheory Set Function
open scoped Topology

/-- A spatial field continuous on the support of a compact test gives an
integrable spatial pairing. -/
theorem integrable_compactSpatialPairing_at {I : Set ℝ} {F : ℝ × ℝ → ℂ} {g : ℝ → ℂ}
    (hg : Continuous g) (hgCompact : HasCompactSupport g)
    (hF : ContinuousOn F (I ×ˢ tsupport g)) {t : ℝ} (ht : t ∈ I) :
    Integrable (fun x => g x * F (t, x)) := by
  have hFt : ContinuousOn (fun x => F (t, x)) (tsupport g) :=
    hF.comp (continuous_const.prodMk continuous_id).continuousOn (fun x hx => ⟨ht, hx⟩)
  refine ((hg.continuousOn.mul hFt).integrableOn_compact hgCompact).integrable_of_forall_notMem_eq_zero ?_
  intro x hx
  simp only [Pi.mul_apply, image_eq_zero_of_notMem_tsupport hx, zero_mul]

/-- A compact spatial test pairs continuously with a jointly continuous
field on a compact time set. -/
theorem continuousOn_compactSpatialPairing {I : Set ℝ} {F : ℝ × ℝ → ℂ} {g : ℝ → ℂ}
    (hI : IsCompact I) (hg : Continuous g) (hgCompact : HasCompactSupport g)
    (hF : ContinuousOn F (I ×ˢ tsupport g)) :
    ContinuousOn (fun t => ∫ x, g x * F (t, x)) I := by
  let K := tsupport g
  have hK : IsCompact K := hgCompact
  obtain ⟨B, hB⟩ := (hI.prod hK).exists_bound_of_continuousOn hF
  let C := max 0 B
  have hC : 0 ≤ C := le_max_left _ _
  have hG : Integrable g := hg.integrable_of_hasCompactSupport hgCompact
  intro t ht
  apply tendsto_integral_filter_of_dominated_convergence (fun x => C * ‖g x‖)
  · filter_upwards [self_mem_nhdsWithin] with u hu
    exact (integrable_compactSpatialPairing_at hg hgCompact hF hu).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with u hu
    refine Eventually.of_forall fun x => ?_
    by_cases hx : x ∈ K
    · rw [norm_mul, mul_comm C]
      exact mul_le_mul_of_nonneg_left ((hB (u, x) ⟨hu, hx⟩).trans (le_max_right _ _)) (norm_nonneg _)
    · rw [image_eq_zero_of_notMem_tsupport hx, zero_mul, norm_zero, mul_zero]
  · exact hG.norm.const_mul C
  · refine Eventually.of_forall fun x => ?_
    by_cases hx : x ∈ K
    · have hMap : Tendsto (fun u : ℝ => (u, x)) (𝓝[I] t) (𝓝[I ×ˢ K] (t, x)) := by
        refine tendsto_nhdsWithin_iff.mpr ⟨(continuous_id.prodMk continuous_const).continuousAt.continuousWithinAt, ?_⟩
        exact Filter.eventually_of_mem self_mem_nhdsWithin fun u hu => ⟨hu, hx⟩
      exact ((hF (t, x) ⟨ht, hx⟩).tendsto.comp hMap).const_mul (g x)
    · simpa only [image_eq_zero_of_notMem_tsupport hx, zero_mul] using
        (tendsto_const_nhds : Tendsto (fun _ : ℝ => (0 : ℂ)) (𝓝[I] t) (𝓝 0))

/-- After multiplying by a time test, the spatial pairing is integrable
on the fixed history measure. -/
theorem integrable_compactTimeSpatialPairing {μ : Measure ℝ} [IsFiniteMeasureOnCompacts μ]
    {ψ : ℝ → ℝ} {F : ℝ × ℝ → ℂ} {g : ℝ → ℂ} (hψ : Continuous ψ) (hψc : HasCompactSupport ψ)
    (hg : Continuous g) (hgc : HasCompactSupport g)
    (hF : ContinuousOn F (tsupport ψ ×ˢ tsupport g)) :
    Integrable (fun t => ψ t • (∫ x, g x * F (t, x))) μ := by
  have hCont := continuousOn_compactSpatialPairing hψc hg hgc hF
  refine ((hψ.continuousOn.smul hCont).integrableOn_compact hψc).integrable_of_forall_notMem_eq_zero ?_
  intro t ht
  change ψ t • (∫ x, g x * F (t, x)) = 0
  rw [image_eq_zero_of_notMem_tsupport ht, zero_smul]

end DropFormation.Manuscript.AppE.Lemma01PairCompactSpatialTest
