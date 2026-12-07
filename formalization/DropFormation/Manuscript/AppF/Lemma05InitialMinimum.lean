import DropFormation.Manuscript.AppF.Lemma05OneSided
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Persistence of the minimum on a one-sided time interval

The positive height gap on the compact period localizes all minima.
Positive local curvature gives uniqueness on the evolution interval.
The moving secant formula then differentiates the critical label at the
initial time within the time interval.
-/

namespace DropFormation.Manuscript.AppF.Lemma05Minimizer

open Filter Set
open scoped Topology

/-- The exact minimum persists at a time boundary and obeys the
one-sided implicit derivative on the original time set. -/
theorem exists_hasDerivWithinAt_minimizingLabel {H : ℝ → ℝ → ℝ} {t₀ s₀ d : ℝ}
    {times K : Set ℝ} (ht₀ : t₀ ∈ times) (hK : IsCompact K) (hs₀ : s₀ ∈ interior K)
    (hFibre : ∀ t ∈ times, ContinuousOn (H t) K)
    (hStrict : ∀ s ∈ K, s ≠ s₀ → H t₀ s₀ < H t₀ s)
    (hUnif : TendstoUniformlyOn H (H t₀) (𝓝[times] t₀) K)
    (hTime : HasDerivWithinAt (fun t => labelSlope H t s₀) d times t₀)
    (hSpace : ∀ t ∈ times, Differentiable ℝ (labelSlope H t))
    (hJoint : ContinuousWithinAt (fun p : ℝ × ℝ => labelCurvature H p.1 p.2)
      (times ×ˢ univ) (t₀, s₀))
    (hCurv : 0 < labelCurvature H t₀ s₀) :
    ∃ s : ℝ → ℝ, s t₀ = s₀ ∧ ContinuousWithinAt s times t₀ ∧
      (∀ᶠ t in 𝓝[times] t₀, s t ∈ interior K ∧ IsMinOn (H t) K (s t) ∧
        ∀ x ∈ K, IsMinOn (H t) K x → x = s t) ∧
      HasDerivWithinAt s (-(d / labelCurvature H t₀ s₀)) times t₀ := by
  classical
  have hsK := interior_subset hs₀
  have hExists (t : ℝ) (ht : t ∈ times) : ∃ x ∈ K, IsMinOn (H t) K x :=
    hK.exists_isMinOn ⟨s₀, hsK⟩ (hFibre t ht)
  let s (t : ℝ) := if ht : t ∈ times then (hExists t ht).choose else s₀
  have hs (t : ℝ) (ht : t ∈ times) : s t ∈ K ∧ IsMinOn (H t) K (s t) := by
    simpa only [s, dite_eq_left ht] using (hExists t ht).choose_spec
  have hBase : s t₀ = s₀ := by
    by_contra h
    exact ((hs t₀ ht₀).2 hsK).not_gt (hStrict (s t₀) (hs t₀ ht₀).1 h)
  have hNear (V : Set ℝ) (hV : IsOpen V) (hsV : s₀ ∈ V) :
      ∀ᶠ t in 𝓝[times] t₀, ∀ x ∈ K, IsMinOn (H t) K x → x ∈ V := by
    obtain ⟨b, hb, hGap⟩ := (hK.diff hV).exists_forall_le' ((hFibre t₀ ht₀).mono sdiff_subset)
      (fun x hx => hStrict x hx.1 (fun h => hx.2 (h.symm ▸ hsV)))
    let ε := (b - H t₀ s₀) / 3
    have hε : 0 < ε := by dsimp [ε]; linarith
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp hUnif ε hε] with t hClose x hx hxMin
    by_contra hxV
    have hxGap := hGap x ⟨hx, hxV⟩
    have hAtMin : H t x ≤ H t s₀ := hxMin hsK
    have hX := hClose x hx
    have hS := hClose s₀ hsK
    simp only [Real.dist_eq, abs_lt] at hX hS
    dsimp [ε] at hX hS
    linarith
  have hsCont : ContinuousWithinAt s times t₀ := by
    change Tendsto s (𝓝[times] t₀) (𝓝 (s t₀))
    rw [hBase]
    intro V hV
    obtain ⟨W, hWV, hOpen, hsW⟩ := mem_nhds_iff.mp hV
    change ∀ᶠ t in 𝓝[times] t₀, s t ∈ V
    filter_upwards [hNear W hOpen hsW, self_mem_nhdsWithin] with t hMin ht
    exact hWV (hMin (s t) (hs t ht).1 (hs t ht).2)
  have hPos : {p : ℝ × ℝ | 0 < labelCurvature H p.1 p.2} ∈ 𝓝[times ×ˢ univ] (t₀, s₀) :=
    hJoint (Ioi_mem_nhds hCurv)
  obtain ⟨U, hU, V, hV, hUV⟩ := mem_nhdsWithin_prod_iff.mp hPos
  rw [nhdsWithin_univ] at hV
  obtain ⟨a, b, hsAB, hAB⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    (inter_mem hV (isOpen_interior.mem_nhds hs₀))
  have hLocation := hNear (Ioo a b) isOpen_Ioo hsAB
  have hUnique : ∀ᶠ t in 𝓝[times] t₀, s t ∈ interior K ∧ IsMinOn (H t) K (s t) ∧
      ∀ x ∈ K, IsMinOn (H t) K x → x = s t := by
    filter_upwards [hU, self_mem_nhdsWithin, hLocation] with t htU ht hClose
    have hSlope : StrictMonoOn (labelSlope H t) (Ioo a b) :=
      strictMonoOn_of_deriv_pos (convex_Ioo a b) (hSpace t ht).continuous.continuousOn
        (fun x hx => hUV (show (t, x) ∈ U ×ˢ V from ⟨htU, (hAB (interior_subset hx)).1⟩))
    have hMin (x : ℝ) (hx : x ∈ K) (hxMin : IsMinOn (H t) K x) : labelSlope H t x = 0 :=
      (hxMin.isLocalMin (mem_interior_iff_mem_nhds.mp (hAB (hClose x hx hxMin)).2)).deriv_eq_zero
    obtain ⟨hsk, hsm⟩ := hs t ht
    have hsAB' := hClose (s t) hsk hsm
    refine ⟨(hAB hsAB').2, hsm, fun x hx hxMin => ?_⟩
    exact hSlope.injOn (hClose x hx hxMin) hsAB' ((hMin x hx hxMin).trans (hMin (s t) hsk hsm).symm)
  have hRoots : ∀ᶠ t in 𝓝[times] t₀, labelSlope H t (s t) = 0 := by
    filter_upwards [hUnique] with t ht
    exact (ht.2.1.isLocalMin (mem_interior_iff_mem_nhds.mp ht.1)).deriv_eq_zero
  have hRoot₀ : labelSlope H t₀ (s t₀) = 0 := by
    have hsInterior : s t₀ ∈ interior K := hBase.symm ▸ hs₀
    exact ((hs t₀ ht₀).2.isLocalMin (mem_interior_iff_mem_nhds.mp hsInterior)).deriv_eq_zero
  have hDiff : ∀ᶠ t in 𝓝[times] t₀, Differentiable ℝ (labelSlope H t) := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact hSpace t ht
  have hDeriv := hasDerivWithinAt_criticalLabel hsCont hRoots hRoot₀
    (by simpa only [hBase] using hTime) hDiff
    (by simpa only [hBase] using hJoint) (by simpa only [hBase] using hCurv)
  exact ⟨s, hBase, hsCont, hUnique, by simpa only [hBase] using hDeriv⟩

end DropFormation.Manuscript.AppF.Lemma05Minimizer
