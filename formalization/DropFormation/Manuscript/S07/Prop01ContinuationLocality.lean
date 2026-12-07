import DropFormation.Definitions.Evolution
import Mathlib.Analysis.Calculus.TangentCone.Real

/-!
# Local time regularity for continuation in Proposition 7.1

The little Hölder profiles on overlapping time neighborhoods agree by
pointwise evaluation. On a time domain admitting unique derivatives, the
derivatives of these profiles agree on the same neighborhoods.
-/

namespace DropFormation.Manuscript.S07.Prop01ContinuationLocality

open Filter Set
open scoped Topology

private theorem littleHolder_ext {L α : ℝ} {k : ℕ} {f g : LittleHolder L k α}
    (heq : (fun z ↦ f z) = (fun z ↦ g z)) : f = g :=
  Subtype.ext (Subtype.ext heq)

theorem hasGraphTimeRegularity_of_local {L : ℝ} [Fact (0 < L)] {times : Set ℝ} {α : ℝ}
    {h : ℝ → AddCircle L → ℝ} (hdiff : UniqueDiffOn ℝ times)
    (hlocal : ∀ t ∈ times, ∃ s : Set ℝ,
      s ⊆ times ∧ s ∈ 𝓝[times] t ∧ HasGraphTimeRegularity s α h) :
    HasGraphTimeRegularity times α h := by
  classical
  choose S hsub hnhds hreg using fun x : times ↦ hlocal x x.property
  unfold HasGraphTimeRegularity at hreg
  choose v₃ v₂ d₂ hc₃ hc₂ hcd₂ hvalues hderiv using hreg
  let V₃ (t : ℝ) := if ht : t ∈ times then v₃ ⟨t, ht⟩ t else 0
  let V₂ (t : ℝ) := if ht : t ∈ times then v₂ ⟨t, ht⟩ t else 0
  have hcenter (x : times) : (x : ℝ) ∈ S x :=
    mem_of_mem_nhdsWithin x.property (hnhds x)
  have hgraph : ∀ t ∈ times, (fun z ↦ V₃ t z) = h t ∧ (fun z ↦ V₂ t z) = h t := by
    intro t ht
    simpa only [V₃, V₂, dite_eq_left ht] using hvalues ⟨t, ht⟩ t (hcenter ⟨t, ht⟩)
  have heq₃ (x : times) : EqOn V₃ (v₃ x) (S x) := by
    intro t ht
    exact littleHolder_ext ((hgraph t (hsub x ht)).1.trans (hvalues x t ht).1.symm)
  have heq₂ (x : times) : EqOn V₂ (v₂ x) (S x) := by
    intro t ht
    exact littleHolder_ext ((hgraph t (hsub x ht)).2.trans (hvalues x t ht).2.symm)
  have hlocalDeriv (x : times) {t : ℝ} (ht : t ∈ times) (hs : S x ∈ 𝓝[times] t) :
      HasDerivWithinAt V₂ (d₂ x t) times t := by
    have hts := mem_of_mem_nhdsWithin ht hs
    exact ((hderiv x t hts).congr_of_mem (heq₂ x) hts).mono_of_mem_nhdsWithin hs
  refine ⟨V₃, V₂, derivWithin V₂ times, ?_, ?_, ?_, hgraph, ?_⟩
  · intro t ht
    let x : times := ⟨t, ht⟩
    exact ((hc₃ x t (hcenter x)).congr (heq₃ x) (heq₃ x (hcenter x))).mono_of_mem_nhdsWithin
      (hnhds x)
  · intro t ht
    let x : times := ⟨t, ht⟩
    exact ((hc₂ x t (hcenter x)).congr (heq₂ x) (heq₂ x (hcenter x))).mono_of_mem_nhdsWithin
      (hnhds x)
  · intro t ht
    let x : times := ⟨t, ht⟩
    have hnear : ∀ᶠ y in 𝓝[times] t, S x ∈ 𝓝[times] y :=
      eventually_mem_nhdsWithin_iff.mpr (hnhds x)
    have hdeq : derivWithin V₂ times =ᶠ[𝓝[times] t] d₂ x := by
      filter_upwards [eventually_mem_nhdsWithin, hnear] with y hy hsy
      exact (hlocalDeriv x hy hsy).derivWithin (hdiff y hy)
    have hdCont : ContinuousWithinAt (d₂ x) times t :=
      (hcd₂ x t (hcenter x)).mono_of_mem_nhdsWithin (hnhds x)
    exact hdCont.congr_of_eventuallyEq_of_mem hdeq ht
  · intro t ht
    exact (hlocalDeriv ⟨t, ht⟩ ht (hnhds ⟨t, ht⟩)).differentiableWithinAt.hasDerivWithinAt

theorem kinematicOn_of_local {L : ℝ} {times : Set ℝ} {h : ℝ → AddCircle L → ℝ}
    {u : ℝ → Velocity L}
    (hlocal : ∀ t ∈ times, ∃ s : Set ℝ, s ∈ 𝓝[times] t ∧ KinematicOn s h u) :
    KinematicOn times h u := by
  intro t ht z
  obtain ⟨s, hs, hkin⟩ := hlocal t ht
  exact (hkin t (mem_of_mem_nhdsWithin ht hs) z).mono_of_mem_nhdsWithin hs

theorem hasGraphTimeRegularity_congr_graph {L : ℝ} [Fact (0 < L)] {times : Set ℝ} {α : ℝ}
    {h g : ℝ → AddCircle L → ℝ} (hreg : HasGraphTimeRegularity times α h)
    (heq : EqOn g h times) : HasGraphTimeRegularity times α g := by
  obtain ⟨v₃, v₂, d₂, hc₃, hc₂, hd₂, hval, hder⟩ := hreg
  refine ⟨v₃, v₂, d₂, hc₃, hc₂, hd₂, ?_, hder⟩
  intro t ht
  rw [heq ht]
  exact hval t ht

theorem kinematicOn_congr_graph {L : ℝ} {times : Set ℝ} {h g : ℝ → AddCircle L → ℝ}
    {u : ℝ → Velocity L} (hkin : KinematicOn times h u) (heq : EqOn g h times) :
    KinematicOn times g u := by
  intro t ht z
  rw [heq ht]
  exact (hkin t ht z).congr_of_mem (fun τ hτ ↦ by rw [heq hτ]) ht

/-- Local positive evolutions on relative time neighborhoods determine a
positive evolution on the whole interval. Each instantaneous field can be
taken from a witness at its own time. -/
theorem isPositiveStokesEvolution_of_local {L : ℝ} [Fact (0 < L)] {η γ α T : ℝ}
    {h₀ : AddCircle L → ℝ} {h : ℝ → AddCircle L → ℝ} (hinit : h 0 = h₀)
    (hlocal : ∀ t ∈ Ico 0 T, ∃ s : Set ℝ,
      s ⊆ Ico 0 T ∧ s ∈ 𝓝[Ico 0 T] t ∧
      (∀ τ ∈ s, ∀ z, 0 < h τ z) ∧ HasGraphTimeRegularity s α h ∧
      ∃ (u : ℝ → Velocity L) (p : ℝ → Pressure L),
        (∀ τ ∈ s, ClassicalStokes η γ (h τ) (u τ) (p τ)) ∧ KinematicOn s h u) :
    IsPositiveStokesEvolution η γ α T h₀ h := by
  classical
  choose S hsub hnhds hpos hreg u p hstokes hkin using fun x : Ico 0 T ↦ hlocal x x.property
  have hcenter (x : Ico 0 T) : (x : ℝ) ∈ S x :=
    mem_of_mem_nhdsWithin x.property (hnhds x)
  let U (t : ℝ) := if ht : t ∈ Ico 0 T then u ⟨t, ht⟩ t else 0
  let P (t : ℝ) := if ht : t ∈ Ico 0 T then p ⟨t, ht⟩ t else 0
  refine ⟨hinit, ?_, ?_, U, P, ?_, ?_⟩
  · intro t ht z
    exact hpos ⟨t, ht⟩ t (hcenter ⟨t, ht⟩) z
  · exact hasGraphTimeRegularity_of_local (uniqueDiffOn_Ico 0 T)
      (fun t ht ↦ ⟨S ⟨t, ht⟩, hsub ⟨t, ht⟩, hnhds ⟨t, ht⟩, hreg ⟨t, ht⟩⟩)
  · intro t ht
    simpa only [U, P, dite_eq_left ht] using hstokes ⟨t, ht⟩ t (hcenter ⟨t, ht⟩)
  · intro t ht z
    simpa only [U, dite_eq_left ht] using
      (hkin ⟨t, ht⟩ t (hcenter ⟨t, ht⟩) z).mono_of_mem_nhdsWithin (hnhds ⟨t, ht⟩)

end DropFormation.Manuscript.S07.Prop01ContinuationLocality
