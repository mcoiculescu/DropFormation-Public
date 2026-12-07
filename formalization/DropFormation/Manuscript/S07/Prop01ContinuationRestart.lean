import DropFormation.Manuscript.S07.Prop01ContinuationCompact
import DropFormation.Manuscript.S07.Prop01ContinuationMaximal
import Mathlib.Tactic.Linarith

/-!
# Restart and compact continuation in Proposition 7.1

Starting a local evolution strictly before the old endpoint creates an
overlap. Uniqueness identifies the two graphs there, and relative time
neighborhoods supply their regularity and equation at every point of the
extended interval. Compactness gives a common local lifetime for the
restart data.
-/

namespace DropFormation.Manuscript.S07.Prop01ContinuationRestart

open Filter Set
open scoped Topology
open Prop01ContinuationCompact Prop01ContinuationLocality Prop01ContinuationMaximal

/-- A restart whose lifespan exceeds the old time remaining gives a
positive extension that agrees with the old graph on its whole interval. -/
theorem splice_positiveStokesEvolution {L : ℝ} [Fact (0 < L)] {η γ α T t₀ S : ℝ}
    {h₀ : AddCircle L → ℝ} {h f : ℝ → AddCircle L → ℝ}
    (hUnique : PositiveStokesOverlapUnique (L := L) η γ α)
    (he : IsPositiveStokesEvolution η γ α T h₀ h) (ht₀ : t₀ ∈ Ico 0 T)
    (hf : IsPositiveStokesEvolution η γ α S (h t₀) f)
    (hLong : T < t₀ + S) :
    ∃ g, IsPositiveStokesEvolution η γ α (t₀ + S) h₀ g ∧ EqOn g h (Ico 0 T) := by
  let g (t : ℝ) := if t < t₀ then h t else f (t - t₀)
  have hOverlap := hUnique hf (he.restart ht₀)
  have hOld : EqOn g h (Ico 0 T) := by
    intro t ht
    by_cases hbefore : t < t₀
    · simp only [g, ite_eq_left hbefore]
    · have hTail : t - t₀ ∈ Ico 0 (min S (T - t₀)) :=
        ⟨sub_nonneg.mpr (le_of_not_gt hbefore),
          lt_min (by linarith [ht.2, hLong]) (sub_lt_sub_right ht.2 _)⟩
      simpa only [g, ite_eq_right hbefore, sub_add_cancel] using hOverlap hTail
  have hInit : g 0 = h₀ := (hOld ⟨le_rfl, ht₀.1.trans_lt ht₀.2⟩).trans he.1
  refine ⟨g, isPositiveStokesEvolution_of_local hInit ?_, hOld⟩
  intro t ht
  by_cases hbefore : t < T
  · let U := Ico (0 : ℝ) (t₀ + S) ∩ Iio T
    have hsub : U ⊆ Ico 0 T := fun _ hτ ↦ ⟨hτ.1.1, hτ.2⟩
    have hnear : U ∈ 𝓝[Ico 0 (t₀ + S)] t :=
      inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (Iio_mem_nhds hbefore))
    have hEq : EqOn g h U := hOld.mono hsub
    obtain ⟨_, hpos, hreg, u, p, hstokes, hkin⟩ := he
    refine ⟨U, inter_subset_left, hnear, ?_, hasGraphTimeRegularity_congr_graph
      (hreg.mono hsub) hEq, u, p, ?_, kinematicOn_congr_graph (hkin.mono hsub) hEq⟩
    · intro τ hτ z
      rw [hEq hτ]
      exact hpos τ (hsub hτ) z
    · intro τ hτ
      rw [hEq hτ]
      exact hstokes τ (hsub hτ)
  · let U := Ico (0 : ℝ) (t₀ + S) ∩ Ici t₀
    have htLater : t₀ < t := ht₀.2.trans_le (le_of_not_gt hbefore)
    have hnear : U ∈ 𝓝[Ico 0 (t₀ + S)] t :=
      inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (Ici_mem_nhds htLater))
    have hmap : MapsTo (fun τ : ℝ ↦ τ + -t₀) U (Ico 0 S) := by
      intro τ hτ
      have hτLo : t₀ ≤ τ := hτ.2
      have hτHi : τ < t₀ + S := hτ.1.2
      exact ⟨by linarith, by linarith⟩
    have hEq : EqOn g (fun τ ↦ f (τ + -t₀)) U := by
      intro τ hτ
      have hτLo : t₀ ≤ τ := hτ.2
      simp only [g, ite_eq_right (not_lt_of_ge hτLo), sub_eq_add_neg]
    obtain ⟨_, hpos, hreg, u, p, hstokes, hkin⟩ := hf
    refine ⟨U, inter_subset_left, hnear, ?_,
      hasGraphTimeRegularity_congr_graph (hreg.comp_add_const (-t₀) hmap) hEq,
      fun τ ↦ u (τ + -t₀), fun τ ↦ p (τ + -t₀), ?_,
      kinematicOn_congr_graph (hkin.comp_add_const (-t₀) hmap) hEq⟩
    · intro τ hτ z
      rw [hEq hτ]
      exact hpos (τ + -t₀) (hmap hτ) z
    · intro τ hτ
      rw [hEq hτ]
      exact hstokes (τ + -t₀) (hmap hτ)

theorem exists_extension_of_eventually_uniform_restart {L : ℝ} [Fact (0 < L)]
    {η γ α T S : ℝ} {h₀ : AddCircle L → ℝ} {h : ℝ → AddCircle L → ℝ}
    (hUnique : PositiveStokesOverlapUnique (L := L) η γ α)
    (hT : 0 < T) (hS : 0 < S) (he : IsPositiveStokesEvolution η γ α T h₀ h)
    (hRestart : ∀ᶠ t in 𝓝[<] T, ∃ f, IsPositiveStokesEvolution η γ α S (h t) f) :
    ∃ T' > T, ∃ g, IsPositiveStokesEvolution η γ α T' h₀ g ∧ EqOn g h (Ico 0 T) := by
  have hLater : ∀ᶠ t in 𝓝[<] T, max 0 (T - S) < t :=
    nhdsWithin_le_nhds (Ioi_mem_nhds (max_lt hT (sub_lt_self T hS)))
  have hBefore : ∀ᶠ t in 𝓝[<] T, t < T := self_mem_nhdsWithin
  obtain ⟨t, ht, hBeforeT, f, hf⟩ := (hLater.and (hBefore.and hRestart)).exists
  have htIco : t ∈ Ico (0 : ℝ) T := ⟨(lt_of_le_of_lt (le_max_left _ _) ht).le, hBeforeT⟩
  have htLong : T < t + S := by
    have htStart := lt_of_le_of_lt (le_max_right (0 : ℝ) (T - S)) ht
    linarith
  exact ⟨t + S, htLong, splice_positiveStokesEvolution hUnique he htIco hf htLong⟩

/-- The terminal tail of a positive evolution continues whenever it stays in
a compact set of data admitting neighborhood-local positive existence. -/
theorem exists_extension_of_eventually_in_compact {L : ℝ} [Fact (0 < L)]
    {η γ α T : ℝ} {K : Set (LittleHolder L 3 α)}
    {h₀ : AddCircle L → ℝ} {h : ℝ → AddCircle L → ℝ}
    (hUnique : PositiveStokesOverlapUnique (L := L) η γ α)
    (hT : 0 < T) (he : IsPositiveStokesEvolution η γ α T h₀ h) (hK : IsCompact K)
    (hLocal : ∀ f ∈ K, ∃ (U : Set (LittleHolder L 3 α)) (S : ℝ),
      IsOpen U ∧ f ∈ U ∧ 0 < S ∧
      ∀ g ∈ K ∩ U, ∃ w, IsPositiveStokesEvolution η γ α S (fun z ↦ g z) w)
    (hTail : ∀ᶠ t in 𝓝[<] T, ∃ f ∈ K, (fun z ↦ f z) = h t) :
    ∃ T' > T, ∃ g, IsPositiveStokesEvolution η γ α T' h₀ g ∧ EqOn g h (Ico 0 T) := by
  obtain ⟨S, hS, hUniform⟩ := exists_uniform_lifetime_of_isCompact hK hLocal
  refine exists_extension_of_eventually_uniform_restart hUnique hT hS he (hTail.mono ?_)
  intro t ht
  obtain ⟨f, hf, heq⟩ := ht
  rw [← heq]
  exact hUniform f hf

/-- The compact continuation criterion applies to a precompact terminal
family with a common positive lower bound. That bound also holds at every
point of its closure. -/
theorem exists_extension_of_precompact_positive_tail {L : ℝ} [Fact (0 < L)]
    {η γ α T c : ℝ} {K : Set (LittleHolder L 3 α)}
    {h₀ : AddCircle L → ℝ} {h : ℝ → AddCircle L → ℝ}
    (hUnique : PositiveStokesOverlapUnique (L := L) η γ α)
    (hT : 0 < T) (he : IsPositiveStokesEvolution η γ α T h₀ h)
    (hCompact : IsCompact (closure K)) (hc : 0 < c)
    (hLower : ∀ f ∈ K, ∀ z, c ≤ f z)
    (hLocal : ∀ f : LittleHolder L 3 α, (∀ z, 0 < f z) →
      ∃ (U : Set (LittleHolder L 3 α)) (S : ℝ), IsOpen U ∧ f ∈ U ∧ 0 < S ∧
        ∀ g ∈ U, (∀ z, 0 < g z) →
          ∃ w, IsPositiveStokesEvolution η γ α S (fun z ↦ g z) w)
    (hTail : ∀ᶠ t in 𝓝[<] T, ∃ f ∈ K, (fun z ↦ f z) = h t) :
    ∃ T' > T, ∃ g, IsPositiveStokesEvolution η γ α T' h₀ g ∧ EqOn g h (Ico 0 T) := by
  have hPositive (f : LittleHolder L 3 α) (hf : f ∈ closure K) (z : AddCircle L) :
      0 < f z := hc.trans_le (lower_bound_of_mem_closure hLower hf z)
  refine exists_extension_of_eventually_in_compact hUnique hT he hCompact ?_ ?_
  · intro f hf
    obtain ⟨U, S, hU, hfU, hS, hExist⟩ := hLocal f (hPositive f hf)
    exact ⟨U, S, hU, hfU, hS, fun g hg ↦ hExist g hg.2 (hPositive g hg.1)⟩
  · exact hTail.mono fun _ ⟨f, hf, heq⟩ ↦ ⟨f, subset_closure hf, heq⟩

end DropFormation.Manuscript.S07.Prop01ContinuationRestart
