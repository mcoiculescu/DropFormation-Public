import DropFormation.Definitions.Evolution
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Topology.Compactness.Compact

/-!
# Restart times for the smoothing argument

A compact family of profiles with neighborhood-local evaluation intervals
has a common positive evaluation interval. The continuous little Hölder
representative of the graph supplies the compact family near the target time.
-/

namespace DropFormation.Manuscript.S07.Prop01SmoothingLifetime

open Set

/-- A finite subcover gives a common interval for the positive evaluation times. -/
theorem exists_uniform_evaluation_interval {X : Type*} [TopologicalSpace X]
    {K : Set X} {P : X → ℝ → Prop} (hK : IsCompact K)
    (hlocal : ∀ f ∈ K, ∃ (U : Set X) (ℓ : ℝ), IsOpen U ∧ f ∈ U ∧ 0 < ℓ ∧
      ∀ g ∈ K ∩ U, ∀ τ ∈ Ioo 0 ℓ, P g τ) :
    ∃ ℓ : ℝ, 0 < ℓ ∧ ∀ g ∈ K, ∀ τ ∈ Ioo 0 ℓ, P g τ := by
  classical
  choose U lifetime hOpen hCenter hLife hEval using fun f : K ↦ hlocal f f.property
  have hCover : K ⊆ ⋃ f : K, U f :=
    fun f hf ↦ mem_iUnion.mpr ⟨⟨f, hf⟩, hCenter ⟨f, hf⟩⟩
  obtain ⟨indices, hFinite⟩ := hK.elim_finite_subcover U hOpen hCover
  let lifetimes : Finset ℝ := insert 1 (indices.image lifetime)
  have hNonempty : lifetimes.Nonempty := ⟨1, Finset.mem_insert_self _ _⟩
  have hPositive (r : ℝ) (hr : r ∈ lifetimes) : 0 < r := by
    rcases Finset.mem_insert.mp hr with rfl | hr
    · exact zero_lt_one
    · obtain ⟨f, _, rfl⟩ := Finset.mem_image.mp hr
      exact hLife f
  let ℓ := lifetimes.min' hNonempty
  refine ⟨ℓ, hPositive ℓ (lifetimes.min'_mem hNonempty), ?_⟩
  intro g hg τ hτ
  obtain ⟨f, hf, hgU⟩ := mem_iUnion₂.mp (hFinite hg)
  have hMem : lifetime f ∈ lifetimes :=
    Finset.mem_insert_of_mem (Finset.mem_image_of_mem lifetime hf)
  exact hEval f g ⟨hg, hgU⟩ τ ⟨hτ.1, hτ.2.trans_le (lifetimes.min'_le _ hMem)⟩

/-- The evaluation at a positive target time can start strictly earlier in
the same graph. The predicate `P` records the supplied property of the
parameterized local solution at a positive evaluation time. -/
theorem exists_restart_for_smoothing {L α T tStar : ℝ} [Fact (0 < L)]
    {h : ℝ → AddCircle L → ℝ}
    (hreg : HasGraphTimeRegularity (Ico 0 T) α h) (ht : tStar ∈ Ioo 0 T)
    (P : ℝ → LittleHolder L 3 α → ℝ → Prop)
    (hlocal : ∀ f : LittleHolder L 3 α,
      (∃ t ∈ Icc (tStar / 2) tStar, (fun z ↦ f z) = h t) →
      ∃ (U : Set (LittleHolder L 3 α)) (ℓ : ℝ),
        IsOpen U ∧ f ∈ U ∧ 0 < ℓ ∧
        ∀ t ∈ Icc (tStar / 2) tStar, ∀ g ∈ U,
          (fun z ↦ g z) = h t → ∀ τ ∈ Ioo 0 ℓ, P t g τ) :
    ∃ t₀ ∈ Ico (tStar / 2) tStar, ∃ f : LittleHolder L 3 α,
      (fun z ↦ f z) = h t₀ ∧ P t₀ f (tStar - t₀) := by
  obtain ⟨V, _, _, hV, _, _, hProfile, _⟩ := hreg
  let I : Set ℝ := Icc (tStar / 2) tStar
  have hI : I ⊆ Ico 0 T := by
    intro t htI
    exact ⟨(half_pos ht.1).le.trans htI.1, htI.2.trans_lt ht.2⟩
  let K : Set (LittleHolder L 3 α) := V '' I
  have hK : IsCompact K := isCompact_Icc.image_of_continuousOn (hV.mono hI)
  let Q (f : LittleHolder L 3 α) (τ : ℝ) : Prop :=
    ∀ t ∈ I, (fun z ↦ f z) = h t → P t f τ
  have hLocal : ∀ f ∈ K, ∃ (U : Set (LittleHolder L 3 α)) (ℓ : ℝ),
      IsOpen U ∧ f ∈ U ∧ 0 < ℓ ∧ ∀ g ∈ K ∩ U, ∀ τ ∈ Ioo 0 ℓ, Q g τ := by
    rintro f ⟨s, hs, rfl⟩
    obtain ⟨U, ℓ, hU, hMem, hℓ, hEval⟩ :=
      hlocal (V s) ⟨s, hs, (hProfile s (hI hs)).1⟩
    exact ⟨U, ℓ, hU, hMem, hℓ, fun g hg τ hτ t htI hEq ↦ hEval t htI g hg.2 hEq τ hτ⟩
  obtain ⟨ℓ, hℓ, hUniform⟩ := exists_uniform_evaluation_interval hK hLocal
  let τ : ℝ := min (tStar / 2) (ℓ / 2)
  have hτ : τ ∈ Ioo 0 ℓ :=
    ⟨lt_min (half_pos ht.1) (half_pos hℓ), (min_le_right _ _).trans_lt (half_lt_self hℓ)⟩
  let t₀ : ℝ := tStar - τ
  have ht₀ : t₀ ∈ Ico (tStar / 2) tStar := by
    have hτle : τ ≤ tStar / 2 := min_le_left _ _
    exact ⟨by dsimp [t₀]; linarith, sub_lt_self _ hτ.1⟩
  have ht₀I : t₀ ∈ I := ⟨ht₀.1, ht₀.2.le⟩
  have hEq := (hProfile t₀ (hI ht₀I)).1
  refine ⟨t₀, ht₀, V t₀, hEq, ?_⟩
  have hTime : tStar - t₀ = τ := by simp [t₀]
  rw [hTime]
  exact hUniform (V t₀) (mem_image_of_mem V ht₀I) τ hτ t₀ ht₀I hEq

end DropFormation.Manuscript.S07.Prop01SmoothingLifetime
