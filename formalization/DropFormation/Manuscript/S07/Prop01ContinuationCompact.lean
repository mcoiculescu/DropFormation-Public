import DropFormation.Manuscript.S07.Prop01ContinuationTime
import Mathlib.Data.Finset.Max
import Mathlib.Topology.Compactness.Compact

/-!
# Common lifetimes on compact sets of Stokes data

Proposition 7.1 obtains a common positive lifetime from a finite cover
of the compact set by neighborhoods on which local existence is uniform.
-/

namespace DropFormation.Manuscript.S07.Prop01ContinuationCompact

open Set

/-- A finite subcover and time restriction give a common positive lifetime. -/
theorem exists_uniform_lifetime_of_isCompact {L η γ α : ℝ} [Fact (0 < L)]
    {K : Set (LittleHolder L 3 α)} (hK : IsCompact K)
    (hlocal : ∀ f ∈ K, ∃ (U : Set (LittleHolder L 3 α)) (T : ℝ),
      IsOpen U ∧ f ∈ U ∧ 0 < T ∧ ∀ g ∈ K ∩ U,
        ∃ h, IsPositiveStokesEvolution η γ α T (fun z ↦ g z) h) :
    ∃ T : ℝ, 0 < T ∧ ∀ g ∈ K,
      ∃ h, IsPositiveStokesEvolution η γ α T (fun z ↦ g z) h := by
  classical
  choose U lifetime hOpen hCenter hLife hSolve using fun f : K ↦ hlocal f f.property
  have hCover : K ⊆ ⋃ f : K, U f :=
    fun f hf ↦ mem_iUnion.mpr ⟨⟨f, hf⟩, hCenter ⟨f, hf⟩⟩
  obtain ⟨indices, hFinite⟩ := hK.elim_finite_subcover U hOpen hCover
  let lifetimes : Finset ℝ := insert 1 (indices.image lifetime)
  have hNonempty : lifetimes.Nonempty := ⟨1, Finset.mem_insert_self _ _⟩
  have hPositive (t : ℝ) (ht : t ∈ lifetimes) : 0 < t := by
    rcases Finset.mem_insert.mp ht with rfl | ht
    · exact zero_lt_one
    · obtain ⟨f, _, rfl⟩ := Finset.mem_image.mp ht
      exact hLife f
  let T := lifetimes.min' hNonempty
  refine ⟨T, hPositive T (lifetimes.min'_mem hNonempty), ?_⟩
  intro g hg
  obtain ⟨f, hf, hgU⟩ := mem_iUnion₂.mp (hFinite hg)
  obtain ⟨h, hh⟩ := hSolve f g ⟨hg, hgU⟩
  have hfLife : lifetime f ∈ lifetimes :=
    Finset.mem_insert_of_mem (Finset.mem_image_of_mem lifetime hf)
  exact ⟨h, hh.restrict (lifetimes.min'_le _ hfLife)⟩

/-- A uniform spatial lower bound on the profiles persists on their closure. -/
theorem lower_bound_of_mem_closure {L α c : ℝ}
    {K : Set (LittleHolder L 3 α)} (hK : ∀ g ∈ K, ∀ z, c ≤ g z)
    {f : LittleHolder L 3 α} (hf : f ∈ closure K) (z : AddCircle L) :
    c ≤ f z := by
  have hEval : Continuous (fun g : LittleHolder L 3 α ↦ g z) :=
    (lipschitzWith_holderProfile_eval z).continuous.comp continuous_subtype_val
  exact closure_minimal (fun g hg ↦ hK g hg z) (isClosed_le continuous_const hEval) hf

end DropFormation.Manuscript.S07.Prop01ContinuationCompact
