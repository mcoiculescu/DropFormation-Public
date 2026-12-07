import DropFormation.Manuscript.S07.Prop01ContinuationTime
import Mathlib.Topology.Order.IntermediateValue

/-!
# Uniqueness on the common positive lifetime

The restart argument in Proposition 7.1 propagates the initial uniqueness
supplied by the local graph problem. Continuity closes the agreement set on
each compact subinterval, and restarting gives agreement immediately to the
right of each point of agreement.
-/

namespace DropFormation

open Set
open scoped Topology

/-- The graph is continuous in time in the topology of pointwise convergence. -/
theorem HasGraphTimeRegularity.continuousOn_graph {L α : ℝ} [Fact (0 < L)]
    {times : Set ℝ} {h : ℝ → AddCircle L → ℝ}
    (hh : HasGraphTimeRegularity times α h) : ContinuousOn h times := by
  obtain ⟨v₃, _, _, hv₃, _, _, hvalues, _⟩ := hh
  have heval (z : AddCircle L) : Continuous (fun v : LittleHolder L 3 α ↦ v z) :=
    (lipschitzWith_holderProfile_eval (k := 3) (α := α) z).continuous.comp
      continuous_subtype_val
  have hcontinuous : ContinuousOn (fun t z ↦ v₃ t z) times :=
    continuousOn_pi.2 fun z ↦ (heval z).comp_continuousOn hv₃
  exact hcontinuous.congr fun t ht ↦ (hvalues t ht).1.symm

namespace Manuscript.S07.Prop01ContinuationUniqueness

/-- Local uniqueness gives an initial interval of agreement for every pair
of positive evolutions starting from the same datum. -/
def PositiveStokesLocalInitialUnique {L : ℝ} [Fact (0 < L)] (η γ α : ℝ) : Prop :=
  ∀ {T S : ℝ} {h₀ : AddCircle L → ℝ} {h g : ℝ → AddCircle L → ℝ},
    0 < T → 0 < S →
    IsPositiveStokesEvolution η γ α T h₀ h →
    IsPositiveStokesEvolution η γ α S h₀ g →
    ∃ ε > 0, EqOn h g (Ico 0 (min ε (min T S)))

/-- Restarting upgrades local initial uniqueness to agreement on the whole
common positive lifetime. -/
theorem eqOn_of_local_initial_unique {L η γ α T S : ℝ} [Fact (0 < L)]
    {h₀ : AddCircle L → ℝ} {h g : ℝ → AddCircle L → ℝ}
    (hLocal : PositiveStokesLocalInitialUnique (L := L) η γ α)
    (hh : IsPositiveStokesEvolution η γ α T h₀ h)
    (hg : IsPositiveStokesEvolution η γ α S h₀ g) :
    EqOn h g (Ico 0 (min T S)) := by
  intro t ht
  let same : Set ℝ := {r | h r = g r}
  have hIccT : Icc (0 : ℝ) t ⊆ Ico 0 T :=
    fun _ hr ↦ ⟨hr.1, hr.2.trans_lt (ht.2.trans_le (min_le_left T S))⟩
  have hIccS : Icc (0 : ℝ) t ⊆ Ico 0 S :=
    fun _ hr ↦ ⟨hr.1, hr.2.trans_lt (ht.2.trans_le (min_le_right T S))⟩
  have hclosed : IsClosed (same ∩ Icc 0 t) := by
    rw [inter_comm]
    exact isClosed_Icc.isClosed_eq (hh.2.2.1.continuousOn_graph.mono hIccT)
      (hg.2.2.1.continuousOn_graph.mono hIccS)
  have hzero : (0 : ℝ) ∈ same := hh.1.trans hg.1.symm
  have hright : ∀ a ∈ same ∩ Ico 0 t, same ∈ 𝓝[>] a := by
    rintro a ⟨ha, hat⟩
    have haT := hIccT ⟨hat.1, hat.2.le⟩
    have haS := hIccS ⟨hat.1, hat.2.le⟩
    have hha := hh.restart haT
    have hga : IsPositiveStokesEvolution η γ α (S - a) (h a) (fun r ↦ g (r + a)) := by
      change h a = g a at ha
      rw [ha]
      exact hg.restart haS
    obtain ⟨ε, hε, heq⟩ := hLocal (sub_pos.mpr haT.2) (sub_pos.mpr haS.2) hha hga
    let δ := min ε (min (T - a) (S - a))
    have hδ : 0 < δ := lt_min hε (lt_min (sub_pos.mpr haT.2) (sub_pos.mpr haS.2))
    refine Filter.mem_of_superset (Ioo_mem_nhdsGT (lt_add_of_pos_right a hδ)) ?_
    intro r hr
    have hr' : r - a ∈ Ico (0 : ℝ) δ :=
      ⟨sub_nonneg.mpr hr.1.le, sub_lt_iff_lt_add'.mpr hr.2⟩
    change h r = g r
    simpa only [sub_add_cancel] using heq hr'
  exact hclosed.Icc_subset_of_forall_mem_nhdsWithin hzero hright ⟨ht.1, le_rfl⟩

end Manuscript.S07.Prop01ContinuationUniqueness
end DropFormation
