import DropFormation.Definitions.CommonEvolution
import DropFormation.Definitions.PinchMaximality
import DropFormation.Manuscript.S07.Prop01ContinuationMaximal
import DropFormation.Manuscript.S08.SmoothTimeRegularity

/-!
# A common pinch-off evolution in every Hölder exponent
-/

namespace DropFormation.Manuscript.S08.CommonPinchEvolution

open Filter Set
open scoped Topology
open S07.Prop01ContinuationLocality S07.Prop01ContinuationMaximal

/-- At the initial time compare with the local solution at the larger
exponent. The original Stokes fields supply the equation on the full interval. -/
theorem common_of_pinchRate {L η γ δ T β₀ : ℝ} [Fact (0 < L)]
    {h₀ : AddCircle L → ℝ} {h : ℝ → AddCircle L → ℝ} (hT : 0 < T)
    (hη : 0 < η) (hγ : 0 < γ) (hδ : 1 < δ) (hβ₀ : β₀ ∈ Ioo (0 : ℝ) 1)
    (he : IsPositiveStokesEvolution η γ β₀ T h₀ h) (hRate : HasPinchRate h δ γ η T)
    (hUnique : ∀ α ∈ Ioo (0 : ℝ) 1, PositiveStokesOverlapUnique (L := L) η γ α)
    (hExist : ∀ α ∈ Ioo (0 : ℝ) 1, ∃ T₀ > 0, ∃ g, IsPositiveStokesEvolution η γ α T₀ h₀ g)
    (hSmooth : IsSmoothPositiveTime h T) :
    ∀ α ∈ Ioo (0 : ℝ) 1, IsPositiveStokesEvolution η γ α T h₀ h ∧
      IsUniqueMaximalStokesEvolution η γ α T h₀ h := by
  intro α hα
  let β := max α β₀
  have hβ : β ∈ Ioo (0 : ℝ) 1 :=
    ⟨hα.1.trans_le (le_max_left _ _), max_lt hα.2 hβ₀.2⟩
  obtain ⟨T₀, hT₀, g, hg⟩ := hExist β hβ
  let a := min T₀ T
  have ha : 0 < a := lt_min hT₀ hT
  have hOverlap : EqOn g h (Ico 0 a) := hUnique β₀ hβ₀ (hg.weaken (le_max_right _ _)) he
  have hInitial : HasGraphTimeRegularity (Ico 0 a) α h :=
    hasGraphTimeRegularity_congr_graph ((hg.weaken (le_max_left _ _)).2.2.1.mono
      (Ico_subset_Ico_right (min_le_left _ _))) hOverlap.symm
  have hReg : HasGraphTimeRegularity (Ico 0 T) α h := by
    apply hasGraphTimeRegularity_of_local (uniqueDiffOn_Ico 0 T)
    intro t ht
    rcases eq_or_lt_of_le ht.1 with hzero | hpos
    · subst t
      refine ⟨Ico 0 a, Ico_subset_Ico_right (min_le_right _ _), ?_, hInitial⟩
      apply mem_of_superset (inter_mem self_mem_nhdsWithin
        (nhdsWithin_le_nhds (Iio_mem_nhds ha)))
      exact fun _ hx => ⟨hx.1.1, hx.2⟩
    · exact ⟨Ioo 0 T, Ioo_subset_Ico_self,
        nhdsWithin_le_nhds (Ioo_mem_nhds hpos ht.2),
        SmoothTimeRegularity.graph_time_regularity_of_smooth hSmooth hα.1.le hα.2.le⟩
  have hAlpha : IsPositiveStokesEvolution η γ α T h₀ h := ⟨he.1, he.2.1, hReg, he.2.2.2⟩
  refine ⟨hAlpha, ?_, noPositiveStokesExtension_of_pinchRate hη hγ hδ hT hRate⟩
  intro T' _ g hg'
  rw [min_comm T T']
  exact hUnique α hα hg' hAlpha

end DropFormation.Manuscript.S08.CommonPinchEvolution
