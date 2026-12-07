import DropFormation.Manuscript.S07.Prop01AnalyticSmoothing
import DropFormation.Manuscript.S07.Prop01SmoothingLifetime

/-!
# Smoothing on a neighboring orbit window

For a positive target time (t_*), the neighborhood lifetimes are needed
only for the orbit segment ([t_*/2,t_*]). A path constructed directly from
the original graph can therefore use a lifetime smaller than (T-t_*),
leaving room for the time dilation near (q=1).
-/

namespace DropFormation.Manuscript.S07.Prop01SmoothingOnWindows

open Set
open Prop01AnalyticSmoothing Prop01SmoothingLifetime

/-- Local analytic restart paths are available on neighborhoods of each
compact orbit window used to reach a positive target time. -/
def HasLocalAnalyticRestartPathsOnWindows {L α : ℝ} (h : ℝ → AddCircle L → ℝ)
    (T : ℝ) : Prop :=
  ∀ tStar ∈ Ioo 0 T, ∀ f : LittleHolder L 3 α,
    (∃ t ∈ Icc (tStar / 2) tStar, (fun z ↦ f z) = h t) →
    ∃ (U : Set (LittleHolder L 3 α)) (ℓ : ℝ), IsOpen U ∧ f ∈ U ∧ 0 < ℓ ∧
      ∀ t ∈ Icc (tStar / 2) tStar, ∀ g ∈ U, (fun z ↦ g z) = h t →
        HasAnalyticRestartPath (α := α) h T t ℓ

theorem analyticOnNhd_graph_of_restart_paths_on_windows {L α T : ℝ} [Fact (0 < L)]
    {h : ℝ → AddCircle L → ℝ} (hReg : HasGraphTimeRegularity (Ico 0 T) α h)
    (hLocal : HasLocalAnalyticRestartPathsOnWindows (α := α) h T) :
    AnalyticOnNhd ℝ (fun tz : ℝ × ℝ ↦ liftCircle L (h tz.1) tz.2)
      (Ioo 0 T ×ˢ univ) := by
  apply analyticOnNhd_graph_of_analytic_restart_slices (α := α)
  intro t ht
  let P (r : ℝ) (_f : LittleHolder L 3 α) (τ : ℝ) : Prop :=
    r + τ ∈ Ioo 0 T → HasAnalyticRestartSlice (α := α) h r τ
  have hAvailable (f : LittleHolder L 3 α)
      (hf : ∃ s ∈ Icc (t / 2) t, (fun z ↦ f z) = h s) :
      ∃ (U : Set (LittleHolder L 3 α)) (ℓ : ℝ), IsOpen U ∧ f ∈ U ∧ 0 < ℓ ∧
        ∀ r ∈ Icc (t / 2) t, ∀ g ∈ U, (fun z ↦ g z) = h r →
          ∀ τ ∈ Ioo 0 ℓ, P r g τ := by
    obtain ⟨U, ℓ, hU, hfU, hℓ, hPath⟩ := hLocal t ht f hf
    refine ⟨U, ℓ, hU, hfU, hℓ, ?_⟩
    intro r hr g hg hGraph τ hτ hTarget
    exact hasAnalyticRestartSlice_of_path (hPath r hr g hg hGraph)
      (Ioo_subset_Icc_self hτ) hTarget
  obtain ⟨t₀, ht₀, _, _, hSlice⟩ := exists_restart_for_smoothing hReg ht P hAvailable
  have hTarget : t₀ + (t - t₀) ∈ Ioo 0 T := by
    rw [show t₀ + (t - t₀) = t by ring]
    exact ht
  exact ⟨t₀, ht₀.2, hSlice hTarget⟩

theorem isSmoothPositiveTime_of_restart_paths_on_windows {L α T : ℝ} [Fact (0 < L)]
    {h : ℝ → AddCircle L → ℝ} (hReg : HasGraphTimeRegularity (Ico 0 T) α h)
    (hLocal : HasLocalAnalyticRestartPathsOnWindows (α := α) h T) :
    IsSmoothPositiveTime h T :=
  (analyticOnNhd_graph_of_restart_paths_on_windows hReg hLocal).contDiffOn_of_completeSpace

end DropFormation.Manuscript.S07.Prop01SmoothingOnWindows
