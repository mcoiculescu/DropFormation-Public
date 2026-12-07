import DropFormation.Manuscript.S07.Prop01AnalyticSmoothing
import DropFormation.Manuscript.S07.Prop01SmoothingLifetime

/-!
# Positive-time smoothing from neighborhood-local analytic paths

The analytic solution supplier gives a parameterized path on a common local
interval for data in a neighborhood of each positive orbit profile. Compactness
of the orbit on a closed subinterval lets the evaluation time be chosen after
a strictly earlier restart and within that common lifespan.
-/

namespace DropFormation.Manuscript.S07.Prop01SmoothingOfLocalPaths

open Filter Set
open scoped Topology
open Prop01AnalyticSmoothing Prop01SmoothingLifetime

/-- The neighborhood-local analytic path supplier on a given positive orbit. -/
def HasLocalAnalyticRestartPaths {L α : ℝ} (h : ℝ → AddCircle L → ℝ)
    (T : ℝ) : Prop :=
  ∀ f : LittleHolder L 3 α, (∃ t ∈ Ioo 0 T, (fun z ↦ f z) = h t) →
    ∃ (U : Set (LittleHolder L 3 α)) (ℓ : ℝ), IsOpen U ∧ f ∈ U ∧ 0 < ℓ ∧
      ∀ t ∈ Ioo 0 T, ∀ g ∈ U, (fun z ↦ g z) = h t →
        HasAnalyticRestartPath (α := α) h T t ℓ

/-- The analytic restart chart covers every point at a positive time. -/
theorem analyticOnNhd_graph_of_local_restart_paths {L α T : ℝ} [Fact (0 < L)]
    {h : ℝ → AddCircle L → ℝ} (hReg : HasGraphTimeRegularity (Ico 0 T) α h)
    (hLocal : HasLocalAnalyticRestartPaths (α := α) h T) :
    AnalyticOnNhd ℝ (fun tz : ℝ × ℝ ↦ liftCircle L (h tz.1) tz.2)
      (Ioo 0 T ×ˢ univ) := by
  apply analyticOnNhd_graph_of_analytic_restart_slices
  intro t ht
  have hWindow : Icc (t / 2) t ⊆ Ioo 0 T := by
    intro s hs
    exact ⟨(half_pos ht.1).trans_le hs.1, hs.2.trans_lt ht.2⟩
  let P (r : ℝ) (_f : LittleHolder L 3 α) (τ : ℝ) : Prop :=
    r + τ ∈ Ioo 0 T → HasAnalyticRestartSlice (α := α) h r τ
  have hAvailable (f : LittleHolder L 3 α)
      (hf : ∃ s ∈ Icc (t / 2) t, (fun z ↦ f z) = h s) :
      ∃ (U : Set (LittleHolder L 3 α)) (ℓ : ℝ), IsOpen U ∧ f ∈ U ∧ 0 < ℓ ∧
        ∀ s ∈ Icc (t / 2) t, ∀ g ∈ U, (fun z ↦ g z) = h s →
          ∀ τ ∈ Ioo 0 ℓ, P s g τ := by
    obtain ⟨s, hs, hf⟩ := hf
    obtain ⟨U, ℓ, hU, hfU, hℓ, hPath⟩ := hLocal f ⟨s, hWindow hs, hf⟩
    refine ⟨U, ℓ, hU, hfU, hℓ, ?_⟩
    intro r hr g hg hGraph τ hτ hTarget
    exact hasAnalyticRestartSlice_of_path (hPath r (hWindow hr) g hg hGraph)
      ⟨hτ.1.le, hτ.2.le⟩ hTarget
  obtain ⟨t₀, ht₀, f, _, hSlice⟩ := exists_restart_for_smoothing hReg ht P hAvailable
  have hTarget : t₀ + (t - t₀) ∈ Ioo 0 T := by
    rw [show t₀ + (t - t₀) = t by ring]
    exact ht
  exact ⟨t₀, ht₀.2, hSlice hTarget⟩

theorem isSmoothPositiveTime_of_local_restart_paths {L α T : ℝ} [Fact (0 < L)]
    {h : ℝ → AddCircle L → ℝ} (hReg : HasGraphTimeRegularity (Ico 0 T) α h)
    (hLocal : HasLocalAnalyticRestartPaths (α := α) h T) : IsSmoothPositiveTime h T :=
  (analyticOnNhd_graph_of_local_restart_paths hReg hLocal).contDiffOn_of_completeSpace

end DropFormation.Manuscript.S07.Prop01SmoothingOfLocalPaths
