import DropFormation.Definitions.Evolution
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Tactic.Ring
import Mathlib.Topology.ContinuousMap.Compact

/-!
# The parameter chart for positive-time smoothing in Proposition 7.1

The restarted path evaluated at time (τ) depends analytically on its
parameters (q,b). Its value at (z_0) is the original graph at time
(t_0+qτ) and coordinate (z_0+bτ). Since (τ>0), this is an
invertible affine chart at ((q,b)=(1,0)).
-/

namespace DropFormation.Manuscript.S07.Prop01AnalyticSmoothing

open Filter Set
open scoped ContDiff Topology

/-- An analytic restarted path and its identification with the original
graph wherever the translated evaluation stays in the positive interval. -/
def HasAnalyticRestartPath {L α : ℝ} (h : ℝ → AddCircle L → ℝ)
    (T t₀ ℓ : ℝ) : Prop :=
  ∃ V : ℝ × ℝ → C(Icc (0 : ℝ) ℓ, LittleHolder L 3 α),
    AnalyticAt ℝ V (1, 0) ∧
    ∀ᶠ qb in 𝓝 ((1 : ℝ), (0 : ℝ)), ∀ τ : Icc (0 : ℝ) ℓ,
      t₀ + qb.1 * (τ : ℝ) ∈ Ico 0 T → ∀ z : ℝ,
        liftCircle L (V qb τ) z =
          liftCircle L (h (t₀ + qb.1 * (τ : ℝ))) (z + qb.2 * (τ : ℝ))

/-- A time slice of the analytic restarted family. -/
def HasAnalyticRestartSlice {L α : ℝ} (h : ℝ → AddCircle L → ℝ)
    (t₀ τ : ℝ) : Prop :=
  ∃ V : ℝ × ℝ → LittleHolder L 3 α, AnalyticAt ℝ V (1, 0) ∧
    ∀ᶠ qb in 𝓝 ((1 : ℝ), (0 : ℝ)), ∀ z : ℝ,
      liftCircle L (V qb) z = liftCircle L (h (t₀ + qb.1 * τ)) (z + qb.2 * τ)

/-- Evaluation on the compact restarted time interval is continuous linear. -/
theorem hasAnalyticRestartSlice_of_path {L α T t₀ ℓ τ : ℝ}
    {h : ℝ → AddCircle L → ℝ} (hpath : HasAnalyticRestartPath (α := α) h T t₀ ℓ)
    (hτ : τ ∈ Icc 0 ℓ) (hTarget : t₀ + τ ∈ Ioo 0 T) :
    HasAnalyticRestartSlice (α := α) h t₀ τ := by
  obtain ⟨V, hV, hEq⟩ := hpath
  let atTime := ContinuousMap.evalCLM ℝ
    (M := LittleHolder L 3 α) (⟨τ, hτ⟩ : Icc (0 : ℝ) ℓ)
  refine ⟨fun qb ↦ V qb ⟨τ, hτ⟩, (atTime.analyticAt (V (1, 0))).comp hV, ?_⟩
  have hContinuous : Continuous (fun qb : ℝ × ℝ ↦ t₀ + qb.1 * τ) :=
    continuous_const.add (continuous_fst.mul continuous_const)
  have hBase : (fun qb : ℝ × ℝ ↦ t₀ + qb.1 * τ) (1, 0) ∈ Ioo 0 T := by
    simpa only [one_mul] using hTarget
  have hNear : ∀ᶠ qb in 𝓝 ((1 : ℝ), (0 : ℝ)), t₀ + qb.1 * τ ∈ Ioo 0 T :=
    hContinuous.continuousAt.tendsto (isOpen_Ioo.mem_nhds hBase)
  filter_upwards [hEq, hNear] with qb hqb hTime
  exact hqb ⟨τ, hτ⟩ (Ioo_subset_Ico_self hTime)

/-- Analytic parameter dependence becomes joint analyticity of the
real periodic lift near the target point. -/
theorem analyticAt_graph_of_restart_slice {L α t₀ τ : ℝ}
    {h : ℝ → AddCircle L → ℝ} (hSlice : HasAnalyticRestartSlice (α := α) h t₀ τ)
    (hτ : 0 < τ) (z₀ : ℝ) :
    AnalyticAt ℝ (fun tz : ℝ × ℝ ↦ liftCircle L (h tz.1) tz.2) (t₀ + τ, z₀) := by
  obtain ⟨V, hV, hEq⟩ := hSlice
  let x : ℝ × ℝ := (t₀ + τ, z₀)
  let chart (tz : ℝ × ℝ) : ℝ × ℝ := ((tz.1 - t₀) / τ, (tz.2 - z₀) / τ)
  have hTime (tz : ℝ × ℝ) : t₀ + (chart tz).1 * τ = tz.1 := by
    change t₀ + ((tz.1 - t₀) / τ) * τ = tz.1
    rw [div_mul_cancel₀ _ hτ.ne']
    ring
  have hAxial (tz : ℝ × ℝ) : z₀ + (chart tz).2 * τ = tz.2 := by
    change z₀ + ((tz.2 - z₀) / τ) * τ = tz.2
    rw [div_mul_cancel₀ _ hτ.ne']
    ring
  have hCenter : chart x = (1, 0) := by
    apply Prod.ext
    · change (t₀ + τ - t₀) / τ = 1
      rw [show t₀ + τ - t₀ = τ by ring, div_self hτ.ne']
    · change (z₀ - z₀) / τ = 0
      rw [sub_self, zero_div]
  have hq : AnalyticAt ℝ (fun tz : ℝ × ℝ ↦ (tz.1 - t₀) / τ) x :=
    (analyticAt_fst.sub analyticAt_const).div analyticAt_const hτ.ne'
  have hb : AnalyticAt ℝ (fun tz : ℝ × ℝ ↦ (tz.2 - z₀) / τ) x :=
    (analyticAt_snd.sub analyticAt_const).div analyticAt_const hτ.ne'
  have hChart : AnalyticAt ℝ chart x := hq.prod hb
  let eval : LittleHolder L 3 α →L[ℝ] ℝ :=
    { toFun := fun f ↦ liftCircle L f z₀
      map_add' := fun f g ↦ littleHolder_add_apply f g (z₀ : AddCircle L)
      map_smul' := fun a f ↦ littleHolder_smul_apply a f (z₀ : AddCircle L)
      cont := (lipschitzWith_holderProfile_eval (k := 3) (α := α) (z₀ : AddCircle L)).continuous.comp
        continuous_subtype_val }
  have hVChart : AnalyticAt ℝ (V ∘ chart) x :=
    hV.comp_of_eq (f := chart) (x := x) hChart hCenter
  have hAnalytic : AnalyticAt ℝ (fun tz ↦ eval (V (chart tz))) x :=
    (eval.analyticAt (V (chart x))).comp (f := V ∘ chart) (x := x) hVChart
  have hNear : Tendsto chart (𝓝 x) (𝓝 ((1 : ℝ), (0 : ℝ))) := by
    simpa only [hCenter] using hChart.continuousAt.tendsto
  refine hAnalytic.congr ?_
  filter_upwards [hNear.eventually hEq] with tz htz
  change liftCircle L (V (chart tz)) z₀ = liftCircle L (h tz.1) tz.2
  rw [htz z₀, hTime, hAxial]

/-- Restart slices at all positive target times give joint real analyticity. -/
theorem analyticOnNhd_graph_of_analytic_restart_slices {L α T : ℝ}
    {h : ℝ → AddCircle L → ℝ}
    (hSlices : ∀ t ∈ Ioo 0 T, ∃ t₀ < t, HasAnalyticRestartSlice (α := α) h t₀ (t - t₀)) :
    AnalyticOnNhd ℝ (fun tz : ℝ × ℝ ↦ liftCircle L (h tz.1) tz.2)
      (Ioo 0 T ×ˢ univ) := by
  rintro ⟨t, z⟩ htz
  obtain ⟨t₀, ht₀, hSlice⟩ := hSlices t htz.1
  have ha := analyticAt_graph_of_restart_slice hSlice (sub_pos.mpr ht₀) z
  rw [show t₀ + (t - t₀) = t by ring] at ha
  exact ha

theorem isSmoothPositiveTime_of_analytic_restart_slices {L α T : ℝ}
    {h : ℝ → AddCircle L → ℝ}
    (hSlices : ∀ t ∈ Ioo 0 T, ∃ t₀ < t, HasAnalyticRestartSlice (α := α) h t₀ (t - t₀)) :
    IsSmoothPositiveTime h T :=
  (analyticOnNhd_graph_of_analytic_restart_slices hSlices).contDiffOn_of_completeSpace

end DropFormation.Manuscript.S07.Prop01AnalyticSmoothing
