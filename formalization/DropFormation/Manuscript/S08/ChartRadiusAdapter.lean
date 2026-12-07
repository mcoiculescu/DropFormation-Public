import DropFormation.Manuscript.S04.Prop02
import DropFormation.Manuscript.S08.RadiusEnvelope

/-!
# The radius lower bound for the chart of Proposition 4.2
-/

namespace DropFormation.Manuscript.S08.ChartRadiusAdapter

open Filter Function Set
open S03.Prop01 (deltaZero two_lt_deltaZero)
open S04.Prop02

theorem height_chart_of_lt_cutoff {μ : ℝ} {C : Chart} {P : Parameters μ}
    (hI : InitialHypotheses (μ := μ) C) {times : Set ℝ} (h : ChartHypotheses C P times)
    {σ : ℝ} (hσ : σ ∈ times) (hPeriod : Periodic (C.H σ) C.period) {s : ℝ}
    (hs : C.H σ s < C.c₀) :
    ∃ y, (s : AddCircle C.period) = (C.coordinate σ y : AddCircle C.period) ∧
      |C.S σ y| ≤ P.A₁ * |y| ∧ C.H σ s = C.m σ * Similarity.profile deltaZero two_lt_deltaZero y := by
  let x := toIcoMod hI.period_pos C.periodStart s
  have hx : x + toIcoDiv hI.period_pos C.periodStart s • C.period = s :=
    toIcoMod_add_toIcoDiv_zsmul hI.period_pos C.periodStart s
  have hsx : C.H σ s = C.H σ x := by
    rw [← hx]
    exact (hPeriod.zsmul (toIcoDiv hI.period_pos C.periodStart s)) x
  have hxCircle : (s : AddCircle C.period) = (x : AddCircle C.period) := by
    conv_lhs => rw [← hx]
    rw [AddCircle.coe_add, AddCircle.coe_zsmul, AddCircle.coe_period, zsmul_zero, add_zero]
  have hxPeriod : x ∈ C.periodSet := Ico_subset_Icc_self (toIcoMod_mem_Ico hI.period_pos C.periodStart s)
  have hxNeck : x ∈ C.neck := by
    by_contra hBad
    have hOutside := h.outside_height σ hσ x ⟨hxPeriod, hBad⟩
    rw [hsx] at hs
    exact (not_le_of_gt hs) hOutside
  rw [← h.chart_range σ hσ] at hxNeck
  obtain ⟨y, hy, hxy⟩ := hxNeck
  have hZero : 0 ∈ C.domain σ := ⟨(h.left_negative σ hσ).le, (h.right_positive σ hσ).le⟩
  refine ⟨y, hxCircle.trans (congrArg (fun z : ℝ => (z : AddCircle C.period)) hxy.symm), ?_, ?_⟩
  · exact S04.Prop02Edges.abs_chart_le_of_slope (convex_Icc _ _) P.a₁_pos hZero hy
      (h.chart_centre σ hσ) (fun r hr => (h.chart_spatial_derivative σ hσ r hr).hasDerivWithinAt)
      (h.chart_slope σ hσ)
  · have hNormalized := h.chart_inverse σ hσ y hy
    change C.H σ (C.coordinate σ y) / C.m σ = Similarity.profile deltaZero two_lt_deltaZero y at hNormalized
    rw [hxy] at hNormalized
    rw [hsx, mul_comm (C.m σ), ← hNormalized, div_mul_cancel₀ _ (h.mass_pos σ hσ).ne']

theorem eventual_height_lower_of_prop02_chart {μ : ℝ} {C : Chart} {P : Parameters μ}
    (hI : InitialHypotheses (μ := μ) C) (h : ChartHypotheses C P (Ici 0))
    {M K sStar : ℝ} (hM : 0 < M) (hK : 0 < K)
    (hPeriod : ∀ᶠ σ in atTop, Periodic (C.H σ) C.period)
    (hScale : ∀ᶠ σ in atTop, C.m σ ≤ M ∧ C.l σ ≤ K * C.m σ ^ deltaZero ∧
      |C.centre σ - sStar| ≤ C.l σ) :
    ∃ c > 0, ∀ᶠ σ in atTop, ∀ s : ℝ,
      c * ((C.m σ / Similarity.chiMin deltaZero) ^ deltaZero +
        dist (s : AddCircle C.period) (sStar : AddCircle C.period)) ^ (1 / deltaZero : ℝ) ≤ C.H σ s := by
  have hχ : 0 < Similarity.chiMin deltaZero := by
    unfold Similarity.chiMin
    exact one_div_pos.mpr (mul_pos (by norm_num) (by linarith only [two_lt_deltaZero]))
  have hScale' : ∀ᶠ σ in atTop, 0 < C.m σ ∧ C.m σ ≤ M ∧ 0 < C.l σ ∧
      C.l σ ≤ K * C.m σ ^ deltaZero ∧ |C.centre σ - sStar| ≤ C.l σ := by
    filter_upwards [eventually_ge_atTop (0 : ℝ), hScale] with σ hσ hs
    exact ⟨h.mass_pos σ hσ, hs.1, h.scale_pos σ hσ, hs.2.1, hs.2.2⟩
  apply RadiusEnvelope.eventually_radiusLower_of_signedChart two_lt_deltaZero hI.period_pos
    hI.exterior_height_pos (P.a₁_pos.le.trans P.slopes_order) hK hM hχ hScale'
    (shape := C.S)
  filter_upwards [eventually_ge_atTop (0 : ℝ), hPeriod] with σ hσ hp s hs
  exact height_chart_of_lt_cutoff hI h hσ hp hs

end DropFormation.Manuscript.S08.ChartRadiusAdapter
