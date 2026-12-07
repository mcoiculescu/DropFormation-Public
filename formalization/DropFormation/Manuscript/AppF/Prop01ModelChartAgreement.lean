import DropFormation.Manuscript.AppF.Prop01ModelChart
import DropFormation.Manuscript.S04.Prop02ForcingCoordinates
import DropFormation.Manuscript.AppF.Prop01ModelBudgets

noncomputable section

namespace DropFormation.Manuscript.AppF.Prop01Model

open Set Similarity SignType
open DropFormation.Manuscript.S03.Prop01 (deltaZero two_lt_deltaZero)
open DropFormation.Manuscript.S04.Prop02 (Chart InitialHypotheses)

private abbrev selectedEndpoint (c₀ m : ℝ) := modelEndpoint deltaZero c₀ m
private abbrev selectedScale (S m : ℝ) := neckScale S m deltaZero

/-- Agreement of the scalar chart at time zero with the explicit selected model. -/
structure MatchesModelAtZero (C : Chart) (S m c₀ : ℝ) : Prop where
  period : C.period = S
  periodStart : C.periodStart = -(S / 2)
  height : C.H 0 = labelLift S m deltaZero two_lt_deltaZero
  centre : C.centre 0 = 0
  mass : C.m 0 = m
  scale : C.l 0 = selectedScale S m
  lower : C.left 0 = -selectedEndpoint c₀ m
  upper : C.right 0 = selectedEndpoint c₀ m
  signedCore : C.Lh = selectedEndpoint c₀ m
  signedBox : C.Lb = selectedEndpoint c₀ m
  level : C.c₀ = c₀
  neckStart : C.neckStart = -(selectedScale S m * selectedEndpoint c₀ m)
  neckEnd : C.neckEnd = selectedScale S m * selectedEndpoint c₀ m
  inverse : EqOn (C.S 0) id (Icc (-selectedEndpoint c₀ m) (selectedEndpoint c₀ m))
  inverseSlope : ∀ y ∈ Icc (-selectedEndpoint c₀ m) (selectedEndpoint c₀ m), C.slope 0 y = 1

theorem MatchesModelAtZero.domain_eq {C : Chart} {S m c₀ : ℝ} (data : MatchesModelAtZero C S m c₀) :
    C.domain 0 = Icc (-selectedEndpoint c₀ m) (selectedEndpoint c₀ m) := by
  rw [Chart.domain, data.lower, data.upper]

theorem MatchesModelAtZero.periodSet_eq {C : Chart} {S m c₀ : ℝ}
    (data : MatchesModelAtZero C S m c₀) : C.periodSet = Icc (-(S / 2)) (S / 2) := by
  rw [Chart.periodSet, data.periodStart, data.period, show -(S / 2) + S = S / 2 by ring]

theorem MatchesModelAtZero.coordinate_eq {C : Chart} {S m c₀ : ℝ}
    (data : MatchesModelAtZero C S m c₀) {y : ℝ} (hy : y ∈ C.domain 0) :
    C.coordinate 0 y = selectedScale S m * y := by
  rw [data.domain_eq] at hy
  rw [Chart.coordinate, data.centre, zero_add, data.scale, data.inverse hy, id_eq]

theorem MatchesModelAtZero.chart_inverse {C : Chart} {S m c₀ : ℝ}
    (data : MatchesModelAtZero C S m c₀)
    (neck : ModelLabelNeck m deltaZero two_lt_deltaZero c₀) (hS : 0 < S) (hm : 0 < m)
    {y : ℝ} (hy : y ∈ C.domain 0) :
    C.normalizedHeight 0 (C.coordinate 0 y) = profile deltaZero two_lt_deltaZero y := by
  have hy' : |y| ≤ selectedEndpoint c₀ m := by
    rw [data.domain_eq] at hy
    exact abs_le.mpr hy
  have hMul := mul_le_mul_of_nonneg_left hy' (Real.rpow_nonneg hm.le deltaZero)
  rw [Chart.normalizedHeight, data.coordinate_eq hy, data.height, data.mass]
  exact modelNormalizedHeight_eq_profile hS hm two_lt_deltaZero
    (hMul.trans (neck.radius_lt.le.trans (by norm_num)))

theorem MatchesModelAtZero.chart_range {C : Chart} {S m c₀ : ℝ}
    (data : MatchesModelAtZero C S m c₀) (hS : 0 < S) (hm : 0 < m) :
    C.coordinate 0 '' C.domain 0 = C.neck := by
  let e := OrderIso.mulLeft₀ (selectedScale S m) (neckScale_pos hS hm)
  calc
    _ = e '' C.domain 0 := Set.image_congr fun y hy => data.coordinate_eq hy
    _ = C.neck := by
      rw [data.domain_eq, e.image_Icc, Chart.neck, data.neckStart, data.neckEnd]
      change Icc (selectedScale S m * -selectedEndpoint c₀ m)
        (selectedScale S m * selectedEndpoint c₀ m) = _
      rw [mul_neg]

theorem MatchesModelAtZero.initialSlopeDefectSet_eq {C : Chart} {S m c₀ μ : ℝ}
    (data : MatchesModelAtZero C S m c₀) (hΛ : 0 < selectedEndpoint c₀ m) :
    C.initialSlopeDefectSet μ = {0} := by
  apply initialSlopeDefectSet_eq_singleton_of_identity C μ
  · rwa [data.signedCore]
  · rw [data.signedCore]
    exact data.inverseSlope

theorem MatchesModelAtZero.initialSlopeDefect_eq_zero {C : Chart} {S m c₀ μ : ℝ}
    (data : MatchesModelAtZero C S m c₀) (hΛ : 0 < selectedEndpoint c₀ m) :
    C.initialSlopeDefect μ = 0 := by
  rw [Chart.initialSlopeDefect, data.initialSlopeDefectSet_eq hΛ, csSup_singleton]

theorem MatchesModelAtZero.exterior_height {C : Chart} {S m c₀ : ℝ}
    (data : MatchesModelAtZero C S m c₀)
    (neck : ModelLabelNeck m deltaZero two_lt_deltaZero c₀) (hS : 0 < S)
    {s : ℝ} (hs : s ∈ C.exterior) : C.c₀ ≤ C.H 0 s := by
  rw [data.level, data.height]
  by_contra! hLow
  have hPeriod : s ∈ Icc (-(S / 2)) (S / 2) := by
    simpa only [data.periodSet_eq] using hs.1
  have hSmall : |s / S| ≤ 1 / 2 := by
    rw [abs_div, abs_of_pos hS, div_le_iff₀ hS, mul_comm]
    have hAbs : |s| ≤ S / 2 := abs_le.mpr hPeriod
    linarith only [hAbs]
  have hIn : s ∈ modelPhysicalNeck S m deltaZero two_lt_deltaZero c₀ := ⟨hSmall, hLow⟩
  rw [neck.modelPhysicalNeck_eq_Ioo hS] at hIn
  apply hs.2
  rw [Chart.neck, data.neckStart, data.neckEnd]
  exact Ioo_subset_Icc_self hIn

theorem MatchesModelAtZero.initialHypotheses {C : Chart} {S m c₀ μ ε CF : ℝ}
    (data : MatchesModelAtZero C S m c₀)
    (neck : ModelLabelNeck m deltaZero two_lt_deltaZero c₀)
    (hS : 0 < S) (hm : 0 < m) (hc₀ : 0 < c₀) (hε : 0 < ε) (hCF : 0 ≤ CF)
    (hΛ : max (Real.exp (3 * deltaZero / 20 + 1)) 8 < selectedEndpoint c₀ m)
    (hBudgetM : C.εM = CF * (m ^ 3 / selectedScale S m) ^ 2)
    (hBudgetW : C.εW = CF * (m ^ 3 / selectedScale S m) ^ 2)
    (hBudgetI : C.εI = CF * ε * (m ^ 3 / selectedScale S m)) :
    InitialHypotheses (μ := μ) C := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rwa [data.period]
  · rw [Chart.neck, data.periodSet_eq, data.neckStart, data.neckEnd]
    have hRadius : selectedScale S m * selectedEndpoint c₀ m < S / 2 := by
      change (S * m ^ deltaZero) * selectedEndpoint c₀ m < _
      rw [mul_assoc]
      change S * modelNeckRadius deltaZero c₀ m < _
      calc
        _ < S * (1 / 16) := mul_lt_mul_of_pos_left neck.radius_lt hS
        _ < _ := by linarith
    intro x hx
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  · rw [data.signedCore]
    exact (le_max_left _ _).trans hΛ.le
  · rw [data.signedCore, data.domain_eq]
  · rw [data.signedBox, data.domain_eq]
  · rwa [data.level]
  · rw [hBudgetM]
    positivity
  · rw [hBudgetW]
    positivity
  · rw [hBudgetI]
    exact mul_nonneg (mul_nonneg hCF hε.le)
      ((div_pos (pow_pos hm 3) (neckScale_pos hS hm)).le)
  · rw [data.initialSlopeDefectSet_eq (neck.endpoint_pos hm)]
    exact bddAbove_singleton


/-- One initial height threshold gives the strict selected endpoint margins and
the exact centered neck. -/
theorem exists_selected_neck_with_stage {stage : ℝ} (hStage : 0 < stage) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ c₀ ≤ 1 ∧ ∃ mStar : ℝ, 0 < mStar ∧ mStar ≤ stage ∧
      ∀ {m : ℝ}, 0 < m → m < mStar →
        ModelLabelNeck m deltaZero two_lt_deltaZero c₀ ∧
          max (Real.exp (3 * deltaZero / 20 + 1)) 8 < selectedEndpoint c₀ m := by
  obtain ⟨c₀, hc₀, hc₁, hNeck⟩ := exists_modelLabelNeck deltaZero two_lt_deltaZero
  obtain ⟨m₀, hm₀, hEndpoint⟩ := exists_modelEndpoint_gt deltaZero two_lt_deltaZero hc₀
    (max (Real.exp (3 * deltaZero / 20 + 1)) 8)
  refine ⟨c₀, hc₀, hc₁, min m₀ (min c₀ stage), lt_min hm₀ (lt_min hc₀ hStage),
    (min_le_right _ _).trans (min_le_right _ _), ?_⟩
  intro m hm hSmall
  exact ⟨hNeck hm (hSmall.trans_le ((min_le_right _ _).trans (min_le_left _ _))),
    hEndpoint m hm (hSmall.trans_le (min_le_left _ _))⟩

theorem MatchesModelAtZero.physicalSignedLabel_coordinate {C : Chart} {S m c₀ : ℝ}
    (data : MatchesModelAtZero C S m c₀) (neck : ModelLabelNeck m deltaZero two_lt_deltaZero c₀)
    (hS : 0 < S) (hm : 0 < m) {y : ℝ} (hy : y ∈ C.domain 0) :
    S04.Prop02ForcingCoordinates.physicalSignedLabel C 0 (C.coordinate 0 y) = y := by
  rw [S04.Prop02ForcingCoordinates.physicalSignedLabel, data.chart_inverse neck hS hm hy,
    data.coordinate_eq hy, data.centre, sub_zero, sign_mul, sign_pos (neckScale_pos hS hm),
    one_mul, heightCoordinate_profile, sign_mul_abs]

end DropFormation.Manuscript.AppF.Prop01Model
