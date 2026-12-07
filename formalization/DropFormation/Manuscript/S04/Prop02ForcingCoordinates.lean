import DropFormation.Manuscript.S04.Prop02
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Data.Sign.Basic

/-!
# The forcing and curvature in the signed chart

The profile identity gives the nonsingular multiplier of the divided
difference. The chart inverse identifies this quotient with the physical
forcing and fixes the length by the two curvatures at the minimum.
-/

open Filter Set SignType
open scoped Topology

noncomputable section

namespace DropFormation.Manuscript.S04.Prop02ForcingCoordinates

open DropFormation.Manuscript.S03.Prop01 (deltaZero two_lt_deltaZero)
open Similarity

/-- The continuous factor in the divided difference formula for the signed
forcing in §6. -/
def forcingFactor (δ : ℝ) (hδ : 2 < δ) (y : ℝ) : ℝ :=
  δ * (profile δ hδ y + (2 * δ - 1)) ^ (2 * δ - 2)

/-- The signed forcing with its divided-difference continuation at the centre. -/
def signedForcing (δ : ℝ) (hδ : 2 < δ) (U : ℝ → ℝ) (y : ℝ) : ℝ :=
  forcingFactor δ hδ y * dslope U 0 y

private theorem profile_gt_one_off_origin {δ y : ℝ} (hδ : 2 < δ) (hy : y ≠ 0) :
    1 < profile δ hδ y := by
  apply lt_of_le_of_ne (one_le_profile δ hδ y)
  intro h
  have hZ := heightCoordinate_profile δ hδ y
  rw [← h, heightCoordinate_one] at hZ
  exact (abs_pos.mpr hy).ne' hZ.symm

private theorem heightCoordinate_profile_sq (δ : ℝ) (hδ : 2 < δ) (y : ℝ) :
    (profile δ hδ y - 1) * (profile δ hδ y + (2 * δ - 1)) ^ (2 * δ - 1) = y ^ (2 : ℕ) := by
  let x := profile δ hδ y
  let c := 2 * δ - 1
  let B := x + c
  have hx₁ : 1 ≤ x := one_le_profile δ hδ y
  have hB : 0 < B := by unfold B c; linarith
  have hBPow : (B ^ (c / 2)) ^ (2 : ℕ) = B ^ c := by
    rw [← Real.rpow_two, ← Real.rpow_mul hB.le]
    congr 1
    ring
  have hCoord := heightCoordinate_profile δ hδ y
  change Real.sqrt (x - 1) * B ^ (c / 2) = |y| at hCoord
  have h := congrArg (fun z : ℝ => z ^ (2 : ℕ)) hCoord
  rw [mul_pow, Real.sq_sqrt (sub_nonneg.mpr hx₁), hBPow, sq_abs] at h
  exact h

/-- The multiplier \(y/(ff')\) of the divided difference reduces to a power
of the height using the implicit profile equation. -/
theorem label_div_profile_mul_deriv_eq_forcingFactor {δ y : ℝ} (hδ : 2 < δ) (hy : y ≠ 0) :
    y / (profile δ hδ y * deriv (profile δ hδ) y) = forcingFactor δ hδ y := by
  let f := profile δ hδ
  let x := f y
  let c := 2 * δ - 1
  let B := x + c
  have hδ₀ : 0 < δ := by linarith
  have hx : 1 < x := profile_gt_one_off_origin hδ hy
  have hx₀ : 0 < x := zero_lt_one.trans hx
  have hx₁ : 0 < x - 1 := sub_pos.mpr hx
  have hB : 0 < B := by unfold B c; linarith
  have hD := profile_deriv_mul_label δ hδ y
  change y * deriv f y = (x - 1) * B / (δ * x) at hD
  have hMul : y * (x * deriv f y) = (x - 1) * B / δ := by
    rw [show y * (x * deriv f y) = x * (y * deriv f y) by ring, hD]
    field_simp [hδ₀.ne', hx₀.ne']
  have hD₀ : x * deriv f y ≠ 0 := by
    intro h
    rw [h, mul_zero] at hMul
    exact (div_pos (mul_pos hx₁ hB) hδ₀).ne' hMul.symm
  have hSq : (x - 1) * B ^ c = y ^ (2 : ℕ) := heightCoordinate_profile_sq δ hδ y
  change y / (x * deriv f y) = δ * B ^ (2 * δ - 2)
  have hExp : 2 * δ - 2 = c - 1 := by unfold c; ring
  rw [hExp, Real.rpow_sub_one hB.ne']
  apply (div_eq_iff hD₀).mpr
  apply (mul_right_inj' hy).mp
  calc
    y * y = (x - 1) * B ^ c := by simpa only [pow_two] using hSq.symm
    _ = (δ * (B ^ c / B)) * ((x - 1) * B / δ) := by field_simp [hB.ne', hδ₀.ne']
    _ = y * ((δ * (B ^ c / B)) * (x * deriv f y)) := by rw [← hMul]; ring

theorem forcingFactor_continuousAt (δ : ℝ) (hδ : 2 < δ) (y : ℝ) :
    ContinuousAt (forcingFactor δ hδ) y := by
  have hy : profile δ hδ y + (2 * δ - 1) ≠ 0 := by linarith [one_le_profile δ hδ y]
  exact (((continuous_profile δ hδ).continuousAt.add continuousAt_const).rpow_const
    (Or.inl hy)).const_mul δ

theorem forcingFactor_differentiableAt (δ : ℝ) (hδ : 2 < δ) (y : ℝ) :
    DifferentiableAt ℝ (forcingFactor δ hδ) y := by
  have hy : profile δ hδ y + (2 * δ - 1) ≠ 0 := by linarith [one_le_profile δ hδ y]
  exact ((((analyticAt_profile δ hδ y).differentiableAt.add_const (2 * δ - 1)).rpow_const
    (Or.inl hy)).const_mul δ)

/-- The continued forcing has the original quotient value away from the centre. -/
theorem signedForcing_eq_quotient {δ y : ℝ} (hδ : 2 < δ) (U : ℝ → ℝ) (hy : y ≠ 0) :
    signedForcing δ hδ U y = (U y - U 0) / (profile δ hδ y * deriv (profile δ hδ) y) := by
  rw [signedForcing, dslope_of_ne U hy, slope_def_field, sub_zero,
    ← label_div_profile_mul_deriv_eq_forcingFactor hδ hy]
  rw [mul_comm, div_mul_div_cancel₀ hy]

theorem signedForcing_at_zero (δ : ℝ) (hδ : 2 < δ) (U : ℝ → ℝ) :
    signedForcing δ hδ U 0 = δ * (1 + (2 * δ - 1)) ^ (2 * δ - 2) * deriv U 0 := by
  simp only [signedForcing, forcingFactor, dslope_same, profile_zero]

theorem signedForcing_continuousAt_zero {δ : ℝ} (hδ : 2 < δ) {U : ℝ → ℝ}
    (hU : DifferentiableAt ℝ U 0) : ContinuousAt (signedForcing δ hδ U) 0 :=
  (forcingFactor_continuousAt δ hδ 0).mul (continuousAt_dslope_same.mpr hU)

/-- At the centre, the normalized signed chart fixes the positive length scale
by the physical and similarity curvatures. -/
theorem chart_scale_eq_curvature {μ σ : ℝ} {C : Prop02.Chart}
    {P : Prop02.Parameters μ} {times : Set ℝ}
    (h : Prop02.ChartHypotheses C P times) (hσ : σ ∈ times)
    (hHeight : ∀ᶠ z in 𝓝 (C.centre σ), DifferentiableAt ℝ (C.H σ) z)
    (hSecond : DifferentiableAt ℝ (deriv (C.H σ)) (C.centre σ))
    (hCurvature : 0 < deriv (deriv (C.H σ)) (C.centre σ)) :
    C.l σ = Real.sqrt (C.m σ *
      deriv (deriv (profile deltaZero two_lt_deltaZero)) 0 /
      deriv (deriv (C.H σ)) (C.centre σ)) := by
  let f := profile deltaZero two_lt_deltaZero
  let s := C.coordinate σ
  let H := C.H σ
  have hl := h.scale_pos σ hσ
  have hm := h.mass_pos σ hσ
  have hs₀ : s 0 = C.centre σ := by
    simp [s, Prop02.Chart.coordinate, h.chart_centre σ hσ]
  have hInside : (0 : ℝ) ∈ Ioo (C.left σ) (C.right σ) :=
    ⟨h.left_negative σ hσ, h.right_positive σ hσ⟩
  have hCoord (y : ℝ) (hy : y ∈ C.domain σ) :
      HasDerivAt s (C.l σ * C.slope σ y) y :=
    ((h.chart_spatial_derivative σ hσ y hy).const_mul (C.l σ)).const_add (C.centre σ)
  have hCoord₀ : HasDerivAt s (C.l σ) 0 := by
    simpa only [h.chart_slope_centre σ hσ, mul_one] using
      hCoord 0 (Ioo_subset_Icc_self hInside)
  have hHeightNear : ∀ᶠ y in 𝓝 (0 : ℝ), DifferentiableAt ℝ H (s y) := by
    have ht := hCoord₀.continuousAt.tendsto
    rw [hs₀] at ht
    exact ht.eventually hHeight
  have hCompose (y : ℝ) (hy : y ∈ Ioo (C.left σ) (C.right σ)) :
      H ∘ s =ᶠ[𝓝 y] fun z => C.m σ * f z := by
    have hDom : C.domain σ ∈ 𝓝 y := Icc_mem_nhds hy.1 hy.2
    filter_upwards [hDom] with z hz
    have hz' : H (s z) / C.m σ = f z := h.chart_inverse σ hσ z hz
    exact ((div_eq_iff hm.ne').mp hz').trans (mul_comm _ _)
  have hDerivative (y : ℝ) (hy : y ∈ Ioo (C.left σ) (C.right σ))
      (hH : DifferentiableAt ℝ H (s y)) :
      deriv H (s y) * (C.l σ * C.slope σ y) = C.m σ * deriv f y := by
    have hLeft := hH.hasDerivAt.comp y (hCoord y (Ioo_subset_Icc_self hy))
    have hf : HasDerivAt f (deriv f y) y :=
      (analyticAt_profile deltaZero two_lt_deltaZero y).differentiableAt.hasDerivAt
    exact hLeft.unique ((hf.const_mul (C.m σ)).congr_of_eventuallyEq (hCompose y hy))
  have hf₀ : deriv f 0 = 0 := by
    have hEven : (fun y : ℝ => f (-y)) = f :=
      funext (profile_even deltaZero two_lt_deltaZero)
    have hd := deriv_comp_neg f (0 : ℝ)
    rw [hEven, neg_zero] at hd
    linarith
  have hH₀ : deriv H (s 0) = 0 := by
    have hd := hDerivative 0 hInside hHeightNear.self_of_nhds
    rw [h.chart_slope_centre σ hσ, mul_one, hf₀, mul_zero] at hd
    exact (mul_eq_zero.mp hd).resolve_right hl.ne'
  have hCurvChain : HasDerivAt (deriv H ∘ s)
      (deriv (deriv H) (C.centre σ) * C.l σ) 0 :=
    hSecond.hasDerivAt.comp_of_eq 0 hCoord₀ hs₀.symm
  have hHeightLimit : Tendsto (fun y : ℝ => y⁻¹ * deriv H (s y)) (𝓝[≠] (0 : ℝ))
      (𝓝 (deriv (deriv H) (C.centre σ) * C.l σ)) := by
    simpa only [zero_add, Function.comp_apply, hH₀, sub_zero, smul_eq_mul] using
      hCurvChain.tendsto_slope_zero
  have hSlopeContinuous : ContinuousAt (C.slope σ) (0 : ℝ) :=
    (h.chart_slope_continuous σ hσ).continuousAt (Icc_mem_nhds hInside.1 hInside.2)
  have hSlopeLimit : Tendsto (fun y : ℝ => C.l σ * C.slope σ y) (𝓝[≠] (0 : ℝ))
      (𝓝 (C.l σ)) := by
    simpa only [h.chart_slope_centre σ hσ, mul_one] using
      (hSlopeContinuous.const_mul (C.l σ)).tendsto.mono_left
        (nhdsWithin_le_nhds : 𝓝[≠] (0 : ℝ) ≤ 𝓝 (0 : ℝ))
  have hProfileLimit : Tendsto (fun y : ℝ => y⁻¹ * deriv f y) (𝓝[≠] (0 : ℝ))
      (𝓝 (deriv (deriv f) 0)) := by
    have hd : HasDerivAt (deriv f) (deriv (deriv f) 0) 0 :=
      (analyticAt_profile deltaZero two_lt_deltaZero 0).deriv.differentiableAt.hasDerivAt
    simpa only [zero_add, hf₀, sub_zero, smul_eq_mul] using hd.tendsto_slope_zero
  have hSlopes : (fun y : ℝ => (y⁻¹ * deriv H (s y)) * (C.l σ * C.slope σ y)) =ᶠ[𝓝 (0 : ℝ)]
      fun y => C.m σ * (y⁻¹ * deriv f y) := by
    filter_upwards [Ioo_mem_nhds hInside.1 hInside.2, hHeightNear] with y hy hHy
    calc
      _ = y⁻¹ * (deriv H (s y) * (C.l σ * C.slope σ y)) := mul_assoc _ _ _
      _ = y⁻¹ * (C.m σ * deriv f y) := by rw [hDerivative y hy hHy]
      _ = _ := mul_left_comm _ _ _
  have hCurv : deriv (deriv H) (C.centre σ) * C.l σ * C.l σ = C.m σ * deriv (deriv f) 0 :=
    tendsto_nhds_unique_of_eventuallyEq (hHeightLimit.mul hSlopeLimit)
      (Filter.Tendsto.const_mul (C.m σ) hProfileLimit) (hSlopes.filter_mono nhdsWithin_le_nhds)
  have hSquare : C.m σ * deriv (deriv f) 0 / deriv (deriv H) (C.centre σ) = C.l σ ^ 2 := by
    apply (div_eq_iff hCurvature.ne').2
    calc
      _ = deriv (deriv H) (C.centre σ) * C.l σ * C.l σ := hCurv.symm
      _ = _ := by ring
  change C.l σ = Real.sqrt (C.m σ * deriv (deriv f) 0 / deriv (deriv H) (C.centre σ))
  rw [hSquare, Real.sqrt_sq_eq_abs, abs_of_pos hl]

/-- The actual closure forcing in minimum-height units as a function of the
signed label. -/
def chartForcingInput (C : Prop02.Chart) (σ y : ℝ) : ℝ :=
  C.E σ (C.coordinate σ y) / C.m σ

/-- The signed forcing obtained by continuing the actual closure forcing. -/
def chartSignedForcing (C : Prop02.Chart) (σ : ℝ) : ℝ → ℝ :=
  signedForcing deltaZero two_lt_deltaZero (chartForcingInput C σ)

private theorem coordinate_at_origin {μ σ : ℝ} {C : Prop02.Chart} {P : Prop02.Parameters μ}
    {times : Set ℝ} (h : Prop02.ChartHypotheses C P times) (hσ : σ ∈ times) :
    C.coordinate σ 0 = C.centre σ := by
  simp [Prop02.Chart.coordinate, h.chart_centre σ hσ]

private theorem origin_mem_domain {μ σ : ℝ} {C : Prop02.Chart} {P : Prop02.Parameters μ}
    {times : Set ℝ} (h : Prop02.ChartHypotheses C P times) (hσ : σ ∈ times) :
    (0 : ℝ) ∈ C.domain σ :=
  ⟨(h.left_negative σ hσ).le, (h.right_positive σ hσ).le⟩

/-- Away from the centre, the continued forcing is the physical quotient of §3. -/
theorem chartSignedForcing_eq_physical_quotient {μ σ y : ℝ} {C : Prop02.Chart}
    {P : Prop02.Parameters μ} {times : Set ℝ} (h : Prop02.ChartHypotheses C P times)
    (hσ : σ ∈ times) (hy : y ≠ 0) :
    chartSignedForcing C σ y = (C.E σ (C.coordinate σ y) - C.E σ (C.centre σ)) /
      (C.m σ * profile deltaZero two_lt_deltaZero y * deriv (profile deltaZero two_lt_deltaZero) y) := by
  rw [chartSignedForcing, signedForcing_eq_quotient two_lt_deltaZero _ hy, chartForcingInput,
    chartForcingInput, coordinate_at_origin h hσ, ← sub_div, div_div]
  congr 1
  ring

/-- The chart's endpoint forcing is the continued physical quotient when its
modulated forcing is formed from the two jets as in §3. -/
theorem endpointForcing_eq_chartSignedForcing {μ σ y : ℝ} {C : Prop02.Chart}
    {P : Prop02.Parameters μ} {times : Set ℝ} (h : Prop02.ChartHypotheses C P times)
    (hσ : σ ∈ times) (hy : y ∈ C.domain σ)
    (hMod : C.W σ y = chartSignedForcing C σ y * C.slope σ y - C.M₀ σ - C.M₁ σ * C.S σ y) :
    C.endpointForcing σ y = chartSignedForcing C σ y := by
  have hs := P.a₁_pos.trans_le (h.chart_slope σ hσ y hy).1
  apply (div_eq_iff hs.ne').mpr
  rw [hMod]
  ring

/-- The signed label constructed from the physical height on the neck. -/
def physicalSignedLabel (C : Prop02.Chart) (σ s : ℝ) : ℝ :=
  (sign (s - C.centre σ) : ℝ) * heightCoordinate deltaZero (C.normalizedHeight σ s)

private theorem chart_strictMono {μ σ : ℝ} {C : Prop02.Chart} {P : Prop02.Parameters μ}
    {times : Set ℝ} (h : Prop02.ChartHypotheses C P times) (hσ : σ ∈ times) :
    StrictMonoOn (C.S σ) (C.domain σ) := by
  have hc : ContinuousOn (C.S σ) (C.domain σ) :=
    fun y hy => (h.chart_spatial_derivative σ hσ y hy).continuousAt.continuousWithinAt
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _) hc
  intro y hy
  have hy' : y ∈ C.domain σ := interior_subset hy
  rw [(h.chart_spatial_derivative σ hσ y hy').deriv]
  exact P.a₁_pos.trans_le (h.chart_slope σ hσ y hy').1

/-- The formula for the signed label inverts the actual chart on its full
closed signed domain. -/
theorem physicalSignedLabel_coordinate {μ σ y : ℝ} {C : Prop02.Chart} {P : Prop02.Parameters μ}
    {times : Set ℝ} (h : Prop02.ChartHypotheses C P times) (hσ : σ ∈ times)
    (hy : y ∈ C.domain σ) : physicalSignedLabel C σ (C.coordinate σ y) = y := by
  have hz := origin_mem_domain h hσ
  have hS := chart_strictMono h hσ
  have hc : C.coordinate σ y - C.centre σ = C.l σ * C.S σ y := by
    unfold Prop02.Chart.coordinate
    ring
  have hSign : sign (C.coordinate σ y - C.centre σ) = sign y := by
    rw [hc, sign_mul, sign_pos (h.scale_pos σ hσ), one_mul]
    rcases lt_trichotomy y 0 with hy₀ | rfl | hy₀
    · have hSneg := hS hy hz hy₀
      rw [h.chart_centre σ hσ] at hSneg
      rw [sign_neg hSneg, sign_neg hy₀]
    · rw [h.chart_centre σ hσ]
    · have hSpos := hS hz hy hy₀
      rw [h.chart_centre σ hσ] at hSpos
      rw [sign_pos hSpos, sign_pos hy₀]
  rw [physicalSignedLabel, hSign, h.chart_inverse σ hσ y hy, heightCoordinate_profile, sign_mul_abs]

private theorem neck_mem_nhds_centre {μ σ : ℝ} {C : Prop02.Chart} {P : Prop02.Parameters μ}
    {times : Set ℝ} (h : Prop02.ChartHypotheses C P times) (hσ : σ ∈ times) :
    C.neck ∈ 𝓝 (C.centre σ) := by
  have hl := h.left_negative σ hσ
  have hr := h.right_positive σ hσ
  have hl' : C.left σ ∈ C.domain σ := ⟨le_rfl, hl.le.trans hr.le⟩
  have hr' : C.right σ ∈ C.domain σ := ⟨hl.le.trans hr.le, le_rfl⟩
  have hS := chart_strictMono h hσ
  have hL := hS hl' (origin_mem_domain h hσ) hl
  have hR := hS (origin_mem_domain h hσ) hr' hr
  rw [h.chart_centre σ hσ] at hL hR
  have hLp : C.neckStart < C.centre σ := by
    rw [← h.chart_left_edge σ hσ, Prop02.Chart.coordinate]
    linarith only [mul_neg_of_pos_of_neg (h.scale_pos σ hσ) hL]
  have hRp : C.centre σ < C.neckEnd := by
    rw [← h.chart_right_edge σ hσ, Prop02.Chart.coordinate]
    linarith only [mul_pos (h.scale_pos σ hσ) hR]
  exact Icc_mem_nhds hLp hRp

/-- At the minimum the inverse label has derivative `1/l`, with the
normalization read from the actual chart. -/
theorem hasDerivAt_physicalSignedLabel_centre {μ σ : ℝ} {C : Prop02.Chart} {P : Prop02.Parameters μ}
    {times : Set ℝ} (h : Prop02.ChartHypotheses C P times) (hσ : σ ∈ times) :
    HasDerivAt (physicalSignedLabel C σ) (C.l σ)⁻¹ (C.centre σ) := by
  let L := physicalSignedLabel C σ
  let Z (s : ℝ) := heightCoordinate deltaZero (C.normalizedHeight σ s)
  have hNeck := neck_mem_nhds_centre h hσ
  have hLabel₀ : L (C.centre σ) = 0 := by
    simpa only [L, coordinate_at_origin h hσ] using
      physicalSignedLabel_coordinate h hσ (origin_mem_domain h hσ)
  have hX₀ : C.normalizedHeight σ (C.centre σ) = 1 := by
    simpa only [coordinate_at_origin h hσ, profile_zero] using
      h.chart_inverse σ hσ 0 (origin_mem_domain h hσ)
  have hZ₀ : Z (C.centre σ) = 0 := by simp [Z, hX₀, heightCoordinate_one]
  have hZ : ContinuousAt Z (C.centre σ) := by
    have hH := (h.height_on_neck_continuous σ hσ).continuousAt hNeck
    exact (continuous_heightCoordinate two_lt_deltaZero).continuousAt.comp (hH.div_const _)
  have hAbs : ∀ᶠ s in 𝓝 (C.centre σ), |L s| = Z s := by
    filter_upwards [hNeck] with s hs
    have hImage : s ∈ C.coordinate σ '' C.domain σ := by rwa [h.chart_range σ hσ]
    obtain ⟨y, hy, rfl⟩ := hImage
    rw [show L (C.coordinate σ y) = y from physicalSignedLabel_coordinate h hσ hy]
    unfold Z
    rw [h.chart_inverse σ hσ y hy, heightCoordinate_profile]
  have hLC : ContinuousAt L (C.centre σ) := by
    rw [ContinuousAt, hLabel₀, Metric.tendsto_nhds]
    intro ε hε
    have hTZ : Tendsto Z (𝓝 (C.centre σ)) (𝓝 0) := hZ₀ ▸ hZ.tendsto
    filter_upwards [Metric.tendsto_nhds.mp hTZ ε hε, hAbs] with s hs hAbsS
    have hs' : |Z s| < ε := by simpa only [Real.dist_eq, sub_zero] using hs
    rw [Real.dist_eq, sub_zero, hAbsS]
    exact (le_abs_self _).trans_lt hs'
  have hCoord : HasDerivAt (C.coordinate σ) (C.l σ) (L (C.centre σ)) := by
    rw [hLabel₀]
    change HasDerivAt (fun y => C.centre σ + C.l σ * C.S σ y) (C.l σ) 0
    simpa only [h.chart_slope_centre σ hσ, mul_one] using
      ((h.chart_spatial_derivative σ hσ 0 (origin_mem_domain h hσ)).const_mul (C.l σ)).const_add (C.centre σ)
  have hInv : ∀ᶠ s in 𝓝 (C.centre σ), C.coordinate σ (L s) = s := by
    filter_upwards [hNeck] with s hs
    have hImage : s ∈ C.coordinate σ '' C.domain σ := by rwa [h.chart_range σ hσ]
    obtain ⟨y, hy, rfl⟩ := hImage
    rw [show L (C.coordinate σ y) = y from physicalSignedLabel_coordinate h hσ hy]
  exact HasDerivAt.of_local_left_inverse hLC hCoord (h.scale_pos σ hσ).ne' hInv

/-- A twice continuously differentiable input has a differentiable divided
difference at zero, with derivative half the second derivative. -/
theorem hasDerivAt_dslope_zero {U : ℝ → ℝ} (hU : ContDiffAt ℝ 2 U 0) :
    HasDerivAt (dslope U 0) (deriv (deriv U) 0 / 2) 0 := by
  have hUwithin : ContDiffWithinAt ℝ 2 U (univ : Set ℝ) 0 := hU
  rcases hUwithin.contDiffOn' (m := 2) le_rfl (by norm_num) with ⟨s, hs, hs₀, hsU⟩
  have hUon : ContDiffOn ℝ 2 U s := by simpa using hsU
  obtain ⟨r, hr, hrsub⟩ := Metric.mem_nhds_iff.mp (hs.mem_nhds hs₀)
  let I := Metric.ball (0 : ℝ) r
  have hI₀ : 0 ∈ I := Metric.mem_ball_self hr
  have hIunique : UniqueDiffOn ℝ I := Metric.isOpen_ball.uniqueDiffOn
  have hI1 : iteratedDerivWithin 1 U I 0 = deriv U 0 := by
    rw [iteratedDerivWithin_eq_iteratedDeriv hIunique (hU.of_le (by norm_num)) hI₀, iteratedDeriv_one]
  have hI2 : iteratedDerivWithin 2 U I 0 = deriv (deriv U) 0 := by
    rw [iteratedDerivWithin_eq_iteratedDeriv hIunique hU hI₀]
    change iteratedDeriv (1 + 1) U 0 = deriv (deriv U) 0
    rw [iteratedDeriv_succ, iteratedDeriv_one]
  have hPoly (x : ℝ) : taylorWithinEval U 2 I 0 x =
      U 0 + deriv U 0 * x + (deriv (deriv U) 0 / 2) * x ^ (2 : ℕ) := by
    rw [taylorWithinEval_succ U 1 I 0 x, taylorWithinEval_succ U 0 I 0 x,
      taylor_within_zero_eval, hI1, hI2]
    norm_num [Nat.factorial, smul_eq_mul]
    ring
  have hTaylor : Tendsto (fun x : ℝ => (x ^ (2 : ℕ))⁻¹ *
      (U x - (U 0 + deriv U 0 * x + (deriv (deriv U) 0 / 2) * x ^ (2 : ℕ)))) (𝓝 0) (𝓝 0) := by
    have ht := taylor_tendsto (convex_ball (0 : ℝ) r) hI₀ (hUon.mono hrsub)
    rw [nhdsWithin_eq_nhds.mpr (Metric.ball_mem_nhds (0 : ℝ) hr)] at ht
    have hPolyBall (x : ℝ) : taylorWithinEval U 2 (Metric.ball (0 : ℝ) r) 0 x =
        U 0 + deriv U 0 * x + (deriv (deriv U) 0 / 2) * x ^ (2 : ℕ) := hPoly x
    simpa only [sub_zero, smul_eq_mul, hPolyBall] using ht
  rw [hasDerivAt_iff_tendsto_slope]
  have hT := (tendsto_const_nhds (x := deriv (deriv U) 0 / 2)).add
    (hTaylor.mono_left (nhdsWithin_le_nhds : 𝓝[≠] (0 : ℝ) ≤ 𝓝 (0 : ℝ)))
  simp only [add_zero] at hT
  refine hT.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hx₀ : x ≠ 0 := hx
  rw [slope_def_field, dslope_of_ne U hx₀, slope_def_field, dslope_same, sub_zero]
  field_simp [hx₀]
  ring

/-- The signed forcing quotient has a genuine derivative at the centre under
the twice differentiable forcing regularity used in Proposition 6.1. -/
theorem signedForcing_differentiableAt_zero {δ : ℝ} (hδ : 2 < δ) {U : ℝ → ℝ}
    (hU : ContDiffAt ℝ 2 U 0) : DifferentiableAt ℝ (signedForcing δ hδ U) 0 :=
  (forcingFactor_differentiableAt δ hδ 0).mul (hasDerivAt_dslope_zero hU).differentiableAt

/-- The differentiated modulation jet is taken from the actual continued
forcing multiplied by the inverse chart slope. -/
theorem chartSignedForcingProduct_differentiableAt_zero {C : Prop02.Chart} {σ : ℝ}
    (hU : ContDiffAt ℝ 2 (chartForcingInput C σ) 0)
    (hS : DifferentiableAt ℝ (C.slope σ) 0) :
    DifferentiableAt ℝ (fun y => chartSignedForcing C σ y * C.slope σ y) 0 :=
  (signedForcing_differentiableAt_zero two_lt_deltaZero hU).mul hS

/-- The canonical subtraction of the two modulation jets leaves zero value
and zero first derivative at the centre of the actual chart. -/
theorem chart_modulated_forcing_zero_jet {μ σ : ℝ} {C : Prop02.Chart}
    {P : Prop02.Parameters μ} {times : Set ℝ} (h : Prop02.ChartHypotheses C P times)
    (hσ : σ ∈ times) (hU : ContDiffAt ℝ 2 (chartForcingInput C σ) 0)
    (hS : DifferentiableAt ℝ (C.slope σ) 0)
    (hM₀ : C.M₀ σ = chartSignedForcing C σ 0 * C.slope σ 0)
    (hM₁ : C.M₁ σ = deriv (fun y => chartSignedForcing C σ y * C.slope σ y) 0)
    (hMod : ∀ y ∈ C.domain σ, C.W σ y =
      chartSignedForcing C σ y * C.slope σ y - C.M₀ σ - C.M₁ σ * C.S σ y) :
    C.W σ 0 = 0 ∧ HasDerivAt (C.W σ) 0 0 := by
  let P₀ y := chartSignedForcing C σ y * C.slope σ y
  have hD₀ := origin_mem_domain h hσ
  have hS₀ : HasDerivAt (C.S σ) 1 0 := by
    simpa only [h.chart_slope_centre σ hσ] using h.chart_spatial_derivative σ hσ 0 hD₀
  have hP : HasDerivAt P₀ (C.M₁ σ) 0 := by
    rw [hM₁]
    exact (chartSignedForcingProduct_differentiableAt_zero hU hS).hasDerivAt
  constructor
  · rw [hMod 0 hD₀, hM₀, h.chart_centre σ hσ, sub_self, mul_zero, sub_zero]
  · have hRaw : HasDerivAt (fun y => P₀ y - C.M₀ σ - C.M₁ σ * C.S σ y) 0 0 := by
      simpa only [mul_one, sub_self] using (hP.sub_const (C.M₀ σ)).fun_sub
        (hS₀.const_mul (C.M₁ σ))
    apply hRaw.congr_of_eventuallyEq
    have hD : C.domain σ ∈ 𝓝 (0 : ℝ) := Icc_mem_nhds (h.left_negative σ hσ) (h.right_positive σ hσ)
    filter_upwards [hD] with y hy
    exact hMod y hy

/-- The derivative of the signed root is the reciprocal of the positive
length scale computed from the curvatures. -/
theorem hasDerivAt_physicalSignedLabel_curvature {μ σ : ℝ} {C : Prop02.Chart}
    {P : Prop02.Parameters μ} {times : Set ℝ} (h : Prop02.ChartHypotheses C P times)
    (hσ : σ ∈ times)
    (hHeight : ∀ᶠ z in 𝓝 (C.centre σ), DifferentiableAt ℝ (C.H σ) z)
    (hSecond : DifferentiableAt ℝ (deriv (C.H σ)) (C.centre σ))
    (hCurvature : 0 < deriv (deriv (C.H σ)) (C.centre σ)) :
    HasDerivAt (physicalSignedLabel C σ)
      (Real.sqrt (C.m σ * deriv (deriv (profile deltaZero two_lt_deltaZero)) 0 /
        deriv (deriv (C.H σ)) (C.centre σ)))⁻¹ (C.centre σ) := by
  rw [← chart_scale_eq_curvature h hσ hHeight hSecond hCurvature]
  exact hasDerivAt_physicalSignedLabel_centre h hσ

end DropFormation.Manuscript.S04.Prop02ForcingCoordinates
