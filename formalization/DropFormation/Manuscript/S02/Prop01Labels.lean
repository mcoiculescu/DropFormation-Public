import DropFormation.Manuscript.S02.Prop01Slab
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Topology.Order.MonotoneContinuity
import Mathlib.Tactic.LinearCombination

/-!
# Proposition 2.1, volume labels

This file constructs the volume-label map from the section area and flux,
using the mass balance already established by the slab calculation.
-/

namespace DropFormation.Manuscript.S02.Prop01Labels

open MeasureTheory Set Filter
open scoped Topology

/-- The volume-label map on the periodic lift, with base point (z₀,t₀). -/
noncomputable def volumeLabel (h Q : ℝ → ℝ → ℝ) (z₀ t₀ z t : ℝ) : ℝ :=
  (∫ x in z₀..z, h x t ^ 2) - (1 / Real.pi) * ∫ τ in t₀..t, Q z₀ τ

/-- The initial volume coordinate of one axial period. -/
noncomputable def labelPeriod (h : ℝ → ℝ → ℝ) (L t₀ : ℝ) : ℝ :=
  ∫ x in 0..L, h x t₀ ^ 2

/-- Differentiation of the label with respect to the axial coordinate. -/
theorem hasDerivAt_volumeLabel_axial {h Q : ℝ → ℝ → ℝ} (z₀ t₀ z t : ℝ)
    (hh : Continuous (fun x => h x t)) :
    HasDerivAt (fun x => volumeLabel h Q z₀ t₀ x t) (h z t ^ 2) z := by
  have hArea := hh.pow 2
  have hFTC := intervalIntegral.integral_hasDerivAt_right
    (hArea.intervalIntegrable z₀ z) (hArea.stronglyMeasurableAtFilter volume (𝓝 z))
    hArea.continuousAt
  exact hFTC.sub_const _

/-- An affine change of variables transfers the derivative of a unit-interval integral
to arbitrary fixed endpoints. -/
private theorem hasDerivAt_fixedIntegral {F F' : ℝ → ℝ → ℝ} (a b t : ℝ)
    (hF : Continuous (fun p : ℝ × ℝ => F p.1 p.2))
    (hF' : Continuous (fun p : ℝ × ℝ => F' p.1 p.2))
    (hd : ∀ x r, HasDerivAt (fun y => F y r) (F' x r) x) :
    HasDerivAt (fun x => ∫ r in a..b, F x r) (∫ r in a..b, F' t r) t := by
  let c := b - a
  have hRescale (f : ℝ → ℝ) :
      (∫ r in a..b, f r) = c * ∫ r in 0..1, f (c * r + a) := by
    symm
    simpa only [smul_eq_mul, mul_zero, zero_add, mul_one, c, sub_add_cancel] using
      intervalIntegral.smul_integral_comp_mul_add (a := 0) (b := 1) f c a
  have hAffine : Continuous (fun p : ℝ × ℝ => (p.1, c * p.2 + a)) :=
    continuous_fst.prodMk ((continuous_const.mul continuous_snd).add continuous_const)
  have res := (Prop01Slab.hasDerivAt_unitIntegral (F := fun x r => F x (c * r + a))
    (F' := fun x r => F' x (c * r + a)) t (hF.comp hAffine) (hF'.comp hAffine)
    (fun x r => hd x (c * r + a))).const_mul c
  change HasDerivAt (fun x => c * ∫ r in 0..1, F x (c * r + a))
    (c * ∫ r in 0..1, F' t (c * r + a)) t at res
  rw [hRescale (F' t)]
  have hFun : (fun x => ∫ r in a..b, F x r) = (fun x => c * ∫ r in 0..1, F x (c * r + a)) :=
    funext fun x => hRescale (F x)
  rw [hFun]
  exact res

/-- The area continuity equation follows from the section-flux derivative. -/
theorem hasDerivAt_area_from_fluxRate {h : ℝ → ℝ} {t radiusRate fluxGradient : ℝ}
    (hh : HasDerivAt h radiusRate t)
    (hFlux : fluxGradient = -(2 * Real.pi * h t * radiusRate)) :
    HasDerivAt (fun τ => h τ ^ 2) (-fluxGradient / Real.pi) t := by
  rw [hFlux]
  have rate : 2 * h t * radiusRate = -(-(2 * Real.pi * h t * radiusRate)) / Real.pi := by
    field_simp [Real.pi_ne_zero]
  rw [← rate]
  simpa only [Nat.cast_ofNat, Nat.reduceSub, pow_one] using hh.fun_pow 2

/-- Integrating the area continuity equation between fixed axial endpoints. -/
private theorem hasDerivAt_areaIntegral {h Q Qz : ℝ → ℝ → ℝ} (a b t : ℝ)
    (hh : Continuous (fun p : ℝ × ℝ => h p.1 p.2))
    (hQz : Continuous (fun p : ℝ × ℝ => Qz p.1 p.2))
    (hSpace : ∀ z t, HasDerivAt (fun x => Q x t) (Qz z t) z)
    (hMass : ∀ z t, HasDerivAt (fun τ => h z τ ^ 2) (-Qz z t / Real.pi) t) :
    HasDerivAt (fun τ => ∫ x in a..b, h x τ ^ 2) (-(Q b t - Q a t) / Real.pi) t := by
  have hArea : Continuous (fun p : ℝ × ℝ => h p.2 p.1 ^ 2) :=
    (hh.comp continuous_swap).pow 2
  have hAreaT : Continuous (fun p : ℝ × ℝ => -Qz p.2 p.1 / Real.pi) :=
    (hQz.comp continuous_swap).neg.div_const _
  have hRate := hasDerivAt_fixedIntegral a b t hArea hAreaT (fun τ x => hMass x τ)
  have hFluxCont : Continuous (fun z => Qz z t) :=
    hQz.comp (continuous_id.prodMk continuous_const)
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ => hSpace x t) (hFluxCont.intervalIntegrable a b)
  have hValue : (∫ x in a..b, -Qz x t / Real.pi) = -(Q b t - Q a t) / Real.pi := by
    simp only [div_eq_mul_inv, intervalIntegral.integral_mul_const, intervalIntegral.integral_neg, hFTC]
  rw [hValue] at hRate
  exact hRate

/-- Differentiation in time gives the local section flux with the initial-label correction. -/
theorem hasDerivAt_volumeLabel_time {h Q Qz : ℝ → ℝ → ℝ} (z₀ t₀ z t : ℝ)
    (hh : Continuous (fun p : ℝ × ℝ => h p.1 p.2))
    (hQ₀ : Continuous (Q z₀))
    (hQz : Continuous (fun p : ℝ × ℝ => Qz p.1 p.2))
    (hSpace : ∀ x τ, HasDerivAt (fun y => Q y τ) (Qz x τ) x)
    (hMass : ∀ x τ, HasDerivAt (fun v => h x v ^ 2) (-Qz x τ / Real.pi) τ) :
    HasDerivAt (fun τ => volumeLabel h Q z₀ t₀ z τ) (-Q z t / Real.pi) t := by
  have hFlux := intervalIntegral.integral_hasDerivAt_right
    (hQ₀.intervalIntegrable t₀ t) (hQ₀.stronglyMeasurableAtFilter volume (𝓝 t)) hQ₀.continuousAt
  have hLabel := (hasDerivAt_areaIntegral z₀ z t hh hQz hSpace hMass).sub
    (hFlux.const_mul (1 / Real.pi))
  have hValue : -(Q z t - Q z₀ t) / Real.pi - (1 / Real.pi) * Q z₀ t =
      -Q z t / Real.pi := by ring
  rw [hValue] at hLabel
  exact hLabel

/-- The local flux derivatives conserve the volume coordinate of a whole period. -/
theorem labelPeriod_timeInvariant {h Q Qz : ℝ → ℝ → ℝ} (L t t₀ : ℝ)
    (hh : Continuous (fun p : ℝ × ℝ => h p.1 p.2))
    (hQz : Continuous (fun p : ℝ × ℝ => Qz p.1 p.2))
    (hPeriod : ∀ τ, Function.Periodic (fun z => Q z τ) L)
    (hSpace : ∀ z τ, HasDerivAt (fun x => Q x τ) (Qz z τ) z)
    (hMass : ∀ z τ, HasDerivAt (fun v => h z v ^ 2) (-Qz z τ / Real.pi) τ) :
    labelPeriod h L t = labelPeriod h L t₀ := by
  have hZero (τ : ℝ) : HasDerivAt (labelPeriod h L) 0 τ := by
    have hDerivative := hasDerivAt_areaIntegral 0 L τ hh hQz hSpace hMass
    have hShift : Q L τ = Q 0 τ := by
      simpa only [zero_add] using hPeriod τ 0
    rw [hShift, sub_self, neg_zero, zero_div] at hDerivative
    exact hDerivative
  exact is_const_of_deriv_eq_zero (fun τ => (hZero τ).differentiableAt)
    (fun τ => (hZero τ).deriv) t t₀

/-- The volume coordinate of a positive axial period is positive. -/
theorem labelPeriod_pos {h : ℝ → ℝ → ℝ} {L t : ℝ}
    (hL : 0 < L) (hh : Continuous (fun z => h z t)) (hPositive : ∀ z, 0 < h z t) :
    0 < labelPeriod h L t := by
  exact intervalIntegral.integral_pos hL (hh.pow 2).continuousOn
    (fun z _ => sq_nonneg (h z t))
    ⟨0, ⟨le_rfl, hL.le⟩, pow_pos (hPositive 0) 2⟩

/-- Shifting by an integer number of axial periods shifts the coordinate by the same
integer number of volume periods. -/
theorem volumeLabel_shift_int {h Q : ℝ → ℝ → ℝ} {L z₀ t₀ z t : ℝ} (n : ℤ)
    (hh : Continuous (fun x => h x t)) (hPeriod : Function.Periodic (fun x => h x t) L) :
    volumeLabel h Q z₀ t₀ (z + (n : ℝ) * L) t =
      volumeLabel h Q z₀ t₀ z t + (n : ℝ) * labelPeriod h L t := by
  have hAreaPeriod : Function.Periodic (fun x => h x t ^ 2) L :=
    fun x => congrArg (fun y : ℝ => y ^ 2) (hPeriod x)
  have hInt (a b : ℝ) : IntervalIntegrable (fun x => h x t ^ 2) volume a b :=
    (hh.pow 2).intervalIntegrable a b
  unfold volumeLabel labelPeriod
  rw [← zsmul_eq_mul, (hAreaPeriod.zsmul n).intervalIntegral_add_eq_add z₀ z hInt,
    hAreaPeriod.intervalIntegral_add_zsmul_eq n z₀ hInt,
    hAreaPeriod.intervalIntegral_add_eq z₀ 0, zero_add, zsmul_eq_mul]
  ring

/-- The volume-label map is strictly increasing as a consequence of the positive radius. -/
theorem volumeLabel_strictMono {h Q : ℝ → ℝ → ℝ} {z₀ t₀ t : ℝ}
    (hh : Continuous (fun z => h z t)) (hPositive : ∀ z, 0 < h z t) :
    StrictMono (fun z => volumeLabel h Q z₀ t₀ z t) := by
  apply strictMono_of_deriv_pos
  intro z
  rw [(hasDerivAt_volumeLabel_axial z₀ t₀ z t hh (Q := Q)).deriv]
  exact pow_pos (hPositive z) 2

/-- The monotone volume-label map is onto the real lift, by its positive periodic shift. -/
theorem volumeLabel_surjective {h Q : ℝ → ℝ → ℝ} {L z₀ t₀ t : ℝ}
    (hL : 0 < L) (hh : Continuous (fun z => h z t)) (hPositive : ∀ z, 0 < h z t)
    (hPeriod : Function.Periodic (fun z => h z t) L) :
    Function.Surjective (fun z => volumeLabel h Q z₀ t₀ z t) := by
  let s := fun z => volumeLabel h Q z₀ t₀ z t
  let S := labelPeriod h L t
  have hs : Continuous s :=
    continuous_iff_continuousAt.mpr fun z => (hasDerivAt_volumeLabel_axial z₀ t₀ z t hh).continuousAt
  have hMono : StrictMono s := volumeLabel_strictMono hh hPositive
  have hS : 0 < S := labelPeriod_pos hL hh hPositive
  have hShift (n : ℤ) : s ((n : ℝ) * L) = s 0 + (n : ℝ) * S := by
    simpa only [zero_add] using
      (volumeLabel_shift_int (Q := Q) (z₀ := z₀) (t₀ := t₀) (z := 0) n hh hPeriod)
  intro y
  obtain ⟨k, hk⟩ := exists_int_lt ((y - s 0) / S)
  obtain ⟨j, hj⟩ := exists_int_gt ((y - s 0) / S)
  have hLower : s ((k : ℝ) * L) < y := by
    rw [hShift]
    have h := (lt_div_iff₀ hS).mp hk
    linarith
  have hUpper : y < s ((j : ℝ) * L) := by
    rw [hShift]
    have h := (div_lt_iff₀ hS).mp hj
    linarith
  have hOrder : (k : ℝ) * L ≤ (j : ℝ) * L :=
    hMono.le_iff_le.mp (hLower.le.trans hUpper.le)
  obtain ⟨z, _, hz⟩ := intermediate_value_Icc hOrder hs.continuousOn
    (show y ∈ Icc (s ((k : ℝ) * L)) (s ((j : ℝ) * L)) from ⟨hLower.le, hUpper.le⟩)
  exact ⟨z, hz⟩

/-- The volume-label coordinate and its inverse are an order isomorphism of real lifts. -/
noncomputable def volumeLabelIso {h Q : ℝ → ℝ → ℝ} {L z₀ t₀ t : ℝ}
    (hL : 0 < L) (hh : Continuous (fun z => h z t)) (hPositive : ∀ z, 0 < h z t)
    (hPeriod : Function.Periodic (fun z => h z t) L) : ℝ ≃o ℝ :=
  StrictMono.orderIsoOfSurjective (fun z => volumeLabel h Q z₀ t₀ z t)
    (volumeLabel_strictMono hh hPositive) (volumeLabel_surjective hL hh hPositive hPeriod)

/-- The spatial derivative of the inverse label is the reciprocal of the section area. -/
theorem hasDerivAt_inverseVolumeLabel {h Q : ℝ → ℝ → ℝ} {L z₀ t₀ t : ℝ}
    (hL : 0 < L) (hh : Continuous (fun z => h z t)) (hPositive : ∀ z, 0 < h z t)
    (hPeriod : Function.Periodic (fun z => h z t) L) (s : ℝ) :
    let e := volumeLabelIso (Q := Q) (z₀ := z₀) (t₀ := t₀) hL hh hPositive hPeriod
    HasDerivAt e.symm ((h (e.symm s) t ^ 2)⁻¹) s := by
  dsimp only
  let e := volumeLabelIso (Q := Q) (z₀ := z₀) (t₀ := t₀) hL hh hPositive hPeriod
  have hFor : HasDerivAt e (h (e.symm s) t ^ 2) (e.symm s) :=
    hasDerivAt_volumeLabel_axial z₀ t₀ (e.symm s) t hh
  exact hFor.of_local_left_inverse e.symm.continuous.continuousAt
    (pow_ne_zero 2 (hPositive (e.symm s)).ne')
    (Eventually.of_forall e.apply_symm_apply)


/-- Parameter continuity of an integral on the fixed unit radial interval. -/
private theorem continuousAt_unitIntegral {X : Type*} [MetricSpace X] [ProperSpace X]
    {F : X → ℝ → ℝ} (t : X) (hF : Continuous (fun p : X × ℝ => F p.1 p.2)) :
    ContinuousAt (fun τ => ∫ r in 0..1, F τ r) t := by
  let s := Metric.closedBall t 1
  have hs : s ∈ 𝓝 t := Metric.closedBall_mem_nhds t zero_lt_one
  have hCompact : IsCompact (s ×ˢ Icc (0 : ℝ) 1) :=
    (isCompact_closedBall t 1).prod isCompact_Icc
  obtain ⟨C, hC⟩ := hCompact.bddAbove_image hF.norm.continuousOn
  refine intervalIntegral.continuousAt_of_dominated_interval (μ := volume)
    (bound := fun _ => C) ?_ ?_ (continuous_const.intervalIntegrable 0 1) ?_
  · exact Eventually.of_forall fun x =>
      (hF.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  · have hsEvent : ∀ᶠ τ in 𝓝 t, τ ∈ s := hs
    refine hsEvent.mono fun τ hτ => Eventually.of_forall fun r hr => ?_
    have hr' : r ∈ Icc (0 : ℝ) 1 := Ioc_subset_Icc_self (by simpa using hr)
    exact hC ⟨(τ, r), ⟨hτ, hr'⟩, rfl⟩
  · exact Eventually.of_forall fun r _ =>
      (hF.comp (continuous_id.prodMk continuous_const)).continuousAt

/-- At a fixed label, the inverse of a strictly increasing family is continuous in time
if every fixed spatial point has continuous label. -/
private theorem continuousAt_inverseFamily {f : ℝ → ℝ → ℝ} {Z : ℝ → ℝ}
    {s t : ℝ} (hMono : ∀ τ, StrictMono (fun x => f x τ))
    (hTime : ∀ x, ContinuousAt (f x) t) (hZ : ∀ τ, f (Z τ) τ = s) :
    ContinuousAt Z t := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hLeft : f (Z t - ε) t < s := by
    rw [← hZ t]
    exact hMono t (sub_lt_self _ hε)
  have hRight : s < f (Z t + ε) t := by
    rw [← hZ t]
    exact hMono t (lt_add_of_pos_right _ hε)
  have hLeftNear := (hTime (Z t - ε)).eventually_lt continuousAt_const hLeft
  have hRightNear := continuousAt_const.eventually_lt (hTime (Z t + ε)) hRight
  apply (hLeftNear.and hRightNear).mono
  intro τ hτ
  have hLower : Z t - ε < Z τ := (hMono τ).lt_iff_lt.mp
    (by simpa only [hZ] using hτ.1)
  have hUpper : Z τ < Z t + ε := (hMono τ).lt_iff_lt.mp
    (by simpa only [hZ] using hτ.2)
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-- At a fixed label, the time derivative of the inverse coordinate is the sectional mean
axial velocity. Here Z is the inverse orbit supplied by the order isomorphism. -/
theorem hasDerivAt_inverseVolumeLabel_time {h Q Qz : ℝ → ℝ → ℝ} {Z : ℝ → ℝ}
    (z₀ t₀ s t : ℝ) (hh : Continuous (fun p : ℝ × ℝ => h p.1 p.2))
    (hPositive : ∀ z τ, 0 < h z τ) (hQ₀ : Continuous (Q z₀))
    (hQz : Continuous (fun p : ℝ × ℝ => Qz p.1 p.2))
    (hSpace : ∀ x τ, HasDerivAt (fun y => Q y τ) (Qz x τ) x)
    (hMass : ∀ x τ, HasDerivAt (fun v => h x v ^ 2) (-Qz x τ / Real.pi) τ)
    (hZ : ∀ τ, volumeLabel h Q z₀ t₀ (Z τ) τ = s) :
    HasDerivAt Z ((Q (Z t) t / Real.pi) / (h (Z t) t ^ 2)) t := by
  let ℓ := volumeLabel h Q z₀ t₀
  let W := Z t
  let A (τ : ℝ) := ∫ r in 0..1, h ((Z τ - W) * r + W) τ ^ 2
  have hAxialCont (τ : ℝ) : Continuous (fun x => h x τ) :=
    hh.comp (continuous_id.prodMk continuous_const)
  have hMono (τ : ℝ) : StrictMono (fun x => ℓ x τ) :=
    volumeLabel_strictMono (hAxialCont τ) (fun x => hPositive x τ)
  have hTime (x τ : ℝ) : HasDerivAt (ℓ x) (-Q x τ / Real.pi) τ :=
    hasDerivAt_volumeLabel_time z₀ t₀ x τ hh hQ₀ hQz hSpace hMass
  have hZCont : Continuous Z := continuous_iff_continuousAt.mpr fun τ =>
    continuousAt_inverseFamily hMono (fun x => (hTime x τ).continuousAt) hZ
  have hACont : ContinuousAt A t := by
    apply continuousAt_unitIntegral
    have hArg : Continuous (fun p : ℝ × ℝ => ((Z p.1 - W) * p.2 + W, p.1)) := by fun_prop
    exact (hh.comp hArg).pow 2
  have hAValue : A t = h W t ^ 2 := by simp [A, W, intervalIntegral.integral_const]
  have hAPos : 0 < A t := by rw [hAValue]; exact pow_pos (hPositive W t) 2
  have hShifted (τ : ℝ) :
      (Z τ - W) * A τ = -(ℓ W τ - ℓ W t) := by
    have hChange : (Z τ - W) * A τ = ∫ x in W..Z τ, h x τ ^ 2 := by
      simpa only [A, smul_eq_mul, mul_zero, zero_add, mul_one, sub_add_cancel] using
        intervalIntegral.smul_integral_comp_mul_add (a := 0) (b := 1)
          (fun x => h x τ ^ 2) (Z τ - W) W
    have hInt (a b : ℝ) : IntervalIntegrable (fun x => h x τ ^ 2) volume a b :=
      ((hAxialCont τ).pow 2).intervalIntegrable a b
    have hAdd := intervalIntegral.integral_add_adjacent_intervals (hInt z₀ W) (hInt W (Z τ))
    have hDiff : (∫ x in W..Z τ, h x τ ^ 2) = ℓ (Z τ) τ - ℓ W τ := by
      dsimp [ℓ, volumeLabel]
      linarith
    have hAt (v : ℝ) : ℓ (Z v) v = s := hZ v
    have hW : ℓ W t = s := hAt t
    rw [hChange, hDiff, hAt, hW]
    ring
  have hAPosEvent : ∀ᶠ τ in 𝓝[≠] t, 0 < A τ :=
    (continuousAt_const.eventually_lt hACont hAPos).filter_mono nhdsWithin_le_nhds
  have hAway : ∀ᶠ τ in 𝓝[≠] t, τ ≠ t := self_mem_nhdsWithin
  have hSlope : (fun τ => -(slope (ℓ W) t τ) / A τ) =ᶠ[𝓝[≠] t] slope Z t := by
    filter_upwards [hAPosEvent, hAway] with τ hPos hNe
    rw [slope_def_field, slope_def_field]
    calc
      _ = -(ℓ W τ - ℓ W t) / (τ - t) / A τ := by ring
      _ = _ := by
        rw [← hShifted τ]
        field_simp [hPos.ne', sub_ne_zero.mpr hNe]
        rfl
  have hLimit := ((hTime W t).tendsto_slope.neg.div
    (hACont.mono_left nhdsWithin_le_nhds) hAPos.ne').congr' hSlope
  exact hasDerivAt_iff_tendsto_slope.mpr (by simpa only [hAValue, ← neg_div, neg_neg, W] using hLimit)

/-- The transport law for the volume labels, with the actual sectional mean velocity. -/
theorem volumeLabel_transport {h Q Qz : ℝ → ℝ → ℝ} (z₀ t₀ z t : ℝ)
    (hh : Continuous (fun p : ℝ × ℝ => h p.1 p.2))
    (hPositive : 0 < h z t) (hQ₀ : Continuous (Q z₀))
    (hQz : Continuous (fun p : ℝ × ℝ => Qz p.1 p.2))
    (hSpace : ∀ x τ, HasDerivAt (fun y => Q y τ) (Qz x τ) x)
    (hMass : ∀ x τ, HasDerivAt (fun v => h x v ^ 2) (-Qz x τ / Real.pi) τ) :
    deriv (fun τ => volumeLabel h Q z₀ t₀ z τ) t +
      (Q z t / (Real.pi * h z t ^ 2)) * deriv (fun x => volumeLabel h Q z₀ t₀ x t) z = 0 := by
  have hAxial : Continuous (fun x => h x t) := hh.comp (continuous_id.prodMk continuous_const)
  rw [(hasDerivAt_volumeLabel_time z₀ t₀ z t hh hQ₀ hQz hSpace hMass).deriv,
    (hasDerivAt_volumeLabel_axial (Q := Q) z₀ t₀ z t hAxial).deriv]
  field_simp [Real.pi_ne_zero, hPositive.ne']
  ring

/-- The \(L\)-shift of the label map is the initial label period for all times. -/
theorem volumeLabel_shift {h Q Qz : ℝ → ℝ → ℝ} {L z₀ t₀ z t : ℝ}
    (hh : Continuous (fun p : ℝ × ℝ => h p.1 p.2))
    (hRadiusPeriod : Function.Periodic (fun x => h x t) L)
    (hQz : Continuous (fun p : ℝ × ℝ => Qz p.1 p.2))
    (hFluxPeriod : ∀ τ, Function.Periodic (fun x => Q x τ) L)
    (hSpace : ∀ x τ, HasDerivAt (fun y => Q y τ) (Qz x τ) x)
    (hMass : ∀ x τ, HasDerivAt (fun v => h x v ^ 2) (-Qz x τ / Real.pi) τ) :
    volumeLabel h Q z₀ t₀ (z + L) t = volumeLabel h Q z₀ t₀ z t + labelPeriod h L t₀ := by
  have hAxial : Continuous (fun x => h x t) := hh.comp (continuous_id.prodMk continuous_const)
  have hShift := volumeLabel_shift_int (Q := Q) (z₀ := z₀) (t₀ := t₀) (z := z) 1 hAxial hRadiusPeriod
  simpa only [Int.cast_one, one_mul, labelPeriod_timeInvariant L t t₀ hh hQz hFluxPeriod hSpace hMass]
    using hShift

/-- In volume labels, the mass equation cancels the two radius derivatives in the
sectional mean velocity, leaving only its axial derivative. -/
theorem hasDerivAt_labelRadius_of_mass {h : ℝ × ℝ → ℝ} {dh : (ℝ × ℝ) →L[ℝ] ℝ}
    {Z meanVelocity : ℝ → ℝ} {t gradient : ℝ}
    (hPositive : 0 < h (Z t, t)) (hJoint : HasFDerivAt h dh (Z t, t))
    (hZ : HasDerivAt Z (meanVelocity (Z t)) t)
    (hVelocity : HasDerivAt meanVelocity gradient (Z t))
    (hFlux : HasDerivAt (fun x => Real.pi * h (x, t) ^ 2 * meanVelocity x)
      (-(2 * Real.pi * h (Z t, t) * dh (0, 1))) (Z t)) :
    HasDerivAt (fun τ => h (Z τ, τ)) (-(h (Z t, t) * gradient) / 2) t := by
  have hSpace : HasDerivAt (fun x => h (x, t)) (dh (1, 0)) (Z t) :=
    hJoint.comp_hasDerivAt (Z t) ((hasDerivAt_id (Z t)).prodMk (hasDerivAt_const (Z t) t))
  have hSquare : HasDerivAt (fun x => h (x, t) ^ 2) (2 * h (Z t, t) * dh (1, 0)) (Z t) := by
    simpa only [Nat.cast_ofNat, Nat.reduceSub, pow_one] using hSpace.fun_pow 2
  have hBalance := ((hSquare.const_mul Real.pi).fun_mul hVelocity).unique hFlux
  have hScaled : (2 * Real.pi * h (Z t, t)) *
      (dh (0, 1) + dh (1, 0) * meanVelocity (Z t) + h (Z t, t) * gradient / 2) = 0 := by
    linear_combination hBalance
  have hFactor : 2 * Real.pi * h (Z t, t) ≠ 0 :=
    ne_of_gt (mul_pos (mul_pos (by norm_num) Real.pi_pos) hPositive)
  have hRate := (mul_eq_zero.mp hScaled).resolve_left hFactor
  have hDirection :
      ((meanVelocity (Z t), 1) : ℝ × ℝ) = (meanVelocity (Z t)) • ((1, 0) : ℝ × ℝ) + (0, 1) := by
    ext <;> simp
  have hPath : HasDerivAt (fun τ => (Z τ, τ)) (meanVelocity (Z t), 1) t := by
    simpa only [id_eq] using hZ.prodMk (hasDerivAt_id t)
  have hMaterial : HasDerivAt (fun τ => h (Z τ, τ)) (dh (meanVelocity (Z t), 1)) t :=
    hJoint.comp_hasDerivAt_of_eq t hPath rfl
  have hValue : dh (meanVelocity (Z t), 1) = -(h (Z t, t) * gradient) / 2 := by
    rw [hDirection, map_add, map_smul, smul_eq_mul]
    linear_combination hRate
  rw [hValue] at hMaterial
  exact hMaterial

/-- The section area difference across a compact time interval, including its endpoints. -/
private theorem areaIntegral_difference {h Q Qz : ℝ → ℝ → ℝ} {c d a b t₀ t : ℝ}
    (ht₀ : t₀ ∈ Icc c d) (ht : t ∈ Icc c d)
    (hh : ContinuousOn (fun p : ℝ × ℝ => h p.1 p.2) (univ ×ˢ Icc c d))
    (hQz : ContinuousOn (fun p : ℝ × ℝ => Qz p.1 p.2) (univ ×ˢ Icc c d))
    (hSpace : ∀ x τ, τ ∈ Icc c d → HasDerivAt (fun y => Q y τ) (Qz x τ) x)
    (hMass : ∀ x τ, τ ∈ Icc c d →
      HasDerivWithinAt (fun v => h x v ^ 2) (-Qz x τ / Real.pi) (Icc c d) τ) :
    (∫ x in a..b, h x t ^ 2 - h x t₀ ^ 2) =
      ∫ τ in t₀..t, -(Q b τ - Q a τ) / Real.pi := by
  have hSubset : uIcc t₀ t ⊆ Icc c d := uIcc_subset_Icc ht₀ ht
  let F (x τ : ℝ) := -Qz x τ / Real.pi
  have hPair : ContinuousOn (fun p : ℝ × ℝ => F p.1 p.2) (univ ×ˢ Icc c d) :=
    hQz.neg.div_const _
  have hInt : IntegrableOn (Function.uncurry F) (uIoc a b ×ˢ uIoc t₀ t) := by
    have hOn : ContinuousOn (Function.uncurry F) (uIcc a b ×ˢ uIcc t₀ t) :=
      hPair.mono (Set.prod_mono (subset_univ _) hSubset)
    exact (hOn.integrableOn_compact (isCompact_uIcc.prod isCompact_uIcc)).mono_set
      (Set.prod_mono uIoc_subset_uIcc uIoc_subset_uIcc)
  have hPointTime (x : ℝ) : (∫ τ in t₀..t, F x τ) = h x t ^ 2 - h x t₀ ^ 2 := by
    have hMap : MapsTo (fun τ => (x, τ)) (uIcc t₀ t) (univ ×ˢ Icc c d) :=
      fun τ hτ => ⟨mem_univ _, hSubset hτ⟩
    have hAreaCont : ContinuousOn (fun τ => h x τ ^ 2) (uIcc t₀ t) :=
      (hh.comp (continuous_const.prodMk continuous_id).continuousOn hMap).pow 2
    have hTimeInt : IntervalIntegrable (F x) volume t₀ t :=
      (hPair.comp (continuous_const.prodMk continuous_id).continuousOn hMap).intervalIntegrable
    refine intervalIntegral.integral_eq_sub_of_hasDeriv_right hAreaCont ?_ hTimeInt
    intro τ hτ
    have hcτ : c < τ := (le_min ht₀.1 ht.1).trans_lt hτ.1
    have hτd : τ < d := hτ.2.trans_le (max_le ht₀.2 ht.2)
    exact ((hMass x τ ⟨hcτ.le, hτd.le⟩).hasDerivAt (Icc_mem_nhds hcτ hτd)).hasDerivWithinAt
  have hPointAxial (τ : ℝ) (hτ : τ ∈ uIcc t₀ t) :
      (∫ x in a..b, F x τ) = -(Q b τ - Q a τ) / Real.pi := by
    have hCont : Continuous (fun x => Qz x τ) := by
      apply continuousOn_univ.mp
      exact hQz.comp (continuous_id.prodMk continuous_const).continuousOn
        (fun _ _ => ⟨mem_univ _, hSubset hτ⟩)
    have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x _ => hSpace x τ (hSubset hτ)) (hCont.intervalIntegrable a b)
    simp only [F, div_eq_mul_inv, intervalIntegral.integral_mul_const, intervalIntegral.integral_neg,
      hFTC]
  calc
    _ = ∫ x in a..b, ∫ τ in t₀..t, F x τ :=
      intervalIntegral.integral_congr fun x _ => (hPointTime x).symm
    _ = ∫ τ in t₀..t, ∫ x in a..b, F x τ := intervalIntegral_intervalIntegral_swap hInt
    _ = _ := intervalIntegral.integral_congr hPointAxial

/-- The label transport identity on a compact time interval, valid also at either endpoint. -/
theorem hasDerivWithinAt_volumeLabel_time {h Q Qz : ℝ → ℝ → ℝ} {c d z₀ t₀ z t : ℝ}
    (ht₀ : t₀ ∈ Icc c d) (ht : t ∈ Icc c d)
    (hh : ContinuousOn (fun p : ℝ × ℝ => h p.1 p.2) (univ ×ˢ Icc c d))
    (hQ : ContinuousOn (fun p : ℝ × ℝ => Q p.1 p.2) (univ ×ˢ Icc c d))
    (hQz : ContinuousOn (fun p : ℝ × ℝ => Qz p.1 p.2) (univ ×ˢ Icc c d))
    (hSpace : ∀ x τ, τ ∈ Icc c d → HasDerivAt (fun y => Q y τ) (Qz x τ) x)
    (hMass : ∀ x τ, τ ∈ Icc c d →
      HasDerivWithinAt (fun v => h x v ^ 2) (-Qz x τ / Real.pi) (Icc c d) τ) :
    HasDerivWithinAt (fun τ => volumeLabel h Q z₀ t₀ z τ) (-Q z t / Real.pi) (Icc c d) t := by
  have hRadiusCont (τ : ℝ) (hτ : τ ∈ Icc c d) : Continuous (fun x => h x τ ^ 2) := by
    apply continuousOn_univ.mp
    exact (hh.comp (continuous_id.prodMk continuous_const).continuousOn
      (fun _ _ => ⟨mem_univ _, hτ⟩)).pow 2
  have hFluxCont (x : ℝ) : ContinuousOn (Q x) (Icc c d) :=
    hQ.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun τ hτ => ⟨mem_univ _, hτ⟩)
  have hDifference (τ : ℝ) (hτ : τ ∈ Icc c d) :
      volumeLabel h Q z₀ t₀ z τ =
        volumeLabel h Q z₀ t₀ z t₀ - (1 / Real.pi) * ∫ v in t₀..τ, Q z v := by
    have hSub := uIcc_subset_Icc ht₀ hτ
    have hQ₁ : IntervalIntegrable (Q z) volume t₀ τ :=
      ((hFluxCont z).mono hSub).intervalIntegrable
    have hQ₀ : IntervalIntegrable (Q z₀) volume t₀ τ :=
      ((hFluxCont z₀).mono hSub).intervalIntegrable
    have hArea := areaIntegral_difference (a := z₀) (b := z) ht₀ hτ hh hQz hSpace hMass
    rw [intervalIntegral.integral_sub ((hRadiusCont τ hτ).intervalIntegrable z₀ z)
      ((hRadiusCont t₀ ht₀).intervalIntegrable z₀ z)] at hArea
    simp only [div_eq_mul_inv, intervalIntegral.integral_mul_const, intervalIntegral.integral_neg,
      intervalIntegral.integral_sub hQ₁ hQ₀] at hArea
    simp only [volumeLabel, intervalIntegral.integral_same, mul_zero, sub_zero]
    linear_combination hArea
  let clamp (τ : ℝ) := max c (min d τ)
  let extended (τ : ℝ) := Q z (clamp τ)
  have hClamp : Continuous clamp :=
    continuous_const.max (continuous_const.min continuous_id)
  have hClampMem (τ : ℝ) : clamp τ ∈ Icc c d :=
    ⟨le_max_left _ _, max_le (ht₀.1.trans ht₀.2) (min_le_left _ _)⟩
  have hEq (τ : ℝ) (hτ : τ ∈ Icc c d) : extended τ = Q z τ := by
    simp only [extended, clamp, min_eq_right hτ.2, max_eq_right hτ.1]
  have hExt : Continuous extended :=
    continuousOn_univ.mp ((hFluxCont z).comp hClamp.continuousOn
      (fun τ _ => hClampMem τ))
  let s₀ := volumeLabel h Q z₀ t₀ z t₀
  have hIntegral := intervalIntegral.integral_hasDerivAt_right
    (hExt.intervalIntegrable t₀ t) (hExt.stronglyMeasurableAtFilter volume (𝓝 t)) hExt.continuousAt
  have hLabel := (hasDerivAt_const t s₀).sub (hIntegral.const_mul (1 / Real.pi))
  have hDerivative : 0 - (1 / Real.pi) * extended t = -Q z t / Real.pi := by
    rw [hEq t ht]
    ring
  rw [hDerivative] at hLabel
  apply hLabel.hasDerivWithinAt.congr_of_mem _ ht
  intro τ hτ
  rw [hDifference τ hτ]
  have hIntegralEq : (∫ v in t₀..τ, extended v) = ∫ v in t₀..τ, Q z v :=
    intervalIntegral.integral_congr fun v hv => hEq v (uIcc_subset_Icc ht₀ hτ hv)
  change _ = s₀ - (1 / Real.pi) * ∫ v in t₀..τ, extended v
  simp only [hIntegralEq, s₀]

/-- Section-area conservation between any two times of the checked compact interval. -/
theorem labelPeriod_timeInvariantOn {h Q Qz : ℝ → ℝ → ℝ} {c d L t₀ t : ℝ}
    (ht₀ : t₀ ∈ Icc c d) (ht : t ∈ Icc c d)
    (hh : ContinuousOn (fun p : ℝ × ℝ => h p.1 p.2) (univ ×ˢ Icc c d))
    (hQz : ContinuousOn (fun p : ℝ × ℝ => Qz p.1 p.2) (univ ×ˢ Icc c d))
    (hPeriod : ∀ τ ∈ Icc c d, Function.Periodic (fun z => Q z τ) L)
    (hSpace : ∀ x τ, τ ∈ Icc c d → HasDerivAt (fun y => Q y τ) (Qz x τ) x)
    (hMass : ∀ x τ, τ ∈ Icc c d →
      HasDerivWithinAt (fun v => h x v ^ 2) (-Qz x τ / Real.pi) (Icc c d) τ) :
    labelPeriod h L t = labelPeriod h L t₀ := by
  have hRadiusCont (τ : ℝ) (hτ : τ ∈ Icc c d) : Continuous (fun x => h x τ ^ 2) := by
    apply continuousOn_univ.mp
    exact (hh.comp (continuous_id.prodMk continuous_const).continuousOn
      (fun _ _ => ⟨mem_univ _, hτ⟩)).pow 2
  have hArea := areaIntegral_difference (a := 0) (b := L) ht₀ ht hh hQz hSpace hMass
  rw [intervalIntegral.integral_sub ((hRadiusCont t ht).intervalIntegrable 0 L)
    ((hRadiusCont t₀ ht₀).intervalIntegrable 0 L)] at hArea
  have hNoFlux : (∫ τ in t₀..t, -(Q L τ - Q 0 τ) / Real.pi) = 0 := by
    calc
      _ = ∫ _ in t₀..t, (0 : ℝ) := by
        apply intervalIntegral.integral_congr
        intro τ hτ
        have hShift : Q L τ = Q 0 τ := by
          simpa only [zero_add] using hPeriod τ (uIcc_subset_Icc ht₀ ht hτ) 0
        change -(Q L τ - Q 0 τ) / Real.pi = 0
        rw [hShift, sub_self, neg_zero, zero_div]
      _ = 0 := intervalIntegral.integral_zero
  exact sub_eq_zero.mp (hArea.trans hNoFlux)


/-- The axial mean normalization makes the section flux jointly continuous. -/
theorem continuousOn_sectionFlux_from_normalization {Q Qz : ℝ → ℝ → ℝ} {L c d : ℝ}
    (hL : 0 < L) (hcd : c ≤ d)
    (hQz : ContinuousOn (fun p : ℝ × ℝ => Qz p.1 p.2) (univ ×ˢ Icc c d))
    (hSpace : ∀ x τ, τ ∈ Icc c d → HasDerivAt (fun y => Q y τ) (Qz x τ) x)
    (hMean : ∀ τ ∈ Icc c d, (∫ x in 0..L, Q x τ) = 0) :
    ContinuousOn (fun p : ℝ × ℝ => Q p.1 p.2) (univ ×ˢ Icc c d) := by
  let clamp (τ : ℝ) := max c (min d τ)
  let extended (x τ : ℝ) := Qz x (clamp τ)
  let G (x τ : ℝ) := ∫ y in 0..x, extended y τ
  have hClamp : Continuous clamp :=
    continuous_const.max (continuous_const.min continuous_id)
  have hClampMem (τ : ℝ) : clamp τ ∈ Icc c d :=
    ⟨le_max_left _ _, max_le hcd (min_le_left _ _)⟩
  have hClip (τ : ℝ) (hτ : τ ∈ Icc c d) : clamp τ = τ := by
    simp only [clamp, min_eq_right hτ.2, max_eq_right hτ.1]
  have hExtCont : Continuous (fun p : ℝ × ℝ => extended p.1 p.2) := by
    apply continuousOn_univ.mp
    exact hQz.comp (continuous_fst.prodMk (hClamp.comp continuous_snd)).continuousOn
      (fun p _ => ⟨mem_univ _, hClampMem p.2⟩)
  have hGCont : Continuous (fun p : ℝ × ℝ => G p.1 p.2) := by
    let F (p : ℝ × ℝ) (r : ℝ) := extended (p.1 * r) p.2
    have hMap : Continuous (fun p : (ℝ × ℝ) × ℝ => (p.1.1 * p.2, p.1.2)) := by fun_prop
    have hF : Continuous (fun p : (ℝ × ℝ) × ℝ => F p.1 p.2) :=
      hExtCont.comp hMap
    have hIntegral : Continuous (fun p : ℝ × ℝ => ∫ r in 0..1, F p r) :=
      continuous_iff_continuousAt.mpr fun p => continuousAt_unitIntegral p hF
    have hAffine (p : ℝ × ℝ) :
        G p.1 p.2 = p.1 * ∫ r in 0..1, F p r := by
      symm
      simpa only [F, G, smul_eq_mul, mul_zero, mul_one] using
        intervalIntegral.smul_integral_comp_mul_left (a := 0) (b := 1)
          (fun x => extended x p.2) p.1
    exact (continuous_fst.mul hIntegral).congr fun p => (hAffine p).symm
  let correction (τ : ℝ) := (∫ x in 0..L, G x τ) / L
  have hCorrectionCont : Continuous correction := by
    let F (τ r : ℝ) := G (L * r) τ
    have hMap : Continuous (fun p : ℝ × ℝ => (L * p.2, p.1)) := by fun_prop
    have hF : Continuous (fun p : ℝ × ℝ => F p.1 p.2) :=
      hGCont.comp hMap
    have hIntegral : Continuous (fun τ => ∫ r in 0..1, F τ r) :=
      continuous_iff_continuousAt.mpr fun τ => continuousAt_unitIntegral τ hF
    have hAffine (τ : ℝ) : (∫ x in 0..L, G x τ) = L * ∫ r in 0..1, F τ r := by
      symm
      simpa only [F, smul_eq_mul, mul_zero, mul_one] using
        intervalIntegral.smul_integral_comp_mul_left (a := 0) (b := 1)
          (fun x => G x τ) L
    have hScaled : Continuous (fun τ => (L * ∫ r in 0..1, F τ r) / L) :=
      (continuous_const.mul hIntegral).div_const _
    exact hScaled.congr fun τ => by
      change (L * ∫ r in 0..1, F τ r) / L = (∫ x in 0..L, G x τ) / L
      rw [hAffine τ]
  have hFTC (x τ : ℝ) (hτ : τ ∈ Icc c d) : Q x τ = Q 0 τ + G x τ := by
    have hSlice : Continuous (fun y => Qz y τ) := by
      apply continuousOn_univ.mp
      exact hQz.comp (continuous_id.prodMk continuous_const).continuousOn
        (fun _ _ => ⟨mem_univ _, hτ⟩)
    have hDifference := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x _ => hSpace x τ hτ) (hSlice.intervalIntegrable 0 x)
    dsimp [G, extended]
    rw [hClip τ hτ, hDifference]
    ring
  have hRecover (x τ : ℝ) (hτ : τ ∈ Icc c d) : Q x τ = G x τ - correction τ := by
    have hGslice : IntervalIntegrable (fun p => G p τ) volume 0 L :=
      (hGCont.comp (continuous_id.prodMk continuous_const)).intervalIntegrable 0 L
    have hConstInt : IntervalIntegrable (fun _ => Q 0 τ) volume 0 L :=
      continuous_const.intervalIntegrable 0 L
    have hIntegralEq :
        (∫ y in 0..L, Q y τ) = ∫ y in 0..L, Q 0 τ + G y τ :=
      intervalIntegral.integral_congr fun y _ => hFTC y τ hτ
    rw [hMean τ hτ, intervalIntegral.integral_add hConstInt hGslice,
      intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hIntegralEq
    have hInitial : Q 0 τ = -correction τ := by
      change Q 0 τ = -((∫ y in 0..L, G y τ) / L)
      rw [← neg_div]
      apply (eq_div_iff hL.ne').2
      change Q 0 τ * L = -(∫ y in 0..L, G y τ)
      linarith [mul_comm L (Q 0 τ)]
    rw [hFTC x τ hτ, hInitial]
    ring
  exact (hGCont.sub (hCorrectionCont.comp continuous_snd)).continuousOn.congr
    (fun p hp => hRecover p.1 p.2 hp.2)

/-- The time derivative of the inverse label, including the ends of a compact interval. -/
theorem hasDerivWithinAt_inverseVolumeLabel_time {h Q : ℝ → ℝ → ℝ} {Z : ℝ → ℝ}
    {c d z₀ t₀ s t : ℝ} (ht : t ∈ Icc c d)
    (hh : ContinuousOn (fun p : ℝ × ℝ => h p.1 p.2) (univ ×ˢ Icc c d))
    (hPositive : ∀ z τ, τ ∈ Icc c d → 0 < h z τ)
    (hTime : ∀ x τ, τ ∈ Icc c d →
      HasDerivWithinAt (volumeLabel h Q z₀ t₀ x) (-Q x τ / Real.pi) (Icc c d) τ)
    (hZ : ∀ τ ∈ Icc c d, volumeLabel h Q z₀ t₀ (Z τ) τ = s) :
    HasDerivWithinAt Z ((Q (Z t) t / Real.pi) / (h (Z t) t ^ 2)) (Icc c d) t := by
  let I := Icc c d
  let ℓ := volumeLabel h Q z₀ t₀
  let W := Z t
  let A (τ : ℝ) := ∫ r in 0..1, h ((Z τ - W) * r + W) τ ^ 2
  have hAxialCont (τ : ℝ) (hτ : τ ∈ I) : Continuous (fun x => h x τ) :=
    continuousOn_univ.mp (hh.comp (continuous_id.prodMk continuous_const).continuousOn
      (fun _ _ => ⟨mem_univ _, hτ⟩))
  have hMono (τ : ℝ) (hτ : τ ∈ I) : StrictMono (fun x => ℓ x τ) :=
    volumeLabel_strictMono (hAxialCont τ hτ) (fun x => hPositive x τ hτ)
  have hZCont : ContinuousOn Z I := by
    intro τ hτ
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    have hLeft : ℓ (Z τ - ε) τ < s := by
      rw [← hZ τ hτ]
      exact hMono τ hτ (sub_lt_self _ hε)
    have hRight : s < ℓ (Z τ + ε) τ := by
      rw [← hZ τ hτ]
      exact hMono τ hτ (lt_add_of_pos_right _ hε)
    have hLeftCont : Tendsto (ℓ (Z τ - ε)) (𝓝[I] τ) (𝓝 (ℓ (Z τ - ε) τ)) :=
      (hTime (Z τ - ε) τ hτ).continuousWithinAt
    have hRightCont : Tendsto (ℓ (Z τ + ε)) (𝓝[I] τ) (𝓝 (ℓ (Z τ + ε) τ)) :=
      (hTime (Z τ + ε) τ hτ).continuousWithinAt
    have hLeftNear := hLeftCont.eventually_lt tendsto_const_nhds hLeft
    have hRightNear := tendsto_const_nhds.eventually_lt hRightCont hRight
    filter_upwards [hLeftNear, hRightNear, self_mem_nhdsWithin (s := I) (a := τ)] with v hL hR hv
    have hValue : ℓ (Z v) v = s := hZ v hv
    have hLower : Z τ - ε < Z v := (hMono v hv).lt_iff_lt.mp
      (by simpa only [hValue] using hL)
    have hUpper : Z v < Z τ + ε := (hMono v hv).lt_iff_lt.mp
      (by simpa only [hValue] using hR)
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith
  let clip (τ : ℝ) := max c (min d τ)
  have hClipC : Continuous clip := continuous_const.max (continuous_const.min continuous_id)
  have hClipMem (τ : ℝ) : clip τ ∈ I :=
    ⟨le_max_left _ _, max_le (ht.1.trans ht.2) (min_le_left _ _)⟩
  have hClipEq (τ : ℝ) (hτ : τ ∈ I) : clip τ = τ := by
    simp only [clip, min_eq_right hτ.2, max_eq_right hτ.1]
  have hZclip : Continuous (fun τ => Z (clip τ)) :=
    continuousOn_univ.mp (hZCont.comp hClipC.continuousOn (fun τ _ => hClipMem τ))
  have hACont : ContinuousWithinAt A I t := by
    let B (τ : ℝ) := ∫ r in 0..1, h ((Z (clip τ) - W) * r + W) (clip τ) ^ 2
    have hBC : Continuous B := by
      apply continuous_iff_continuousAt.mpr
      intro τ
      apply continuousAt_unitIntegral
      let P (p : ℝ × ℝ) := ((Z (clip p.1) - W) * p.2 + W, clip p.1)
      have hP : Continuous P :=
        ((((hZclip.comp continuous_fst).sub continuous_const).mul continuous_snd).add
          continuous_const).prodMk (hClipC.comp continuous_fst)
      have hF := continuousOn_univ.mp (hh.comp hP.continuousOn
        (fun p _ => ⟨mem_univ _, hClipMem p.1⟩))
      exact hF.pow 2
    exact (hBC.continuousOn.congr (fun τ hτ => by simp only [A, B, hClipEq τ hτ])) t ht
  have hAValue : A t = h W t ^ 2 := by simp [A, W, intervalIntegral.integral_const]
  have hAPos : 0 < A t := by rw [hAValue]; exact pow_pos (hPositive W t ht) 2
  have hShifted (τ : ℝ) (hτ : τ ∈ I) :
      (Z τ - W) * A τ = -(ℓ W τ - ℓ W t) := by
    have hChange : (Z τ - W) * A τ = ∫ x in W..Z τ, h x τ ^ 2 := by
      simpa only [A, smul_eq_mul, mul_zero, zero_add, mul_one, sub_add_cancel] using
        intervalIntegral.smul_integral_comp_mul_add (a := 0) (b := 1)
          (fun x => h x τ ^ 2) (Z τ - W) W
    have hInt (a b : ℝ) : IntervalIntegrable (fun x => h x τ ^ 2) volume a b :=
      ((hAxialCont τ hτ).pow 2).intervalIntegrable a b
    have hAdd := intervalIntegral.integral_add_adjacent_intervals (hInt z₀ W) (hInt W (Z τ))
    have hDiff : (∫ x in W..Z τ, h x τ ^ 2) = ℓ (Z τ) τ - ℓ W τ := by
      dsimp [ℓ, volumeLabel]
      linarith
    have hAt : ℓ (Z τ) τ = s := hZ τ hτ
    have hW : ℓ W t = s := hZ t ht
    rw [hChange, hDiff, hAt, hW]
    ring
  have hSub : 𝓝[I \ {t}] t ≤ 𝓝[I] t := nhdsWithin_mono t sdiff_subset
  have hAPosEvent : ∀ᶠ τ in 𝓝[I \ {t}] t, 0 < A τ :=
    (tendsto_const_nhds.eventually_lt hACont hAPos).filter_mono hSub
  have hSlope : (fun τ => -(slope (ℓ W) t τ) / A τ) =ᶠ[𝓝[I \ {t}] t] slope Z t := by
    filter_upwards [hAPosEvent, self_mem_nhdsWithin (s := I \ {t}) (a := t)] with τ hPos hτ
    rw [slope_def_field, slope_def_field]
    calc
      _ = -(ℓ W τ - ℓ W t) / (τ - t) / A τ := by ring
      _ = _ := by
        rw [← hShifted τ hτ.1]
        field_simp [hPos.ne', sub_ne_zero.mpr (show τ ≠ t from hτ.2)]
        rfl
  have hT := hasDerivWithinAt_iff_tendsto_slope.mp (hTime W t ht)
  have hLimit := (hT.neg.div (hACont.mono_left hSub) hAPos.ne').congr' hSlope
  exact hasDerivWithinAt_iff_tendsto_slope.mpr
    (by simpa only [hAValue, ← neg_div, neg_neg, W] using hLimit)

/-- In volume labels, the mass equation cancels the two radius derivatives in the
sectional mean velocity, within the solution time set. -/
theorem hasDerivWithinAt_labelRadius_of_mass {h : ℝ × ℝ → ℝ} {dh : (ℝ × ℝ) →L[ℝ] ℝ}
    {Z meanVelocity : ℝ → ℝ} {t gradient : ℝ} {times : Set ℝ}
    (ht : t ∈ times) (hPositive : 0 < h (Z t, t))
    (hJoint : HasFDerivWithinAt h dh (univ ×ˢ times) (Z t, t))
    (hZ : HasDerivWithinAt Z (meanVelocity (Z t)) times t)
    (hVelocity : HasDerivAt meanVelocity gradient (Z t))
    (hFlux : HasDerivAt (fun x => Real.pi * h (x, t) ^ 2 * meanVelocity x)
      (-(2 * Real.pi * h (Z t, t) * dh (0, 1))) (Z t)) :
    HasDerivWithinAt (fun τ => h (Z τ, τ)) (-(h (Z t, t) * gradient) / 2) times t := by
  have hSpace : HasDerivAt (fun x => h (x, t)) (dh (1, 0)) (Z t) :=
    hJoint.comp_hasDerivAt_of_eq (Z t) (f := fun x : ℝ => (x, t))
      ((hasDerivAt_id (Z t)).prodMk (hasDerivAt_const (Z t) t))
      (Eventually.of_forall (fun x => ⟨mem_univ x, ht⟩)) rfl
  have hSquare : HasDerivAt (fun x => h (x, t) ^ 2) (2 * h (Z t, t) * dh (1, 0)) (Z t) := by
    simpa only [Nat.cast_ofNat, Nat.reduceSub, pow_one] using hSpace.fun_pow 2
  have hBalance := ((hSquare.const_mul Real.pi).fun_mul hVelocity).unique hFlux
  have hScaled : (2 * Real.pi * h (Z t, t)) *
      (dh (0, 1) + dh (1, 0) * meanVelocity (Z t) + h (Z t, t) * gradient / 2) = 0 := by
    linear_combination hBalance
  have hFactor : 2 * Real.pi * h (Z t, t) ≠ 0 :=
    ne_of_gt (mul_pos (mul_pos (by norm_num) Real.pi_pos) hPositive)
  have hRate := (mul_eq_zero.mp hScaled).resolve_left hFactor
  have hDirection :
      ((meanVelocity (Z t), 1) : ℝ × ℝ) = (meanVelocity (Z t)) • ((1, 0) : ℝ × ℝ) + (0, 1) := by
    ext <;> simp
  have hPath : HasDerivWithinAt (fun τ => (Z τ, τ)) (meanVelocity (Z t), 1) times t := by
    simpa only [id_eq] using hZ.prodMk ((hasDerivAt_id t).hasDerivWithinAt)
  have hMaterial : HasDerivWithinAt (fun τ => h (Z τ, τ)) (dh (meanVelocity (Z t), 1)) times t :=
    hJoint.comp_hasDerivWithinAt_of_eq t hPath (fun τ hτ => ⟨mem_univ (Z τ), hτ⟩) rfl
  have hValue : dh (meanVelocity (Z t), 1) = -(h (Z t, t) * gradient) / 2 := by
    rw [hDirection, map_add, map_smul, smul_eq_mul]
    linear_combination hRate
  rw [hValue] at hMaterial
  exact hMaterial

end DropFormation.Manuscript.S02.Prop01Labels
