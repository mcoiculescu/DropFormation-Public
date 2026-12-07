import DropFormation.Manuscript.S04.Lemma01Decay
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Minimum height and the terminal time in §8

The physical minimum law bounds the interval of positive existence.
The continuation step supplies the absence of a positive uniform lower
bound. The resulting terminal zero is the endpoint condition for the
integral identity for the remaining-time proxy.
-/

open Filter MeasureTheory Set
open scoped Interval Topology

noncomputable section

namespace DropFormation.Manuscript.S08.TerminalMass

open Similarity

def chi (δ : ℝ) : ℝ := qOfDelta δ - 1

def tauMin (δ : ℝ) (m : ℝ → ℝ) (t : ℝ) : ℝ := m t / chiMin δ

def normalizedSlope (δ : ℝ) (p : ℝ → ℝ) (t : ℝ) : ℝ := 1 + p t / chi δ

/-- Logarithmic time as the integral along the physical minimum. -/
def logarithmicTime (m : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ v in (0 : ℝ)..t, (6 * m v)⁻¹

theorem chiMin_pos {δ : ℝ} (hδ : 2 < δ) : 0 < chiMin δ := by
  unfold chiMin
  exact one_div_pos.mpr (mul_pos (by norm_num) (by linarith))

theorem chi_eq_six_chiMin {δ : ℝ} (hδ : 2 < δ) : chi δ = 6 * chiMin δ := by
  unfold chi qOfDelta chiMin
  have hnz : δ - 1 ≠ 0 := by linarith
  field_simp [hnz]
  ring

/-- The physical minimum law in the normalization `γ = η = 1` gives
the derivative of the remaining-time proxy. -/
theorem hasDerivAt_tauMin_of_minimumLaw {δ t : ℝ} (hδ : 2 < δ) {m p : ℝ → ℝ}
    (hLaw : HasDerivAt m ((1 - (qOfDelta δ + p t)) / 6) t) :
    HasDerivAt (tauMin δ m) (-(normalizedSlope δ p t)) t := by
  refine (hLaw.div_const (chiMin δ)).congr_deriv ?_
  unfold normalizedSlope
  rw [show 1 - (qOfDelta δ + p t) = -(chi δ + p t) by unfold chi; ring,
    chi_eq_six_chiMin hδ]
  field_simp [(chiMin_pos hδ).ne']

private theorem slope_difference_bounds {f g : ℝ → ℝ} {x y a b : ℝ} (hxy : x ≤ y)
    (hf : ContinuousOn f (Icc x y))
    (hD : ∀ r ∈ Ioo x y, HasDerivAt f (-(g r)) r)
    (hBounds : ∀ r ∈ Ioo x y, a ≤ g r ∧ g r ≤ b) :
    a * (y - x) ≤ f x - f y ∧ f x - f y ≤ b * (y - x) := by
  have hDi : DifferentiableOn ℝ f (interior (Icc x y)) := by
    rw [interior_Icc]
    exact fun r hr => (hD r hr).differentiableAt.differentiableWithinAt
  have hUpper := (convex_Icc x y).image_sub_le_mul_sub_of_deriv_le hf hDi
    (C := -a) (by
      rw [interior_Icc]
      intro r hr
      rw [(hD r hr).deriv]
      exact neg_le_neg (hBounds r hr).1) x ⟨le_rfl, hxy⟩ y ⟨hxy, le_rfl⟩ hxy
  have hLower := (convex_Icc x y).mul_sub_le_image_sub_of_le_deriv hf hDi
    (C := -b) (by
      rw [interior_Icc]
      intro r hr
      rw [(hD r hr).deriv]
      exact neg_le_neg (hBounds r hr).2) x ⟨le_rfl, hxy⟩ y ⟨hxy, le_rfl⟩ hxy
  constructor <;> linarith

/-- The lifetime bound also excludes an infinite endpoint. -/
theorem lifetime_le_of_slope {T : WithTop ℝ} {f g : ℝ → ℝ} {a b : ℝ}
    (hT : (0 : WithTop ℝ) < T) (ha : 0 < a)
    (hPos : ∀ t : ℝ, 0 ≤ t → (t : WithTop ℝ) < T → 0 < f t)
    (hCont : ContinuousOn f {t : ℝ | 0 ≤ t ∧ (t : WithTop ℝ) < T})
    (hD : ∀ t : ℝ, 0 < t → (t : WithTop ℝ) < T → HasDerivAt f (-(g t)) t)
    (hBounds : ∀ t : ℝ, 0 < t → (t : WithTop ℝ) < T → a ≤ g t ∧ g t ≤ b) :
    T ≤ ((f 0 / a : ℝ) : WithTop ℝ) := by
  by_contra! hEnd
  let t := f 0 / a
  have h₀ : 0 < f 0 := hPos 0 le_rfl (by simpa using hT)
  have ht : 0 ≤ t := (div_pos h₀ ha).le
  have hRange {r : ℝ} (hr : r ≤ t) : (r : WithTop ℝ) < T :=
    (WithTop.coe_le_coe.mpr hr).trans_lt hEnd
  have hF := slope_difference_bounds ht
    (hCont.mono fun _ hr => ⟨hr.1, hRange hr.2⟩)
    (fun r hr => hD r hr.1 (hRange hr.2.le))
    (fun r hr => hBounds r hr.1 (hRange hr.2.le))
  have hEq : a * (t - 0) = f 0 := by
    rw [sub_zero, mul_comm]
    exact div_mul_cancel₀ _ ha.ne'
  rw [hEq] at hF
  linarith [hPos t ht hEnd]

private theorem difference_bounds {T a b : ℝ} {f g : ℝ → ℝ}
    (hCont : ContinuousOn f (Ico 0 T))
    (hD : ∀ t ∈ Ioo 0 T, HasDerivAt f (-(g t)) t)
    (hBounds : ∀ t ∈ Ioo 0 T, a ≤ g t ∧ g t ≤ b)
    {t u : ℝ} (ht : t ∈ Ico 0 T) (hu : u ∈ Ico 0 T) (htu : t ≤ u) :
    a * (u - t) ≤ f t - f u ∧ f t - f u ≤ b * (u - t) := by
  exact slope_difference_bounds htu (hCont.mono fun r hr =>
    ⟨ht.1.trans hr.1, hr.2.trans_lt hu.2⟩)
    (fun r hr => hD r ⟨ht.1.trans_lt hr.1, hr.2.trans hu.2⟩)
    (fun r hr => hBounds r ⟨ht.1.trans_lt hr.1, hr.2.trans hu.2⟩)

private theorem eventually_terminal_interval {a T : ℝ} (h : a < T) :
    ∀ᶠ t in 𝓝[<] T, t ∈ Ioo a T := Ioo_mem_nhdsLT h

/-- The continuation argument rules out a uniform positive lower bound
for the decreasing minimum, so its terminal limit is zero. -/
theorem tendsto_zero_of_antitone_of_no_positive_lower {T : ℝ} (hT : 0 < T)
    {m : ℝ → ℝ} (hm : ∀ t ∈ Ico 0 T, 0 < m t) (hAnti : AntitoneOn m (Ico 0 T))
    (hNo : ¬ ∃ c > 0, ∀ t ∈ Ico 0 T, c ≤ m t) : Tendsto m (𝓝[<] T) (𝓝 0) := by
  apply tendsto_order.2
  constructor
  · intro a ha
    exact (eventually_terminal_interval hT).mono fun t ht => ha.trans (hm t ⟨ht.1.le, ht.2⟩)
  · intro b hb
    have hWitness : ∃ t ∈ Ico 0 T, m t < b := by
      by_contra! hNever
      exact hNo ⟨b, hb, hNever⟩
    obtain ⟨t, ht, hmSmall⟩ := hWitness
    exact (eventually_terminal_interval ht.2).mono fun r hr =>
      (hAnti ht ⟨ht.1.trans hr.1.le, hr.2⟩ hr.1.le).trans_lt hmSmall

/-- A bound on the normalized physical slope gives integrability up to the
terminal time. The value assigned at the terminal time is immaterial. -/
theorem integrableOn_slope_of_bound {T a b : ℝ} {g : ℝ → ℝ} (ha : 0 ≤ a)
    (hCont : ContinuousOn g (Ico 0 T))
    (hBounds : ∀ t ∈ Ico 0 T, a ≤ g t ∧ g t ≤ b) : IntegrableOn g (Ico 0 T) := by
  refine IntegrableOn.of_bound (by rw [Real.volume_Ico]; exact ENNReal.ofReal_lt_top)
    (hCont.aestronglyMeasurable measurableSet_Ico) b ?_
  filter_upwards [ae_restrict_mem measurableSet_Ico] with t ht
  rw [Real.norm_eq_abs, abs_of_nonneg (ha.trans (hBounds t ht).1)]
  exact (hBounds t ht).2

/-- The exact terminal identity for the remaining-time proxy. -/
theorem eq_terminal_integral {T : ℝ} {f g : ℝ → ℝ}
    (hf : ContinuousOn f (Ico 0 T))
    (hD : ∀ t ∈ Ioo 0 T, HasDerivAt f (-(g t)) t)
    (hInt : IntegrableOn g (Ico 0 T)) (hZero : Tendsto f (𝓝[<] T) (𝓝 0))
    {t : ℝ} (ht : t ∈ Ico 0 T) : f t = ∫ v in t..T, g v := by
  have hIntC : IntegrableOn g (uIcc t T) := by
    rw [uIcc_of_le ht.2.le, integrableOn_Icc_iff_integrableOn_Ico]
    exact hInt.mono_set fun _ hr => ⟨ht.1.trans hr.1, hr.2⟩
  have hWithin : 𝓝[<] T ≤ 𝓝[uIcc t T] T := le_inf nhdsWithin_le_nhds
    (le_principal_iff.mpr ((eventually_terminal_interval ht.2).mono fun _ hv =>
      Icc_subset_uIcc ⟨hv.1.le, hv.2.le⟩))
  have hIntegral := ((intervalIntegral.continuousOn_primitive_interval hIntC)
    T right_mem_uIcc).tendsto.mono_left hWithin
  have hMass : Tendsto (fun u => f t - f u) (𝓝[<] T) (𝓝 (f t)) := by
    simpa only [sub_zero] using tendsto_const_nhds.sub hZero
  have hEq : ∀ᶠ u in 𝓝[<] T, f t - f u = ∫ v in t..u, g v := by
    filter_upwards [Ioo_mem_nhdsLT ht.2] with u hu
    have hInt' := (intervalIntegrable_iff_integrableOn_Ioc_of_le hu.1.le).2
      (hInt.mono_set fun _ hv => ⟨ht.1.trans hv.1.le, hv.2.trans_lt hu.2⟩)
    have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hu.1.le
      (hf.mono fun _ hv => ⟨ht.1.trans hv.1, hv.2.trans_lt hu.2⟩)
      (fun r hr => hD r ⟨ht.1.trans_lt hr.1, hr.2.trans hu.2⟩) hInt'.neg
    rw [intervalIntegral.integral_neg] at hFTC
    linarith
  exact tendsto_nhds_unique hMass (hIntegral.congr' (hEq.mono fun _ h => h.symm))

theorem terminal_comparison {T a b : ℝ} {f g : ℝ → ℝ}
    (hf : ContinuousOn f (Ico 0 T))
    (hD : ∀ t ∈ Ioo 0 T, HasDerivAt f (-(g t)) t)
    (hBounds : ∀ t ∈ Ioo 0 T, a ≤ g t ∧ g t ≤ b)
    (hZero : Tendsto f (𝓝[<] T) (𝓝 0)) {t : ℝ} (ht : t ∈ Ico 0 T) :
    a * (T - t) ≤ f t ∧ f t ≤ b * (T - t) := by
  have hArg : Tendsto (fun u : ℝ => u - t) (𝓝[<] T) (𝓝 (T - t)) :=
    (tendsto_id.mono_left nhdsWithin_le_nhds).sub_const t
  have hF : Tendsto (fun u => f t - f u) (𝓝[<] T) (𝓝 (f t)) := by
    simpa only [sub_zero] using tendsto_const_nhds.sub hZero
  have hComp := (eventually_terminal_interval ht.2).mono fun u hu =>
    difference_bounds hf hD hBounds ht ⟨ht.1.trans hu.1.le, hu.2⟩ hu.1.le
  exact ⟨le_of_tendsto_of_tendsto (hArg.const_mul a) hF (hComp.mono fun _ h => h.1),
    le_of_tendsto_of_tendsto hF (hArg.const_mul b) (hComp.mono fun _ h => h.2)⟩

/-- The decaying logarithmic-time envelope implies that the physical
tension perturbation tends to zero. -/
theorem tendsto_tension_of_clock_diverges {T B κ : ℝ} {p σ : ℝ → ℝ}
    (hT : 0 < T) (hκ : 0 < κ) (hClock : Tendsto σ (𝓝[<] T) atTop)
    (hBound : ∀ t ∈ Ico 0 T, |p t| ≤ B * Real.exp (-κ * σ t)) :
    Tendsto p (𝓝[<] T) (𝓝 0) := by
  have hE : Tendsto (fun r : ℝ => Real.exp (-κ * r)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp ((tendsto_const_mul_atBot_of_neg (neg_lt_zero.mpr hκ)).mpr tendsto_id)
  have hUpper : Tendsto (fun t => B * Real.exp (-κ * σ t)) (𝓝[<] T) (𝓝 0) := by
    simpa only [Function.comp_apply, mul_zero] using (hE.comp hClock).const_mul B
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ hUpper
  filter_upwards [Ioo_mem_nhdsLT hT] with t ht
  simpa only [Real.dist_eq, sub_zero] using hBound t ⟨ht.1.le, ht.2⟩

/-- The logarithmic clock diverges as the positive mass approaches its terminal
time with a linear upper bound. -/
theorem tendsto_integral_inv_mass_at_terminal {m : ℝ → ℝ} {T C : ℝ}
    (hT : 0 < T) (hC : 0 < C) (hm : ContinuousOn m (Ico 0 T))
    (hmPos : ∀ t ∈ Ico 0 T, 0 < m t)
    (hmBound : ∀ t ∈ Ico 0 T, m t ≤ C * (T - t)) :
    Tendsto (fun t => ∫ v in (0 : ℝ)..t, (6 * m v)⁻¹) (𝓝[<] T) atTop := by
  have hRemaining : Tendsto (fun t : ℝ => T - t) (𝓝[<] T) (𝓝 0) := by
    have hId : Tendsto (fun t : ℝ => t) (𝓝[<] T) (𝓝 T) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    simpa only [sub_self] using (tendsto_const_nhds (x := T)).sub hId
  have hRemainingPos : Tendsto (fun t : ℝ => T - t) (𝓝[<] T) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨hRemaining, ?_⟩
    exact (eventually_terminal_interval hT).mono fun _ ht => sub_pos.mpr ht.2
  have hLog : Tendsto (fun t : ℝ => Real.log (T - t)) (𝓝[<] T) atBot :=
    Real.tendsto_log_nhdsGT_zero.comp hRemainingPos
  have hSixC : 0 < 6 * C := mul_pos (by norm_num) hC
  refine tendsto_atTop.2 fun b => ?_
  filter_upwards [Ioo_mem_nhdsLT hT,
    (tendsto_atBot.1 hLog) (Real.log T - 6 * C * b)] with t ht hLogBound
  have hRange : Icc (0 : ℝ) t ⊆ Ico 0 T := fun v hv => ⟨hv.1, hv.2.trans_lt ht.2⟩
  have hGap (v : ℝ) (hv : v ∈ Icc (0 : ℝ) t) : 0 < T - v :=
    sub_pos.mpr (hv.2.trans_lt ht.2)
  have hInv : ContinuousOn (fun v : ℝ => (T - v)⁻¹) (Icc 0 t) :=
    (continuous_const.sub continuous_id).continuousOn.inv₀ fun v hv => (hGap v hv).ne'
  have hMassInv : ContinuousOn (fun v : ℝ => (6 * m v)⁻¹) (Icc 0 t) :=
    (continuousOn_const.mul (hm.mono hRange)).inv₀ fun v hv =>
      (mul_pos (by norm_num) (hmPos v (hRange hv))).ne'
  have hInt : IntervalIntegrable (fun v : ℝ => (T - v)⁻¹) volume 0 t :=
    hInv.intervalIntegrable_of_Icc ht.1.le
  have hDerivative (v : ℝ) (hv : v ∈ uIcc (0 : ℝ) t) :
      HasDerivAt (fun u : ℝ => Real.log T - Real.log (T - u)) (T - v)⁻¹ v := by
    rw [uIcc_of_le ht.1.le] at hv
    have hInner : HasDerivAt (fun u : ℝ => T - u) (-1) v :=
      (hasDerivAt_id v).const_sub T
    have hLogDeriv := (Real.hasDerivAt_log (hGap v hv).ne').comp v hInner
    simpa only [Function.comp_def, mul_neg, mul_one, neg_neg] using
      hLogDeriv.const_sub (Real.log T)
  have hFTC : (∫ v in (0 : ℝ)..t, (T - v)⁻¹) = Real.log T - Real.log (T - t) := by
    simpa only [sub_zero, sub_self] using
      intervalIntegral.integral_eq_sub_of_hasDerivAt hDerivative hInt
  have hCompareCont :
      ContinuousOn (fun v : ℝ => (6 * C)⁻¹ * (T - v)⁻¹) (Icc 0 t) :=
    continuousOn_const.mul hInv
  have hCompare := intervalIntegral.integral_mono_on (μ := volume) ht.1.le
    (hCompareCont.intervalIntegrable_of_Icc ht.1.le)
    (hMassInv.intervalIntegrable_of_Icc ht.1.le) (fun v hv => by
      rw [← (Commute.all (6 * C) (T - v)).mul_inv]
      exact (inv_le_inv₀ (mul_pos hSixC (hGap v hv))
        (mul_pos (by norm_num) (hmPos v (hRange hv)))).2 (by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left (hmBound v (hRange hv)) (by norm_num)))
  calc
    b ≤ (Real.log T - Real.log (T - t)) / (6 * C) := by
      apply (le_div_iff₀ hSixC).2
      rw [mul_comm b]
      linarith only [hLogBound]
    _ = (∫ v in (0 : ℝ)..t, (6 * C)⁻¹ * (T - v)⁻¹) := by
      rw [div_eq_inv_mul, ← hFTC, ← intervalIntegral.integral_const_mul]
    _ ≤ ∫ v in (0 : ℝ)..t, (6 * m v)⁻¹ := hCompare

/-- An integrable function with a left limit has the same limit after
averaging over the remaining time interval. -/
theorem tendsto_terminal_interval_average {f : ℝ → ℝ} {T L : ℝ} (hT : 0 < T)
    (hfInt : IntegrableOn f (Ico (0 : ℝ) T) volume)
    (hfLim : Tendsto f (𝓝[<] T) (𝓝 L)) :
    Tendsto (fun t => (∫ r in t..T, f r) / (T - t)) (𝓝[<] T) (𝓝 L) := by
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  have hNear : {r : ℝ | dist (f r) L < ε / 2} ∈ 𝓝[<] T :=
    (Metric.tendsto_nhds.1 hfLim) (ε / 2) (half_pos hε)
  obtain ⟨a, ha, hTail⟩ := (mem_nhdsLT_iff_exists_mem_Ico_Ioo_subset hT).1 hNear
  filter_upwards [Ioo_mem_nhdsLT ha.2] with t ht
  have hLength : 0 < T - t := sub_pos.mpr ht.2
  have ht₀ : 0 ≤ t := ha.1.trans ht.1.le
  have hInt : IntervalIntegrable f volume t T :=
    (intervalIntegrable_iff_integrableOn_Ico_of_le ht.2.le).2
      (hfInt.mono_set fun _ hr => ⟨ht₀.trans hr.1, hr.2⟩)
  have hErrorInt : IntervalIntegrable (fun r => f r - L) volume t T :=
    hInt.sub intervalIntegrable_const
  have hError : |∫ r in t..T, f r - L| ≤ (T - t) * (ε / 2) := by
    calc
      _ ≤ ∫ r in t..T, |f r - L| :=
        intervalIntegral.abs_integral_le_integral_abs ht.2.le
      _ ≤ ∫ _ in t..T, (ε / 2 : ℝ) := by
        refine intervalIntegral.integral_mono_on_of_le_Ioo ht.2.le hErrorInt.abs
          intervalIntegrable_const (fun r hr => ?_)
        rw [← Real.dist_eq]
        exact (show dist (f r) L < ε / 2 from hTail ⟨ht.1.trans hr.1, hr.2⟩).le
      _ = _ := by simp only [intervalIntegral.integral_const, smul_eq_mul]
  have hRewrite : (∫ r in t..T, f r) / (T - t) - L =
      (∫ r in t..T, f r - L) / (T - t) := by
    rw [intervalIntegral.integral_sub hInt intervalIntegrable_const, intervalIntegral.integral_const,
      smul_eq_mul, sub_div, mul_div_cancel_left₀ _ hLength.ne']
  rw [Real.dist_eq, hRewrite, abs_div, abs_of_pos hLength]
  exact ((div_le_iff₀ hLength).2 (hError.trans_eq (mul_comm _ _))).trans_lt
    (half_lt_self hε)

/-- The exact terminal mass equation and vanishing normalized tension give
the physical pinch rate in §8. -/
theorem tendsto_terminal_mass_ratio {m p : ℝ → ℝ} {T χ : ℝ}
    (hT : 0 < T) (hχ : 0 < χ)
    (hgInt : IntegrableOn (fun r => 1 + p r / χ) (Ico (0 : ℝ) T) volume)
    (hMass : ∀ t ∈ Ico (0 : ℝ) T,
      m t / (χ / 6) = ∫ r in t..T, (1 + p r / χ))
    (hpLim : Tendsto p (𝓝[<] T) (𝓝 0)) :
    Tendsto (fun t => m t / (T - t)) (𝓝[<] T) (𝓝 (χ / 6)) := by
  have hgLim : Tendsto (fun r => 1 + p r / χ) (𝓝[<] T) (𝓝 1) := by
    simpa only [zero_div, add_zero] using (hpLim.div_const χ).const_add (1 : ℝ)
  have hAverage := (tendsto_terminal_interval_average hT hgInt hgLim).const_mul (χ / 6)
  rw [mul_one] at hAverage
  refine hAverage.congr' ?_
  have hχ₆ : 0 < χ / 6 := div_pos hχ (by norm_num)
  filter_upwards [Ioo_mem_nhdsLT hT] with t ht
  rw [← mul_div_assoc, ← hMass t ⟨ht.1.le, ht.2⟩, ← mul_div_assoc,
    mul_div_cancel_left₀ _ hχ₆.ne']

/-- The normalized minimum law gives the stated numerical upper bound on
the maximal positive lifetime, even when it is initially allowed to be infinite. -/
theorem normalized_lifetime_le {δ : ℝ} (hδ : 2 < δ) {T : WithTop ℝ} {m p : ℝ → ℝ}
    (hT : (0 : WithTop ℝ) < T)
    (hPos : ∀ t : ℝ, 0 ≤ t → (t : WithTop ℝ) < T → 0 < m t)
    (hCont : ContinuousOn m {t : ℝ | 0 ≤ t ∧ (t : WithTop ℝ) < T})
    (hD : ∀ t : ℝ, 0 < t → (t : WithTop ℝ) < T →
      HasDerivAt m ((1 - (qOfDelta δ + p t)) / 6) t)
    (hBounds : ∀ t : ℝ, 0 < t → (t : WithTop ℝ) < T →
      0.9647 ≤ normalizedSlope δ p t ∧ normalizedSlope δ p t ≤ 1.0353) :
    T ≤ ((tauMin δ m 0 / 0.9647 : ℝ) : WithTop ℝ) :=
  lifetime_le_of_slope hT (by norm_num)
    (fun t ht hEnd => div_pos (hPos t ht hEnd) (chiMin_pos hδ)) (hCont.div_const _)
    (fun t ht hEnd => hasDerivAt_tauMin_of_minimumLaw hδ (hD t ht hEnd)) hBounds

/-- Equation \(\mathrm{asm{:}tau}\) for the normalized minimum and the
physical integral clock. Maximality and positive-profile continuation
supply the absence of a uniform positive lower bound. -/
theorem result {δ T B κ : ℝ} (hδ : 2 < δ) (hT : 0 < T) (hκ : 0 < κ) {m p : ℝ → ℝ}
    (hPos : ∀ t ∈ Ico 0 T, 0 < m t)
    (hCont : ContinuousOn m (Ico 0 T)) (hPCont : ContinuousOn p (Ico 0 T))
    (hD : ∀ t ∈ Ioo 0 T, HasDerivAt m ((1 - (qOfDelta δ + p t)) / 6) t)
    (hBounds : ∀ t ∈ Ico 0 T,
      0.9647 ≤ normalizedSlope δ p t ∧ normalizedSlope δ p t ≤ 1.0353)
    (hNo : ¬ ∃ c > 0, ∀ t ∈ Ico 0 T, c ≤ m t)
    (hPDecay : ∀ t ∈ Ico 0 T, |p t| ≤ B * Real.exp (-κ * logarithmicTime m t)) :
    T ≤ tauMin δ m 0 / 0.9647 ∧ Tendsto m (𝓝[<] T) (𝓝 0) ∧
      IntegrableOn (normalizedSlope δ p) (Ico 0 T) ∧
      (∀ t ∈ Ico 0 T, tauMin δ m t = ∫ v in t..T, normalizedSlope δ p v) ∧
      (∀ t ∈ Ico 0 T, 0.9647 * (T - t) ≤ tauMin δ m t ∧
        tauMin δ m t ≤ 1.0353 * (T - t)) ∧
      Tendsto (logarithmicTime m) (𝓝[<] T) atTop ∧ Tendsto p (𝓝[<] T) (𝓝 0) ∧
      Tendsto (fun t => m t / (T - t)) (𝓝[<] T) (𝓝 (chiMin δ)) := by
  have hMinPos := chiMin_pos hδ
  have hTauCont : ContinuousOn (tauMin δ m) (Ico 0 T) := hCont.div_const _
  have hTauD : ∀ t ∈ Ioo 0 T, HasDerivAt (tauMin δ m) (-(normalizedSlope δ p t)) t :=
    fun t ht => hasDerivAt_tauMin_of_minimumLaw hδ (hD t ht)
  have hSlope := fun t (ht : t ∈ Ioo (0 : ℝ) T) => hBounds t ⟨ht.1.le, ht.2⟩
  have hAnti : AntitoneOn m (Ico 0 T) := by
    intro x hx y hy hxy
    have hDiff := (difference_bounds hTauCont hTauD hSlope hx hy hxy).1
    have hTau : tauMin δ m y ≤ tauMin δ m x := by
      exact sub_nonneg.mp ((mul_nonneg (by norm_num : 0 ≤ (0.9647 : ℝ))
        (sub_nonneg.mpr hxy)).trans hDiff)
    exact (div_le_div_iff_of_pos_right hMinPos).1 hTau
  have hMassZero := tendsto_zero_of_antitone_of_no_positive_lower hT hPos hAnti hNo
  have hTauZero : Tendsto (tauMin δ m) (𝓝[<] T) (𝓝 0) := by
    unfold tauMin
    simpa only [zero_div] using hMassZero.div_const (chiMin δ)
  have hSlopeCont : ContinuousOn (normalizedSlope δ p) (Ico 0 T) :=
    continuousOn_const.add (hPCont.div_const _)
  have hInt := integrableOn_slope_of_bound (by norm_num : 0 ≤ (0.9647 : ℝ)) hSlopeCont hBounds
  have hEq := fun (t : ℝ) (ht : t ∈ Ico 0 T) =>
    eq_terminal_integral hTauCont hTauD hInt hTauZero ht
  have hComp := fun (t : ℝ) (ht : t ∈ Ico 0 T) =>
    terminal_comparison hTauCont hTauD hSlope hTauZero ht
  have hTime : T ≤ tauMin δ m 0 / 0.9647 := by
    refine (le_div_iff₀ (by norm_num : 0 < (0.9647 : ℝ))).2 ?_
    simpa only [sub_zero, mul_comm T] using (hComp 0 ⟨le_rfl, hT⟩).1
  have hMassUpper (t : ℝ) (ht : t ∈ Ico 0 T) :
      m t ≤ (1.0353 * chiMin δ) * (T - t) := by
    calc
      _ ≤ (1.0353 * (T - t)) * chiMin δ := (div_le_iff₀ hMinPos).1 (hComp t ht).2
      _ = _ := by ring
  have hClock : Tendsto (logarithmicTime m) (𝓝[<] T) atTop :=
    tendsto_integral_inv_mass_at_terminal hT (mul_pos (by norm_num) hMinPos) hCont hPos hMassUpper
  have hPLim := tendsto_tension_of_clock_diverges hT hκ hClock hPDecay
  have hχ : 0 < chi δ := by
    rw [chi_eq_six_chiMin hδ]
    exact mul_pos (by norm_num) hMinPos
  have hχRate : chi δ / 6 = chiMin δ := by rw [chi_eq_six_chiMin hδ]; ring
  have hRatio := tendsto_terminal_mass_ratio (m := m) (p := p) hT hχ hInt
    (fun t ht => by rw [hχRate]; exact hEq t ht) hPLim
  rw [hχRate] at hRatio
  exact ⟨hTime, hMassZero, hInt, hEq, hComp, hClock, hPLim, hRatio⟩

end DropFormation.Manuscript.S08.TerminalMass
