import DropFormation.Manuscript.S06.Prop01Local
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral

/-!
# Weighted averages for the local signed chart

Averaging along segments from the centre preserves the Hölder estimate.
Differentiation puts one more factor of the segment parameter into the
weight. The divided difference is the average with unit weight, including
at the centre.
-/

open Filter MeasureTheory Set
open scoped Interval Topology

noncomputable section

namespace DropFormation.Manuscript.S06.Prop01DividedDifference

def average (w F : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..1, w t * F (t * x)

private theorem scaled_mem {K : Set ℝ} (hK : Convex ℝ K) (h₀ : 0 ∈ K)
    {t x : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (hx : x ∈ K) : t * x ∈ K :=
  hK.smul_mem_of_zero_mem h₀ hx ht

private theorem integrand_continuousOn {K : Set ℝ} (hK : Convex ℝ K) (h₀ : 0 ∈ K)
    {w F : ℝ → ℝ} (hw : ContinuousOn w (Icc (0 : ℝ) 1))
    (hF : ContinuousOn F K) {x : ℝ} (hx : x ∈ K) :
    ContinuousOn (fun t => w t * F (t * x)) (Icc (0 : ℝ) 1) :=
  hw.mul (hF.comp (continuous_id.mul continuous_const).continuousOn
    (fun _ ht => scaled_mem hK h₀ ht hx))

/-- On the unit interval the uniform bound of the integrand bounds its integral. -/
theorem average_abs_le {K : Set ℝ} (hK : Convex ℝ K) (h₀ : 0 ∈ K)
    {w F : ℝ → ℝ} {W C x : ℝ} (hW : 0 ≤ W)
    (hw : ∀ t ∈ Icc (0 : ℝ) 1, |w t| ≤ W) (hF : ∀ z ∈ K, |F z| ≤ C)
    (hx : x ∈ K) : |average w F x| ≤ W * C := by
  have hIntegral := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := 0) (b := 1) (C := W * C) (f := fun t => w t * F (t * x)) (by
      intro t ht
      rw [uIoc_of_le zero_le_one] at ht
      have ht' := Ioc_subset_Icc_self ht
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (hw t ht') (hF _ (scaled_mem hK h₀ ht' hx)) (abs_nonneg _) hW)
  simpa only [average, Real.norm_eq_abs, sub_zero, abs_one, mul_one] using hIntegral

/-- The segment average keeps the same Hölder exponent, with the weight's
uniform bound multiplying the Hölder constant. -/
theorem average_holder_le {K : Set ℝ} (hK : Convex ℝ K) (h₀ : 0 ∈ K)
    {w F : ℝ → ℝ} {W C α x y : ℝ} (hW : 0 ≤ W) (hC : 0 ≤ C) (hα : 0 ≤ α)
    (hw : ContinuousOn w (Icc (0 : ℝ) 1)) (hF : ContinuousOn F K)
    (hwBound : ∀ t ∈ Icc (0 : ℝ) 1, |w t| ≤ W)
    (hHolder : ∀ x ∈ K, ∀ y ∈ K, |F x - F y| ≤ C * |x - y| ^ α)
    (hx : x ∈ K) (hy : y ∈ K) : |average w F x - average w F y| ≤ W * C * |x - y| ^ α := by
  have hInt (z : ℝ) (hz : z ∈ K) : IntervalIntegrable (fun t => w t * F (t * z)) volume 0 1 :=
    (integrand_continuousOn hK h₀ hw hF hz).intervalIntegrable_of_Icc zero_le_one
  have hIntegral := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := 0) (b := 1) (C := W * C * |x - y| ^ α)
    (f := fun t => w t * F (t * x) - w t * F (t * y)) (by
      intro t ht
      rw [uIoc_of_le zero_le_one] at ht
      have ht' := Ioc_subset_Icc_self ht
      have hDist : |t * x - t * y| ≤ |x - y| := by
        rw [← mul_sub, abs_mul, abs_of_nonneg ht'.1]
        exact mul_le_of_le_one_left (abs_nonneg _) ht'.2
      have hDiff : |F (t*x) - F (t*y)| ≤ C * |x - y| ^ α :=
        (hHolder _ (scaled_mem hK h₀ ht' hx) _ (scaled_mem hK h₀ ht' hy)).trans
          (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (abs_nonneg _) hDist hα) hC)
      rw [Real.norm_eq_abs, ← mul_sub, abs_mul, mul_assoc]
      exact mul_le_mul (hwBound t ht') hDiff (abs_nonneg _) hW)
  rw [average, average, ← intervalIntegral.integral_sub (hInt x hx) (hInt y hy)]
  simpa only [Real.norm_eq_abs, sub_zero, abs_one, mul_one] using hIntegral

/-- Differentiating the weighted segment average multiplies the weight by
the segment parameter. -/
theorem hasDerivAt_average {K : Set ℝ} (hK : Convex ℝ K) (hOpen : IsOpen K) (h₀ : 0 ∈ K)
    {w F F' : ℝ → ℝ} {W C x : ℝ} (hx : x ∈ K) (hW : 0 ≤ W)
    (hw : ContinuousOn w (Icc (0 : ℝ) 1)) (hF' : ContinuousOn F' K)
    (hwBound : ∀ t ∈ Icc (0 : ℝ) 1, |w t| ≤ W)
    (hF'Bound : ∀ z ∈ K, |F' z| ≤ C)
    (hD : ∀ z ∈ K, HasDerivAt F (F' z) z) :
    HasDerivAt (average w F) (average (fun t => t * w t) F' x) x := by
  have hf : ContinuousOn F K := HasDerivAt.continuousOn hD
  have hTw : ContinuousOn (fun t => t * w t) (Icc (0 : ℝ) 1) := continuousOn_id.mul hw
  have hs : ∀ᶠ z in 𝓝 x, z ∈ K := hOpen.mem_nhds hx
  have hMeas (G : ℝ → ℝ) (v : ℝ → ℝ) (hv : ContinuousOn v (Icc (0 : ℝ) 1))
      (hG : ContinuousOn G K) {z : ℝ} (hz : z ∈ K) :
      AEStronglyMeasurable (fun t => v t * G (t*z)) (volume.restrict (Ι (0 : ℝ) 1)) :=
    ((integrand_continuousOn hK h₀ hv hG hz).mono <|
      (uIoc_of_le (a := (0 : ℝ)) zero_le_one).symm ▸ Ioc_subset_Icc_self).aestronglyMeasurable
        measurableSet_uIoc
  apply (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (a := 0) (b := 1) (μ := volume) (s := K) (bound := fun _ => W * C)
    (F := fun z t => w t * F (t * z)) (F' := fun z t => (t * w t) * F' (t * z)) hs
    (hs.mono (fun z hz => hMeas F w hw hf hz))
    ((integrand_continuousOn hK h₀ hw hf hx).intervalIntegrable_of_Icc zero_le_one)
    (hMeas F' (fun t => t * w t) hTw hF' hx) ?_ (continuous_const.intervalIntegrable _ _) ?_).2
  · exact Eventually.of_forall fun t ht z hz => by
      rw [uIoc_of_le zero_le_one] at ht
      have ht' := Ioc_subset_Icc_self ht
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg ht'.1]
      have hWt : t * |w t| ≤ W :=
        (mul_le_of_le_one_left (abs_nonneg _) ht'.2).trans (hwBound t ht')
      exact mul_le_mul hWt (hF'Bound _ (scaled_mem hK h₀ ht' hz)) (abs_nonneg _) hW
  · exact Eventually.of_forall fun t ht z hz => by
      rw [uIoc_of_le zero_le_one] at ht
      have ht' := Ioc_subset_Icc_self ht
      have hInner : HasDerivAt (fun y : ℝ => t*y) t z := by
        simpa only [id_eq, mul_one] using (hasDerivAt_id z).const_mul t
      refine (((hD _ (scaled_mem hK h₀ ht' hz)).comp z hInner).const_mul (w t)).congr_deriv ?_
      ring

/-- The average of the derivative gives the canonical divided difference
with its continued value at zero. -/
theorem dslope_eq_average {K : Set ℝ} (hK : Convex ℝ K) (h₀ : 0 ∈ K)
    {F F' : ℝ → ℝ} (hF' : ContinuousOn F' K)
    (hD : ∀ z ∈ K, HasDerivAt F (F' z) z) {x : ℝ} (hx : x ∈ K) :
    dslope F 0 x = average (fun _ => 1) F' x := by
  by_cases hx₀ : x = 0
  · subst x
    rw [dslope_same, (hD 0 h₀).deriv]
    simp [average]
  · have hs : uIcc 0 x ⊆ K := by
      rw [← segment_eq_uIcc]
      exact hK.segment_subset h₀ hx
    rw [dslope_of_ne F hx₀, slope_def_field, sub_zero]
    simpa only [average, one_mul, mul_comm x] using
      Prop01Local.signed_dividedDifference_eq_average hx₀ (fun z hz => hD z (hs hz)) (hF'.mono hs)

/-- The continued divided difference has derivative given by the average of
the second derivative with weight equal to the segment parameter. -/
theorem hasDerivAt_dslope {K : Set ℝ} (hK : Convex ℝ K) (hOpen : IsOpen K) (h₀ : 0 ∈ K)
    {F F' F'' : ℝ → ℝ} {C x : ℝ} (hx : x ∈ K)
    (hF'' : ContinuousOn F'' K) (hF''Bound : ∀ z ∈ K, |F'' z| ≤ C)
    (hD : ∀ z ∈ K, HasDerivAt F (F' z) z)
    (hD' : ∀ z ∈ K, HasDerivAt F' (F'' z) z) :
    HasDerivAt (dslope F 0) (average id F'' x) x := by
  have hAvg := hasDerivAt_average hK hOpen h₀ hx zero_le_one
    (w := fun _ => 1) continuousOn_const hF'' (fun _ _ => by norm_num) hF''Bound hD'
  simp only [mul_one] at hAvg
  have hs : ∀ᶠ z in 𝓝 x, z ∈ K := hOpen.mem_nhds hx
  exact hAvg.congr_of_eventuallyEq (hs.mono fun z hz =>
    dslope_eq_average hK h₀ (HasDerivAt.continuousOn hD') hD hz)

private theorem first_order_remainder {K : Set ℝ} (hK : Convex ℝ K)
    {F F' : ℝ → ℝ} {C α a b : ℝ} (hC : 0 ≤ C) (hα : 0 ≤ α)
    (hD : ∀ z ∈ K, HasDerivWithinAt F (F' z) K z)
    (hHolder : ∀ u ∈ K, ∀ v ∈ K, |F' u - F' v| ≤ C * |u - v| ^ α)
    (ha : a ∈ K) (hb : b ∈ K) :
    |F b - F a - (b - a) * F' a| ≤ C * |b - a| ^ (1 + α) := by
  let G := fun z => F z - z * F' a
  have hseg : uIcc a b ⊆ K := by rw [← segment_eq_uIcc]; exact hK.segment_subset ha hb
  have hDG (z : ℝ) (hz : z ∈ uIcc a b) :
      HasDerivWithinAt G (F' z - F' a) (uIcc a b) z := by
    have hLin : HasDerivAt (fun t : ℝ => t * F' a) (F' a) z := by
      simpa only [id_eq, one_mul] using (hasDerivAt_id z).mul_const (F' a)
    exact ((hD z (hseg hz)).mono hseg).fun_sub hLin.hasDerivWithinAt
  have hBound (z : ℝ) (hz : z ∈ uIcc a b) :
      ‖F' z - F' a‖ ≤ C * |b - a| ^ α := by
    rw [Real.norm_eq_abs]
    exact (hHolder z (hseg hz) a ha).trans
      (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (abs_nonneg _) (abs_sub_left_of_mem_uIcc hz) hα) hC)
  have hMVT := (convex_uIcc a b).norm_image_sub_le_of_norm_hasDerivWithin_le
    hDG hBound left_mem_uIcc right_mem_uIcc
  have hEq : G b - G a = F b - F a - (b - a) * F' a := by dsimp only [G]; ring
  rw [hEq, Real.norm_eq_abs, Real.norm_eq_abs] at hMVT
  calc
    _ ≤ _ := hMVT
    _ = _ := by
      rw [Real.rpow_add_of_nonneg (abs_nonneg _) zero_le_one hα, Real.rpow_one]
      ring

/-- A Hölder derivative on a convex core suffices for differentiation within
the core, including at its endpoints. -/
theorem hasDerivWithinAt_average {K : Set ℝ} (hK : Convex ℝ K) (h₀ : 0 ∈ K)
    {w F F' : ℝ → ℝ} {W C α x : ℝ} (hx : x ∈ K)
    (hW : 0 ≤ W) (hC : 0 ≤ C) (hα : 0 < α)
    (hw : ContinuousOn w (Icc (0 : ℝ) 1)) (hF' : ContinuousOn F' K)
    (hwBound : ∀ t ∈ Icc (0 : ℝ) 1, |w t| ≤ W)
    (hD : ∀ z ∈ K, HasDerivWithinAt F (F' z) K z)
    (hHolder : ∀ u ∈ K, ∀ v ∈ K, |F' u - F' v| ≤ C * |u - v| ^ α) :
    HasDerivWithinAt (average w F) (average (fun t => t * w t) F' x) K x := by
  have hf : ContinuousOn F K := fun z hz => (hD z hz).continuousWithinAt
  have hInt (z : ℝ) (hz : z ∈ K) :
      IntervalIntegrable (fun t => w t * F (t * z)) volume 0 1 :=
    (integrand_continuousOn hK h₀ hw hf hz).intervalIntegrable_of_Icc zero_le_one
  have hTw : ContinuousOn (fun t => t * w t) (Icc (0 : ℝ) 1) := continuousOn_id.mul hw
  have hInt' : IntervalIntegrable (fun t => (t * w t) * F' (t * x)) volume 0 1 :=
    (integrand_continuousOn hK h₀ hTw hF' hx).intervalIntegrable_of_Icc zero_le_one
  have hRemainder (z : ℝ) (hz : z ∈ K) :
      |average w F z - average w F x - (z - x) * average (fun t => t * w t) F' x| ≤
        W * C * |z - x| ^ (1 + α) := by
    unfold average
    rw [← intervalIntegral.integral_sub (hInt z hz) (hInt x hx),
      ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_sub ((hInt z hz).sub (hInt x hx)) (hInt'.const_mul (z - x))]
    have hIntegral := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 1)
      (C := W * C * |z - x| ^ (1 + α)) (f := fun t =>
        w t * F (t * z) - w t * F (t * x) - (z - x) * ((t * w t) * F' (t * x))) (by
        intro t ht
        rw [uIoc_of_le zero_le_one] at ht
        have ht' := Ioc_subset_Icc_self ht
        have hDist : |t * z - t * x| ≤ |z - x| := by
          rw [← mul_sub, abs_mul, abs_of_nonneg ht'.1]
          exact mul_le_of_le_one_left (abs_nonneg _) ht'.2
        have hT := first_order_remainder hK hC hα.le hD hHolder
          (scaled_mem hK h₀ ht' hx) (scaled_mem hK h₀ ht' hz)
        have hBound := hT.trans (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (abs_nonneg _) hDist (by positivity : 0 ≤ 1 + α)) hC)
        rw [Real.norm_eq_abs, show
          w t * F (t * z) - w t * F (t * x) - (z - x) * ((t * w t) * F' (t * x)) =
            w t * (F (t * z) - F (t * x) - (t * z - t * x) * F' (t * x)) by ring,
          abs_mul, mul_assoc]
        exact mul_le_mul (hwBound t ht') hBound (abs_nonneg _) hW)
    simpa only [Real.norm_eq_abs, sub_zero, abs_one, mul_one] using hIntegral
  apply hasDerivWithinAt_iff_isLittleO.mpr
  rw [Asymptotics.isLittleO_iff]
  intro ε hε
  have hCont : ContinuousAt (fun z : ℝ => W * C * |z - x| ^ α) x :=
    continuousAt_const.mul ((continuous_id.sub continuous_const).abs.continuousAt.rpow_const
      (Or.inr hα.le))
  have hTendsto : Tendsto (fun z : ℝ => W * C * |z - x| ^ α) (𝓝[K] x) (𝓝 0) := by
    simpa only [sub_self, abs_zero, Real.zero_rpow hα.ne', mul_zero] using
      (hCont.tendsto.mono_left (nhdsWithin_le_nhds : 𝓝[K] x ≤ 𝓝 x))
  filter_upwards [self_mem_nhdsWithin, (tendsto_order.1 hTendsto).2 ε hε] with z hz hSmall
  simp only [smul_eq_mul, Real.norm_eq_abs]
  calc
    _ ≤ W * C * |z - x| ^ (1 + α) := hRemainder z hz
    _ = (W * C * |z - x| ^ α) * |z - x| := by
      rw [Real.rpow_add_of_nonneg (abs_nonneg _) zero_le_one hα.le, Real.rpow_one]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hSmall.le (abs_nonneg _)

/-- The continued divided difference is the unit-weight average even when
the outer endpoint derivatives are specified only within the core. -/
theorem dslope_eq_average_of_within {K : Set ℝ} (hK : Convex ℝ K) (h₀ : 0 ∈ K)
    {F F' : ℝ → ℝ} (hF' : ContinuousOn F' K) (hD₀ : HasDerivAt F (F' 0) 0)
    (hD : ∀ z ∈ K, HasDerivWithinAt F (F' z) K z) {x : ℝ} (hx : x ∈ K) :
    dslope F 0 x = average (fun _ => 1) F' x := by
  by_cases hx₀ : x = 0
  · subst x
    rw [dslope_same, hD₀.deriv]
    simp [average]
  · have hs : uIcc 0 x ⊆ K := by rw [← segment_eq_uIcc]; exact hK.segment_subset h₀ hx
    have hcont : ContinuousOn F K := fun z hz => (hD z hz).continuousWithinAt
    have hi := intervalIntegral.integral_eq_sub_of_hasDeriv_right (hcont.mono hs)
      (fun z hz => ((hD z (hs (Ioo_subset_Icc_self hz))).hasDerivAt
        (mem_of_superset (Icc_mem_nhds hz.1 hz.2) hs)).hasDerivWithinAt)
      (hF'.mono hs).intervalIntegrable
    rw [dslope_of_ne F hx₀, slope_def_field, sub_zero, average]
    simp only [one_mul, mul_comm _ x]
    rw [intervalIntegral.integral_comp_mul_left (f := F') hx₀]
    simp only [mul_zero, mul_one, smul_eq_mul]
    rw [hi, div_eq_mul_inv, mul_comm]

/-- Hölder second derivatives on the core control the derivative of the
continued divided difference at its endpoints as well as in its interior. -/
theorem hasDerivWithinAt_dslope {K : Set ℝ} (hK : Convex ℝ K) (h₀ : 0 ∈ K)
    {F F' F'' : ℝ → ℝ} {C α x : ℝ} (hx : x ∈ K) (hC : 0 ≤ C) (hα : 0 < α)
    (hF'' : ContinuousOn F'' K) (hD₀ : HasDerivAt F (F' 0) 0)
    (hD : ∀ z ∈ K, HasDerivWithinAt F (F' z) K z)
    (hD' : ∀ z ∈ K, HasDerivWithinAt F' (F'' z) K z)
    (hHolder : ∀ u ∈ K, ∀ v ∈ K, |F'' u - F'' v| ≤ C * |u - v| ^ α) :
    HasDerivWithinAt (dslope F 0) (average id F'' x) K x := by
  have hAvg := hasDerivWithinAt_average hK h₀ hx zero_le_one hC hα
    (w := fun _ => 1) continuousOn_const hF'' (fun _ _ => by norm_num) hD' hHolder
  simp only [mul_one] at hAvg
  exact hAvg.congr_of_mem (fun z hz => dslope_eq_average_of_within hK h₀
    (fun z hz => (hD' z hz).continuousWithinAt) hD₀ hD hz) hx

/-- The quadratic chart factor is the weighted second derivative average
when the endpoints have only derivatives within the core. -/
theorem quadraticFactor_eq_average_of_within {K : Set ℝ} (hK : Convex ℝ K) (h₀ : 0 ∈ K)
    {g g' g'' : ℝ → ℝ} {x : ℝ} (hx : x ∈ K) (hx₀ : x ≠ 0)
    (hg₀ : g 0 = 0) (hg'₀ : g' 0 = 0)
    (hD : ∀ z ∈ K, HasDerivWithinAt g (g' z) K z)
    (hD' : ∀ z ∈ K, HasDerivWithinAt g' (g'' z) K z)
    (hC : ContinuousOn g'' K) :
    g x / x ^ (2 : ℕ) = average (fun t => 1 - t) g'' x := by
  have hs : uIcc 0 x ⊆ K := by rw [← segment_eq_uIcc]; exact hK.segment_subset h₀ hx
  have hgCont : ContinuousOn g (uIcc 0 x) := (HasDerivWithinAt.continuousOn hD).mono hs
  have hg'Cont : ContinuousOn g' (uIcc 0 x) := (HasDerivWithinAt.continuousOn hD').mono hs
  have hg''Cont : ContinuousOn g'' (uIcc 0 x) := hC.mono hs
  have hi := intervalIntegral.integral_eq_sub_of_hasDeriv_right hgCont
    (fun z hz => ((hD z (hs (Ioo_subset_Icc_self hz))).hasDerivAt
      (mem_of_superset (Icc_mem_nhds hz.1 hz.2) hs)).hasDerivWithinAt)
    hg'Cont.intervalIntegrable
  have hPart := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivWithinAt
    (a := 0) (b := x) (u := fun t => x - t) (u' := fun _ => -1)
    (v := g') (v' := g'')
    (fun t _ => ((hasDerivAt_id t).const_sub x).hasDerivWithinAt)
    (fun t ht => (hD' t (hs ht)).mono hs)
    (continuous_const.intervalIntegrable _ _) hg''Cont.intervalIntegrable
  simp only [sub_self, zero_mul, hg'₀, mul_zero, sub_zero, neg_one_mul,
    intervalIntegral.integral_neg, zero_sub, neg_neg] at hPart
  rw [hi, hg₀, sub_zero] at hPart
  have hScale := intervalIntegral.smul_integral_comp_mul_left
    (a := 0) (b := 1) (fun t => (x - t) * g'' t) x
  simp only [smul_eq_mul, mul_zero, mul_one] at hScale
  rw [hPart] at hScale
  have hIntegrand (t : ℝ) : (x - x * t) * g'' (x * t) = x * ((1 - t) * g'' (t * x)) := by
    rw [mul_comm t x]
    ring
  simp_rw [hIntegrand, intervalIntegral.integral_const_mul] at hScale
  unfold average
  apply (div_eq_iff (pow_ne_zero 2 hx₀)).2
  rw [← hScale]
  ring

/-- A positive Hölder exponent yields continuity up to the endpoints of the
set on which the increment estimate is given. -/
theorem continuousOn_of_holder {K : Set ℝ} {F : ℝ → ℝ} {C α : ℝ} (hα : 0 < α)
    (hHolder : ∀ x ∈ K, ∀ y ∈ K, |F x - F y| ≤ C * |x - y| ^ α) :
    ContinuousOn F K := by
  intro x hx
  apply tendsto_iff_dist_tendsto_zero.mpr
  have hCont : ContinuousAt (fun z : ℝ => C * |z - x| ^ α) x :=
    continuousAt_const.mul ((continuous_id.sub continuous_const).abs.continuousAt.rpow_const
      (Or.inr hα.le))
  have hLimit : Tendsto (fun z : ℝ => C * |z - x| ^ α) (𝓝[K] x) (𝓝 0) := by
    simpa only [sub_self, abs_zero, Real.zero_rpow hα.ne', mul_zero] using
      (hCont.tendsto.mono_left (nhdsWithin_le_nhds : 𝓝[K] x ≤ 𝓝 x))
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ hLimit
  filter_upwards [self_mem_nhdsWithin] with z hz
  simpa only [Real.dist_eq] using hHolder z hz x hx

end DropFormation.Manuscript.S06.Prop01DividedDifference
