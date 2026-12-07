import DropFormation.Manuscript.AppG.Prop01LabelLift
import DropFormation.Manuscript.AppG.Prop01Velocity
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Tactic.FieldSimp

/-!
# The spatial derivative of volume-label velocity in Appendix G

Differentiate the integral form of `z_s = H⁻²` in time and then take its
spatial derivative. This uses the continuous first time derivative of H.
-/

namespace DropFormation.Manuscript.AppG.Prop01InverseLabelDerivative

open Filter MeasureTheory Set
open scoped Topology

private theorem hasDerivAt_local_intervalIntegral_of_le {F F' : ℝ → ℝ → ℝ}
    {a b l u t : ℝ} (hab : a ≤ b) (ht : t ∈ Ioo l u)
    (hF : ContinuousOn (fun p : ℝ × ℝ => F p.1 p.2) (Ioo l u ×ˢ univ))
    (hF' : ContinuousOn (fun p : ℝ × ℝ => F' p.1 p.2) (Ioo l u ×ˢ univ))
    (hd : ∀ τ ∈ Ioo l u, ∀ x, HasDerivAt (fun v => F v x) (F' τ x) τ) :
    HasDerivAt (fun τ => ∫ x in a..b, F τ x) (∫ x in a..b, F' t x) t := by
  let r := min (t - l) (u - t) / 2
  let I := Icc (t - r) (t + r)
  let μ := (volume : Measure ℝ).restrict (Ioc a b)
  have hr : 0 < r := div_pos (lt_min (sub_pos.mpr ht.1) (sub_pos.mpr ht.2)) (by norm_num)
  have hNear : I ∈ 𝓝 t := Icc_mem_nhds (sub_lt_self t hr) (lt_add_of_pos_right t hr)
  have hSub : I ⊆ Ioo l u := by
    have h₁ : 2 * r ≤ t - l := by dsimp only [r]; linarith [min_le_left (t - l) (u - t)]
    have h₂ : 2 * r ≤ u - t := by dsimp only [r]; linarith [min_le_right (t - l) (u - t)]
    intro τ hτ
    exact ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
  have hCompact : IsCompact (I ×ˢ Icc a b) := isCompact_Icc.prod isCompact_Icc
  have hRestricted : ContinuousOn (fun p : ℝ × ℝ => ‖F' p.1 p.2‖) (I ×ˢ Icc a b) :=
    hF'.norm.mono fun _ hp => ⟨hSub hp.1, mem_univ _⟩
  obtain ⟨M, hBound⟩ := hCompact.bddAbove_image hRestricted
  have hSlice (τ : ℝ) (hτ : τ ∈ Ioo l u) : Continuous (F τ) :=
    continuousOn_univ.mp (hF.comp (continuous_const.prodMk continuous_id).continuousOn
      fun _ _ => ⟨hτ, mem_univ _⟩)
  have hSlice' : Continuous (F' t) := continuousOn_univ.mp
    (hF'.comp (continuous_const.prodMk continuous_id).continuousOn
      fun _ _ => ⟨ht, mem_univ _⟩)
  have hMeas : ∀ᶠ τ in 𝓝 t, AEStronglyMeasurable (F τ) μ := by
    have hTimes : ∀ᶠ τ in 𝓝 t, τ ∈ Ioo l u := Ioo_mem_nhds ht.1 ht.2
    exact hTimes.mono fun τ hτ => (hSlice τ hτ).aestronglyMeasurable
  have hInt : Integrable (F t) μ := ((hSlice t ht).intervalIntegrable a b).1
  have hM : Integrable (fun _ : ℝ => M) μ := (continuous_const.intervalIntegrable a b).1
  have hDom : ∀ᵐ x ∂μ, ∀ τ ∈ I, ‖F' τ x‖ ≤ M :=
    (ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioc).mono fun x hx τ hτ =>
      hBound ⟨(τ, x), ⟨hτ, Ioc_subset_Icc_self hx⟩, rfl⟩
  have hDerivative : ∀ᵐ x ∂μ, ∀ τ ∈ I, HasDerivAt (fun v => F v x) (F' τ x) τ :=
    Eventually.of_forall fun x τ hτ => hd τ (hSub hτ) x
  have result := (hasDerivAt_integral_of_dominated_loc_of_deriv_le hNear hMeas hInt
    hSlice'.aestronglyMeasurable hDom hM hDerivative).2
  simpa only [μ, intervalIntegral.integral_of_le hab] using result

set_option maxHeartbeats 2000000 in
/-- A time slice with `z_s=H⁻²` has the spatial velocity derivative used in G.1. -/
theorem hasDerivAt_inverseLabelVelocity {l u t : ℝ} {Z H Ht V : ℝ → ℝ → ℝ}
    (ht : t ∈ Ioo l u)
    (hH : ContinuousOn (fun p : ℝ × ℝ => H p.2 p.1) (Ioo l u ×ˢ univ))
    (hHt : ContinuousOn (fun p : ℝ × ℝ => Ht p.2 p.1) (Ioo l u ×ˢ univ))
    (hPos : ∀ s τ, τ ∈ Ioo l u → 0 < H s τ)
    (hTime : ∀ s τ, τ ∈ Ioo l u → HasDerivAt (H s) (Ht s τ) τ)
    (hLiftSpace : ∀ s τ, τ ∈ Ioo l u → HasDerivAt (fun x => Z x τ) ((H s τ ^ 2)⁻¹) s)
    (hLiftTime : ∀ s, HasDerivAt (Z s) (V s t) t) (s : ℝ) :
    HasDerivAt (fun x => V x t) (-(2 * ((H s t ^ 3)⁻¹ * Ht s t))) s := by
  let F (τ x : ℝ) := (H x τ ^ 2)⁻¹
  let F' (τ x : ℝ) := -(2 * ((H x τ ^ 3)⁻¹ * Ht x τ))
  have hF : ContinuousOn (fun p : ℝ × ℝ => F p.1 p.2) (Ioo l u ×ˢ univ) :=
    (hH.pow 2).inv₀ fun p hp => pow_ne_zero 2 (hPos p.2 p.1 hp.1).ne'
  have hF' : ContinuousOn (fun p : ℝ × ℝ => F' p.1 p.2) (Ioo l u ×ˢ univ) :=
    (continuousOn_const.mul (((hH.pow 3).inv₀
      (fun p hp => pow_ne_zero 3 (hPos p.2 p.1 hp.1).ne')).mul hHt)).neg
  have hFd (τ : ℝ) (hτ : τ ∈ Ioo l u) (x : ℝ) :
      HasDerivAt (fun v => F v x) (F' τ x) τ := by
    have hsq : HasDerivAt (fun v => H x v ^ 2) (2 * H x τ * Ht x τ) τ := by
      simpa only [Nat.cast_ofNat, Nat.reduceSub, pow_one] using (hTime x τ hτ).fun_pow 2
    refine (hsq.fun_inv (pow_ne_zero 2 (hPos x τ hτ).ne')).congr_deriv ?_
    dsimp only [F']
    field_simp [(hPos x τ hτ).ne']
  have hIntDeriv (x : ℝ) :
      HasDerivAt (fun τ => ∫ y in 0..x, F τ y) (∫ y in 0..x, F' t y) t := by
    by_cases hx : 0 ≤ x
    · exact hasDerivAt_local_intervalIntegral_of_le hx ht hF hF' hFd
    · have hd := hasDerivAt_local_intervalIntegral_of_le (le_of_not_ge hx) ht hF hF' hFd
      have hReverse : (fun τ => ∫ y in 0..x, F τ y) = fun τ => -(∫ y in x..0, F τ y) :=
        funext fun τ => intervalIntegral.integral_symm x 0
      rw [hReverse, intervalIntegral.integral_symm x 0]
      exact hd.neg
  have hFslice (τ : ℝ) (hτ : τ ∈ Ioo l u) : Continuous (F τ) :=
    continuousOn_univ.mp (hF.comp (continuous_const.prodMk continuous_id).continuousOn
      fun _ _ => ⟨hτ, mem_univ _⟩)
  have hDerivativeEq (x : ℝ) : V x t - V 0 t = ∫ y in 0..x, F' t y := by
    have hFTCτ (τ : ℝ) (hτ : τ ∈ Ioo l u) :
        (∫ y in 0..x, F τ y) = Z x τ - Z 0 τ :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun y _ => hLiftSpace y τ hτ) ((hFslice τ hτ).intervalIntegrable 0 x)
    have hEqNear : (fun τ => Z x τ - Z 0 τ) =ᶠ[𝓝 t] fun τ => ∫ y in 0..x, F τ y := by
      have hTimes : ∀ᶠ τ in 𝓝 t, τ ∈ Ioo l u := Ioo_mem_nhds ht.1 ht.2
      exact hTimes.mono fun τ hτ => (hFTCτ τ hτ).symm
    exact ((hLiftTime x).sub (hLiftTime 0)).unique
      ((hIntDeriv x).congr_of_eventuallyEq hEqNear)
  have hF'slice : Continuous (F' t) :=
    continuousOn_univ.mp (hF'.comp (continuous_const.prodMk continuous_id).continuousOn
      fun _ _ => ⟨ht, mem_univ _⟩)
  have hFTC := intervalIntegral.integral_hasDerivAt_right (hF'slice.intervalIntegrable 0 s)
    (hF'slice.stronglyMeasurableAtFilter volume (𝓝 s)) hF'slice.continuousAt
  have hVEq : (fun x => V x t) = fun x => (∫ y in 0..x, F' t y) + V 0 t :=
    funext fun x => sub_eq_iff_eq_add.mp (hDerivativeEq x)
  rw [hVEq]
  exact hFTC.add_const (V 0 t)

/-- The mean of a volume-label lift is constant when its label velocity has zero mean. -/
theorem integral_inverseLabel_eq_of_velocityMeanZero {l u a b t t₀ : ℝ}
    {Z V : ℝ → ℝ → ℝ} (hab : a ≤ b) (ht : t ∈ Ioo l u) (ht₀ : t₀ ∈ Ioo l u)
    (hZ : ContinuousOn (fun p : ℝ × ℝ => Z p.1 p.2) (Ioo l u ×ˢ univ))
    (hV : ContinuousOn (fun p : ℝ × ℝ => V p.1 p.2) (Ioo l u ×ˢ univ))
    (hTime : ∀ τ ∈ Ioo l u, ∀ s, HasDerivAt (fun v => Z v s) (V τ s) τ)
    (hMean : ∀ τ ∈ Ioo l u, (∫ s in a..b, V τ s) = 0) :
    (∫ s in a..b, Z t s) = ∫ s in a..b, Z t₀ s := by
  let F (τ : ℝ) := ∫ s in a..b, Z τ s
  have hDeriv (τ : ℝ) (hτ : τ ∈ Ioo l u) : HasDerivAt F 0 τ := by
    have hd := hasDerivAt_local_intervalIntegral_of_le hab hτ hZ hV hTime
    rw [hMean τ hτ] at hd
    exact hd
  have hSubset := (show OrdConnected (Ioo l u) from inferInstance).uIcc_subset ht₀ ht
  have hFt := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun τ hτ => hDeriv τ (hSubset hτ)) (continuous_const.intervalIntegrable t₀ t)
  rw [intervalIntegral.integral_zero] at hFt
  exact sub_eq_zero.mp hFt.symm

end DropFormation.Manuscript.AppG.Prop01InverseLabelDerivative
