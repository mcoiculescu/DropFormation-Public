import Mathlib.Algebra.Order.ToIntervalMod
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Uniform upper height on the bootstrap interval
-/

namespace DropFormation.Manuscript.S08.BootstrapHeightBound

open Set

/-- A bounded slope on an axial circle bounds the departure from a known height by
the slope bound times half the period. -/
theorem initial_height_upper {L L₁ ε B b z₀ : ℝ} {h : ℝ → ℝ}
    (hL : 0 < L) (hPeriod : ε * L = L₁) (hB : 0 ≤ B) (hε : 0 ≤ ε)
    (hPer : Function.Periodic h L) (hDiff : Differentiable ℝ h)
    (hSlope : ∀ z, |deriv h z| ≤ B * ε) (hEdge : h z₀ ≤ b) (z : ℝ) :
    h z ≤ b + B * L₁ / 2 := by
  let x := toIcoMod hL (z₀ - L / 2) z
  let n := toIcoDiv hL (z₀ - L / 2) z
  have hx : x ∈ Ico (z₀ - L / 2) (z₀ - L / 2 + L) := toIcoMod_mem_Ico hL _ _
  have hRep : x + n • L = z := toIcoMod_add_toIcoDiv_zsmul hL _ _
  have hEq : h z = h x := hRep ▸ hPer.zsmul n x
  have hDist : |x - z₀| ≤ L / 2 := abs_le.mpr ⟨by linarith only [hx.1], by linarith only [hx.2]⟩
  have hLip : |h x - h z₀| ≤ (B * ε) * |x - z₀| := by
    simpa only [Real.norm_eq_abs] using
      Convex.norm_image_sub_le_of_norm_deriv_le (s := univ) (f := h)
        (fun y _ => hDiff y) (fun y _ => by simpa only [Real.norm_eq_abs] using hSlope y)
        (convex_univ : Convex ℝ (univ : Set ℝ)) (mem_univ z₀) (mem_univ x)
  have hMove := (le_abs_self _).trans
    (hLip.trans (mul_le_mul_of_nonneg_left hDist (mul_nonneg hB hε)))
  rw [show B * ε * (L / 2) = B * (ε * L) / 2 by ring, hPeriod] at hMove
  linarith only [hMove, hEdge, hEq]

/-- On the short physical time interval the height grows by at most the unit
allowance in the uniform envelope cap. -/
theorem bootstrap_height_upper {T τ₀ b B L₁ η : ℝ} {H Q e Ht : ℝ → ℝ}
    (hT : T ≤ (26 / 25 : ℝ) * τ₀) (hStage : τ₀ ≤ b / 4) (hb : b ≤ 1) (hη : η ≤ 3 / 200)
    (hInitial : H 0 ≤ b + B * L₁ / 2) (hCont : ContinuousOn H (Icc 0 T))
    (hDeriv : ∀ t ∈ Icc 0 T, HasDerivWithinAt H (Ht t) (Icc 0 T) t)
    (hPositive : ∀ t ∈ Icc 0 T, 0 < H t ∧ 0 ≤ Q t) (hError : ∀ t ∈ Icc 0 T, |e t| ≤ η)
    (hLaw : ∀ t ∈ Icc 0 T, 6 * Ht t = 1 - Q t / H t + e t) :
    ∀ t ∈ Icc 0 T, H t ≤ b + B * L₁ / 2 + 1 := by
  let F : ℝ → ℝ := fun t => (1 + η) / 6 * t - H t
  have hF : ContinuousOn F (Icc 0 T) :=
    (continuous_const.mul continuous_id).continuousOn.sub hCont
  have hFDeriv (t : ℝ) (ht : t ∈ interior (Icc 0 T)) :
      HasDerivWithinAt F ((1 + η) / 6 - Ht t) (interior (Icc 0 T)) t :=
    (((hasDerivAt_id t).const_mul ((1 + η) / 6)).hasDerivWithinAt.sub
      ((hDeriv t (interior_subset ht)).mono interior_subset)).congr_deriv (by simp)
  have hRate (t : ℝ) (ht : t ∈ Icc 0 T) : 0 ≤ (1 + η) / 6 - Ht t := by
    have hQ := div_nonneg (hPositive t ht).2 (hPositive t ht).1.le
    linarith only [hLaw t ht, (le_abs_self _).trans (hError t ht), hQ]
  have hMono := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _) hF hFDeriv
    (fun t ht => hRate t (interior_subset ht))
  intro t ht
  have hCompare := hMono ⟨le_rfl, ht.1.trans ht.2⟩ ht ht.1
  dsimp [F] at hCompare
  have htUpper : t ≤ (1 : ℝ) := by linarith only [ht.2, hT, hStage, hb]
  have hSpeed : (1 + η) / 6 ≤ 1 := by linarith only [hη]
  have hMove := (mul_le_mul_of_nonneg_right hSpeed ht.1).trans (one_mul t ▸ htUpper)
  linarith only [hCompare, hMove, hInitial]

end DropFormation.Manuscript.S08.BootstrapHeightBound
