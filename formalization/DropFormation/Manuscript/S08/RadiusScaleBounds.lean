import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Tactic.Positivity

/-!
# Comparing the height and label scales near pinch-off
-/

namespace DropFormation.Manuscript.S08.RadiusScaleBounds

open Filter Set
open scoped Topology

theorem eventual_scale_comparison {ι : Type*} {l : Filter ι} {δ c lengthScale sStar : ℝ}
    {m ell τ centre : ι → ℝ} (hc : 0 < c) (hLengthScale : 0 < lengthScale)
    (hτ₀ : Tendsto τ l (𝓝 0)) (hτ : ∀ᶠ t in l, 0 < τ t)
    (hm : ∀ᶠ t in l, 0 < m t) (hEll : ∀ᶠ t in l, 0 < ell t)
    (hMass : Tendsto (fun t => m t / τ t) l (𝓝 c))
    (hLength : Tendsto (fun t => ell t / τ t ^ δ) l (𝓝 lengthScale))
    (hShift : Tendsto (fun t => (sStar - centre t) / ell t) l (𝓝 0)) :
    ∃ K > 0, ∀ᶠ t in l, m t ≤ 1 ∧ ell t ≤ K * m t ^ δ ∧ |centre t - sStar| ≤ ell t := by
  have hm₀ : Tendsto m l (𝓝 0) := by
    have h := hMass.mul hτ₀
    rw [mul_zero] at h
    exact h.congr' (hτ.mono fun t ht => div_mul_cancel₀ (m t) ht.ne')
  let q := lengthScale / c ^ δ
  have hq : 0 < q := div_pos hLengthScale (Real.rpow_pos_of_pos hc δ)
  have hRatio : Tendsto (fun t => ell t / m t ^ δ) l (𝓝 q) := by
    refine (hLength.div (hMass.rpow_const (.inl hc.ne')) (Real.rpow_pos_of_pos hc δ).ne').congr' ?_
    filter_upwards [hm, hτ] with t htM htτ
    change (ell t / τ t ^ δ) / (m t / τ t) ^ δ = ell t / m t ^ δ
    rw [Real.div_rpow htM.le htτ.le, div_div_div_cancel_right₀ (Real.rpow_pos_of_pos htτ δ).ne']
  have hmUpper := hm₀.eventually (Iio_mem_nhds (show (0 : ℝ) < 1 by norm_num))
  have hEllUpper := hRatio.eventually (Iio_mem_nhds (lt_add_one q))
  have hShiftAbs : Tendsto (fun t => |(sStar - centre t) / ell t|) l (𝓝 0) := by
    simpa only [abs_zero] using hShift.abs
  have hShiftSmall := hShiftAbs.eventually (Iio_mem_nhds (show (0 : ℝ) < 1 by norm_num))
  refine ⟨q + 1, by positivity, ?_⟩
  filter_upwards [hmUpper, hm, hEll, hEllUpper, hShiftSmall] with t htM htMpos htL htE htS
  have hBound : ell t ≤ (q + 1) * m t ^ δ :=
    ((div_lt_iff₀ (Real.rpow_pos_of_pos htMpos δ)).mp htE).le
  have hShiftBound : |centre t - sStar| ≤ ell t := by
    change |(sStar - centre t) / ell t| < 1 at htS
    rw [abs_div, abs_of_pos htL, abs_sub_comm] at htS
    exact (by simpa only [one_mul] using (div_lt_iff₀ htL).mp htS : |centre t - sStar| < ell t).le
  exact ⟨htM.le, hBound, hShiftBound⟩

end DropFormation.Manuscript.S08.RadiusScaleBounds
