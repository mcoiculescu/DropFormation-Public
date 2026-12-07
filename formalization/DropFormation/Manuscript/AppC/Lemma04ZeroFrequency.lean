import DropFormation.Manuscript.AppC.Lemma04Bessel
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# Zero-frequency limits in Section C.3

The first two Bessel coefficients control the three quotients at the origin.
The variable is the nonnegative frequency modulus, so the approach is from the right.
-/

set_option autoImplicit false

open Filter Set
open scoped Interval Topology

namespace DropFormation.Manuscript.AppC.Lemma04ZeroFrequency

open DropFormation.Manuscript.AppA.Lemma04Integral
open DropFormation.Manuscript.AppC.Lemma04Bessel

private theorem besselI0_zero : besselI0 0 = 1 := by
  have h := cosineMoment_zero_eq_besselI0 0
  have heq : cosineMoment 0 0 = Real.pi * 1 := by
    simp [cosineMoment]
  rw [heq] at h
  exact (mul_left_cancel₀ Real.pi_pos.ne' h).symm

private theorem cosineMoment_one_zero : cosineMoment 1 0 = 0 := by
  simp [cosineMoment]

private theorem cosineMoment_two_zero : cosineMoment 2 0 = Real.pi / 2 := by
  simp [cosineMoment]

theorem tendsto_besselI0_zero :
    Tendsto besselI0 (𝓝[>] (0 : ℝ)) (𝓝 1) := by
  rw [← besselI0_zero]
  exact (hasDerivAt_besselI0 (by simp : (0 : ℝ) ≤ 0)).continuousAt.continuousWithinAt

theorem tendsto_besselI1_div_zero :
    Tendsto (fun x => besselI1 x / x) (𝓝[>] (0 : ℝ)) (𝓝 (1 / 2)) := by
  let meanOne := fun x => cosineMoment 1 x / Real.pi
  have h : HasDerivAt meanOne (1 / 2) 0 := by
    have hder := (hasDerivAt_cosineMoment 1 0).div_const Real.pi
    change HasDerivAt meanOne (cosineMoment 2 0 / Real.pi) 0 at hder
    rw [cosineMoment_two_zero] at hder
    have heq : Real.pi / 2 / Real.pi = 1 / 2 := by field_simp [Real.pi_pos.ne']
    exact heq ▸ hder
  have hm : meanOne 0 = 0 := by simp [meanOne, cosineMoment_one_zero]
  refine ((hasDerivWithinAt_iff_tendsto_slope' (s := Ioi (0 : ℝ)) self_notMem_Ioi).1
    h.hasDerivWithinAt).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  rw [slope_def_field, hm, sub_zero, sub_zero]
  dsimp [meanOne]
  rw [cosineMoment_one_eq_besselI1 (mem_Ioi.mp hx).le]
  field_simp [Real.pi_pos.ne']

theorem tendsto_besselI1_zero :
    Tendsto besselI1 (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hidentity : Tendsto (fun x : ℝ => x) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hlim : Tendsto (fun x : ℝ => x * (besselI1 x / x)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa using hidentity.mul tendsto_besselI1_div_zero
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  field_simp [(mem_Ioi.mp hx).ne']

theorem tendsto_besselRatio_two :
    Tendsto (fun x => x * besselI0 x / besselI1 x) (𝓝[>] (0 : ℝ)) (𝓝 2) := by
  have h := tendsto_besselI0_zero.div tendsto_besselI1_div_zero
    (by norm_num : (1 / 2 : ℝ) ≠ 0)
  simp only [show (1 : ℝ) / (1 / 2) = 2 by norm_num] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hx' := mem_Ioi.mp hx
  change besselI0 x / (besselI1 x / x) = x * besselI0 x / besselI1 x
  field_simp [hx'.ne', (besselI1_pos hx').ne']

private noncomputable def normalizedDenominator (x : ℝ) : ℝ :=
  besselI0 x ^ 2 - besselI1 x ^ 2 - (besselI1 x / x) ^ 2

private theorem normalizedDenominator_eq {x : ℝ} (hx : 0 < x) :
    normalizedDenominator x = cylinderDenominator x (besselI0 x) (besselI1 x) / x ^ 2 := by
  unfold normalizedDenominator cylinderDenominator
  field_simp [hx.ne']

private theorem tendsto_normalizedDenominator :
    Tendsto normalizedDenominator (𝓝[>] (0 : ℝ)) (𝓝 (3 / 4)) := by
  have h := ((tendsto_besselI0_zero.pow 2).sub (tendsto_besselI1_zero.pow 2)).sub
    (tendsto_besselI1_div_zero.pow 2)
  convert! h using 1
  norm_num

theorem tendsto_cylinderDenominator_div_sq :
    Tendsto (fun x => cylinderDenominator x (besselI0 x) (besselI1 x) / x ^ 2)
      (𝓝[>] (0 : ℝ)) (𝓝 (3 / 4)) := by
  refine tendsto_normalizedDenominator.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  exact normalizedDenominator_eq (mem_Ioi.mp hx)

theorem tendsto_cylinderOmega :
    Tendsto (fun x => cylinderOmega x (besselI0 x) (besselI1 x))
      (𝓝[>] (0 : ℝ)) (𝓝 (1 / 6)) := by
  have hidentity : Tendsto (fun x : ℝ => x) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have h₁ : Tendsto (fun x : ℝ => 1 - x ^ 2) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    simpa using tendsto_const_nhds.sub (hidentity.pow 2)
  have hlimit := (h₁.mul (tendsto_besselI1_div_zero.pow 2)).div
    (tendsto_normalizedDenominator.const_mul 2) (by norm_num)
  have hnorm : (1 : ℝ) * (1 / 2) ^ 2 / (2 * (3 / 4)) = 1 / 6 := by norm_num
  rw [hnorm] at hlimit
  refine hlimit.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hx' := mem_Ioi.mp hx
  have hb := (cylinderDenominator_pos hx').ne'
  change (1 - x ^ 2) * (besselI1 x / x) ^ 2 / (2 * normalizedDenominator x) =
    cylinderOmega x (besselI0 x) (besselI1 x)
  rw [normalizedDenominator_eq hx']
  unfold cylinderOmega
  field_simp [hx'.ne', hb]

theorem tendsto_cylinderBe :
    Tendsto (fun x => cylinderBe x (besselI0 x) (besselI1 x))
      (𝓝[>] (0 : ℝ)) (𝓝 1) := by
  have htop := (((tendsto_besselI0_zero.pow 2).sub (tendsto_besselI1_zero.pow 2)).sub
    (tendsto_besselI0_zero.mul tendsto_besselI1_div_zero)).const_mul 3
  have hlim := htop.div (tendsto_normalizedDenominator.const_mul 2) (by norm_num)
  have hnorm : (3 : ℝ) * (1 ^ 2 - 0 ^ 2 - 1 * (1 / 2)) / (2 * (3 / 4)) = 1 := by norm_num
  rw [hnorm] at hlim
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hx' := mem_Ioi.mp hx
  have hb := (cylinderDenominator_pos hx').ne'
  change 3 * (besselI0 x ^ 2 - besselI1 x ^ 2 - besselI0 x * (besselI1 x / x)) /
      (2 * normalizedDenominator x) = cylinderBe x (besselI0 x) (besselI1 x)
  rw [normalizedDenominator_eq hx']
  unfold cylinderBe
  field_simp [hx'.ne', hb]

end DropFormation.Manuscript.AppC.Lemma04ZeroFrequency
