import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Set

namespace DropFormation.Manuscript.AppF.FrameBand

private theorem positiveHalf {b b' : ℝ → ℝ} {R L : ℝ}
    (hb : ∀ x, HasDerivAt b (b' x) x)
    (hinit : b 0 ∈ Icc (3/4 : ℝ) (5/4))
    (hL : 0 ≤ L) (hsmall : L * R < 1/4)
    (hslope : ∀ x ∈ Icc (0 : ℝ) R, b x ∈ Icc (1/2 : ℝ) 2 → |b' x| ≤ L)
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) R) :
    b x ∈ Ioo (1/2 : ℝ) 2 := by
  have h0 : 3/4 ≤ b 0 ∧ b 0 ≤ 5/4 := hinit
  suffices hdifference : |b x - b 0| < 1/4 by
    obtain ⟨hlower, hupper⟩ := abs_lt.mp hdifference
    exact ⟨by linarith [h0.1], by linarith [h0.2]⟩
  by_contra! hcross
  let C := Icc (0 : ℝ) x ∩ (fun y => |b y - b 0|) ⁻¹' Ici (1/4 : ℝ)
  have hcont : Continuous b := continuous_iff_continuousAt.mpr (fun y => (hb y).continuousAt)
  have hclosed : IsClosed ((fun y => |b y - b 0|) ⁻¹' Ici (1/4 : ℝ)) :=
    isClosed_Ici.preimage (hcont.sub continuous_const).abs
  have hC : IsCompact C := isCompact_Icc.inter_right hclosed
  have hCne : C.Nonempty := ⟨x, ⟨right_mem_Icc.mpr hx.1, hcross⟩⟩
  obtain ⟨y, hy⟩ := hC.exists_isLeast hCne
  have hyI : y ∈ Icc (0 : ℝ) x := hy.1.1
  have hycross : 1/4 ≤ |b y - b 0| := hy.1.2
  have hbound : ∀ z ∈ Ico (0 : ℝ) y, ‖b' z‖ ≤ L := by
    intro z hz
    have hzncross : |b z - b 0| < 1/4 := by
      by_contra! hzbad
      have hzC : z ∈ C := ⟨⟨hz.1, hz.2.le.trans hyI.2⟩, hzbad⟩
      exact (not_le_of_gt hz.2) (hy.2 hzC)
    obtain ⟨hlower, hupper⟩ := abs_lt.mp hzncross
    rw [Real.norm_eq_abs]
    exact hslope z ⟨hz.1, hz.2.le.trans (hyI.2.trans hx.2)⟩
      ⟨by linarith [h0.1], by linarith [h0.2]⟩
  have hmean := norm_image_sub_le_of_norm_deriv_le_segment'
    (fun z (_ : z ∈ Icc (0 : ℝ) y) => (hb z).hasDerivWithinAt)
    hbound y (right_mem_Icc.mpr hyI.1)
  rw [Real.norm_eq_abs, sub_zero] at hmean
  exact (not_lt_of_ge hycross) (hmean.trans_lt
    ((mul_le_mul_of_nonneg_left (hyI.2.trans hx.2) hL).trans_lt hsmall))

/-- First exit bound for a positive-radius slice. The slope bound is required only inside the band. -/
theorem band {b b' : ℝ → ℝ} {R L : ℝ}
    (hb : ∀ x, HasDerivAt b (b' x) x)
    (hinit : b 0 ∈ Icc (3/4 : ℝ) (5/4))
    (hL : 0 ≤ L) (hsmall : L * R < 1/4)
    (hslope : ∀ x, |x| ≤ R → b x ∈ Icc (1/2 : ℝ) 2 → |b' x| ≤ L)
    {x : ℝ} (hx : |x| ≤ R) : b x ∈ Ioo (1/2 : ℝ) 2 := by
  rcases le_or_gt 0 x with hxpos | hxneg
  · rw [abs_of_nonneg hxpos] at hx
    exact positiveHalf hb hinit hL hsmall
      (fun y hy hbnd => hslope y (by simpa only [abs_of_nonneg hy.1] using hy.2) hbnd) ⟨hxpos, hx⟩
  · have hreflect (y : ℝ) :
        HasDerivAt (fun z => b (-z)) (-b' (-y)) y := by
      simpa only [zero_sub] using
        HasDerivAt.comp_const_sub (f := b) (f' := b' (-y)) (0 : ℝ) y
          (by simpa only [zero_sub] using hb (-y))
    have hinit' : (fun z : ℝ => b (-z)) 0 ∈ Icc (3/4 : ℝ) (5/4) := by
      simpa only [neg_zero] using hinit
    have hslope' : ∀ y ∈ Icc (0 : ℝ) R,
        b (-y) ∈ Icc (1/2 : ℝ) 2 → |-b' (-y)| ≤ L := by
      intro y hy hbnd
      rw [abs_neg]
      exact hslope (-y) (by simpa only [abs_neg, abs_of_nonneg hy.1] using hy.2) hbnd
    rw [abs_of_neg hxneg] at hx
    simpa only [neg_neg] using
      positiveHalf hreflect hinit' hL hsmall hslope' ⟨by linarith, hx⟩

/-- The hypotheses and enlarged window of the radius band in Lemma F.3. -/
theorem sliceBand {b b' : ℝ → ℝ} {M u ω : ℝ}
    (hb : ∀ x, HasDerivAt b (b' x) x)
    (hinit : b 0 ∈ Icc (3/4 : ℝ) (5/4))
    (hu : 0 ≤ u) (hω : ω < 1)
    (hsize : (M + 3) * u ≤ 1/8)
    (hslope : ∀ x, |x| ≤ M + 3 → b x ∈ Icc (1/2 : ℝ) 2 → |b' x| ≤ 2 ^ ω * u)
    {x : ℝ} (hx : |x| ≤ M + 3) : b x ∈ Ioo (1/2 : ℝ) 2 := by
  have hpow : (2 : ℝ) ^ ω < 2 := by
    simpa only [Real.rpow_one] using
      Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) hω
  have hpos : 0 < (2 : ℝ) ^ ω := Real.rpow_pos_of_pos (by norm_num) _
  apply band hb hinit (mul_nonneg hpos.le hu) ?_ hslope hx
  calc
    (2 : ℝ) ^ ω * u * (M + 3) = (2 : ℝ) ^ ω * ((M + 3) * u) := by ring
    _ ≤ (2 : ℝ) ^ ω * (1/8) := mul_le_mul_of_nonneg_left hsize hpos.le
    _ < 1/4 := by linarith

end DropFormation.Manuscript.AppF.FrameBand
