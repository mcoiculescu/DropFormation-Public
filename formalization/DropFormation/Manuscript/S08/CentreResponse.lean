import DropFormation.Definitions.SimilarityProfile
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.Data.Real.Sign
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Parity of the rescaled response at the fixed limiting label
-/

namespace DropFormation.Manuscript.S08.CentreResponse

open Filter MeasureTheory Set
open scoped Topology

noncomputable section

/-- One centered period in rescaled volume coordinates. -/
def centreWindow (S ell : ℝ) : Set ℝ := Ioo (-(S / (2 * ell))) (S / (2 * ell))

/-- The signed representative of the axial-velocity kernel on `centreWindow`. -/
def centreKernel (S ell y : ℝ) : ℝ :=
  (if 0 ≤ y then 1 else -1) - 2 * ell * y / S

/-- The normalized integrand for the velocity at the limiting label, extended by zero. -/
def centreIntegrand (S ell q : ℝ) (X e : ℝ → ℝ) : ℝ → ℝ :=
  (centreWindow S ell).indicator fun y =>
    (1 / 6 : ℝ) * centreKernel S ell y * (X y ^ 3)⁻¹ * (1 - q / X y + e y)

private theorem abs_centreKernel_le_one {S ell y : ℝ} (hS : 0 < S) (hell : 0 < ell)
    (hy : y ∈ centreWindow S ell) : |centreKernel S ell y| ≤ 1 := by
  have h₂ell : 0 < 2 * ell := by positivity
  have hLower : -1 < 2 * ell * y / S := by
    apply (lt_div_iff₀ hS).mpr
    have hy' : -S / (2 * ell) < y := by simpa only [centreWindow, neg_div] using hy.1
    have h := (div_lt_iff₀ h₂ell).mp hy'
    linarith only [h, mul_comm y (2 * ell)]
  have hUpper : 2 * ell * y / S < 1 := by
    apply (div_lt_iff₀ hS).mpr
    have h := (lt_div_iff₀ h₂ell).mp hy.2
    linarith only [h, mul_comm y (2 * ell)]
  unfold centreKernel
  split_ifs with h
  · have hpos : 0 ≤ 2 * ell * y / S := div_nonneg (mul_nonneg h₂ell.le h) hS.le
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · have hneg : 2 * ell * y / S ≤ 0 := div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos h₂ell.le (le_of_not_ge h)) hS.le
    exact abs_le.mpr ⟨by linarith, by linarith⟩

private theorem measurable_centreIntegrand {S ell q : ℝ} {X e : ℝ → ℝ}
    (hX : Measurable X) (he : Measurable e) : Measurable (centreIntegrand S ell q X e) := by
  have hK : Measurable (centreKernel S ell) := by
    unfold centreKernel
    exact (Measurable.ite measurableSet_Ici measurable_const measurable_const).sub
      ((measurable_const.mul measurable_id).div_const _)
  exact (((measurable_const.mul hK).mul ((hX.pow_const (3 : ℕ)).inv)).mul
    ((measurable_const.sub (measurable_const.div hX)).add he)).indicator measurableSet_Ioo

private theorem inverseCube_le_of_radius_lower {δ c x y : ℝ}
    (hc : 0 < c) (hxy : c * (Real.sqrt (1 + y ^ 2)) ^ (1 / δ : ℝ) ≤ x) :
    (x ^ 3)⁻¹ ≤ (c ^ 3)⁻¹ * (1 + y ^ 2) ^ (-3 / (2 * δ) : ℝ) := by
  have hBase : 0 < 1 + y ^ 2 := by positivity
  have hRoot := Real.sqrt_pos.mpr hBase
  have hPow := Real.rpow_pos_of_pos hRoot (1 / δ : ℝ)
  have hx : 0 < x := (mul_pos hc hPow).trans_le hxy
  have hcPow : (c ^ 3)⁻¹ = c ^ (-3 : ℝ) := by rw [Real.rpow_neg hc.le]; norm_cast
  have hxPow : (x ^ 3)⁻¹ = x ^ (-3 : ℝ) := by rw [Real.rpow_neg hx.le]; norm_cast
  calc
    _ = x ^ (-3 : ℝ) := hxPow
    _ ≤ (c * Real.sqrt (1 + y ^ 2) ^ (1 / δ : ℝ)) ^ (-3 : ℝ) :=
      Real.rpow_le_rpow_of_nonpos (mul_pos hc hPow) hxy (by norm_num)
    _ = _ := by
      rw [Real.mul_rpow hc.le hPow.le, ← Real.rpow_mul hRoot.le,
        Real.sqrt_eq_rpow, ← Real.rpow_mul hBase.le, hcPow]
      congr 2
      ring

private theorem abs_centreIntegrand_le {S ell δ c Q E q : ℝ} {X e : ℝ → ℝ}
    (hS : 0 < S) (hell : 0 < ell) (hδ : 0 < δ) (hc : 0 < c) (hQ : 0 ≤ Q) (hE : 0 ≤ E)
    (hq : |q| ≤ Q) (he : ∀ y ∈ centreWindow S ell, |e y| ≤ E)
    (hX : ∀ y ∈ centreWindow S ell, c * Real.sqrt (1 + y ^ 2) ^ (1 / δ : ℝ) ≤ X y)
    (y : ℝ) : |centreIntegrand S ell q X e y| ≤
      ((1 / 6 : ℝ) * (1 + Q / c + E) * (c ^ 3)⁻¹) * (1 + y ^ 2) ^ (-3 / (2 * δ) : ℝ) := by
  by_cases hy : y ∈ centreWindow S ell
  · have hRoot : 1 ≤ Real.sqrt (1 + y ^ 2) := by
      have h : (1 : ℝ) ≤ 1 + y ^ 2 := le_add_of_nonneg_right (sq_nonneg y)
      simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt h
    have hXc : c ≤ X y := by
      have hPow : 1 ≤ Real.sqrt (1 + y ^ 2) ^ (1 / δ : ℝ) :=
        Real.one_le_rpow hRoot (div_nonneg zero_le_one hδ.le)
      exact (le_mul_of_one_le_right hc.le hPow).trans (hX y hy)
    have hX₀ : 0 < X y := hc.trans_le hXc
    have hBracket : |1 - q / X y + e y| ≤ 1 + Q / c + E := by
      calc
        _ ≤ |1 - q / X y| + |e y| := abs_add_le _ _
        _ ≤ 1 + |q / X y| + E := by
          have h := abs_add_le (1 : ℝ) (-(q / X y))
          exact add_le_add (by simpa only [← sub_eq_add_neg, abs_one, abs_neg] using h) (he y hy)
        _ ≤ _ := by
          rw [abs_div, abs_of_pos hX₀]
          have h := (div_le_div_of_nonneg_right hq hX₀.le).trans
            (div_le_div_of_nonneg_left hQ hc hXc)
          linarith only [h]
    have hInv := inverseCube_le_of_radius_lower hc (hX y hy)
    rw [centreIntegrand, indicator_of_mem hy, abs_mul, abs_mul, abs_mul,
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 6),
      abs_of_nonneg (inv_nonneg.mpr (pow_nonneg hX₀.le 3))]
    calc
      _ ≤ (1 / 6 : ℝ) * 1 * ((c ^ 3)⁻¹ * (1 + y ^ 2) ^ (-3 / (2 * δ) : ℝ)) *
          (1 + Q / c + E) := by
          have hK := mul_le_mul_of_nonneg_left (abs_centreKernel_le_one hS hell hy)
            (by norm_num : (0 : ℝ) ≤ 1 / 6)
          have hI := mul_le_mul hK hInv (inv_nonneg.mpr (pow_nonneg hX₀.le 3)) (by norm_num)
          exact mul_le_mul hI hBracket (abs_nonneg _) (by positivity)
      _ = _ := by ring
  · rw [centreIntegrand, indicator_of_notMem hy, abs_zero]
    positivity

private theorem tendsto_centreKernel {ι : Type*} {l : Filter ι} {S y : ℝ} {ell : ι → ℝ}
    (hEll : Tendsto ell l (𝓝 0)) (hy : y ≠ 0) :
    Tendsto (fun t => centreKernel S (ell t) y) l (𝓝 (Real.sign y)) := by
  have hSide : (if 0 ≤ y then (1 : ℝ) else -1) = Real.sign y := by
    rcases hy.lt_or_gt with h | h
    · rw [ite_eq_right (not_le.mpr h), Real.sign_of_neg h]
    · rw [ite_eq_left h.le, Real.sign_of_pos h]
  have hPart : Tendsto (fun t => 2 * ell t * y / S) l (𝓝 0) := by
    simpa only [mul_zero, zero_mul, zero_div] using ((hEll.const_mul 2).mul_const y).div_const S
  simpa only [centreKernel, hSide, sub_zero] using tendsto_const_nhds.sub hPart

private theorem eventually_mem_centreWindow {ι : Type*} {l : Filter ι} {S : ℝ} {ell : ι → ℝ}
    (hS : 0 < S) (hEll : Tendsto ell l (𝓝 0)) (hPos : ∀ᶠ t in l, 0 < ell t) (y : ℝ) :
    ∀ᶠ t in l, y ∈ centreWindow S (ell t) := by
  let B := 2 * (|y| + 1)
  have hB : 0 < B := by dsimp only [B]; positivity
  have hSmall := hEll.eventually (gt_mem_nhds (div_pos hS hB))
  filter_upwards [hPos, hSmall] with t ht hs
  have hProd := (lt_div_iff₀ hB).mp hs
  have hAbs : |y| < S / (2 * ell t) := by
    apply (lt_div_iff₀ (mul_pos (by norm_num) ht)).mpr
    dsimp only [B] at hProd
    nlinarith only [hProd, ht]
  exact abs_lt.mp hAbs

/-- The rescaled fixed-label velocity integral tends to zero by parity. -/
theorem integral_centreIntegrand_tendsto_zero {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {S δ c Q E q₀ : ℝ} {ell q : ι → ℝ} {X e : ι → ℝ → ℝ}
    (hS : 0 < S) (hδ : 2 < δ) (hδU : δ < 3) (hc : 0 < c) (hQ : 0 ≤ Q) (hE : 0 ≤ E)
    (hEll : Tendsto ell l (𝓝 0)) (hPos : ∀ᶠ t in l, 0 < ell t)
    (hMeas : ∀ᶠ t in l, Measurable (X t) ∧ Measurable (e t))
    (hQB : ∀ᶠ t in l, |q t| ≤ Q)
    (hEB : ∀ᶠ t in l, ∀ y ∈ centreWindow S (ell t), |e t y| ≤ E)
    (hLower : ∀ᶠ t in l, ∀ y ∈ centreWindow S (ell t),
      c * Real.sqrt (1 + y ^ 2) ^ (1 / δ : ℝ) ≤ X t y)
    (hXlim : ∀ y, Tendsto (fun t => X t y) l (𝓝 (Similarity.profile δ hδ y)))
    (heLim : ∀ y, Tendsto (fun t => e t y) l (𝓝 0)) (hqLim : Tendsto q l (𝓝 q₀)) :
    Tendsto (fun t => ∫ y : ℝ, centreIntegrand S (ell t) (q t) (X t) (e t) y) l (𝓝 0) := by
  let f := Similarity.profile δ hδ
  let g (y : ℝ) := (1 / 6 : ℝ) * Real.sign y * (f y ^ 3)⁻¹ * (1 - q₀ / f y)
  let D := (1 / 6 : ℝ) * (1 + Q / c + E) * (c ^ 3)⁻¹
  let M (y : ℝ) := D * (1 + y ^ 2) ^ (-3 / (2 * δ) : ℝ)
  have hδ₀ : 0 < δ := zero_lt_two.trans hδ
  have hInt : Integrable M := by
    have hExp : (Module.finrank ℝ ℝ : ℝ) < 3 / δ := by
      simpa only [Module.finrank_self, Nat.cast_one] using
        (lt_div_iff₀ hδ₀).mpr (by simpa only [one_mul] using hδU)
    have hi : Integrable (fun y : ℝ => (1 + ‖y‖ ^ 2) ^ (-(3 / δ) / 2 : ℝ)) :=
      integrable_rpow_neg_one_add_norm_sq hExp
    have hEq : -(3 / δ) / 2 = -3 / (2 * δ) := by ring
    simpa only [M, Real.norm_eq_abs, sq_abs, hEq] using hi.const_mul D
  have hLim : Tendsto (fun t => ∫ y : ℝ, centreIntegrand S (ell t) (q t) (X t) (e t) y)
      l (𝓝 (∫ y, g y)) := by
    apply tendsto_integral_filter_of_dominated_convergence M
    · exact hMeas.mono fun t ht => (measurable_centreIntegrand ht.1 ht.2).aestronglyMeasurable
    · filter_upwards [hPos, hQB, hEB, hLower] with t ht hq he hX
      exact Eventually.of_forall fun y => by
        simpa only [Real.norm_eq_abs] using abs_centreIntegrand_le hS ht hδ₀ hc hQ hE hq he hX y
    · exact hInt
    · have hNonzero : ∀ᵐ y : ℝ, y ≠ 0 := by rw [ae_iff]; simp
      filter_upwards [hNonzero] with y hy
      have hf : 0 < f y := zero_lt_one.trans_le (Similarity.one_le_profile δ hδ y)
      have hCube := ((hXlim y).pow 3).inv₀ (pow_ne_zero 3 hf.ne')
      have hBracket := ((tendsto_const_nhds (x := (1 : ℝ))).sub
        (hqLim.div (hXlim y) hf.ne')).add (heLim y)
      have hPoint := (((tendsto_centreKernel (S := S) hEll hy).const_mul (1 / 6 : ℝ)).mul hCube).mul hBracket
      have hPoint' : Tendsto (fun t => (1 / 6 : ℝ) * centreKernel S (ell t) y *
          (X t y ^ 3)⁻¹ * (1 - q t / X t y + e t y)) l (𝓝 (g y)) := by
        simpa only [g, f, add_zero, Pi.div_apply] using hPoint
      exact hPoint'.congr' ((eventually_mem_centreWindow hS hEll hPos y).mono fun t ht => by
        simp only [centreIntegrand, indicator_of_mem ht])
  have hOdd (y : ℝ) : g (-y) = -g y := by
    simp only [g, f, Real.sign_neg, Similarity.profile_even δ hδ y]
    ring
  have hReflect : (∫ y : ℝ, g (-y)) = ∫ y, g y :=
    (Measure.measurePreserving_neg (volume : Measure ℝ)).integral_comp
      (Homeomorph.neg ℝ).measurableEmbedding g
  have hZero : (∫ y : ℝ, g y) = 0 := by
    simp only [hOdd, integral_neg] at hReflect
    linarith only [hReflect]
  simpa only [hZero] using hLim

end

end DropFormation.Manuscript.S08.CentreResponse
