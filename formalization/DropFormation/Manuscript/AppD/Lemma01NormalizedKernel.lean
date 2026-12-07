import DropFormation.Manuscript.AppD.Lemma01FourierKernel
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Uniform kernel estimate for the normalized multiplier in Lemma D.1

The scalar bounds on the normalized multiplier and its derivative dominate
both by an integrable exponential. The Fourier kernel estimate then gives
one integral bound independent of the multiplier.
-/

set_option autoImplicit false

namespace DropFormation.Manuscript.AppD.Lemma01NormalizedKernel

open MeasureTheory Set
open scoped ENNReal FourierTransform
open Lemma01FourierKernel

private theorem integrable_exp_neg_mul_abs {b : ℝ} (hb : 0 < b) :
    Integrable (fun y : ℝ => Real.exp (-b * |y|)) volume := by
  have hleft : IntegrableOn (fun y : ℝ => Real.exp (-b * |y|)) (Iic 0) :=
    (integrableOn_exp_mul_Iic hb 0).congr_fun
      (fun _ hy => by rw [abs_of_nonpos (mem_Iic.mp hy), neg_mul_neg]) measurableSet_Iic
  have hright : IntegrableOn (fun y : ℝ => Real.exp (-b * |y|)) (Ioi 0) :=
    (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hb) 0).congr_fun
      (fun _ hy => by rw [abs_of_pos (mem_Ioi.mp hy)]) measurableSet_Ioi
  simpa only [Iic_union_Ioi, integrableOn_univ] using hleft.union hright

private theorem exponential_envelopes {c C : ℝ} (hc : 0 < c) (hC : 0 ≤ C) (y : ℝ) :
    Real.exp (-c * min (y ^ 2) |y|) ≤ Real.exp c * Real.exp (-(c / 2) * |y|) ∧
      C * max 1 |y| * Real.exp (-c * min (y ^ 2) |y|) ≤
        (C * (1 + (c / 2)⁻¹) * Real.exp c) * Real.exp (-(c / 2) * |y|) := by
  let b := c / 2
  have hb : 0 < b := half_pos hc
  have hmin : |y| - 1 ≤ min (y ^ 2) |y| := by
    refine le_min ?_ (by linarith)
    nlinarith [sq_abs y, sq_nonneg (|y| - 1), abs_nonneg y]
  have hphase : Real.exp (-c * min (y ^ 2) |y|) ≤ Real.exp c * Real.exp (-c * |y|) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    nlinarith [mul_le_mul_of_nonneg_left hmin hc.le]
  have hval : Real.exp (-c * |y|) ≤ Real.exp (-b * |y|) := by
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by dsimp [b]; linarith) (abs_nonneg y))
  have hy : |y| ≤ b⁻¹ * Real.exp (b * |y|) := by
    have h := Real.add_one_le_exp (b * |y|)
    calc
      |y| = b⁻¹ * (b * |y|) := by rw [← mul_assoc, inv_mul_cancel₀ hb.ne', one_mul]
      _ ≤ b⁻¹ * Real.exp (b * |y|) :=
        mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr hb.le)
  have hmax : max 1 |y| ≤ (1 + b⁻¹) * Real.exp (b * |y|) := by
    rw [add_mul, one_mul]
    exact (max_le (by linarith [abs_nonneg y]) (by linarith)).trans
      (add_le_add (Real.one_le_exp (mul_nonneg hb.le (abs_nonneg _))) hy)
  refine ⟨hphase.trans (mul_le_mul_of_nonneg_left hval (Real.exp_nonneg _)), ?_⟩
  calc
    C * max 1 |y| * Real.exp (-c * min (y ^ 2) |y|) ≤
        (C * ((1 + b⁻¹) * Real.exp (b * |y|))) * (Real.exp c * Real.exp (-c * |y|)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hmax hC) hphase
        (Real.exp_nonneg _) (by positivity)
    _ = (C * (1 + b⁻¹) * Real.exp c) * (Real.exp (b * |y|) * Real.exp (-c * |y|)) := by ring
    _ = (C * (1 + b⁻¹) * Real.exp c) * Real.exp (-b * |y|) := by
      rw [← Real.exp_add, show b * |y| + -c * |y| = -b * |y| by dsimp [b]; ring]

/-- The normalized scalar bounds give integrability and uniform (H^1) control. -/
theorem uniform_normalized_multiplier_h1 {c C : ℝ} (hc : 0 < c) (hC : 0 ≤ C) :
    ∃ M : ℝ≥0∞, M ≠ ⊤ ∧ ∀ (m : ℝ → ℂ), Differentiable ℝ m →
      (∀ y, ‖m y‖ ≤ Real.exp (-c * min (y ^ 2) |y|)) →
      (∀ y, ‖deriv m y‖ ≤ C * max 1 |y| * Real.exp (-c * min (y ^ 2) |y|)) →
      Integrable m volume ∧ MemLp m 2 volume ∧ Integrable (deriv m) volume ∧
        MemLp (deriv m) 2 volume ∧
        eLpNorm m 2 volume + ‖inverseDerivativeFactor‖ₑ * eLpNorm (deriv m) 2 volume ≤ M := by
  let g : ℝ → ℝ := fun y => Real.exp (-(c / 2) * |y|)
  let G : ℝ → ℝ := fun y => Real.exp c * g y
  let D : ℝ → ℝ := fun y => (C * (1 + (c / 2)⁻¹) * Real.exp c) * g y
  have hg : Integrable g volume := integrable_exp_neg_mul_abs (half_pos hc)
  have hgmeas : AEStronglyMeasurable g volume :=
    (show Continuous g by unfold g; fun_prop).aestronglyMeasurable
  have hg2 : MemLp g 2 volume := by
    refine (memLp_two_iff_integrable_sq hgmeas).2
      (hg.mono' (hgmeas.pow 2) (Filter.Eventually.of_forall fun y => ?_))
    have hy : g y ≤ 1 := Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (half_pos hc).le) (abs_nonneg y))
    rw [Real.norm_of_nonneg (sq_nonneg (g y)), sq]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hy (Real.exp_nonneg _)
  have hG : Integrable G volume := hg.const_mul _
  have hD : Integrable D volume := hg.const_mul _
  have hG2 : MemLp G 2 volume := hg2.const_mul _
  have hD2 : MemLp D 2 volume := hg2.const_mul _
  refine ⟨eLpNorm G 2 volume + ‖inverseDerivativeFactor‖ₑ * eLpNorm D 2 volume,
    ENNReal.add_ne_top.2 ⟨hG2.eLpNorm_ne_top, ENNReal.mul_ne_top (by simp) hD2.eLpNorm_ne_top⟩,
    fun m hmd hm hd => ?_⟩
  have hb (y : ℝ) : ‖m y‖ ≤ G y := (hm y).trans (exponential_envelopes hc hC y).1
  have hdb (y : ℝ) : ‖deriv m y‖ ≤ D y := (hd y).trans (exponential_envelopes hc hC y).2
  have hmmeas := hmd.continuous.aestronglyMeasurable (μ := volume)
  have hdmeas := (stronglyMeasurable_deriv m).aestronglyMeasurable (μ := volume)
  exact ⟨hG.mono' hmmeas (Filter.Eventually.of_forall hb),
    hG2.mono' hmmeas (Filter.Eventually.of_forall hb),
    hD.mono' hdmeas (Filter.Eventually.of_forall hdb),
    hD2.mono' hdmeas (Filter.Eventually.of_forall hdb),
    add_le_add (eLpNorm_mono_real hb) (mul_le_mul_right (eLpNorm_mono_real hdb) _)⟩

/-- The inverse Fourier kernels have a uniform integral bound. -/
theorem uniform_inverseFourier_kernel_L1 {c C : ℝ} (hc : 0 < c) (hC : 0 ≤ C) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (m : ℝ → ℂ), Differentiable ℝ m →
      (∀ y, ‖m y‖ ≤ Real.exp (-c * min (y ^ 2) |y|)) →
      (∀ y, ‖deriv m y‖ ≤ C * max 1 |y| * Real.exp (-c * min (y ^ 2) |y|)) →
      Integrable (𝓕⁻ m) volume ∧ (∫ y : ℝ, ‖𝓕⁻ m y‖) ≤ M := by
  obtain ⟨B, hB, hbounds⟩ := uniform_normalized_multiplier_h1 hc hC
  let M := eLpNorm (fun y => (weight y)⁻¹) 2 volume * B
  have hM : M ≠ ⊤ := ENNReal.mul_ne_top weight_inv_memLp.eLpNorm_ne_top hB
  refine ⟨M.toReal, ENNReal.toReal_nonneg, fun m hmd hval hderiv => ?_⟩
  obtain ⟨hm, hm2, hd, hd2, hnorm⟩ := hbounds m hmd hval hderiv
  obtain ⟨hk, hknorm⟩ := inverseFourier_kernel_L1 hm hm2 hmd hd hd2
  refine ⟨hk, ?_⟩
  have hkM : eLpNorm (𝓕⁻ m) 1 volume ≤ M := hknorm.trans (mul_le_mul_right hnorm _)
  rw [eLpNorm_one_eq_lintegral_enorm, ← ofReal_integral_norm_eq_lintegral_enorm hk] at hkM
  simpa only [ENNReal.toReal_ofReal (integral_nonneg fun _ => norm_nonneg _)] using
    ENNReal.toReal_mono hM hkM

end DropFormation.Manuscript.AppD.Lemma01NormalizedKernel
