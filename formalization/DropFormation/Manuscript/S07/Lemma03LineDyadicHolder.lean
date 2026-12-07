import DropFormation.Manuscript.S07.Lemma03DyadicHolder
import DropFormation.Manuscript.AppD.Lemma01FourierScaling

/-!
# Hölder control of a high dyadic block on the real line

The same normalized inverse kernel used on the circle cancels the Taylor
polynomial of a bounded real-line profile. The scale need only be positive.
-/

open MeasureTheory Filter
open scoped BigOperators ContDiff FourierTransform

namespace DropFormation.Manuscript.S07.Lemma03LineDyadicHolder

open Lemma03DyadicHolder

/-- The high block on the line, with normalized inverse kernel. -/
noncomputable def lineHighBlock (N : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℂ :=
  ∫ y : ℝ, highKernel y * (f (x - y / N) : ℂ)

private theorem integrable_highKernel_norm_mul_abs_rpow {s : ℝ} (hs : 0 ≤ s) :
    Integrable (fun y : ℝ => ‖highKernel y‖ * |y| ^ s) := by
  obtain ⟨m, hm⟩ := exists_nat_ge s
  have hint : Integrable (fun y : ℝ => ‖highKernel y‖ + ‖y‖ ^ m * ‖highKernel y‖) :=
    highKernel.integrable.norm.add (highKernel.integrable_pow_mul volume m)
  refine hint.mono' (highKernel.continuous.norm.mul
    (continuous_abs.rpow_const (fun _ => Or.inr hs))).aestronglyMeasurable
    (Eventually.of_forall fun y => ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (Real.rpow_nonneg (abs_nonneg _) _))]
  have hle : |y| ^ s ≤ 1 + ‖y‖ ^ m := by
    by_cases h : |y| ≤ 1
    · exact (Real.rpow_le_one (abs_nonneg y) h hs).trans
        (le_add_of_nonneg_right (pow_nonneg (norm_nonneg _) _))
    · have hp := Real.rpow_le_rpow_of_exponent_le (le_of_lt (lt_of_not_ge h)) hm
      rw [Real.rpow_natCast, ← Real.norm_eq_abs] at hp
      exact hp.trans (le_add_of_nonneg_left zero_le_one)
  calc
    _ ≤ ‖highKernel y‖ * (1 + ‖y‖ ^ m) := mul_le_mul_of_nonneg_left hle (norm_nonneg _)
    _ = _ := by ring

private theorem highKernel_mul_monomial (c : ℝ) (j : ℕ) (y : ℝ) :
    highKernel y * ((c * y ^ j : ℝ) : ℂ) = c • (y ^ j • highKernel y) := by
  simp only [Complex.ofReal_mul, Complex.real_smul]
  ring

private theorem integrable_highKernel_mul_monomial (c : ℝ) (j : ℕ) :
    Integrable (fun y : ℝ => highKernel y * ((c * y ^ j : ℝ) : ℂ)) := by
  simp_rw [highKernel_mul_monomial]
  have h : Integrable (fun y : ℝ => y ^ j • highKernel y) := by
    refine (highKernel.integrable_pow_mul volume j).mono'
      ((continuous_id.pow j).smul highKernel.continuous).aestronglyMeasurable ?_
    exact Eventually.of_forall fun y => by rw [norm_smul, norm_pow]
  exact h.smul c

private theorem integral_highKernel_mul_monomial (c : ℝ) (j : ℕ) :
    (∫ y : ℝ, highKernel y * ((c * y ^ j : ℝ) : ℂ)) = 0 := by
  simp_rw [highKernel_mul_monomial]
  rw [integral_smul, highKernel_moment_eq_zero, smul_zero]

/-- Taylor cancellation gives decay at order `k + α` at any positive scale. -/
theorem norm_lineHighBlock_le_holder {f : ℝ → ℝ} {N α H : ℝ} {k : ℕ}
    (hN : 0 < N) (hα : 0 ≤ α) (hH : 0 ≤ H) (hf : ContDiff ℝ k f)
    (hbounded : ∀ z : ℝ, |f z| ≤ H)
    (hholder : ∀ z w : ℝ, |iteratedDeriv k f z - iteratedDeriv k f w| ≤ H * |z - w| ^ α)
    (x : ℝ) :
    ‖lineHighBlock N f x‖ ≤ N ^ (-((k : ℝ) + α)) * highKernelMoment ((k : ℝ) + α) * H := by
  classical
  let s : ℝ := (k : ℝ) + α
  have hs : 0 ≤ s := add_nonneg (Nat.cast_nonneg _) hα
  let G : ℝ → ℝ := fun y => f (x - y / N)
  let c (j : ℕ) : ℝ := (j.factorial : ℝ)⁻¹ * (-N⁻¹) ^ j * iteratedDeriv j f x
  let P (y : ℝ) : ℝ := ∑ j ∈ Finset.range (k + 1), c j * y ^ j
  have hG : Continuous G := hf.continuous.comp (continuous_const.sub (continuous_id.div_const N))
  have hprod : Integrable (fun y => highKernel y * (G y : ℂ)) := by
    apply (highKernel.integrable.norm.mul_const H).mono'
    · exact (highKernel.continuous.mul (Complex.continuous_ofReal.comp hG)).aestronglyMeasurable
    · exact Eventually.of_forall fun y => by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left (hbounded (x - y / N)) (norm_nonneg _)
  have hsum (y : ℝ) : highKernel y * (P y : ℂ) =
      ∑ j ∈ Finset.range (k + 1), highKernel y * ((c j * y ^ j : ℝ) : ℂ) := by
    simp only [P, Complex.ofReal_sum, Finset.mul_sum]
  have hP : Integrable (fun y => highKernel y * (P y : ℂ)) := by
    simp_rw [hsum]
    exact integrable_finsetSum _ (fun j _ => integrable_highKernel_mul_monomial (c j) j)
  have hzero : (∫ y : ℝ, highKernel y * (P y : ℂ)) = 0 := by
    simp_rw [hsum]
    rw [integral_finsetSum _ (fun j _ => integrable_highKernel_mul_monomial (c j) j)]
    simp only [integral_highKernel_mul_monomial, Finset.sum_const_zero]
  have hcancel : (∫ y : ℝ, highKernel y * (G y - P y : ℝ)) = lineHighBlock N f x := by
    change (∫ y : ℝ, highKernel y * (G y - P y : ℝ)) =
      ∫ y : ℝ, highKernel y * (G y : ℂ)
    simp_rw [Complex.ofReal_sub, mul_sub]
    rw [integral_sub hprod hP, hzero, sub_zero]
  have hT (y : ℝ) : |G y - P y| ≤ H * |y / N| ^ s := by
    have harg : x - y / N - x = - (y / N) := by ring
    have hterm (j : ℕ) :
        ((j.factorial : ℝ)⁻¹ * (x - y / N - x) ^ j) * iteratedDeriv j f x = c j * y ^ j := by
      rw [harg, div_eq_mul_inv, ← mul_neg, mul_pow]
      dsimp [c]
      ring
    have h := abs_sub_taylor_sum_le_of_holder k hα hH hf hholder x (x - y / N)
    simp_rw [hterm] at h
    rw [harg, abs_neg] at h
    exact h
  let C : ℝ := N ^ (-s) * H
  have hmoment : Integrable (fun y : ℝ => ‖highKernel y‖ * |y| ^ s) :=
    integrable_highKernel_norm_mul_abs_rpow hs
  rw [← hcancel]
  calc
    _ ≤ ∫ y : ℝ, C * (‖highKernel y‖ * |y| ^ s) :=
      norm_integral_le_of_norm_le (hmoment.const_mul C) (Eventually.of_forall fun y => by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        have hscale : |y / N| ^ s = |y| ^ s * N ^ (-s) := by
          rw [abs_div, abs_of_pos hN, Real.div_rpow (abs_nonneg _) hN.le,
            Real.rpow_neg hN.le, div_eq_mul_inv]
        calc
          _ ≤ ‖highKernel y‖ * (H * |y / N| ^ s) :=
            mul_le_mul_of_nonneg_left (hT y) (norm_nonneg _)
          _ = _ := by rw [hscale]; dsimp [C]; ring)
    _ = _ := by rw [integral_const_mul]; dsimp [C, s, highKernelMoment]; ring

/-- The normalized line block is convolution by the inverse Fourier kernel
of the dilated physical symbol. -/
theorem lineHighBlock_eq_inverseFourier_convolution {N : ℝ} (hN : 0 < N)
    (f : ℝ → ℝ) (x : ℝ) :
    lineHighBlock N f x =
      ∫ y : ℝ, (𝓕⁻ (fun ξ : ℝ => highSymbol (ξ / N))) y * (f (x - y) : ℂ) := by
  let g : ℝ → ℂ := fun y => highKernel y * (f (x - y / N) : ℂ)
  have hfreq : (fun ξ : ℝ => highSymbol (ξ / N)) =
      (fun ξ : ℝ => highSymbol (N⁻¹ * ξ)) := by
    funext ξ
    rw [div_eq_mul_inv, mul_comm ξ]
  have hpoint (y : ℝ) :
      (𝓕⁻ (fun ξ : ℝ => highSymbol (ξ / N))) y * (f (x - y) : ℂ) =
        N • g (y * N) := by
    rw [hfreq, AppD.Lemma01FourierScaling.inverseFourier_dilate _ (inv_pos.mpr hN),
      inv_inv, div_inv_eq_mul, ← SchwartzMap.fourierInv_coe]
    dsimp only [g, highKernel]
    rw [mul_div_cancel_right₀ _ hN.ne', smul_mul_assoc]
  symm
  calc
    _ = ∫ y : ℝ, N • g (y * N) := by simp only [hpoint]
    _ = ∫ y : ℝ, g y := by
      rw [integral_smul, Measure.integral_comp_mul_right, abs_of_pos (inv_pos.mpr hN),
        smul_smul, mul_inv_cancel₀ hN.ne', one_smul]
    _ = _ := rfl

end DropFormation.Manuscript.S07.Lemma03LineDyadicHolder
