import DropFormation.Manuscript.AppC.Lemma04TaylorRemainder
import DropFormation.Manuscript.AppC.Lemma04AngularQuadraticKernel
import Mathlib.Tactic.Ring

/-! The integral estimate for the Taylor remainder in Lemma C.4. -/

set_option autoImplicit false

open MeasureTheory Set
open scoped ContDiff

namespace DropFormation.Manuscript.AppC

open Lemma04TaylorRemainder Lemma04OffZeroKernel

/-- The quadratic Taylor remainder preserves the bounded Hölder class when
its kernel weight is integrable. `B` and `H` bound the sup norm and Hölder
seminorm of `f`, and `M₂` and `M₃` bound the Taylor factor and its Lipschitz
constant in the first argument. -/
theorem commutator_taylorRemainder_holder {W f : ℝ → ℂ} {r : ℝ → ℝ → ℂ}
    {σ B H M₂ M₃ : ℝ} (hσ₀ : 0 ≤ σ) (hσ₁ : σ ≤ 1) (hM₂ : 0 ≤ M₂)
    (hM₃ : 0 ≤ M₃) (hW : Integrable W)
    (hf : ∀ x, ‖f x‖ ≤ B) (hfH : ∀ x y, ‖f x - f y‖ ≤ H * |x - y| ^ σ)
    (hr : ∀ x z, ‖r x z‖ ≤ M₂)
    (hrL : ∀ x y z, ‖r x z - r y z‖ ≤ M₃ * |x - y|)
    (hmeas : ∀ x, AEStronglyMeasurable (fun z => W z * (r x z * f (x - z))) volume) :
    let R := fun x : ℝ => ∫ z : ℝ, W z * (r x z * f (x - z))
    let mass := ∫ z : ℝ, ‖W z‖
    (∀ x, ‖R x‖ ≤ (M₂ * B) * mass) ∧
      ∀ x y, ‖R x - R y‖ ≤
        ((M₂ * H + max M₃ (2 * M₂) * B) * |x - y| ^ σ) * mass := by
  let q (x z : ℝ) := W z * (r x z * f (x - z))
  have hsup (x z : ℝ) : ‖q x z‖ ≤ (M₂ * B) * ‖W z‖ := by
    simp only [q, norm_mul]
    rw [mul_comm (M₂ * B)]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul (hr x z) (hf (x - z)) (norm_nonneg _) hM₂) (norm_nonneg _)
  have henv : Integrable (fun z : ℝ => (M₂ * B) * ‖W z‖) := hW.norm.const_mul _
  have hi (x : ℝ) : Integrable (q x) :=
    henv.mono' (hmeas x) (Filter.Eventually.of_forall (hsup x))
  have hmax : 0 ≤ max M₃ (2 * M₂) := hM₃.trans (le_max_left _ _)
  have hrH (x y z : ℝ) : ‖r x z - r y z‖ ≤ max M₃ (2 * M₂) * |x - y| ^ σ := by
    by_cases hxy : |x - y| ≤ 1
    · have hpow : |x - y| ≤ |x - y| ^ σ := by
        simpa only [Real.rpow_one] using
          Real.rpow_le_rpow_of_exponent_ge' (abs_nonneg (x - y)) hxy hσ₀ hσ₁
      calc
        ‖r x z - r y z‖ ≤ M₃ * |x - y| := hrL x y z
        _ ≤ M₃ * |x - y| ^ σ := mul_le_mul_of_nonneg_left hpow hM₃
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (abs_nonneg _) _)
    · have hpow : 1 ≤ |x - y| ^ σ := Real.one_le_rpow (le_of_lt (lt_of_not_ge hxy)) hσ₀
      calc
        ‖r x z - r y z‖ ≤ ‖r x z‖ + ‖r y z‖ := norm_sub_le _ _
        _ ≤ M₂ + M₂ := add_le_add (hr x z) (hr y z)
        _ = 2 * M₂ := by ring
        _ ≤ max M₃ (2 * M₂) := le_max_right _ _
        _ ≤ _ := le_mul_of_one_le_right hmax hpow
  change (∀ x, ‖∫ z : ℝ, q x z‖ ≤ (M₂ * B) * (∫ z : ℝ, ‖W z‖)) ∧
    ∀ x y, ‖(∫ z : ℝ, q x z) - ∫ z : ℝ, q y z‖ ≤
      ((M₂ * H + max M₃ (2 * M₂) * B) * |x - y| ^ σ) * (∫ z : ℝ, ‖W z‖)
  refine ⟨fun x => ?_, fun x y => ?_⟩
  · simpa only [integral_const_mul] using
      (norm_integral_le_of_norm_le henv (Filter.Eventually.of_forall (hsup x)))
  · let C := (M₂ * H + max M₃ (2 * M₂) * B) * |x - y| ^ σ
    have hdiff (z : ℝ) : ‖q x z - q y z‖ ≤ C * ‖W z‖ := by
      have hcut : ‖f (x - z) - f (y - z)‖ ≤ H * |x - y| ^ σ := by
        simpa only [sub_sub_sub_cancel_right] using hfH (x - z) (y - z)
      have hfactor : ‖r x z * f (x - z) - r y z * f (y - z)‖ ≤ C := by
        rw [show r x z * f (x - z) - r y z * f (y - z) =
          r x z * (f (x - z) - f (y - z)) + (r x z - r y z) * f (y - z) by ring]
        refine (norm_add_le _ _).trans ?_
        simp only [norm_mul]
        exact (add_le_add (mul_le_mul (hr x z) hcut (norm_nonneg _) hM₂)
          (mul_le_mul (hrH x y z) (hf (y - z)) (norm_nonneg _)
            (mul_nonneg hmax (Real.rpow_nonneg (abs_nonneg _) _)))).trans_eq (by dsimp [C]; ring)
      rw [show q x z - q y z = W z * (r x z * f (x - z) - r y z * f (y - z)) by
        simp only [q, mul_sub], norm_mul, mul_comm C]
      exact mul_le_mul_of_nonneg_left hfactor (norm_nonneg _)
    rw [← integral_sub (hi x) (hi y)]
    simpa only [C, integral_const_mul] using
      (norm_integral_le_of_norm_le (hW.norm.const_mul C) (Filter.Eventually.of_forall hdiff))

/-- The fixed-force cylinder's quadratic commutator remainder has the
uniform supremum and Hölder bounds obtained from the cutoff's second and
third derivative bounds. -/
theorem cylinderAngularQuadraticRemainder_holder {K : ℝ} (hK : 0 ≤ K) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ R ∈ Icc (1 / 2 : ℝ) 2, ∀ e : ℝ, |e| ≤ K →
      ∀ {χ f : ℝ → ℝ} {σ B H M₂ M₃ : ℝ}, 0 ≤ σ → σ ≤ 1 → 0 ≤ H →
        ContDiff ℝ 3 χ → Continuous f →
        (∀ x, |f x| ≤ B) → (∀ x y, |f x - f y| ≤ H * |x - y| ^ σ) →
        (∀ x, |deriv (deriv χ) x| ≤ M₂) → (∀ x, |deriv (deriv (deriv χ)) x| ≤ M₃) →
      let Q := fun x : ℝ => ∫ z : ℝ, cylinderAngularQuadraticKernel R e z *
        ((cutoffTaylorRemainder χ x z : ℂ) * (f (x - z) : ℂ))
      (∀ x, ‖Q x‖ ≤ M₂ * B * M) ∧
        ∀ x y, ‖Q x - Q y‖ ≤ (M₂ * H + max M₃ (2 * M₂) * B) * |x - y| ^ σ * M := by
  obtain ⟨M, hM, htail⟩ := cylinderAngularQuadraticKernel_uniform_L1 hK
  refine ⟨M, hM, ?_⟩
  intro R hR e he χ f σ B H M₂ M₃ hσ₀ hσ₁ hH hχ hf hB hF h₂ h₃
  obtain ⟨hW, hMass⟩ := htail R hR e he
  have hM₂ : 0 ≤ M₂ := (abs_nonneg _).trans (h₂ 0)
  have hM₃ : 0 ≤ M₃ := (abs_nonneg _).trans (h₃ 0)
  have hB₀ : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  have hShift (x : ℝ) : Continuous (cutoffTaylorRemainder χ x) := by
    have hLip : LipschitzWith ⟨M₃, hM₃⟩ (cutoffTaylorRemainder χ x) := by
      apply LipschitzWith.of_dist_le_mul
      intro z w
      change dist _ _ ≤ M₃ * dist z w
      simpa only [Real.dist_eq] using cutoffTaylorRemainder_shift_lipschitz hχ h₃ x z w
    exact hLip.continuous
  have hmeas (x : ℝ) : AEStronglyMeasurable
      (fun z : ℝ => cylinderAngularQuadraticKernel R e z *
        ((cutoffTaylorRemainder χ x z : ℂ) * (f (x - z) : ℂ))) volume :=
    hW.aestronglyMeasurable.mul
      ((Complex.continuous_ofReal.comp (hShift x)).aestronglyMeasurable.mul
        (Complex.continuous_ofReal.comp
          (hf.comp (continuous_const.sub continuous_id))).aestronglyMeasurable)
  have hnorm := commutator_taylorRemainder_holder
    (f := fun x : ℝ => (f x : ℂ)) (r := fun x z => (cutoffTaylorRemainder χ x z : ℂ))
    hσ₀ hσ₁ hM₂ hM₃ hW
    (fun x => by simpa only [Complex.norm_real, Real.norm_eq_abs] using hB x)
    (fun x y => by rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]; exact hF x y)
    (fun x z => by
      simpa only [Complex.norm_real, Real.norm_eq_abs] using cutoffTaylorRemainder_abs_le h₂ x z)
    (fun x y z => by
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      exact cutoffTaylorRemainder_base_lipschitz hχ h₃ x y z)
    hmeas
  exact ⟨fun x => (hnorm.1 x).trans (mul_le_mul_of_nonneg_left hMass (by positivity)),
    fun x y => (hnorm.2 x y).trans (mul_le_mul_of_nonneg_left hMass (by positivity))⟩

end DropFormation.Manuscript.AppC
