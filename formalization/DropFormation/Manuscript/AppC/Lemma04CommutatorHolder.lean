import DropFormation.Manuscript.AppC.Lemma04CommutatorExtension
import DropFormation.Manuscript.AppC.Lemma04RemainderHolder

/-!
# The bounded Hölder estimate for the physical commutator

The first weighted kernel acts as a bounded Hölder multiplier. The
quadratic remainder is an ordinary absolutely convergent integral.
-/

set_option autoImplicit false

namespace DropFormation.Manuscript.AppC.Lemma04CommutatorExtension

open MeasureTheory Set Filter
open scoped ContDiff ENNReal SchwartzMap
open DropFormation.Manuscript.AppC.Lemma04AngularHolderMapping
open DropFormation.Manuscript.AppC.Lemma04DyadicMultiplier
open DropFormation.Manuscript.AppC.Lemma04HolderInput
open DropFormation.Manuscript.AppC.Lemma04OffZeroKernel
open DropFormation.Manuscript.AppC.Lemma04RemainderLimits
open DropFormation.Manuscript.AppC.Lemma04TaylorRemainder

noncomputable section

theorem norm_sub_le_holder_of_bound_and_lipschitz
    {F : ℝ → ℂ} {α B D : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) (hD : 0 ≤ D)
    (hBound : ∀ x, ‖F x‖ ≤ B) (hLip : ∀ x y, ‖F x - F y‖ ≤ D * |x - y|)
    (x y : ℝ) : ‖F x - F y‖ ≤ max D (2 * B) * |x - y| ^ α := by
  by_cases hxy : |x - y| ≤ 1
  · have hp : |x - y| ≤ |x - y| ^ α := by
      simpa only [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_ge' (abs_nonneg (x - y)) hxy hα₀ hα₁
    exact (hLip x y).trans ((mul_le_mul_of_nonneg_left hp hD).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (abs_nonneg _) _)))
  · have hp : 1 ≤ |x - y| ^ α := Real.one_le_rpow (le_of_lt (lt_of_not_ge hxy)) hα₀
    have h0 : 0 ≤ max D (2 * B) := hD.trans (le_max_left _ _)
    calc
      _ ≤ ‖F x‖ + ‖F y‖ := norm_sub_le _ _
      _ ≤ B + B := add_le_add (hBound x) (hBound y)
      _ = 2 * B := (two_mul _).symm
      _ ≤ max D (2 * B) := le_max_right _ _
      _ ≤ _ := le_mul_of_one_le_right h0 hp

/-- The commutator is represented by a bounded continuous Hölder profile.
The bound uses only the first three derivative bounds of the cutoff and the
supremum and Hölder bounds of the input. -/
theorem cylinderAngularCommutator_holder {K α : ℝ} (hK : 0 ≤ K)
    (hα : 0 < α) (hα₁ : α < 1) :
    ∃ C > 0, ∀ R ∈ Icc (1 / 2 : ℝ) 2, ∀ e : ℝ, |e| ≤ K →
      ∀ (χ : 𝓢(ℝ, ℝ)) {J H : ℝ} {f : ℝ → ℝ}, 0 ≤ J → 0 ≤ H → ∀ hf : Continuous f,
      ∀ hbound : ∀ x, |f x| ≤ H,
      (∀ x y : ℝ, |f x - f y| ≤ H * |x - y| ^ α) →
      (∀ x, |deriv χ x| ≤ J) → (∀ x, |deriv (deriv χ) x| ≤ J) →
      (∀ x, |deriv (deriv (deriv χ)) x| ≤ J) →
      ∃ v : ℝ → ℂ, Continuous v ∧ (∀ x, ‖v x‖ ≤ C * J * H) ∧
        (∀ x y : ℝ, ‖v x - v y‖ ≤ C * J * H * |x - y| ^ α) ∧
        ∀ φ : 𝓢(ℝ, ℂ),
          cylinderAngularCommutator R e χ
              (Lp.toTemperedDistribution (realProfileLInf hf hbound)) φ =
            ∫ x : ℝ, φ x * v x := by
  obtain ⟨C, hC, hB⟩ := cylinderAngular_orderZero_holder hK hα hα₁
  obtain ⟨M, hM, hQ⟩ := cylinderAngularQuadraticRemainder_holder hK
  refine ⟨3 * (C + M), by positivity, ?_⟩
  intro R hR e he χ J H f hJ hH hf hbound hholder hχ₁ hχ₂ hχ₃
  let U := Lp.toTemperedDistribution (realProfileLInf hf hbound)
  let χD := fun x : ℝ => (Complex.ofReal (deriv χ x))
  let W := cylinderAngularQuadraticKernel R e
  let r := fun x z : ℝ => (cutoffTaylorRemainder χ x z : ℂ)
  let Q := quadraticRemainder W r f
  obtain ⟨u, hmem, hU, hu, hUsup, hUholder⟩ :=
    hB R hR e he hH hf hbound hholder
  let P := fun x : ℝ => χD x * u x
  let v := fun x : ℝ => P x + Q x
  have hχ3 : ContDiff ℝ 3 χ := (χ.smooth ⊤).of_le (by simp)
  have hχ2 : ContDiff ℝ 2 χ := hχ3.of_le (by norm_num)
  have hDsup (x : ℝ) : ‖χD x‖ ≤ J := by
    simpa only [χD, Complex.norm_real, Real.norm_eq_abs] using hχ₁ x
  have hDlip (x y : ℝ) : ‖χD x - χD y‖ ≤ J * |x - y| := by
    have h := Convex.norm_image_sub_le_of_norm_deriv_le (s := Set.univ) (f := deriv χ)
      (fun t _ => hχ2.differentiable_deriv_two t) (fun t _ => by
        simpa only [Real.norm_eq_abs] using hχ₂ t)
      convex_univ (Set.mem_univ y) (Set.mem_univ x)
    simpa only [χD, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] using h
  have hDholder (x y : ℝ) : ‖χD x - χD y‖ ≤ 2 * J * |x - y| ^ α := by
    have hJmax : max J (2 * J) = 2 * J := max_eq_right (by linarith)
    simpa only [hJmax] using
      norm_sub_le_holder_of_bound_and_lipschitz hα.le hα₁.le hJ hDsup hDlip x y
  have hDcont : Continuous χD :=
    Complex.continuous_ofReal.comp (hχ2.continuous_deriv (by norm_num))
  have hPcont : Continuous P := hDcont.mul hu
  have hPsup (x : ℝ) : ‖P x‖ ≤ J * (C * H) := by
    rw [show P x = χD x * u x from rfl, norm_mul]
    exact mul_le_mul (hDsup x) (hUsup x) (norm_nonneg _) hJ
  have hPholder (x y : ℝ) : ‖P x - P y‖ ≤ (3 * C * J * H) * |x - y| ^ α := by
    rw [show P x - P y = χD x * (u x - u y) + (χD x - χD y) * u y by dsimp [P]; ring]
    refine (norm_add_le _ _).trans ?_
    simp only [norm_mul]
    refine (add_le_add (mul_le_mul (hDsup x) (hUholder x y) (norm_nonneg _) hJ)
      (mul_le_mul (hDholder x y) (hUsup y) (norm_nonneg _) (by positivity))).trans_eq ?_
    ring
  obtain ⟨hQsup, hQholder⟩ := hQ R hR e he hα.le hα₁.le hH hχ3 hf hbound
    hholder hχ₂ hχ₃
  obtain ⟨_, _, hW'⟩ := cylinderAngularQuadraticKernel_uniform_L1 hK
  have hr (x z : ℝ) : ‖r x z‖ ≤ J := by
    simpa only [r, Complex.norm_real, Real.norm_eq_abs] using cutoffTaylorRemainder_abs_le hχ₂ x z
  have hQcont : Continuous Q :=
    continuous_quadraticRemainder (hW' R hR e he).1 hJ hr
      (continuous_remainder_base hχ3 hJ hχ₃) (continuous_remainder_shift hχ3 hJ hχ₃) hf hbound
  refine ⟨v, hPcont.add hQcont, ?_, ?_, ?_⟩
  · intro x
    have hh : ‖Q x‖ ≤ J * H * M := hQsup x
    exact ((norm_add_le (P x) (Q x)).trans (add_le_add (hPsup x) hh)).trans
      (by nlinarith [mul_nonneg hJ (mul_nonneg hC.le hH), mul_nonneg hJ (mul_nonneg hH hM)])
  · intro x y
    have hJmax : max J (2 * J) = 2 * J := max_eq_right (by linarith)
    have hh : ‖Q x - Q y‖ ≤ (J * H + 2 * J * H) * |x - y| ^ α * M := by
      rw [hJmax] at hQholder
      exact hQholder x y
    rw [show v x - v y = (P x - P y) + (Q x - Q y) by dsimp [v]; ring]
    exact ((norm_add_le _ _).trans (add_le_add (hPholder x y) hh)).trans_eq (by ring)
  · intro φ
    have hTest := cylinderAngularCommutator_pairing_eq hK hR he χ hf hbound φ
    change (cylinderAngularCommutator R e χ U -
      TemperedDistribution.smulLeftCLM ℂ χD
        (lineMultiplier (cylinderAngularLinearSymbol R e) U)) φ =
          ∫ x : ℝ, φ x * Q x at hTest
    have hLin : TemperedDistribution.smulLeftCLM ℂ χD
        (lineMultiplier (cylinderAngularLinearSymbol R e) U) φ =
          ∫ x : ℝ, φ x * P x := by
      rw [show lineMultiplier (cylinderAngularLinearSymbol R e) U =
        Lp.toTemperedDistribution (hmem.toLp u) from hU.symm]
      rw [TemperedDistribution.smulLeftCLM_apply_apply, Lp.toTemperedDistribution_apply]
      have hDgrow : χD.HasTemperateGrowth := realSchwartzDeriv_temperate χ
      apply integral_congr_ae
      filter_upwards [hmem.coeFn_toLp] with x hx
      rw [SchwartzMap.smulLeftCLM_apply_apply hDgrow, hx]
      simp only [P, smul_eq_mul]
      ring
    simp only [sub_apply, hLin] at hTest
    have hiP : Integrable (fun x : ℝ => φ x * P x) :=
      (φ.integrable.norm.mul_const (J * (C * H))).mono'
        (φ.continuous.mul hPcont).aestronglyMeasurable
        (Eventually.of_forall fun x => by
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_left (hPsup x) (norm_nonneg _))
    have hiQ : Integrable (fun x : ℝ => φ x * Q x) :=
      (φ.integrable.norm.mul_const (J * H * M)).mono'
        (φ.continuous.mul hQcont).aestronglyMeasurable
        (Eventually.of_forall fun x => by
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_left (hQsup x) (norm_nonneg _))
    simp only [v, mul_add]
    rw [integral_add hiP hiQ]
    calc
      _ = (cylinderAngularCommutator R e χ U φ - (∫ x : ℝ, φ x * P x)) +
          (∫ x : ℝ, φ x * P x) := (sub_add_cancel _ _).symm
      _ = _ := by rw [hTest, add_comm]

end

end DropFormation.Manuscript.AppC.Lemma04CommutatorExtension
