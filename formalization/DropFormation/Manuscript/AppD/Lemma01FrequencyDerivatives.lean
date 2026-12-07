import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.RealDeriv

/-!
# Derivative estimates for the symbol in Lemma D.1

The real derivative agrees locally with the real part of the complex
derivative. An even twice differentiable symbol has a first derivative of
order x at the origin.
-/

set_option autoImplicit false

namespace DropFormation.Manuscript.AppD.Lemma01FrequencyBounds

open Filter Set
open scoped Topology

theorem deriv_of_complex_restriction {F : ℂ → ℂ} {f : ℝ → ℝ} {x : ℝ}
    (hF : DifferentiableAt ℂ F (x : ℂ))
    (hagree : ∀ᶠ y : ℝ in 𝓝 x, (f y : ℂ) = F (y : ℂ)) :
    deriv f x = (deriv F (x : ℂ)).re := by
  have hagree' : f =ᶠ[𝓝 x] fun y : ℝ => (F (y : ℂ)).re := hagree.mono fun y hy => by
    simpa only [Complex.ofReal_re] using congrArg Complex.re hy
  exact (hF.hasDerivAt.real_of_complex.congr_of_eventuallyEq hagree').deriv

theorem abs_deriv_le_norm_complex_restriction {F : ℂ → ℂ} {f : ℝ → ℝ} {x : ℝ}
    (hF : DifferentiableAt ℂ F (x : ℂ))
    (hagree : ∀ᶠ y : ℝ in 𝓝 x, (f y : ℂ) = F (y : ℂ)) :
    |deriv f x| ≤ ‖deriv F (x : ℂ)‖ := by
  rw [deriv_of_complex_restriction hF hagree]
  exact Complex.abs_re_le_norm _

theorem deriv_zero_of_even_at {f : ℝ → ℝ}
    (hf : DifferentiableAt ℝ f 0) (heven : ∀ᶠ x : ℝ in 𝓝 0, f (-x) = f x) :
    deriv f 0 = 0 := by
  have hf' : HasDerivAt f (deriv f 0) (-(0 : ℝ)) := by
    simpa only [neg_zero] using hf.hasDerivAt
  have hneg : HasDerivAt (f ∘ Neg.neg) (-deriv f 0) 0 := by
    simpa only [id_eq, Pi.neg_apply, mul_neg, mul_one] using
      hf'.comp 0 (hasDerivAt_id (0 : ℝ)).neg
  have heven' : f =ᶠ[𝓝 0] f ∘ Neg.neg := heven.mono fun _ hy => hy.symm
  have h := (hneg.congr_of_eventuallyEq heven').deriv
  linarith

theorem exists_abs_deriv_le_mul_of_even_contDiffAt_two {f : ℝ → ℝ}
    (hf : ContDiffAt ℝ 2 f 0) (heven : ∀ᶠ x : ℝ in 𝓝 0, f (-x) = f x) :
    ∃ δ > 0, ∃ C > 0, ∀ x : ℝ, 0 ≤ x → x ≤ δ → |deriv f x| ≤ C * x := by
  have hd0 := deriv_zero_of_even_at (hf.differentiableAt (by norm_num)) heven
  have hf' : ContDiffAt ℝ 1 (deriv f) 0 := hf.derivWithin (by norm_num)
  have hf'' : ContDiffAt ℝ 0 (deriv (deriv f)) 0 := hf'.derivWithin (by norm_num)
  obtain ⟨u, hu, hdu⟩ := hf'.contDiffOn (m := 1) le_rfl (by simp)
  obtain ⟨v, hvu, hv, h0v⟩ := mem_nhds_iff.mp hu
  let C := |deriv (deriv f) 0| + 1
  have hC : 0 < C := by dsimp [C]; positivity
  have hC₀ : |deriv (deriv f) 0| < C := lt_add_of_pos_right _ zero_lt_one
  have hc : ContinuousAt (fun y => |deriv (deriv f) y|) (0 : ℝ) :=
    continuous_abs.continuousAt.comp hf''.continuousAt
  have hC_nhds : {y : ℝ | |deriv (deriv f) y| < C} ∈ 𝓝 0 := hc (Iio_mem_nhds hC₀)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (inter_mem (hv.mem_nhds h0v) hC_nhds)
  let δ := ε / 2
  have hδ : 0 < δ := half_pos hε
  have hδ_lt : δ < ε := half_lt_self hε
  have hsmall (y : ℝ) (hy : y ∈ Icc 0 δ) :
      y ∈ v ∧ |deriv (deriv f) y| < C := by
    apply hball
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hy.1]
    exact hy.2.trans_lt hδ_lt
  have hdiff (y : ℝ) (hy : y ∈ Icc 0 δ) : DifferentiableAt ℝ (deriv f) y :=
    ((hdu.mono hvu).differentiableOn_one y (hsmall y hy).1).differentiableAt
      (hv.mem_nhds (hsmall y hy).1)
  have hbound (y : ℝ) (hy : y ∈ Icc 0 δ) : ‖deriv (deriv f) y‖ ≤ C := by
    simpa only [Real.norm_eq_abs] using (hsmall y hy).2.le
  refine ⟨δ, hδ, C, hC, ?_⟩
  intro x hx₀ hxδ
  have h := (convex_Icc 0 δ).norm_image_sub_le_of_norm_deriv_le hdiff hbound
    (left_mem_Icc.mpr hδ.le) (show x ∈ Icc 0 δ from ⟨hx₀, hxδ⟩)
  simpa only [hd0, sub_zero, Real.norm_eq_abs, abs_of_nonneg hx₀] using h

end DropFormation.Manuscript.AppD.Lemma01FrequencyBounds
