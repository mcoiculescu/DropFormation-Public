import DropFormation.Manuscript.AppC.Lemma04HolderSymbol
import Mathlib.Analysis.Calculus.Deriv.Support

/-!
# Uniform cutoff H¹ bounds for the cylinder multipliers

The estimates supply the enlarged line annuli for the order-one operator
and its order-zero frequency derivative.
-/

set_option autoImplicit false

namespace DropFormation.Manuscript.AppC.Lemma04HolderSymbol

open MeasureTheory Set
open DropFormation.Manuscript.AppC.Lemma04OffZeroKernel
open scoped ContDiff SchwartzMap

noncomputable section

private theorem schwartz_L2_le_of_support {f : 𝓢(ℝ, ℂ)} {b M : ℝ}
    (hb : tsupport (f : ℝ → ℂ) ⊆ Icc (-b) b)
    (hbound : ∀ x ∈ Icc (-b) b, ‖f x‖ ≤ M) :
    ‖f.toLp 2‖ ≤ Real.sqrt ((volume.real (Icc (-b) b)) * M ^ 2) := by
  have hf := (memLp_two_iff_integrable_sq_norm (f.memLp 2).aestronglyMeasurable).mp (f.memLp 2)
  have hEq : (Icc (-b) b).indicator (fun x : ℝ => ‖f x‖ ^ 2) = fun x => ‖f x‖ ^ 2 := by
    funext x
    by_cases hx : x ∈ Icc (-b) b
    · rw [indicator_of_mem hx]
    · have hz : f x = 0 := Function.notMem_support.mp
        (fun h => hx (hb (subset_tsupport _ h)))
      simp [indicator_of_notMem hx, hz]
  have hint : (∫ x : ℝ, ‖f x‖ ^ 2) ≤ (volume.real (Icc (-b) b)) * M ^ 2 := by
    calc
      _ = ∫ x in Icc (-b) b, ‖f x‖ ^ 2 := by rw [← integral_indicator measurableSet_Icc, hEq]
      _ ≤ ∫ _ in Icc (-b) b, M ^ 2 :=
        setIntegral_mono_on hf.integrableOn (integrableOn_const isCompact_Icc.measure_ne_top)
          measurableSet_Icc (fun x hx => pow_le_pow_left₀ (norm_nonneg _) (hbound x hx) _)
      _ = _ := by rw [setIntegral_const, smul_eq_mul]
  have hn : ‖f.toLp 2‖ = Real.sqrt (∫ x, ‖f x‖ ^ 2) := by
    rw [Real.sqrt_eq_rpow]
    simpa [Real.rpow_natCast, one_div] using
      (SchwartzMap.norm_toLp' (f := f) (p := 2) (μ := volume) (by norm_num) (by simp))
  rw [hn]
  exact Real.sqrt_le_sqrt hint

/-- Smooth symbols with uniform pointwise derivative bounds on the compact
cutoff support give a Schwartz symbol with a uniform (H^1) bound. -/
theorem cutoff_H1_bound {a b C : ℝ} (hC : 0 ≤ C)
    (χ : 𝓢(ℝ, ℂ)) (hχc : HasCompactSupport (χ : ℝ → ℂ))
    (hχs : tsupport (χ : ℝ → ℂ) ⊆ {x | a ≤ |x| ∧ |x| ≤ b})
    (f : ℝ → ℂ) (hf : ContDiff ℝ ∞ f)
    (hbound : ∀ x, a ≤ |x| → |x| ≤ b → ‖f x‖ ≤ C ∧ ‖deriv f x‖ ≤ C) :
    ∃ q : 𝓢(ℝ, ℂ), (∀ x, q x = χ x * f x) ∧
      ‖q.toLp 2‖ + ‖(SchwartzMap.derivCLM ℂ ℂ q).toLp 2‖ ≤
        2 * Real.sqrt ((volume.real (Icc (-b) b)) *
          ((SchwartzMap.seminorm ℝ 0 0 χ + SchwartzMap.seminorm ℝ 0 1 χ) * C) ^ 2) := by
  have hcomp : HasCompactSupport (fun x => χ x * f x) := hχc.mul_right
  let q := hcomp.toSchwartzMap ((χ.smooth ⊤).mul hf)
  let q' := SchwartzMap.derivCLM ℂ ℂ q
  let D := (SchwartzMap.seminorm ℝ 0 0 χ + SchwartzMap.seminorm ℝ 0 1 χ) * C
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hq : (q : ℝ → ℂ) = fun x => χ x * f x := rfl
  have hsub : tsupport (q : ℝ → ℂ) ⊆ tsupport (χ : ℝ → ℂ) := by
    rw [hq]
    exact tsupport_mul_subset_left
  have hsub' : tsupport (q' : ℝ → ℂ) ⊆ tsupport (χ : ℝ → ℂ) := by
    have heq : (q' : ℝ → ℂ) = deriv q := funext (SchwartzMap.derivCLM_apply ℂ q)
    rw [heq]
    exact tsupport_deriv_subset.trans hsub
  have hs' : tsupport (χ : ℝ → ℂ) ⊆ Icc (-b) b := fun _ hx => abs_le.mp (hχs hx).2
  have hχ0 (x : ℝ) : ‖χ x‖ ≤ SchwartzMap.seminorm ℝ 0 0 χ := by
    exact SchwartzMap.norm_le_seminorm ℝ χ x
  have hχ1 (x : ℝ) : ‖deriv χ x‖ ≤ SchwartzMap.seminorm ℝ 0 1 χ := by
    simpa only [pow_zero, one_mul, iteratedDeriv_one] using
      SchwartzMap.le_seminorm' ℝ 0 1 χ x
  have hq0 (x : ℝ) : ‖q x‖ ≤ D := by
    by_cases hx : x ∈ tsupport (q : ℝ → ℂ)
    · obtain ⟨ha, hb⟩ := hχs (hsub hx)
      rw [congrFun hq x, norm_mul]
      exact (mul_le_mul (hχ0 x) (hbound x ha hb).1 (norm_nonneg _) (by positivity)).trans
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) hC)
    · have hz : q x = 0 := Function.notMem_support.mp (fun h => hx (subset_tsupport _ h))
      simpa only [hz, norm_zero] using hD
  have hq1 (x : ℝ) : ‖q' x‖ ≤ D := by
    by_cases hx : x ∈ tsupport (q' : ℝ → ℂ)
    · obtain ⟨ha, hb⟩ := hχs (hsub' hx)
      have hc := χ.differentiableAt.hasDerivAt (x := x)
      have hfd := (hf.differentiable (by simp) x).hasDerivAt
      have heq : q' x = deriv χ x * f x + χ x * deriv f x := by
        change SchwartzMap.derivCLM ℂ ℂ q x = _
        rw [SchwartzMap.derivCLM_apply, hq]
        exact (hc.mul hfd).deriv
      rw [heq]
      refine (norm_add_le _ _).trans ?_
      simp only [norm_mul]
      exact (add_le_add
        (mul_le_mul (hχ1 x) (hbound x ha hb).1 (norm_nonneg _) (by positivity))
        (mul_le_mul (hχ0 x) (hbound x ha hb).2 (norm_nonneg _) (by positivity))).trans_eq (by
          dsimp only [D]
          ring)
    · have hz : q' x = 0 := Function.notMem_support.mp (fun h => hx (subset_tsupport _ h))
      simpa only [hz, norm_zero] using hD
  refine ⟨q, congrFun hq, ?_⟩
  have h0 := schwartz_L2_le_of_support (hsub.trans hs') (fun x _ => hq0 x)
  have h1 := schwartz_L2_le_of_support (hsub'.trans hs') (fun x _ => hq1 x)
  exact (add_le_add h0 h1).trans_eq (two_mul _).symm

/-- A single cutoff H¹ bound serves the rescaled order-one and order-zero
symbols on every enlarged annulus, uniformly in the cylinder parameters. -/
theorem cylinderRealSymbol_annular_H1 {K a b : ℝ} (hK : 0 ≤ K) (ha : 0 < a)
    (χ : 𝓢(ℝ, ℂ)) (hc : HasCompactSupport (χ : ℝ → ℂ))
    (hs : tsupport (χ : ℝ → ℂ) ⊆ {x | a ≤ |x| ∧ |x| ≤ b}) :
    ∃ M > 0, ∀ R ∈ Icc (1 / 2 : ℝ) 2, ∀ e : ℝ, |e| ≤ K → ∀ N : ℝ, 1 ≤ N →
      ∃ q₁ q₀ : 𝓢(ℝ, ℂ),
        (∀ x : ℝ, q₁ x = χ x * (cylinderWeighted R e 0 (N * x) / (N : ℂ))) ∧
        (∀ x : ℝ, q₀ x = χ x * deriv (cylinderWeighted R e 0) (N * x)) ∧
        ‖q₁.toLp 2‖ + ‖(SchwartzMap.derivCLM ℂ ℂ q₁).toLp 2‖ ≤ M ∧
        ‖q₀.toLp 2‖ + ‖(SchwartzMap.derivCLM ℂ ℂ q₀).toLp 2‖ ≤ M := by
  obtain ⟨C, hC, h⟩ := cylinderRealSymbol_rescaled_annuli hK ha (b := b)
  let B := 2 * Real.sqrt (volume.real (Icc (-b) b) *
    ((SchwartzMap.seminorm ℝ 0 0 χ + SchwartzMap.seminorm ℝ 0 1 χ) * C) ^ 2)
  refine ⟨B + 1, by dsimp [B]; positivity, fun R hR e he N hN => ?_⟩
  have hm := (cylinderWeighted_temperate hK hR he 0).1
  have hm' := (contDiff_infty_iff_deriv.mp hm).2
  have hscale : ContDiff ℝ ∞ (fun x : ℝ => N * x) := by fun_prop
  have h₁ : ContDiff ℝ ∞ (fun x : ℝ => cylinderWeighted R e 0 (N * x) / (N : ℂ)) :=
    (hm.comp hscale).div_const _
  have h₀ : ContDiff ℝ ∞ (fun x : ℝ => deriv (cylinderWeighted R e 0) (N * x)) :=
    hm'.comp hscale
  obtain ⟨q₁, eq₁, hq₁⟩ := cutoff_H1_bound hC.le χ hc hs _ h₁ fun x hx hy =>
    ⟨(h R hR e he N hN x hx hy).1, (h R hR e he N hN x hx hy).2.1⟩
  obtain ⟨q₀, eq₀, hq₀⟩ := cutoff_H1_bound hC.le χ hc hs _ h₀ fun x hx hy =>
    (h R hR e he N hN x hx hy).2.2
  exact ⟨q₁, q₀, eq₁, eq₀, hq₁.trans (le_add_of_nonneg_right zero_le_one),
    hq₀.trans (le_add_of_nonneg_right zero_le_one)⟩

/-- The low cutoff does not need an annular separation from frequency zero. -/
theorem cylinderRealSymbol_low_H1 {K b : ℝ} (hK : 0 ≤ K)
    (χ : 𝓢(ℝ, ℂ)) (hc : HasCompactSupport (χ : ℝ → ℂ))
    (hs : tsupport (χ : ℝ → ℂ) ⊆ Icc (-b) b) :
    ∃ M > 0, ∀ R ∈ Icc (1 / 2 : ℝ) 2, ∀ e : ℝ, |e| ≤ K →
      ∃ q₁ q₀ : 𝓢(ℝ, ℂ),
        (∀ x : ℝ, q₁ x = χ x * cylinderWeighted R e 0 x) ∧
        (∀ x : ℝ, q₀ x = χ x * deriv (cylinderWeighted R e 0) x) ∧
        ‖q₁.toLp 2‖ + ‖(SchwartzMap.derivCLM ℂ ℂ q₁).toLp 2‖ ≤ M ∧
        ‖q₀.toLp 2‖ + ‖(SchwartzMap.derivCLM ℂ ℂ q₀).toLp 2‖ ≤ M := by
  obtain ⟨C, hC, h⟩ := cylinderRealSymbol_bounds hK
  let D := C * (1 + |b|)
  have hCD : C ≤ D :=
    le_mul_of_one_le_right hC.le (le_add_of_nonneg_right (abs_nonneg b))
  let B := 2 * Real.sqrt (volume.real (Icc (-b) b) *
    ((SchwartzMap.seminorm ℝ 0 0 χ + SchwartzMap.seminorm ℝ 0 1 χ) * D) ^ 2)
  refine ⟨B + 1, by dsimp [B]; positivity, fun R hR e he => ?_⟩
  have hD : 0 ≤ D := hC.le.trans hCD
  have hχ : tsupport (χ : ℝ → ℂ) ⊆ {x | 0 ≤ |x| ∧ |x| ≤ b} :=
    fun _ hx => ⟨abs_nonneg _, abs_le.mpr (hs hx)⟩
  have hm := (cylinderWeighted_temperate hK hR he 0).1
  have hm' := (contDiff_infty_iff_deriv.mp hm).2
  obtain ⟨q₁, eq₁, hq₁⟩ := cutoff_H1_bound hD χ hc hχ _ hm fun x _ hx =>
    ⟨(h R hR e he x).1.trans (mul_le_mul_of_nonneg_left
      (add_le_add le_rfl (hx.trans (le_abs_self _))) hC.le), (h R hR e he x).2.1.trans hCD⟩
  obtain ⟨q₀, eq₀, hq₀⟩ := cutoff_H1_bound hD χ hc hχ _ hm' fun x _ _ => by
    have h2 := (h R hR e he x).2.2
    rw [show (2 : ℕ) = 1 + 1 by rfl, iteratedDeriv_succ, iteratedDeriv_one] at h2
    have hle : ‖deriv (deriv (cylinderWeighted R e 0)) x‖ ≤
        ‖deriv (deriv (cylinderWeighted R e 0)) x‖ * (1 + |x|) ^ 2 :=
      le_mul_of_one_le_right (norm_nonneg _) (one_le_pow₀ (le_add_of_nonneg_right (abs_nonneg x)))
    exact ⟨(h R hR e he x).2.1.trans hCD, (hle.trans h2).trans hCD⟩
  exact ⟨q₁, q₀, eq₁, eq₀, hq₁.trans (le_add_of_nonneg_right zero_le_one),
    hq₀.trans (le_add_of_nonneg_right zero_le_one)⟩

end

end DropFormation.Manuscript.AppC.Lemma04HolderSymbol
