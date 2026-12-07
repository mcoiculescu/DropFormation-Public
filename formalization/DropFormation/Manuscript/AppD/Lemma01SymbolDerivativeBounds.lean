import DropFormation.Manuscript.AppC.Lemma04Strip
import DropFormation.Manuscript.AppD.Lemma01FrequencyBounds
import DropFormation.Manuscript.AppD.Lemma01FrequencyDerivatives
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

/-!
# Derivative bounds for the cylinder symbol in Lemma D.1

Even analyticity gives the quadratic weighted derivative bound near zero.
The Cauchy estimate for the corrected radial symbols gives the linear
weighted derivative bound at infinity.
-/

set_option autoImplicit false

namespace DropFormation.Manuscript.AppD.Lemma01FrequencyBounds

open Filter Set
open scoped Topology
open DropFormation.Manuscript.AppA.Lemma04Integral
open DropFormation.Manuscript.AppC.Lemma04Bessel
open DropFormation.Manuscript.AppC.Lemma04PositiveFrequency
open DropFormation.Manuscript.AppC.Lemma04Strip
open DropFormation.Manuscript.AppD.Lemma01Symbol

noncomputable section

private abbrev omegaReal (x : ℝ) : ℝ := cylinderOmega x (besselI0 x) (besselI1 x)
private abbrev beReal (x : ℝ) : ℝ := cylinderBe x (besselI0 x) (besselI1 x)

private theorem exists_abs_deriv_le_mul_of_even_complex_extension {F : ℂ → ℂ} {f : ℝ → ℝ}
    (hF : AnalyticAt ℂ F ((0 : ℝ) : ℂ)) (heven : ∀ z : ℂ, F (-z) = F z)
    (hagree : ∀ x : ℝ, 0 < x → F (x : ℂ) = (f x : ℂ)) :
    ∃ δ > 0, ∃ C > 0, ∀ x : ℝ, 0 < x → x ≤ δ → |deriv f x| ≤ C * x := by
  let fR := fun x : ℝ => (F (x : ℂ)).re
  have hF' : ContDiffAt ℂ 2 F ((0 : ℝ) : ℂ) := hF.contDiffAt
  have hfR : ContDiffAt ℝ 2 fR 0 := hF'.real_of_complex
  have hevenR : ∀ᶠ x : ℝ in 𝓝 0, fR (-x) = fR x :=
    Filter.Eventually.of_forall fun x => by simp only [fR, Complex.ofReal_neg, heven]
  obtain ⟨δ, hδ, C, hC, hclose⟩ := exists_abs_deriv_le_mul_of_even_contDiffAt_two hfR hevenR
  refine ⟨δ, hδ, C, hC, ?_⟩
  intro x hx hxδ
  have hpos : ∀ᶠ y : ℝ in 𝓝 x, 0 < y := Ioi_mem_nhds hx
  have hlocal : f =ᶠ[𝓝 x] fR := hpos.mono fun y hy => by
    simpa only [fR, Complex.ofReal_re] using congrArg Complex.re (hagree y hy).symm
  rw [hlocal.deriv_eq]
  exact hclose x hx.le hxδ

theorem cylinderPsi_small_deriv_bound :
    ∃ δ > 0, δ ≤ 1 ∧ ∃ C > 0, ∀ θ x : ℝ, 0 ≤ θ → θ ≤ 3 / 2 → 0 < x → x ≤ δ →
      |x * deriv (fun y => cylinderPsi θ y (besselI0 y) (besselI1 y)) x| ≤
        C * min (x ^ 2) x := by
  obtain ⟨ε, hε, hΩ, hBe⟩ := cylinder_symbols_analytic_on_strip
  have hz : ((0 : ℝ) : ℂ) ∈ {z : ℂ | |z.im| < ε} := by simpa using hε
  obtain ⟨δΩ, hδΩ, CΩ, hCΩ, hω⟩ := exists_abs_deriv_le_mul_of_even_complex_extension (f := omegaReal)
    (hΩ _ hz) extendedOmega_neg (fun _ hx => extendedOmega_ofReal hx.ne')
  obtain ⟨δBe, hδBe, CBe, hCBe, hbe⟩ := exists_abs_deriv_le_mul_of_even_complex_extension (f := beReal)
    (hBe _ hz) extendedBe_neg (fun _ hx => extendedBe_ofReal hx.ne')
  let δ := min 1 (min δΩ δBe)
  have hδ : 0 < δ := lt_min zero_lt_one (lt_min hδΩ hδBe)
  have hδ₁ : δ ≤ 1 := min_le_left _ _
  refine ⟨δ, hδ, hδ₁, 6 * CΩ + 2 * CBe, by positivity, ?_⟩
  intro θ x hθ₀ hθ₁ hx hxδ
  have hx₁ : x ≤ 1 := hxδ.trans hδ₁
  have hxΩ : x ≤ δΩ := (hxδ.trans (min_le_right _ _)).trans (min_le_left _ _)
  have hxBe : x ≤ δBe := (hxδ.trans (min_le_right _ _)).trans (min_le_right _ _)
  have hmin : min (x ^ 2) x = x ^ 2 := min_eq_left (by
    simpa only [pow_two, mul_one] using mul_le_mul_of_nonneg_left hx₁ hx.le)
  rw [abs_mul, abs_of_pos hx, hmin]
  calc
    _ ≤ x * (6 * |deriv omegaReal x| + 2 * |deriv beReal x|) :=
      mul_le_mul_of_nonneg_left (abs_deriv_cylinderPsi_le hθ₀ hθ₁ hx) hx.le
    _ ≤ x * (6 * (CΩ * x) + 2 * (CBe * x)) := by
      apply mul_le_mul_of_nonneg_left _ hx.le
      exact add_le_add (mul_le_mul_of_nonneg_left (hω x hx hxΩ) (by norm_num))
        (mul_le_mul_of_nonneg_left (hbe x hx hxBe) (by norm_num))
    _ = _ := by ring

theorem cylinderPsi_tail_deriv_bound :
    ∃ R ≥ (2 : ℝ), ∃ C > 0, ∀ θ x : ℝ, 0 ≤ θ → θ ≤ 3 / 2 → R ≤ x →
      |x * deriv (fun y => cylinderPsi θ y (besselI0 y) (besselI1 y)) x| ≤
        C * min (x ^ 2) x := by
  obtain ⟨R, hR, C, hC, hCauchy⟩ := cylinder_symbols_Cauchy_right
  obtain ⟨ε, hε, hΩ, hBe⟩ := cylinder_symbols_analytic_on_strip
  refine ⟨R, hR, 6 * (2 * C + 1 / 2) + 2 * (2 * C), by positivity, ?_⟩
  intro θ x hθ₀ hθ₁ hxR
  have hx₂ := hR.trans hxR
  have hx : 0 < x := by linarith
  have hxr : (x : ℂ) ∈ {z : ℂ | |z.im| < ε} := by simpa using hε
  have hcauchy := hCauchy 1 (x : ℂ) (by simpa only [Complex.ofReal_re] using hxR) (by simp)
  have hsimp :
      ‖deriv (fun z : ℂ => extendedOmega z + z / 2) (x : ℂ)‖ ≤ C / (x / 4) ∧
      ‖deriv extendedBe (x : ℂ)‖ ≤ C / (x / 4) := by
    simpa only [iteratedDeriv_one, Nat.factorial_one, Nat.cast_one, one_mul, pow_one,
      Complex.ofReal_re] using hcauchy
  have hquot : C / (x / 4) ≤ 2 * C := (div_le_iff₀ (by positivity)).2 (by
    nlinarith [mul_nonneg hC.le (sub_nonneg.mpr hx₂)])
  have hωd : DifferentiableAt ℂ (fun z : ℂ => extendedOmega z + z / 2) (x : ℂ) :=
    ((hΩ _ hxr).add (analyticAt_id.div_const (c := 2))).differentiableAt
  have hpos : ∀ᶠ y : ℝ in 𝓝 x, 0 < y := Ioi_mem_nhds hx
  have hωagree : ∀ᶠ y : ℝ in 𝓝 x, ((omegaReal y + y / 2 : ℝ) : ℂ) =
      extendedOmega (y : ℂ) + (y : ℂ) / 2 :=
    hpos.mono fun y hy => by
      simp [omegaReal, extendedOmega_ofReal hy.ne']
  have hBeagree : ∀ᶠ y : ℝ in 𝓝 x, (beReal y : ℂ) = extendedBe (y : ℂ) :=
    hpos.mono fun _ hy => (extendedBe_ofReal hy.ne').symm
  have hωreal := (contDiffOn_cylinderOmega.differentiableOn_one x hx).differentiableAt
    (isOpen_Ioi.mem_nhds hx)
  have hωderiv : deriv (fun y => omegaReal y + y / 2) x = deriv omegaReal x + 1 / 2 :=
    (hωreal.hasDerivAt.add ((hasDerivAt_id x).div_const 2)).deriv
  have hωcorr := (abs_deriv_le_norm_complex_restriction hωd hωagree).trans
    (hsimp.1.trans hquot)
  rw [hωderiv] at hωcorr
  have hωabs := abs_le.mp hωcorr
  have hωbound : |deriv omegaReal x| ≤ 2 * C + 1 / 2 :=
    abs_le.mpr ⟨by linarith [hωabs.1], by linarith [hωabs.2]⟩
  have hBebound : |deriv beReal x| ≤ 2 * C :=
    (abs_deriv_le_norm_complex_restriction (hBe _ hxr).differentiableAt hBeagree).trans
      (hsimp.2.trans hquot)
  have hx₁ : 1 ≤ x := by linarith
  have hmin : min (x ^ 2) x = x := min_eq_right (by
    simpa only [pow_two, mul_one] using mul_le_mul_of_nonneg_left hx₁ hx.le)
  rw [abs_mul, abs_of_pos hx, hmin]
  calc
    _ ≤ x * (6 * |deriv omegaReal x| + 2 * |deriv beReal x|) :=
      mul_le_mul_of_nonneg_left (abs_deriv_cylinderPsi_le hθ₀ hθ₁ hx) hx.le
    _ ≤ x * (6 * (2 * C + 1 / 2) + 2 * (2 * C)) := by
      apply mul_le_mul_of_nonneg_left _ hx.le
      exact add_le_add (mul_le_mul_of_nonneg_left hωbound (by norm_num))
        (mul_le_mul_of_nonneg_left hBebound (by norm_num))
    _ = _ := mul_comm _ _

theorem cylinderPsi_frequency_deriv_bound :
    ∃ C > 0, ∀ θ x : ℝ, 0 ≤ θ → θ ≤ 3 / 2 → 0 < x →
      |x * deriv (fun y => cylinderPsi θ y (besselI0 y) (besselI1 y)) x| ≤
        C * min (x ^ 2) x := by
  obtain ⟨δ, hδ, hδ₁, Cδ, hCδ, hsmall⟩ := cylinderPsi_small_deriv_bound
  obtain ⟨R, hR, CR, _, htail⟩ := cylinderPsi_tail_deriv_bound
  have hδR : δ ≤ R := by linarith
  obtain ⟨CM, _, hcompact⟩ := cylinderPsi_compact_deriv_bound hδ hδR
  let C := max Cδ (max CM CR)
  have hCδ' : Cδ ≤ C := le_max_left _ _
  have hCM' : CM ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hCR' : CR ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨C, hCδ.trans_le hCδ', ?_⟩
  intro θ x hθ₀ hθ₁ hx
  have hφ : 0 ≤ min (x ^ 2) x := le_min (sq_nonneg x) hx.le
  by_cases hxδ : x ≤ δ
  · exact (hsmall θ x hθ₀ hθ₁ hx hxδ).trans (mul_le_mul_of_nonneg_right hCδ' hφ)
  by_cases hxR : R ≤ x
  · exact (htail θ x hθ₀ hθ₁ hxR).trans (mul_le_mul_of_nonneg_right hCR' hφ)
  · exact (hcompact θ x hθ₀ hθ₁ (le_of_not_ge hxδ) (le_of_not_ge hxR)).trans
      (mul_le_mul_of_nonneg_right hCM' hφ)

/-- The even real cylinder phase, with its removable value at zero. -/
def extendedCylinderPsi (θ x : ℝ) : ℝ :=
  1 - 6 * (extendedOmega (x : ℂ)).re + 2 * (θ - 1) * (1 - (extendedBe (x : ℂ)).re)

theorem extendedCylinderPsi_zero (θ : ℝ) : extendedCylinderPsi θ 0 = 0 := by
  norm_num [extendedCylinderPsi, extendedOmega_zero, extendedBe_zero, Complex.div_re]

theorem extendedCylinderPsi_neg (θ x : ℝ) : extendedCylinderPsi θ (-x) = extendedCylinderPsi θ x := by
  simp only [extendedCylinderPsi, Complex.ofReal_neg, extendedOmega_neg, extendedBe_neg]

theorem extendedCylinderPsi_eq {θ x : ℝ} (hx : x ≠ 0) :
    extendedCylinderPsi θ x = cylinderPsi θ x (besselI0 x) (besselI1 x) := by
  simp only [extendedCylinderPsi, extendedOmega_ofReal hx, extendedBe_ofReal hx,
    Complex.ofReal_re, cylinderPsi]

theorem analyticAt_extendedCylinderPsi (θ x : ℝ) : AnalyticAt ℝ (extendedCylinderPsi θ) x := by
  obtain ⟨ε, hε, hΩ, hBe⟩ := cylinder_symbols_analytic_on_strip
  have hx : (x : ℂ) ∈ {z : ℂ | |z.im| < ε} := by simpa using hε
  exact (analyticAt_const.sub (analyticAt_const.mul (hΩ _ hx).re_ofReal)).add
    (analyticAt_const.mul (analyticAt_const.sub (hBe _ hx).re_ofReal))

theorem continuous_extendedCylinderPsi :
    Continuous (fun p : ℝ × ℝ => extendedCylinderPsi p.1 p.2) := by
  obtain ⟨ε, hε, hΩ, hBe⟩ := cylinder_symbols_analytic_on_strip
  have hΩr : Continuous (fun x : ℝ => (extendedOmega (x : ℂ)).re) :=
    continuous_iff_continuousAt.2 fun x =>
      (hΩ (x : ℂ) (by simpa using hε)).re_ofReal.continuousAt
  have hBer : Continuous (fun x : ℝ => (extendedBe (x : ℂ)).re) :=
    continuous_iff_continuousAt.2 fun x =>
      (hBe (x : ℂ) (by simpa using hε)).re_ofReal.continuousAt
  exact (continuous_const.sub (continuous_const.mul (hΩr.comp continuous_snd))).add
    ((continuous_const.mul (continuous_fst.sub continuous_const)).mul
      (continuous_const.sub (hBer.comp continuous_snd)))

theorem deriv_extendedCylinderPsi_neg (θ x : ℝ) :
    deriv (extendedCylinderPsi θ) (-x) = -deriv (extendedCylinderPsi θ) x := by
  have heq : (fun y : ℝ => extendedCylinderPsi θ (-y)) = extendedCylinderPsi θ :=
    funext (extendedCylinderPsi_neg θ)
  have h := deriv_comp_neg (f := extendedCylinderPsi θ) (x := x)
  rw [heq] at h
  linarith

theorem deriv_extendedCylinderPsi_zero (θ : ℝ) : deriv (extendedCylinderPsi θ) 0 = 0 :=
  deriv_zero_of_even_at (analyticAt_extendedCylinderPsi θ 0).differentiableAt
    (Filter.Eventually.of_forall (extendedCylinderPsi_neg θ))

theorem extendedCylinderPsi_frequency_bounds :
    ∃ c > 0, ∃ C > 0, ∀ θ x : ℝ, 0 ≤ θ → θ ≤ 3 / 2 →
      c * min (x ^ 2) |x| ≤ extendedCylinderPsi θ x ∧
      extendedCylinderPsi θ x ≤ C * min (x ^ 2) |x| ∧
      |x * deriv (extendedCylinderPsi θ) x| ≤ C * min (x ^ 2) |x| := by
  obtain ⟨c, hc, C₀, hC₀, hvalue⟩ := cylinderPsi_frequency_bounds
  obtain ⟨C₁, _, hderiv⟩ := cylinderPsi_frequency_deriv_bound
  let C := max C₀ C₁
  have hC : 0 < C := hC₀.trans_le (le_max_left _ _)
  refine ⟨c, hc, C, hC, ?_⟩
  intro θ x hθ₀ hθ₁
  have hpositive (y : ℝ) (hy : 0 < y) :
      c * min (y ^ 2) y ≤ extendedCylinderPsi θ y ∧
      extendedCylinderPsi θ y ≤ C * min (y ^ 2) y ∧
      |y * deriv (extendedCylinderPsi θ) y| ≤ C * min (y ^ 2) y := by
    have hφ : 0 ≤ min (y ^ 2) y := le_min (sq_nonneg y) hy.le
    have hpos : ∀ᶠ z : ℝ in 𝓝 y, 0 < z := Ioi_mem_nhds hy
    have hlocal : extendedCylinderPsi θ =ᶠ[𝓝 y] fun z => cylinderPsi θ z (besselI0 z) (besselI1 z) :=
      hpos.mono fun _ hz => extendedCylinderPsi_eq hz.ne'
    have hval := hvalue θ y hθ₀ hθ₁ hy
    rw [extendedCylinderPsi_eq hy.ne', hlocal.deriv_eq]
    exact ⟨hval.1, hval.2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hφ),
      (hderiv θ y hθ₀ hθ₁ hy).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hφ)⟩
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · simpa only [neg_sq, abs_of_neg hx, extendedCylinderPsi_neg, deriv_extendedCylinderPsi_neg,
      neg_mul_neg] using hpositive (-x) (neg_pos.mpr hx)
  · simp [extendedCylinderPsi_zero]
  · simpa only [abs_of_pos hx] using hpositive x hx

theorem continuous_deriv_extendedCylinderPsi :
    Continuous (fun p : ℝ × ℝ => deriv (extendedCylinderPsi p.1) p.2) := by
  let ω : ℝ → ℝ := fun x => (extendedOmega (x : ℂ)).re
  let Be : ℝ → ℝ := fun x => (extendedBe (x : ℂ)).re
  obtain ⟨ε, hε, hΩ, hBe⟩ := cylinder_symbols_analytic_on_strip
  have hω : ContDiff ℝ 1 ω :=
    contDiff_iff_contDiffAt.mpr fun x =>
      (hΩ (x : ℂ) (by simpa using hε)).re_ofReal.contDiffAt
  have hBe₁ : ContDiff ℝ 1 Be :=
    contDiff_iff_contDiffAt.mpr fun x =>
      (hBe (x : ℂ) (by simpa using hε)).re_ofReal.contDiffAt
  have hformula (p : ℝ × ℝ) : deriv (extendedCylinderPsi p.1) p.2 =
      -6 * deriv ω p.2 - 2 * (p.1 - 1) * deriv Be p.2 := by
    have hωd := (hω.differentiable_one p.2).hasDerivAt
    have hBed := (hBe₁.differentiable_one p.2).hasDerivAt
    have hcap := (hasDerivAt_const p.2 (1 : ℝ)).sub (hωd.const_mul (6 : ℝ))
    have hstr := ((hasDerivAt_const p.2 (1 : ℝ)).sub hBed).const_mul (2 * (p.1 - 1))
    calc
      _ = (0 - 6 * deriv ω p.2) + 2 * (p.1 - 1) * (0 - deriv Be p.2) :=
        (hcap.add hstr).deriv
      _ = _ := by ring
  rw [show (fun p : ℝ × ℝ => deriv (extendedCylinderPsi p.1) p.2) =
    (fun p : ℝ × ℝ => -6 * deriv ω p.2 - 2 * (p.1 - 1) * deriv Be p.2) from funext hformula]
  exact (continuous_const.mul (hω.continuous_deriv_one.comp continuous_snd)).sub
    ((continuous_const.mul (continuous_fst.sub continuous_const)).mul
      (hBe₁.continuous_deriv_one.comp continuous_snd))

end

end DropFormation.Manuscript.AppD.Lemma01FrequencyBounds
