import DropFormation.Manuscript.AppC.Lemma04HorizontalIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Contour shift in Lemma C.4

Integration over rectangles transfers the Fourier integral to either
horizontal side of a narrower strip. The vertical edges vanish by
quadratic decay, and the shifted exponential gives the decay in space.
-/

set_option autoImplicit false

open Complex Set Filter MeasureTheory
open scoped Interval Topology

namespace DropFormation.Manuscript.AppC.Lemma04Strip

theorem integral_eq_shifted_horizontal_line {f : ℂ → ℂ} {e d s R C : ℝ}
    (hf : DifferentiableOn ℂ f {z : ℂ | |z.im| < e})
    (hd : d < e) (hs : |s| ≤ d)
    (htail : ∀ z : ℂ, R ≤ |z.re| → |z.im| ≤ d → ‖f z‖ ≤ C / z.re ^ 2)
    (h₀ : Integrable (fun x : ℝ => f (x : ℂ)))
    (h₁ : Integrable (fun x : ℝ => f ((x : ℂ) + (s : ℂ) * I))) :
    (∫ x : ℝ, f (x : ℂ)) = ∫ x : ℝ, f ((x : ℂ) + (s : ℂ) * I) := by
  let line : ℝ → ℝ → ℂ := fun x y => (x : ℂ) + (y : ℂ) * I
  have hre (x y : ℝ) : (line x y).re = x := by simp [line, Complex.mul_re]
  have him (x y : ℝ) : (line x y).im = y := by simp [line, Complex.mul_im]
  have hiy (y : ℝ) (hy : y ∈ uIcc 0 s) : |y| ≤ d := by
    have hd₀ : 0 ≤ d := (abs_nonneg _).trans hs
    exact abs_le.mpr (uIcc_subset_Icc ⟨neg_nonpos.mpr hd₀, hd₀⟩ (abs_le.mp hs) hy)
  have hlim : Tendsto (fun r : ℝ => C / r ^ 2 * |s|) atTop (𝓝 0) := by
    have hp := (tendsto_pow_atTop (α := ℝ) (by decide : (2 : ℕ) ≠ 0)).inv_tendsto_atTop
    simpa [div_eq_mul_inv] using (hp.const_mul C).mul_const |s|
  have hvertical (ρ : ℝ) (hρ : |ρ| = 1) :
      Tendsto (fun r : ℝ => ∫ y in 0..s, f (line (ρ * r) y)) atTop (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr
      (squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hlim)
    filter_upwards [eventually_ge_atTop (max R 0)] with r hr
    have hρr : |ρ * r| = r := by rw [abs_mul, hρ, one_mul, abs_of_nonneg ((le_max_right _ _).trans hr)]
    have hr₂ : (ρ * r) ^ 2 = r ^ 2 := by rw [← sq_abs (ρ * r), hρr]
    simpa only [sub_zero] using intervalIntegral.norm_integral_le_of_norm_le_const
      (a := 0) (b := s) (C := C / r ^ 2)
      (fun y hy => by
        have h := htail (line (ρ * r) y)
          (by rw [hre, hρr]; exact (le_max_left _ _).trans hr)
          (by rw [him]; exact hiy y (uIoc_subset_uIcc hy))
        simpa only [hre, hr₂] using h)
  have hlim_right : Tendsto (fun r : ℝ => ∫ y in 0..s, f (line r y)) atTop (𝓝 0) := by
    simpa only [one_mul] using hvertical 1 (abs_one : |(1 : ℝ)| = 1)
  have hlim_left : Tendsto (fun r : ℝ => ∫ y in 0..s, f (line (-r) y)) atTop (𝓝 0) := by
    simpa only [neg_one_mul] using hvertical (-1) (by simp)
  have hbot := intervalIntegral_tendsto_integral h₀
    (tendsto_neg_atTop_atBot : Tendsto (fun r : ℝ => -r) atTop atBot) tendsto_id
  have htop := intervalIntegral_tendsto_integral h₁
    (tendsto_neg_atTop_atBot : Tendsto (fun r : ℝ => -r) atTop atBot) tendsto_id
  have heq (r : ℝ) :
      (∫ x : ℝ in -r..r, f (x : ℂ)) - (∫ x : ℝ in -r..r, f (line x s)) +
        I • (∫ y : ℝ in 0..s, f (line r y)) - I • (∫ y : ℝ in 0..s, f (line (-r) y)) = 0 := by
    let bl := line (-r) 0
    let tr := line r s
    have hrect : DifferentiableOn ℂ f (uIcc bl.re tr.re ×ℂ uIcc bl.im tr.im) := by
      refine hf.mono (fun z hz => ?_)
      have hz' := (mem_reProdIm.mp hz).2
      change |z.im| < e
      exact (hiy z.im (by simpa only [bl, tr, him] using hz')).trans_lt hd
    simpa only [bl, tr, hre, him, line, ofReal_re, ofReal_im, ofReal_zero,
      zero_mul, add_zero] using
      Complex.integral_boundary_rect_eq_zero_of_differentiableOn f bl tr hrect
  have hresult := (((hbot.sub htop).add (hlim_right.const_smul_zero I)).sub
    (hlim_left.const_smul_zero I)).congr' (Eventually.of_forall heq)
  have hresult' : Tendsto (fun _ : ℝ => (0 : ℂ)) atTop
      (𝓝 ((∫ x : ℝ, f (x : ℂ)) - (∫ x : ℝ, f (line x s)))) := by simpa using hresult
  exact sub_eq_zero.mp (tendsto_nhds_unique hresult' tendsto_const_nhds)

theorem integral_exp_mul_eq_shifted_horizontal_line {f : ℂ → ℂ} {e d s R C : ℝ}
    (hf : DifferentiableOn ℂ f {z : ℂ | |z.im| < e})
    (hd : d < e) (hs : |s| ≤ d)
    (htail : ∀ z : ℂ, R ≤ |z.re| → |z.im| ≤ d → ‖f z‖ ≤ C / z.re ^ 2)
    (h₀ : Integrable (fun x : ℝ => f (x : ℂ)))
    (h₁ : Integrable (fun x : ℝ => f ((x : ℂ) + (s : ℂ) * I))) (t : ℝ) :
    (∫ x : ℝ, Complex.exp (I * (t : ℂ) * (x : ℂ)) * f (x : ℂ)) =
      (Real.exp (-t * s) : ℂ) *
        ∫ x : ℝ, Complex.exp (I * (t : ℂ) * (x : ℂ)) * f ((x : ℂ) + (s : ℂ) * I) := by
  let G : ℂ → ℂ := fun z => Complex.exp (I * (t : ℂ) * z) * f z
  have hexp : DifferentiableOn ℂ (fun z : ℂ => Complex.exp (I * (t : ℂ) * z))
      {z : ℂ | |z.im| < e} := by fun_prop
  have hG : DifferentiableOn ℂ G {z : ℂ | |z.im| < e} := hexp.mul hf
  let D : ℝ := Real.exp (|t| * d)
  have hD : 0 ≤ D := (Real.exp_pos _).le
  have hbound (z : ℂ) (hz : |z.im| ≤ d) : ‖G z‖ ≤ D * ‖f z‖ := by
    have hreal : (I * (t : ℂ) * z).re = -t * z.im := by
      simp [Complex.mul_re, Complex.mul_im, neg_mul]
    have hexp : -t * z.im ≤ |t| * d := calc
      _ ≤ |-t * z.im| := le_abs_self _
      _ = |t| * |z.im| := by rw [abs_mul, abs_neg]
      _ ≤ _ := mul_le_mul_of_nonneg_left hz (abs_nonneg _)
    simp only [G, norm_mul, Complex.norm_exp, hreal]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hexp) (norm_nonneg _)
  have htG (z : ℂ) (hz : R ≤ |z.re|) (hi : |z.im| ≤ d) :
      ‖G z‖ ≤ (D * C) / z.re ^ 2 := by
    rw [mul_div_assoc]
    exact (hbound z hi).trans (mul_le_mul_of_nonneg_left (htail z hz hi) hD)
  have hGline (y : ℝ) (hy : |y| ≤ d)
      (hint : Integrable (fun x : ℝ => f ((x : ℂ) + (y : ℂ) * I))) :
      Integrable (fun x : ℝ => G ((x : ℂ) + (y : ℂ) * I)) := by
    have hexp : Continuous (fun x : ℝ =>
        Complex.exp (I * (t : ℂ) * ((x : ℂ) + (y : ℂ) * I))) := by fun_prop
    exact (hint.norm.const_mul D).mono'
      (hexp.aestronglyMeasurable.mul hint.aestronglyMeasurable)
      (Eventually.of_forall fun x => hbound _ (by simpa [Complex.mul_im] using hy))
  have hd₀ : 0 ≤ d := (abs_nonneg _).trans hs
  have hG₀ : Integrable (fun x : ℝ => G (x : ℂ)) := by
    simpa using hGline 0 (by simpa using hd₀) (by simpa using h₀)
  have hshift := integral_eq_shifted_horizontal_line hG hd hs htG hG₀ (hGline s hs h₁)
  have hfactor (x : ℝ) : I * (t : ℂ) * ((x : ℂ) + (s : ℂ) * I) =
      I * (t : ℂ) * (x : ℂ) + ((-t * s : ℝ) : ℂ) := by
    rw [mul_add]
    congr 1
    calc
      _ = (t : ℂ) * (s : ℂ) * (I * I) := by ring
      _ = _ := by
        rw [I_mul_I]
        push_cast
        ring
  have htop : (fun x : ℝ => G ((x : ℂ) + (s : ℂ) * I)) = fun x : ℝ =>
      (Real.exp (-t * s) : ℂ) *
        (Complex.exp (I * (t : ℂ) * (x : ℂ)) * f ((x : ℂ) + (s : ℂ) * I)) := by
    funext x
    dsimp only [G]
    rw [hfactor, Complex.exp_add, Complex.ofReal_exp]
    ring
  change (∫ x : ℝ, G (x : ℂ)) = _
  rw [hshift, htop, integral_const_mul]

theorem norm_integral_exp_mul_le_strip_decay {f : ℂ → ℂ} {e d R C M : ℝ}
    (hf : DifferentiableOn ℂ f {z : ℂ | |z.im| < e})
    (hd₀ : 0 ≤ d) (hd : d < e)
    (htail : ∀ z : ℂ, R ≤ |z.re| → |z.im| ≤ d → ‖f z‖ ≤ C / z.re ^ 2)
    (hlines : ∀ y : ℝ, |y| ≤ d →
      Integrable (fun x : ℝ => f ((x : ℂ) + (y : ℂ) * I)) ∧
      (∫ x : ℝ, ‖f ((x : ℂ) + (y : ℂ) * I)‖) ≤ M) (t : ℝ) :
    ‖∫ x : ℝ, Complex.exp (I * (t : ℂ) * (x : ℂ)) * f (x : ℂ)‖ ≤
      Real.exp (-d * |t|) * M := by
  let s := if 0 ≤ t then d else -d
  have hs : |s| ≤ d := by
    by_cases ht : 0 ≤ t <;> simp [s, ht, abs_of_nonneg hd₀]
  have hts : -t * s = -d * |t| := by
    by_cases ht : 0 ≤ t
    · simp only [s, ite_eq_left ht, abs_of_nonneg ht]
      ring
    · simp only [s, ite_eq_right ht, abs_of_neg (lt_of_not_ge ht)]
      ring
  have h₀ : Integrable (fun x : ℝ => f (x : ℂ)) := by
    simpa using (hlines 0 (by simpa using hd₀)).1
  have hshift := integral_exp_mul_eq_shifted_horizontal_line hf hd hs htail h₀ (hlines s hs).1 t
  rw [hshift, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, hts]
  refine mul_le_mul_of_nonneg_left (?_ : ‖∫ x : ℝ,
    Complex.exp (I * (t : ℂ) * (x : ℂ)) * f ((x : ℂ) + (s : ℂ) * I)‖ ≤ M)
    (Real.exp_pos _).le
  refine (norm_integral_le_integral_norm _).trans ?_
  simp only [norm_mul, Complex.norm_exp, Complex.mul_re, Complex.mul_im, I_re, I_im,
    ofReal_re, ofReal_im, zero_mul, mul_zero, sub_zero, Real.exp_zero, one_mul]
  exact (hlines s hs).2

theorem cylinderMultiplier_weighted_fourier_tail {K : ℝ} (hK : 0 ≤ K) :
    ∃ d > 0, ∀ j : ℕ, ∃ M : ℝ,
      ∀ R ∈ Icc (1 / 2 : ℝ) 2, ∀ e : ℝ, |e| ≤ K → ∀ t : ℝ,
      ‖∫ x : ℝ, Complex.exp (Complex.I * (t : ℂ) * (x : ℂ)) *
        iteratedDeriv (j + 2) (fun w : ℂ => w ^ j * cylinderMultiplier R e w) (x : ℂ)‖ ≤
        Real.exp (-d * |t|) * M := by
  obtain ⟨a, ha, hintegral⟩ := cylinderMultiplier_uniform_integrable_horizontal_lines hK
  obtain ⟨ε, hε, hstrip⟩ := cylinderMultiplier_analytic_on_strip
  obtain ⟨S, hS, C, hC, htail⟩ := cylinderMultiplier_weighted_tail hK
  let d := min (min a (ε / 2)) 1
  have hd₀ : 0 < d := lt_min (lt_min ha (by positivity)) zero_lt_one
  have hd₁ : d ≤ 1 := min_le_right _ _
  have hdₐ : d ≤ a := (min_le_left _ _).trans (min_le_left _ _)
  have hdε : d < ε := ((min_le_left _ _).trans (min_le_right _ _)).trans_lt (half_lt_self hε)
  refine ⟨d, hd₀, fun j => ?_⟩
  obtain ⟨M, hM⟩ := hintegral j
  refine ⟨M, fun R hR e he t => ?_⟩
  let F := fun w : ℂ => w ^ j * cylinderMultiplier R e w
  let G := iteratedDeriv (j + 2) F
  let U := {z : ℂ | |z.im| < ε}
  have hU : IsOpen U := isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const
  have hAnalytic : AnalyticOnNhd ℂ F U :=
    (analyticOnNhd_id.pow j).mul (hstrip R hR e)
  have hSmooth : ContDiffOn ℂ (j + 3 : ℕ) F U := hAnalytic.contDiffOn_of_completeSpace
  have hDiff : DifferentiableOn ℂ G U :=
    (hSmooth.differentiableOn_iteratedDerivWithin (by exact_mod_cast Nat.lt_succ_self (j + 2))
      hU.uniqueDiffOn).congr (fun _ hz => (iteratedDerivWithin_of_isOpen hU hz).symm)
  let T := ((j + 2).factorial : ℝ) * C * 2 ^ j * 4 ^ (j + 2)
  have hDecay (z : ℂ) (hz : S ≤ |z.re|) (hi : |z.im| ≤ d) : ‖G z‖ ≤ T / z.re ^ 2 :=
    htail R hR e he j z hz (hi.trans hd₁)
  exact norm_integral_exp_mul_le_strip_decay hDiff hd₀.le hdε hDecay
    (fun y hy => hM R hR e he y (hy.trans hdₐ)) t

end DropFormation.Manuscript.AppC.Lemma04Strip
