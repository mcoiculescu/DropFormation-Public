import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Topology.MetricSpace.Thickening

/-!
# Strip and sector geometry in Lemma C.4

A compact segment of the real axis has a neighborhood of uniform width. In the
right sector, discs of radius proportional to the real part give Cauchy bounds.
-/

set_option autoImplicit false

open Set Filter

namespace DropFormation.Manuscript.AppC.Lemma04Strip

theorem open_set_contains_strip_segment {U : Set ℂ} {R : ℝ} (hU : IsOpen U)
    (hreal : ∀ x : ℝ, |x| ≤ R → (x : ℂ) ∈ U) :
    ∃ ε > 0, ∀ z : ℂ, |z.re| ≤ R → |z.im| < ε → z ∈ U := by
  let K : Set ℂ := Complex.ofReal '' Icc (-R) R
  have hK : IsCompact K := isCompact_Icc.image Complex.continuous_ofReal
  have hKU : K ⊆ U := by
    rintro _ ⟨x, hx, rfl⟩
    exact hreal x (abs_le.mpr hx)
  obtain ⟨ε, hε, hsub⟩ := hK.exists_thickening_subset_open hU hKU
  refine ⟨ε, hε, fun z hz hi => hsub (Metric.mem_thickening_iff.mpr ?_)⟩
  refine ⟨(z.re : ℂ), ⟨z.re, abs_le.mp hz, rfl⟩, ?_⟩
  rw [Complex.dist_of_re_eq (by simp only [Complex.ofReal_re]), Complex.ofReal_im,
    Real.dist_eq, sub_zero]
  exact hi

theorem abs_arg_le_quarter_pi {z : ℂ} (hre : 0 < z.re) (him : |z.im| ≤ z.re) :
    |z.arg| ≤ Real.pi / 4 := by
  have harg := abs_lt.mp
    (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hre : 0 < z.re ∨ z = 0))
  have hangle : Real.arctan (z.im / z.re) = z.arg := by
    rw [← Complex.tan_arg, Real.arctan_tan harg.1 harg.2]
  rw [← hangle, abs_le, ← Real.arctan_one, ← Real.arctan_neg]
  exact ⟨Real.arctan_le_arctan_iff.mpr (by
    apply (le_div_iff₀ hre).mpr
    simpa using (abs_le.mp him).1),
    Real.arctan_le_arctan_iff.mpr (by
      apply (div_le_iff₀ hre).mpr
      simpa using (abs_le.mp him).2)⟩

theorem exists_quarter_sector_tail {p : ℂ → Prop}
    (hp : ∀ᶠ z in (comap (norm : ℂ → ℝ) atTop ⊓ 𝓟 {z : ℂ | |z.arg| ≤ Real.pi / 4}), p z) :
    ∃ R : ℝ, ∀ z : ℂ, R ≤ ‖z‖ → |z.arg| ≤ Real.pi / 4 → p z := by
  have h := ((Filter.atTop_basis.comap (norm : ℂ → ℝ)).inf_principal
    {z : ℂ | |z.arg| ≤ Real.pi / 4}).mem_iff.mp hp
  obtain ⟨R, _, hR⟩ := h
  exact ⟨R, fun z hz ha => hR ⟨hz, ha⟩⟩

theorem even_nonzero_on_strip {f : ℂ → ℂ} (hf : Continuous f)
    (heven : ∀ z : ℂ, f (-z) = f z)
    (hreal : ∀ x : ℝ, f (x : ℂ) ≠ 0)
    (htail : ∀ᶠ z in (comap (norm : ℂ → ℝ) atTop ⊓ 𝓟 {z : ℂ | |z.arg| ≤ Real.pi / 4}),
      f z ≠ 0) :
    ∃ ε > 0, ∀ z : ℂ, |z.im| < ε → f z ≠ 0 := by
  obtain ⟨R, hR⟩ := exists_quarter_sector_tail htail
  let B : ℝ := max 1 R
  have hB₁ : 1 ≤ B := le_max_left _ _
  have hBR : R ≤ B := le_max_right _ _
  have hU : IsOpen {z : ℂ | f z ≠ 0} :=
    isClosed_singleton.isOpen_compl.preimage hf
  obtain ⟨ε, hε, hsmall⟩ := open_set_contains_strip_segment (R := B) hU fun x _ => hreal x
  refine ⟨min 1 ε, lt_min zero_lt_one hε, fun z hz => ?_⟩
  by_cases hB : |z.re| ≤ B
  · exact hsmall z hB (hz.trans_le (min_le_right _ _))
  have hlarge : B < |z.re| := lt_of_not_ge hB
  have htail_right : ∀ w : ℂ, B < w.re → |w.im| < 1 → f w ≠ 0 := by
    intro w hr hi
    have hpos : 0 < w.re := by linarith
    exact hR w (hBR.trans (hr.le.trans (Complex.re_le_norm w)))
      (abs_arg_le_quarter_pi hpos (hi.le.trans (hB₁.trans hr.le)))
  have hi : |z.im| < 1 := hz.trans_le (min_le_left _ _)
  by_cases hpos : 0 ≤ z.re
  · exact htail_right z (by simpa only [abs_of_nonneg hpos] using hlarge) hi
  · rw [← heven z]
    exact htail_right (-z) (by simpa [abs_of_nonpos (le_of_not_ge hpos)] using hlarge)
      (by simpa using hi)

theorem closedBall_subset_quarter_sector_tail {R : ℝ} {z : ℂ}
    (hre : max 2 (2 * R) ≤ z.re) (him : |z.im| ≤ 1) :
    Metric.closedBall z (z.re / 4) ⊆ {w : ℂ | R ≤ ‖w‖ ∧ |w.arg| ≤ Real.pi / 4} := by
  intro w hw
  have hd : ‖w - z‖ ≤ z.re / 4 := by
    simpa only [Metric.mem_closedBall, dist_eq_norm] using hw
  have hrd : |w.re - z.re| ≤ z.re / 4 := by
    simpa only [Complex.sub_re] using (Complex.abs_re_le_norm (w - z)).trans hd
  have hid : |w.im - z.im| ≤ z.re / 4 := by
    simpa only [Complex.sub_im] using (Complex.abs_im_le_norm (w - z)).trans hd
  have hreal : 3 * z.re / 4 ≤ w.re := by linarith [(abs_le.mp hrd).1]
  have himag : |w.im| ≤ z.re / 4 + 1 := calc
    |w.im| = |(w.im - z.im) + z.im| := by rw [sub_add_cancel]
    _ ≤ |w.im - z.im| + |z.im| := abs_add_le _ _
    _ ≤ z.re / 4 + 1 := add_le_add hid him
  have htwo : 2 ≤ z.re := (le_max_left _ _).trans hre
  have hR : 2 * R ≤ z.re := (le_max_right _ _).trans hre
  exact ⟨(show R ≤ w.re by linarith).trans (Complex.re_le_norm w),
    abs_arg_le_quarter_pi (by linarith) (by linarith)⟩

theorem norm_iteratedDeriv_right_half_strip {f : ℂ → ℂ} {C R : ℝ}
    (hf : DifferentiableOn ℂ f {z : ℂ | R ≤ ‖z‖ ∧ |z.arg| ≤ Real.pi / 4})
    (hC : ∀ z : ℂ, R ≤ ‖z‖ → |z.arg| ≤ Real.pi / 4 → ‖f z‖ ≤ C)
    {z : ℂ} (hre : max 2 (2 * R) ≤ z.re) (him : |z.im| ≤ 1) (n : ℕ) :
    ‖iteratedDeriv n f z‖ ≤ (n.factorial : ℝ) * C / (z.re / 4) ^ n := by
  have hs := closedBall_subset_quarter_sector_tail hre him
  have hr : 0 < z.re / 4 := by linarith [(le_max_left 2 (2 * R)).trans hre]
  refine Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n hr
    (hf.mono (Metric.closure_ball_subset_closedBall.trans hs)).diffContOnCl ?_
  intro w hw
  have hw' := hs (Metric.sphere_subset_closedBall hw)
  exact hC w hw'.1 hw'.2

theorem norm_iteratedDeriv_even_linear_left_half_strip {f : ℂ → ℂ} {a : ℂ} {C R : ℝ}
    (heven : ∀ z : ℂ, f (-z) = f z)
    (hf : DifferentiableOn ℂ (fun z => f z + a * z)
      {z : ℂ | R ≤ ‖z‖ ∧ |z.arg| ≤ Real.pi / 4})
    (hC : ∀ z : ℂ, R ≤ ‖z‖ → |z.arg| ≤ Real.pi / 4 → ‖f z + a * z‖ ≤ C)
    {z : ℂ} (hre : max 2 (2 * R) ≤ -z.re) (him : |z.im| ≤ 1) (n : ℕ) :
    ‖iteratedDeriv n (fun w => f w - a * w) z‖ ≤
      (n.factorial : ℝ) * C / (-z.re / 4) ^ n := by
  have hfun : (fun w : ℂ => f w - a * w) = fun w => (fun u => f u + a * u) (-w) := by
    funext w
    change f w - a * w = f (-w) + a * (-w)
    rw [heven, mul_neg, sub_eq_add_neg]
  have hmirror := iteratedDeriv_comp_neg n (fun w : ℂ => f w + a * w) z
  rw [hfun, hmirror]
  have h := norm_iteratedDeriv_right_half_strip hf hC
    (z := -z) (by simpa only [Complex.neg_re] using hre)
    (by simpa only [Complex.neg_im, abs_neg] using him) n
  simpa [norm_smul] using h

theorem norm_iteratedDeriv_weighted_right_half_strip {f : ℂ → ℂ} {a : ℂ} {C R : ℝ}
    (hf : DifferentiableOn ℂ (fun z => f z + a * z)
      {z : ℂ | R ≤ ‖z‖ ∧ |z.arg| ≤ Real.pi / 4})
    (hC : ∀ z : ℂ, R ≤ ‖z‖ → |z.arg| ≤ Real.pi / 4 → ‖f z + a * z‖ ≤ C)
    {z : ℂ} (hre : max 2 (2 * R) ≤ z.re) (him : |z.im| ≤ 1) (j : ℕ) :
    ‖iteratedDeriv (j + 2) (fun w => w ^ j * f w) z‖ ≤
      ((j + 2).factorial : ℝ) * C * 2 ^ j * 4 ^ (j + 2) / z.re ^ 2 := by
  let g : ℂ → ℂ := fun w => w ^ j * (f w + a * w)
  have hdiff : DifferentiableOn ℂ g {w : ℂ | R ≤ ‖w‖ ∧ |w.arg| ≤ Real.pi / 4} :=
    (differentiableOn_id.pow j).mul hf
  have hs := closedBall_subset_quarter_sector_tail hre him
  have hz₂ : 2 ≤ z.re := (le_max_left _ _).trans hre
  have hz : 0 < z.re := by linarith
  have hr : 0 < z.re / 4 := by linarith
  have hnorm : ‖z‖ ≤ z.re + 1 := calc
    _ ≤ |z.re| + |z.im| := Complex.norm_le_abs_re_add_abs_im z
    _ ≤ _ := by rw [abs_of_pos hz]; gcongr
  have hboundary : ∀ w ∈ Metric.sphere z (z.re / 4), ‖g w‖ ≤ (2 * z.re) ^ j * C := by
    intro w hw
    have hws := hs (Metric.sphere_subset_closedBall hw)
    have hdist : dist w z ≤ z.re / 4 := (Metric.mem_sphere.mp hw).le
    have hnorm' : ‖w‖ ≤ ‖z‖ + z.re / 4 := norm_le_norm_add_const_of_dist_le hdist
    have hnorm'' : ‖w‖ ≤ 2 * z.re := by linarith
    simp only [g, norm_mul, norm_pow]
    exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hnorm'' j)
      (hC w hws.1 hws.2) (norm_nonneg _) (pow_nonneg (by positivity) j)
  have hcauchy := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le (j + 2) hr
    (hdiff.mono (Metric.closure_ball_subset_closedBall.trans hs)).diffContOnCl hboundary
  have hg : ContDiffAt ℂ (j + 2 : ℕ) g z :=
    (hdiff.analyticAt (mem_of_superset (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr))
      (Metric.ball_subset_closedBall.trans hs))).contDiffAt
  have hpolydiff : ContDiffAt ℂ (j + 2 : ℕ) (fun w : ℂ => a * w ^ (j + 1)) z := by fun_prop
  have hpoly : iteratedDeriv (j + 2) (fun w : ℂ => a * w ^ (j + 1)) z = 0 := by
    simp
  have hfunction : (fun w : ℂ => w ^ j * f w) = fun w => g w - a * w ^ (j + 1) := by
    funext w
    dsimp only [g]
    rw [pow_succ]
    ring
  rw [hfunction, iteratedDeriv_fun_sub hg hpolydiff, hpoly, sub_zero]
  calc
    _ ≤ ((j + 2).factorial : ℝ) * ((2 * z.re) ^ j * C) / (z.re / 4) ^ (j + 2) := hcauchy
    _ = _ := by
      rw [mul_pow, div_pow, pow_add z.re j 2]
      field_simp [hz.ne']

theorem norm_iteratedDeriv_weighted_even_left_half_strip {f : ℂ → ℂ} {a : ℂ} {C R : ℝ}
    (heven : ∀ z : ℂ, f (-z) = f z)
    (hf : DifferentiableOn ℂ (fun z => f z + a * z)
      {z : ℂ | R ≤ ‖z‖ ∧ |z.arg| ≤ Real.pi / 4})
    (hC : ∀ z : ℂ, R ≤ ‖z‖ → |z.arg| ≤ Real.pi / 4 → ‖f z + a * z‖ ≤ C)
    {z : ℂ} (hre : max 2 (2 * R) ≤ -z.re) (him : |z.im| ≤ 1) (j : ℕ) :
    ‖iteratedDeriv (j + 2) (fun w => w ^ j * f w) z‖ ≤
      ((j + 2).factorial : ℝ) * C * 2 ^ j * 4 ^ (j + 2) / (-z.re) ^ 2 := by
  let g : ℂ → ℂ := fun w => w ^ j * f w
  have hfun : (fun w : ℂ => g (-w)) = fun w => (-1 : ℂ) ^ j * g w := by
    funext w
    change (-w) ^ j * f (-w) = (-1 : ℂ) ^ j * (w ^ j * f w)
    rw [heven, neg_pow, mul_assoc]
  have hmirror := iteratedDeriv_comp_neg (j + 2) g z
  rw [hfun, iteratedDeriv_const_mul_field ((-1 : ℂ) ^ j) g] at hmirror
  have hnorm : ‖iteratedDeriv (j + 2) g z‖ = ‖iteratedDeriv (j + 2) g (-z)‖ := by
    simpa [norm_smul] using congrArg norm hmirror
  rw [show (fun w : ℂ => w ^ j * f w) = g from rfl, hnorm]
  simpa only [Complex.neg_re] using norm_iteratedDeriv_weighted_right_half_strip hf hC
    (z := -z) (by simpa only [Complex.neg_re] using hre)
    (by simpa only [Complex.neg_im, abs_neg] using him) j

end DropFormation.Manuscript.AppC.Lemma04Strip
