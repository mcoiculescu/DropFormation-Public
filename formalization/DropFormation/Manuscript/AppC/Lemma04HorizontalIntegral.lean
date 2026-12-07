import DropFormation.Manuscript.AppC.Lemma04Strip
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.Complex.Basic

/-!
# Integrability on horizontal lines in Lemma C.4

A compact rectangle bounds the central frequencies and quadratic decay
controls the two tails on a narrower strip.
-/

set_option autoImplicit false

open Set MeasureTheory

namespace DropFormation.Manuscript.AppC.Lemma04Strip

theorem uniform_integrable_horizontal_lines {G : ℂ → ℂ} {e d R C : ℝ}
    (hd₀ : 0 ≤ d) (hd : d < e) (hR : 1 ≤ R) (hC : 0 ≤ C)
    (hG : ContinuousOn G {z : ℂ | |z.im| < e})
    (htail : ∀ z : ℂ, R ≤ |z.re| → |z.im| ≤ d → ‖G z‖ ≤ C / z.re ^ 2) :
    ∃ M : ℝ, ∀ y : ℝ, |y| ≤ d →
      Integrable (fun x : ℝ => G ((x : ℂ) + (y : ℂ) * Complex.I)) ∧
      (∫ x : ℝ, ‖G ((x : ℂ) + (y : ℂ) * Complex.I)‖) ≤ M := by
  let z : ℝ × ℝ → ℂ := fun p => (p.1 : ℂ) + (p.2 : ℂ) * Complex.I
  let K : Set (ℝ × ℝ) := Icc (-R) R ×ˢ Icc (-d) d
  have hK : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hR₀ : 0 ≤ R := zero_le_one.trans hR
  have him (p : ℝ × ℝ) : (z p).im = p.2 := by simp [z, Complex.mul_im]
  have hre (p : ℝ × ℝ) : (z p).re = p.1 := by simp [z, Complex.mul_re]
  have hz : Continuous z := by fun_prop
  have hrect : MapsTo z K {w : ℂ | |w.im| < e} := by
    intro p hp
    change |(z p).im| < e
    rw [him]
    exact (abs_le.mpr hp.2).trans_lt hd
  have hK₀ : (0, 0) ∈ K := ⟨abs_le.mp (by simpa using hR₀), abs_le.mp (by simpa using hd₀)⟩
  obtain ⟨p, _, hp⟩ := hK.exists_isMaxOn ⟨(0, 0), hK₀⟩ (hG.comp hz.continuousOn hrect).norm
  let A : ℝ := ‖G (z p)‖
  let B : ℝ := max (A * (1 + R ^ 2)) (2 * C)
  have hpoint (x y : ℝ) (hy : |y| ≤ d) :
      ‖G (z (x, y))‖ ≤ B * (1 + x ^ 2)⁻¹ := by
    rw [← div_eq_mul_inv]
    have hden : 0 < 1 + x ^ 2 := by positivity
    by_cases hx : |x| ≤ R
    · have hle : ‖G (z (x, y))‖ ≤ A := hp ⟨abs_le.mp hx, abs_le.mp hy⟩
      have hsq : x ^ 2 ≤ R ^ 2 := sq_le_sq.mpr (by simpa only [abs_of_nonneg hR₀] using hx)
      refine hle.trans ((le_div_iff₀ hden).mpr ?_)
      exact (mul_le_mul_of_nonneg_left (add_le_add le_rfl hsq) (norm_nonneg (G (z p)))).trans
        (le_max_left _ _)
    · have hxlarge := le_of_lt (lt_of_not_ge hx)
      have htail' := htail (z (x, y)) (by simpa only [hre] using hxlarge) (by simpa only [him] using hy)
      have hsq : 1 ≤ x ^ 2 := by
        have h := sq_le_sq.mpr (show |(1 : ℝ)| ≤ |x| from by simpa using hR.trans hxlarge)
        simpa using h
      have hxsq : 0 < x ^ 2 := zero_lt_one.trans_le hsq
      calc
        ‖G (z (x, y))‖ ≤ C / x ^ 2 := by simpa only [hre] using htail'
        _ ≤ (2 * C) / (1 + x ^ 2) := (div_le_div_iff₀ hxsq hden).2 (by
          nlinarith [mul_nonneg hC (sub_nonneg.mpr hsq)])
        _ ≤ B / (1 + x ^ 2) := div_le_div_of_nonneg_right (le_max_right _ _) hden.le
  have hdom : Integrable (fun x : ℝ => B * (1 + x ^ 2)⁻¹) :=
    integrable_inv_one_add_sq.const_mul B
  refine ⟨∫ x : ℝ, B * (1 + x ^ 2)⁻¹, fun y hy => ?_⟩
  have hl : Continuous (fun x : ℝ => z (x, y)) := hz.comp (continuous_id.prodMk continuous_const)
  have hmap : MapsTo (fun x : ℝ => z (x, y)) univ {w : ℂ | |w.im| < e} := by
    intro x _
    change |(z (x, y)).im| < e
    rw [him]
    exact hy.trans_lt hd
  have hc : Continuous (fun x : ℝ => G (z (x, y))) :=
    continuousOn_univ.mp (hG.comp hl.continuousOn hmap)
  have hi := hdom.mono' hc.aestronglyMeasurable (Filter.Eventually.of_forall fun x => hpoint x y hy)
  exact ⟨hi, integral_mono hi.norm hdom fun x => hpoint x y hy⟩

theorem cylinderMultiplier_integrable_horizontal_lines {K : ℝ} (hK : 0 ≤ K) :
    ∃ d > 0, ∀ R ∈ Icc (1 / 2 : ℝ) 2, ∀ e : ℝ, |e| ≤ K → ∀ j : ℕ,
      ∃ M : ℝ, ∀ y : ℝ, |y| ≤ d →
        let F := fun w : ℂ => w ^ j * cylinderMultiplier R e w
        let G := fun x : ℝ => iteratedDeriv (j + 2) F ((x : ℂ) + (y : ℂ) * Complex.I)
        Integrable G ∧ (∫ x : ℝ, ‖G x‖) ≤ M := by
  obtain ⟨ε, hε, hstrip⟩ := cylinderMultiplier_analytic_on_strip
  obtain ⟨S, hS, C, hC, htail⟩ := cylinderMultiplier_weighted_tail hK
  let d := min (ε / 2) 1
  have hd0 : 0 < d := lt_min (by positivity) zero_lt_one
  have hdε : d < ε := (min_le_left _ _).trans_lt (half_lt_self hε)
  refine ⟨d, hd0, fun R hR e he j => ?_⟩
  let F := fun w : ℂ => w ^ j * cylinderMultiplier R e w
  let U := {z : ℂ | |z.im| < ε}
  let B := ((j + 2).factorial : ℝ) * C * 2 ^ j * 4 ^ (j + 2)
  have hU : IsOpen U := isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const
  have hAnalytic : AnalyticOnNhd ℂ F U :=
    (analyticOnNhd_id.pow j).mul (hstrip R hR e)
  have hSmooth : ContDiffOn ℂ (j + 2 : ℕ) F U := hAnalytic.contDiffOn_of_completeSpace
  have hContinuous : ContinuousOn (iteratedDeriv (j + 2) F) U :=
    (hSmooth.continuousOn_iteratedDerivWithin le_rfl hU.uniqueDiffOn).congr
      (fun _ hz => (iteratedDerivWithin_of_isOpen hU hz).symm)
  have hDecay (z : ℂ) (hz : S ≤ |z.re|) (hi : |z.im| ≤ d) :
      ‖iteratedDeriv (j + 2) F z‖ ≤ B / z.re ^ 2 :=
    htail R hR e he j z hz (hi.trans (min_le_right _ _))
  exact uniform_integrable_horizontal_lines hd0.le hdε (one_le_two.trans hS)
    (by dsimp [B]; positivity) hContinuous hDecay

private theorem compact_radial_symbol_bound {ε L : ℝ} (hε : 0 < ε) (hL : 0 ≤ L)
    (hΩ : AnalyticOnNhd ℂ extendedOmega {z : ℂ | |z.im| < ε})
    (hBe : AnalyticOnNhd ℂ extendedBe {z : ℂ | |z.im| < ε}) :
    ∃ B > 0, ∀ z : ℂ, ‖z‖ ≤ L → |z.im| ≤ ε / 2 →
      ‖extendedOmega z‖ ≤ B ∧ ‖extendedBe z‖ ≤ B := by
  let rectangle := Metric.closedBall (0 : ℂ) L ∩ {z : ℂ | |z.im| ≤ ε / 2}
  have hCompact : IsCompact rectangle :=
    (isCompact_closedBall (0 : ℂ) L).inter_right
      (isClosed_le (continuous_abs.comp Complex.continuous_im) continuous_const)
  have h0 : (0 : ℂ) ∈ rectangle := by
    exact ⟨Metric.mem_closedBall_self hL, by simpa using (half_pos hε).le⟩
  have hsub : rectangle ⊆ {z : ℂ | |z.im| < ε} :=
    fun _ hz => hz.2.trans_lt (half_lt_self hε)
  have hcont : ContinuousOn (fun z => ‖extendedOmega z‖ + ‖extendedBe z‖) rectangle :=
    (hΩ.continuousOn.mono hsub).norm.add (hBe.continuousOn.mono hsub).norm
  obtain ⟨z₀, _, hmax⟩ := hCompact.exists_isMaxOn ⟨0, h0⟩ hcont
  let B := ‖extendedOmega z₀‖ + ‖extendedBe z₀‖ + 1
  refine ⟨B, by dsimp [B]; positivity, fun z hz hi => ?_⟩
  have hm : ‖extendedOmega z‖ + ‖extendedBe z‖ ≤
      ‖extendedOmega z₀‖ + ‖extendedBe z₀‖ :=
    hmax ⟨by simpa [Metric.mem_closedBall, dist_eq_norm] using hz, hi⟩
  dsimp [B]
  exact ⟨by linarith [norm_nonneg (extendedBe z)], by linarith [norm_nonneg (extendedOmega z)]⟩

private theorem cylinderMultiplier_compact_bound {K ε L : ℝ} (hK : 0 ≤ K)
    (hε : 0 < ε) (hL : 0 ≤ L)
    (hΩ : AnalyticOnNhd ℂ extendedOmega {z : ℂ | |z.im| < ε})
    (hBe : AnalyticOnNhd ℂ extendedBe {z : ℂ | |z.im| < ε}) :
    ∃ B > 0, ∀ R ∈ Icc (1 / 2 : ℝ) 2, ∀ e : ℝ, |e| ≤ K →
      ∀ z : ℂ, ‖z‖ ≤ L → |z.im| ≤ ε / 4 → ‖cylinderMultiplier R e z‖ ≤ B := by
  obtain ⟨B, hB, hb⟩ := compact_radial_symbol_bound hε
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hL) hΩ hBe
  refine ⟨2 * B + K * (B + 1 / 2), by positivity, ?_⟩
  intro R hR e he z hz hi
  have hR0 : 0 < R := (by norm_num : (0 : ℝ) < 1 / 2).trans_le hR.1
  have hScaledNorm : ‖(R : ℂ) * z‖ ≤ 2 * L := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR0]
    exact mul_le_mul hR.2 hz (norm_nonneg _) (by norm_num)
  have hScaledIm : |((R : ℂ) * z).im| ≤ ε / 2 := by
    rw [Complex.im_ofReal_mul, abs_mul, abs_of_pos hR0]
    calc
      R * |z.im| ≤ 2 * (ε / 4) := mul_le_mul hR.2 hi (abs_nonneg _) (by norm_num)
      _ = ε / 2 := by ring
  obtain ⟨hω, hbe⟩ := hb _ hScaledNorm hScaledIm
  have hInv : ‖(R : ℂ)⁻¹‖ ≤ 2 := by
    rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR0, ← one_div]
    exact (div_le_iff₀ hR0).mpr (by linarith [hR.1])
  have hbe' : ‖extendedBe ((R : ℂ) * z) - 1 / 2‖ ≤ B + 1 / 2 := by
    simpa [norm_div] using (norm_sub_le _ (1 / 2 : ℂ)).trans
      (add_le_add_left hbe ‖(1 / 2 : ℂ)‖)
  unfold cylinderMultiplier
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact add_le_add (mul_le_mul hInv hω (norm_nonneg _) (by norm_num))
    (mul_le_mul he hbe' (norm_nonneg _) hK)

theorem cylinderMultiplier_uniform_integrable_horizontal_lines {K : ℝ} (hK : 0 ≤ K) :
    ∃ d > 0, ∀ j : ℕ, ∃ M : ℝ,
      ∀ R ∈ Icc (1 / 2 : ℝ) 2, ∀ e : ℝ, |e| ≤ K → ∀ y : ℝ, |y| ≤ d →
        let F := fun w : ℂ => w ^ j * cylinderMultiplier R e w
        let G := fun x : ℝ => iteratedDeriv (j + 2) F ((x : ℂ) + (y : ℂ) * Complex.I)
        Integrable G ∧ (∫ x : ℝ, ‖G x‖) ≤ M := by
  obtain ⟨ε, hε, hΩ, hBe⟩ := cylinder_symbols_analytic_on_strip
  obtain ⟨δ, hδ, hstrip⟩ := cylinderMultiplier_analytic_on_strip
  obtain ⟨S, hS, C, hC, htail⟩ := cylinderMultiplier_weighted_tail hK
  let d := min (min (ε / 8) (δ / 4)) 1
  let L := S + 3 * d
  have hd0 : 0 < d := lt_min (lt_min (by positivity) (by positivity)) zero_lt_one
  have hd1 : d ≤ 1 := min_le_right _ _
  have hdε : d ≤ ε / 8 := (min_le_left _ _).trans (min_le_left _ _)
  have hdδ : d ≤ δ / 4 := (min_le_left _ _).trans (min_le_right _ _)
  have hS0 : 0 ≤ S := by linarith
  have hL : 0 ≤ L := by dsimp [L]; linarith
  obtain ⟨B, hB, hb⟩ := cylinderMultiplier_compact_bound hK hε hL hΩ hBe
  refine ⟨d, hd0, fun j => ?_⟩
  let T := ((j + 2).factorial : ℝ) * C * 2 ^ j * 4 ^ (j + 2)
  let P := ((j + 2).factorial : ℝ) * (L ^ j * B) / d ^ (j + 2)
  let E := max (P * (1 + S ^ 2)) (2 * T)
  have hT : 0 ≤ T := by dsimp [T]; positivity
  have hP : 0 ≤ P := by dsimp [P]; positivity
  let line := fun x y : ℝ => (x : ℂ) + (y : ℂ) * Complex.I
  have hre (x y : ℝ) : (line x y).re = x := by simp [line, Complex.mul_re]
  have him (x y : ℝ) : (line x y).im = y := by simp [line, Complex.mul_im]
  have hdom : Integrable (fun x : ℝ => E * (1 + x ^ 2)⁻¹) :=
    integrable_inv_one_add_sq.const_mul E
  refine ⟨∫ x : ℝ, E * (1 + x ^ 2)⁻¹, fun R hR e he y hy => ?_⟩
  let F := fun w : ℂ => w ^ j * cylinderMultiplier R e w
  let U := {z : ℂ | |z.im| < δ}
  have hU : IsOpen U := isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const
  have hAnalytic : AnalyticOnNhd ℂ F U :=
    (analyticOnNhd_id.pow j).mul (hstrip R hR e)
  have hSmooth : ContDiffOn ℂ (j + 2 : ℕ) F U := hAnalytic.contDiffOn_of_completeSpace
  have hContinuous : ContinuousOn (iteratedDeriv (j + 2) F) U :=
    (hSmooth.continuousOn_iteratedDerivWithin le_rfl hU.uniqueDiffOn).congr
      (fun _ hz => (iteratedDerivWithin_of_isOpen hU hz).symm)
  have hcenter (z : ℂ) (hz : |z.re| ≤ S) (hzi : |z.im| ≤ d) :
      ‖iteratedDeriv (j + 2) F z‖ ≤ P := by
    have ht (w : ℂ) (hw : w ∈ Metric.closedBall z d) :
        ‖w‖ ≤ L ∧ |w.im| ≤ 2 * d := by
      have hdist : ‖w - z‖ ≤ d := by simpa only [Metric.mem_closedBall, dist_eq_norm] using hw
      have hre' : |w.re - z.re| ≤ d := by
        simpa only [Complex.sub_re] using (Complex.abs_re_le_norm (w - z)).trans hdist
      have him' : |w.im - z.im| ≤ d := by
        simpa only [Complex.sub_im] using (Complex.abs_im_le_norm (w - z)).trans hdist
      have hre'' : |w.re| ≤ d + S := by
        simpa only [sub_add_cancel] using (abs_add_le (w.re - z.re) z.re).trans
          (add_le_add hre' hz)
      have him'' : |w.im| ≤ 2 * d := by
        have h := (abs_add_le (w.im - z.im) z.im).trans (add_le_add him' hzi)
        rw [sub_add_cancel] at h
        linarith
      refine ⟨(Complex.norm_le_abs_re_add_abs_im w).trans (by dsimp [L]; linarith), him''⟩
    have hsub : Metric.closedBall z d ⊆ U :=
      fun w hw => (ht w hw).2.trans_lt (by linarith)
    have hbound (w : ℂ) (hw : w ∈ Metric.sphere z d) : ‖F w‖ ≤ L ^ j * B := by
      obtain ⟨hn, hi⟩ := ht w (Metric.sphere_subset_closedBall hw)
      have hM := hb R hR e he w hn (hi.trans (by linarith))
      simp only [F, norm_mul, norm_pow]
      exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hn j) hM (norm_nonneg _)
        (pow_nonneg hL j)
    exact Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le _ hd0
      (hAnalytic.differentiableOn.mono (Metric.closure_ball_subset_closedBall.trans hsub)).diffContOnCl
      hbound
  have hpoint (x : ℝ) : ‖iteratedDeriv (j + 2) F (line x y)‖ ≤ E * (1 + x ^ 2)⁻¹ := by
    rw [← div_eq_mul_inv]
    have hden : 0 < 1 + x ^ 2 := by positivity
    by_cases hx : |x| ≤ S
    · have hcenter' := hcenter (line x y) (by simpa only [hre] using hx)
        (by simpa only [him] using hy)
      have hsq : x ^ 2 ≤ S ^ 2 := sq_le_sq.mpr (by simpa only [abs_of_nonneg hS0] using hx)
      refine hcenter'.trans ((le_div_iff₀ hden).mpr ?_)
      exact (mul_le_mul_of_nonneg_left (add_le_add le_rfl hsq) hP).trans (le_max_left _ _)
    · have hxlarge := le_of_lt (lt_of_not_ge hx)
      have ht := htail R hR e he j (line x y) (by simpa only [hre] using hxlarge)
        (by simpa only [him] using hy.trans hd1)
      have hsq : 1 ≤ x ^ 2 := by
        have h := sq_le_sq.mpr (show |(1 : ℝ)| ≤ |x| from
          by simpa using (one_le_two.trans hS).trans hxlarge)
        simpa using h
      have hxsq : 0 < x ^ 2 := zero_lt_one.trans_le hsq
      calc
        ‖iteratedDeriv (j + 2) F (line x y)‖ ≤ T / x ^ 2 := by simpa only [hre] using ht
        _ ≤ (2 * T) / (1 + x ^ 2) := (div_le_div_iff₀ hxsq hden).2 (by
          nlinarith [mul_nonneg hT (sub_nonneg.mpr hsq)])
        _ ≤ E / (1 + x ^ 2) := div_le_div_of_nonneg_right (le_max_right _ _) hden.le
  have hl : Continuous (fun x : ℝ => line x y) := by dsimp [line]; fun_prop
  have hmap : MapsTo (fun x : ℝ => line x y) univ U := by
    intro x _
    change |(line x y).im| < δ
    rw [him]
    exact hy.trans_lt (by linarith)
  have hc : Continuous (fun x : ℝ => iteratedDeriv (j + 2) F (line x y)) :=
    continuousOn_univ.mp (hContinuous.comp hl.continuousOn hmap)
  have hi := hdom.mono' hc.aestronglyMeasurable (Filter.Eventually.of_forall hpoint)
  exact ⟨hi, integral_mono hi.norm hdom hpoint⟩

end DropFormation.Manuscript.AppC.Lemma04Strip
