import DropFormation.Manuscript.AppC.Lemma04HolderSymbol
import DropFormation.Manuscript.AppC.Lemma05CylinderSymbol
import DropFormation.Manuscript.AppC.Lemma05TimeMultiplier

/-!
# The annular bound for the cylindrical propagator in Lemma C.5

The real part of the actual cylinder symbol differs from its dissipative
principal part by a uniformly bounded term. Integrating the dilated symbol
gives the propagator with the derivative bound used in the time convolution.
-/

namespace DropFormation.Manuscript.AppC.Lemma05CylinderPropagator

open Filter MeasureTheory Set
open Lemma04Strip Lemma04OffZeroKernel Lemma04HolderSymbol
open Lemma05CylinderSymbol Lemma05TimeMultiplier Lemma05TimeConvolution

noncomputable section

/-- On the real axis the leading dissipative term is \(-|k|/2\). -/
theorem cylinderMultiplier_re_le_half_abs_plus {K : ℝ} (hK : 0 ≤ K) :
    ∃ A > 0, ∀ R ∈ Icc (1 / 2 : ℝ) 2, ∀ e : ℝ, |e| ≤ K → ∀ x : ℝ,
      (cylinderMultiplier R e (x : ℂ)).re ≤ A - |x| / 2 := by
  obtain ⟨ρ, hρ, C, hC, hSector⟩ := cylinderMultiplier_sector_bounds hK
  obtain ⟨M, hM, hBound⟩ := cylinderRealSymbol_bounds hK
  let A := M * (1 + ρ) + ρ / 2 + C
  have hρ₀ : 0 < ρ := zero_lt_one.trans_le hρ
  refine ⟨A, by dsimp [A]; positivity, fun R hR e he x => ?_⟩
  by_cases hx : ρ ≤ |x|
  · have hSym : cylinderMultiplier R e (↑|x| : ℂ) = cylinderMultiplier R e (x : ℂ) := by
      by_cases h : 0 ≤ x
      · rw [abs_of_nonneg h]
      · rw [abs_of_neg (lt_of_not_ge h), Complex.ofReal_neg, cylinderMultiplier_neg]
    have hCone : |((↑|x| : ℂ)).arg| ≤ Real.pi / 4 :=
      abs_arg_le_quarter_pi (by simpa only [Complex.ofReal_re] using hρ₀.trans_le hx) (by simp)
    have hTail := (hSector R hR e he).2 (↑|x| : ℂ)
      (by simpa only [Complex.norm_real, Real.norm_eq_abs, abs_abs] using hx) hCone
    have hCast : (1 / 2 : ℂ) * (↑|x| : ℂ) = ((|x| / 2 : ℝ) : ℂ) := by
      push_cast
      ring
    have hRe := (le_abs_self _).trans
      (Complex.abs_re_le_norm (cylinderMultiplier R e (↑|x| : ℂ) + (1 / 2 : ℂ) * ↑|x|))
    rw [hSym, hCast, Complex.add_re, Complex.ofReal_re] at hRe
    rw [hSym, hCast] at hTail
    have hA : C ≤ A := by
      dsimp only [A]
      exact le_add_of_nonneg_left (by positivity)
    linarith only [hRe.trans hTail, hA]
  · have hnorm : ‖cylinderMultiplier R e (x : ℂ)‖ ≤ M * (1 + |x|) := by
      simpa only [cylinderWeighted, pow_zero, one_mul] using (hBound R hR e he x).1
    have hnormρ : ‖cylinderMultiplier R e (x : ℂ)‖ ≤ M * (1 + ρ) :=
      hnorm.trans (mul_le_mul_of_nonneg_left (add_le_add_right (le_of_not_ge hx) _) hM.le)
    have hre := (le_abs_self _).trans (Complex.abs_re_le_norm (cylinderMultiplier R e (x : ℂ)))
    dsimp only [A]
    linarith only [hre.trans hnormρ, le_of_not_ge hx, hC.le]

/-- Uniform growth, damping, and frequency derivative estimates after dilation. -/
theorem uniform_dilatedSymbol_bounds {K lo hi : ℝ} (hK : 0 ≤ K) (hlo : 0 < lo) (hhi : 0 < hi) :
    ∃ A > 0, ∃ c > 0, ∃ D > 0, ∀ R ∈ Icc (1 / 2 : ℝ) 2, ∀ e : ℝ, |e| ≤ K →
      ∀ scale ∈ Icc lo hi, ∀ k : ℝ,
      ‖dilatedSymbol R e scale k‖ ≤ A * (1 + |k|) ∧
      (dilatedSymbol R e scale k).re ≤ A - c * |k| ∧
      ‖dilatedSymbolDerivative R e scale k‖ ≤ D := by
  obtain ⟨B, hB, hRe⟩ := cylinderMultiplier_re_le_half_abs_plus hK
  obtain ⟨M, hM, hBound⟩ := cylinderRealSymbol_bounds hK
  let A := max B (M * (1 + lo⁻¹))
  let c := (2 * hi)⁻¹
  let D := M * lo⁻¹
  have hA : 0 < A := hB.trans_le (le_max_left _ _)
  have hc : 0 < c := inv_pos.mpr (mul_pos zero_lt_two hhi)
  have hD : 0 < D := mul_pos hM (inv_pos.mpr hlo)
  refine ⟨A, hA, c, hc, D, hD, fun R hR e he scale hDilation k => ?_⟩
  have hDilation₀ : 0 < scale := hlo.trans_le hDilation.1
  let x := k / scale
  have hx : |x| = |k| / scale := by simp only [x, abs_div, abs_of_pos hDilation₀]
  have hx₀ : |x| ≤ lo⁻¹ * |k| := by
    rw [hx, ← div_eq_inv_mul]
    exact div_le_div_of_nonneg_left (abs_nonneg _) hlo hDilation.1
  obtain ⟨hN, hDeriv, _⟩ := hBound R hR e he x
  have hNorm : ‖dilatedSymbol R e scale k‖ ≤ M * (1 + |x|) := by
    simpa only [dilatedSymbol, x, cylinderWeighted, pow_zero, one_mul] using hN
  have hMass : |k| ≤ hi * |x| := by
    calc
      |k| = scale * |x| := by rw [hx, mul_div_cancel₀ _ hDilation₀.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_right hDilation.2 (abs_nonneg _)
  have hRate : c * |k| ≤ |x| / 2 := by
    calc
      _ = |k| / (2 * hi) := by dsimp only [c]; rw [div_eq_inv_mul]
      _ ≤ |x| / 2 := (div_le_iff₀ (mul_pos zero_lt_two hhi)).mpr (by nlinarith only [hMass])
  have hDerivEq : deriv (cylinderWeighted R e 0) x = deriv (cylinderMultiplier R e) (x : ℂ) := by
    simpa only [iteratedDeriv_one, pow_zero, one_mul] using
      congrFun (iteratedDeriv_cylinderWeighted hK hR he 0 1) x
  refine ⟨?_, ?_, ?_⟩
  · calc
      _ ≤ M * (1 + |x|) := hNorm
      _ ≤ M * (1 + lo⁻¹ * |k|) := mul_le_mul_of_nonneg_left (add_le_add_right hx₀ _) hM.le
      _ ≤ M * ((1 + lo⁻¹) * (1 + |k|)) :=
        mul_le_mul_of_nonneg_left (by nlinarith only [inv_nonneg.mpr hlo.le, abs_nonneg k]) hM.le
      _ = (M * (1 + lo⁻¹)) * (1 + |k|) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
  · change (cylinderMultiplier R e (x : ℂ)).re ≤ A - c * |k|
    exact (hRe R hR e he x).trans (sub_le_sub (le_max_left _ _) hRate)
  · rw [dilatedSymbolDerivative_eq, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hDilation₀, ← hDerivEq]
    exact mul_le_mul hDeriv (inv_anti₀ hlo hDilation.1) (by positivity) hM.le

/-- The actual Fourier multiplier obtained by integrating the dilated symbol
from the earlier time to the terminal time. -/
def cylindricalWindowPropagator (R e scale : ℝ → ℝ) (s t k : ℝ) : ℂ :=
  Complex.exp (∫ r in s..t, dilatedSymbol (R r) (e r) (scale r) k)

/-- The scalar annular estimate for the actual time-dependent cylinder. -/
theorem cylindricalWindowPropagator_annular_bound {K lo hi : ℝ}
    (hK : 0 ≤ K) (hlo : 0 < lo) (hhi : 0 < hi) :
    ∃ C > 0, ∃ c > 0, ∀ {R e scale : ℝ → ℝ} {s t : ℝ}, s ≤ t → t - s ≤ 1 →
      let μ := volume.restrict (Ioc s t)
      AEMeasurable R μ → AEMeasurable e μ → AEMeasurable scale μ →
      (∀ᵐ r ∂μ, R r ∈ Icc (1 / 2 : ℝ) 2 ∧ |e r| ≤ K ∧ scale r ∈ Icc lo hi) →
      ∀ k N : ℝ, 0 ≤ N → N ≤ |k| →
        ‖cylindricalWindowPropagator R e scale s t k‖ +
          N * ‖deriv (cylindricalWindowPropagator R e scale s t) k‖ ≤
            C * annularTimeWeight c N (t - s) := by
  obtain ⟨A, hA, c, hc, D, _, hBound⟩ := uniform_dilatedSymbol_bounds hK hlo hhi
  let C := Real.exp A * max 1 D
  have hC : 0 < C :=
    mul_pos (Real.exp_pos _) (zero_lt_one.trans_le (le_max_left _ _))
  refine ⟨C, hC, c, hc, ?_⟩
  intro R e scale s t hst hLength
  dsimp only
  intro hR he hDilation hParams k N hN hNk
  let μ := volume.restrict (Ioc s t)
  let a (r k : ℝ) := dilatedSymbol (R r) (e r) (scale r) k
  let a' (r k : ℝ) := dilatedSymbolDerivative (R r) (e r) (scale r) k
  have hLen : μ.real univ = t - s := by
    dsimp only [μ]
    rw [measureReal_restrict_apply_univ, Real.volume_real_Ioc_of_le hst]
  have hb (k : ℝ) : ∃ B, ∀ᵐ r ∂μ, ‖a r k‖ ≤ B :=
    ⟨A * (1 + |k|), hParams.mono fun r hr => (hBound _ hr.1 _ hr.2.1 _ hr.2.2 k).1⟩
  have hd : ∀ᵐ r ∂μ, ∀ k, ‖a' r k‖ ≤ D :=
    hParams.mono fun r hr k => (hBound _ hr.1 _ hr.2.1 _ hr.2.2 k).2.2
  obtain ⟨hInt, hDeriv⟩ := integratedSymbol_hasDerivAt
    (fun k => (aemeasurable_dilatedSymbol hR he hDilation k).aestronglyMeasurable)
    hb (fun k => (aemeasurable_dilatedSymbolDerivative hR he hDilation k).aestronglyMeasurable)
    (Eventually.of_forall fun r k => hasDerivAt_dilatedSymbol (R r) (e r) (scale r) k) hd k
  have hRe : ∀ᵐ r ∂μ, (a r k).re ≤ A - c * |k| :=
    hParams.mono fun r hr => (hBound _ hr.1 _ hr.2.1 _ hr.2.2 k).2.1
  have hEq : cylindricalWindowPropagator R e scale s t = timeMultiplier μ a := by
    funext k
    simp only [cylindricalWindowPropagator, timeMultiplier, integratedSymbol, μ, a,
      intervalIntegral.integral_of_le hst]
  rw [hEq, ← hLen]
  exact norm_timeMultiplier_add_weighted_deriv_le hA.le hc.le hN hNk
    (hLen.trans_le hLength) hInt hRe hDeriv (hd.mono fun _ hr => hr k)

end

end DropFormation.Manuscript.AppC.Lemma05CylinderPropagator
