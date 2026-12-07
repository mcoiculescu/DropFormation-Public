import DropFormation.Manuscript.AppC.Lemma05Duhamel

/-!
# Reality of the cylindrical Duhamel term

The real-axis cylinder symbol is real and even. Together with the even
cutoffs, this gives real inverse kernels and preserves real forcing
through the temporal integral and dyadic sum.
-/

namespace DropFormation.Manuscript.AppC.Lemma05RealDuhamel

open Filter MeasureTheory Set
open scoped ComplexConjugate ContDiff FourierTransform RealInnerProductSpace
open AppD.Lemma01Convolution Lemma04DyadicMultiplier Lemma04Strip Lemma05CylinderKernel
open Lemma05CylinderPropagator Lemma05CylinderSymbol Lemma05Duhamel Lemma05ForcingInput
open Lemma05HighSynthesis Lemma05LowDuhamel S07.Lemma03DyadicCutoff
open S07.Lemma03DyadicHolder S07.Lemma03LineDyadicHolder

private theorem conj_dilatedSymbol {R : ℝ} (hR : R ≠ 0) (e scale k : ℝ) :
    conj (dilatedSymbol R e scale k) = dilatedSymbol R e scale k := by
  unfold dilatedSymbol
  by_cases h : k / scale = 0
  · rw [h, Complex.ofReal_zero, cylinderMultiplier_zero]
    simp [map_ofNat]
  · rw [cylinderMultiplier_ofReal hR h e, Complex.conj_ofReal]

theorem cylindricalWindowPropagator_even (R e scale : ℝ → ℝ) (s t k : ℝ) :
    cylindricalWindowPropagator R e scale s t (-k) = cylindricalWindowPropagator R e scale s t k := by
  simp only [cylindricalWindowPropagator, dilatedSymbol, neg_div, Complex.ofReal_neg, cylinderMultiplier_neg]

theorem conj_cylindricalWindowPropagator {R e scale : ℝ → ℝ} {s t : ℝ} (hst : s ≤ t)
    (hR : ∀ᵐ r ∂volume.restrict (Ioc s t), R r ≠ 0) (k : ℝ) :
    conj (cylindricalWindowPropagator R e scale s t k) = cylindricalWindowPropagator R e scale s t k := by
  unfold cylindricalWindowPropagator
  rw [← Complex.exp_conj, intervalIntegral.integral_of_le hst, ← integral_conj]
  apply congrArg Complex.exp
  exact integral_congr_ae (hR.mono fun r hr => conj_dilatedSymbol hr (e r) (scale r) k)

private theorem conj_fourierInv {g : ℝ → ℂ} (h : ∀ ξ, conj (g ξ) = g (-ξ)) (x : ℝ) :
    conj (𝓕⁻ g x) = 𝓕⁻ g x := by
  rw [Real.fourierInv_eq', ← integral_conj]
  simp only [smul_eq_mul]
  let F (ξ : ℝ) := Complex.exp ((↑(2 * Real.pi * ⟪ξ, x⟫) : ℂ) * Complex.I) * g ξ
  change (∫ ξ, conj (F ξ)) = ∫ ξ, F ξ
  have hF (ξ : ℝ) : conj (F ξ) = F (-ξ) := by
    unfold F
    rw [map_mul, h ξ, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I, inner_neg_left]
    congr 2
    push_cast
    ring
  simp only [hF, integral_neg_eq_self]

private theorem low_even (ξ : ℝ) : low (-ξ) = low ξ := by
  unfold low
  rw [sub_neg_eq_add, ← sub_eq_add_neg, mul_comm]

private theorem high_even (ξ : ℝ) : high (-ξ) = high ξ := by
  simp only [high, neg_div, low_even]

private theorem enlarged_even (ξ : ℝ) : enlarged (-ξ) = enlarged ξ := by
  simp only [enlarged, neg_neg, add_comm]

/-- Convolution preserves conjugation-fixed values. -/
theorem conj_convolve {K f : ℝ → ℂ}
    (hK : ∀ x, conj (K x) = K x) (hf : ∀ x, conj (f x) = f x) (x : ℝ) :
    conj (convolve K f x) = convolve K f x := by
  change conj (∫ y : ℝ, K y * f (x - y)) = ∫ y : ℝ, K y * f (x - y)
  rw [← integral_conj]
  apply integral_congr_ae
  exact Eventually.of_forall fun y => by
    change conj (K y * f (x - y)) = K y * f (x - y)
    rw [map_mul, hK, hf]

theorem conj_cylindricalWindowLowKernel {R e scale : ℝ → ℝ} {s t : ℝ} (hst : s ≤ t)
    (hR : ∀ᵐ r ∂volume.restrict (Ioc s t), R r ≠ 0) (x : ℝ) :
    conj (cylindricalWindowLowKernel R e scale s t x) = cylindricalWindowLowKernel R e scale s t x := by
  unfold cylindricalWindowLowKernel
  apply conj_fourierInv
  intro ξ
  have hCut : ∀ η : ℝ, lineEnlargedLowCutoff η = (low (η / 2) : ℂ) := fun _ => rfl
  simp only [hCut, map_mul, Complex.conj_ofReal, conj_cylindricalWindowPropagator hst hR,
    neg_div, low_even, mul_neg, cylindricalWindowPropagator_even]

theorem conj_cylindricalWindowHighKernel {R e scale : ℝ → ℝ} {s t : ℝ} (hst : s ≤ t)
    (hR : ∀ᵐ r ∂volume.restrict (Ioc s t), R r ≠ 0) (N x : ℝ) :
    conj (cylindricalWindowHighKernel R e scale s t N x) = cylindricalWindowHighKernel R e scale s t N x := by
  unfold cylindricalWindowHighKernel
  apply conj_fourierInv
  intro ξ
  simp only [map_mul, Complex.conj_ofReal, conj_cylindricalWindowPropagator hst hR,
    neg_div, enlarged_even, mul_neg, cylindricalWindowPropagator_even]

/-- The low dyadic block of a real profile is real. -/
theorem conj_lineLowBlock (f : ℝ → ℝ) (x : ℝ) :
    conj (lineLowBlock f x) = lineLowBlock f x := by
  unfold lineLowBlock
  refine conj_convolve (fun y => conj_fourierInv (fun ξ => ?_) y) (fun y => Complex.conj_ofReal _) x
  change conj ((low (ξ / 1) : ℝ) : ℂ) = (low ((-ξ) / 1) : ℂ)
  simp only [Complex.conj_ofReal, neg_div, low_even]

/-- The high dyadic block of a real profile is real. -/
theorem conj_lineHighBlock (f : ℝ → ℝ) {N : ℝ} (hN : 0 < N) (x : ℝ) :
    conj (lineHighBlock N f x) = lineHighBlock N f x := by
  rw [lineHighBlock_eq_inverseFourier_convolution hN]
  change conj (convolve (𝓕⁻ (fun ξ : ℝ => highSymbol (ξ / N))) (fun y => (f y : ℂ)) x) = _
  refine conj_convolve (fun y => conj_fourierInv (fun ξ => ?_) y) (fun y => Complex.conj_ofReal _) x
  change conj ((high (ξ / N) : ℝ) : ℂ) = (high ((-ξ) / N) : ℂ)
  simp only [Complex.conj_ofReal, neg_div, high_even]

/-- Summing the dyadic blocks preserves reality. -/
theorem conj_tsum_of_fixed {f : ℕ → ℂ} (h : ∀ n, conj (f n) = f n) :
    conj (∑' n, f n) = ∑' n, f n := by
  change Complex.conjLIE.toContinuousLinearEquiv (∑' n, f n) = _
  rw [Complex.conjLIE.toContinuousLinearEquiv.map_tsum]
  exact tsum_congr h

/-- The actual low and high Duhamel terms preserve real values. -/
theorem conj_cylindricalWindowDuhamel {R e scale : ℝ → ℝ} {s t : ℝ} (hst : s ≤ t)
    (hR : ∀ r ∈ Icc s t, R r ≠ 0) (F : ℝ → ℝ → ℝ) (x : ℝ) :
    conj (cylindricalWindowDuhamel R e scale s t F x) = cylindricalWindowDuhamel R e scale s t F x := by
  have hRoc {r : ℝ} (hr : r ∈ Ioc s t) :
      ∀ᵐ q ∂volume.restrict (Ioc r t), R q ≠ 0 :=
    (ae_restrict_mem measurableSet_Ioc).mono fun q hq => hR q ⟨hr.1.le.trans hq.1.le, hq.2⟩
  have hLow : conj (cylindricalWindowLowDuhamel R e scale s t F x) =
      cylindricalWindowLowDuhamel R e scale s t F x := by
    unfold cylindricalWindowLowDuhamel
    rw [intervalIntegral.integral_of_le hst, ← integral_conj]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    exact conj_convolve (conj_cylindricalWindowLowKernel hr.2 (hRoc hr)) (conj_lineLowBlock (F r)) x
  have hHigh : conj (cylindricalWindowHighDuhamel R e scale s t F x) =
      cylindricalWindowHighDuhamel R e scale s t F x := by
    unfold cylindricalWindowHighDuhamel
    apply conj_tsum_of_fixed
    intro n
    rw [intervalIntegral.integral_of_le hst, ← integral_conj]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    have hN : 0 < (2 : ℝ) ^ n := by positivity
    exact conj_convolve (conj_cylindricalWindowHighKernel hr.2 (hRoc hr) ((2 : ℝ) ^ n))
      (conj_lineHighBlock (F r) hN) x
  change conj (cylindricalWindowLowDuhamel R e scale s t F x +
    cylindricalWindowHighDuhamel R e scale s t F x) =
      cylindricalWindowLowDuhamel R e scale s t F x + cylindricalWindowHighDuhamel R e scale s t F x
  rw [map_add, hLow, hHigh]

/-- The real-valued Duhamel term has the same spatial Hölder bound. -/
theorem cylindricalWindowDuhamel_real_holder {K lo hi σ : ℝ}
    (hK : 0 ≤ K) (hlo : 0 < lo) (hhi : 0 < hi) (hσ : 0 < σ) (hσ₁ : σ < 1) :
    ∃ C > 0, ∀ {R e scale : ℝ → ℝ} {s t : ℝ}, s ≤ t → t - s ≤ 1 →
      Measurable R → Measurable e → Measurable scale →
      (∀ r ∈ Icc s t, R r ∈ Icc (1 / 2 : ℝ) 2 ∧ |e r| ≤ K ∧ scale r ∈ Icc lo hi) →
      ∀ {F : ℝ → ℝ → ℝ} {H : ℝ}, 0 ≤ H →
      (∀ x, Measurable (fun r => F r x)) →
      (∀ r x, |F r x| ≤ H) → (∀ r x y, |F r x - F r y| ≤ H * |x - y| ^ σ) →
      let u := cylindricalWindowDuhamel R e scale s t F
      let v := fun x => (u x).re
      (∀ x, (v x : ℂ) = u x) ∧ ContDiff ℝ 1 v ∧
        (∀ j ≤ (1 : ℕ), ∀ x, ‖iteratedDeriv j v x‖ ≤ C * H) ∧
        (∀ x y, ‖deriv v x - deriv v y‖ ≤ (C * H) * |x - y| ^ σ) := by
  obtain ⟨C, hC, hBound⟩ := cylindricalWindowDuhamel_holder hK hlo hhi hσ hσ₁
  refine ⟨C, hC, ?_⟩
  intro R e scale s t hst hLength hR he hScale hParams F H hH hTime hFbound hFHolder
  let u := cylindricalWindowDuhamel R e scale s t F
  let v (x : ℝ) := (u x).re
  obtain ⟨hU, hUNorm, hUInc⟩ := hBound hst hLength hR he hScale hParams hH hTime hFbound hFHolder
  have hRnz (r : ℝ) (hr : r ∈ Icc s t) : R r ≠ 0 :=
    ((by norm_num : (0 : ℝ) < 1 / 2).trans_le (hParams r hr).1.1).ne'
  have hReal (x : ℝ) : (v x : ℂ) = u x := by
    have hc : conj (u x) = u x := conj_cylindricalWindowDuhamel hst hRnz F x
    have hI := congrArg Complex.im hc
    simp only [Complex.conj_im] at hI
    have hIm : (u x).im = 0 := by linarith only [hI]
    apply Complex.ext
    · simp only [v, Complex.ofReal_re]
    · rw [Complex.ofReal_im, hIm]
  have hV : ContDiff ℝ 1 v := Complex.reCLM.contDiff.comp hU
  have hDeriv (x : ℝ) : deriv v x = (deriv u x).re :=
    (Complex.reCLM.hasFDerivAt.comp_hasDerivAt x (hU.differentiable_one x).hasDerivAt).deriv
  refine ⟨hReal, hV, ?_, ?_⟩
  · intro j hj x
    interval_cases j
    · rw [iteratedDeriv_zero, Real.norm_eq_abs]
      exact (Complex.abs_re_le_norm _).trans (by simpa only [iteratedDeriv_zero] using hUNorm 0 (by decide) x)
    · rw [iteratedDeriv_one, hDeriv, Real.norm_eq_abs]
      exact (Complex.abs_re_le_norm _).trans (by simpa only [iteratedDeriv_one] using hUNorm 1 le_rfl x)
  · intro x y
    rw [hDeriv x, hDeriv y, Real.norm_eq_abs, ← Complex.sub_re]
    exact (Complex.abs_re_le_norm _).trans (hUInc x y)

end DropFormation.Manuscript.AppC.Lemma05RealDuhamel
