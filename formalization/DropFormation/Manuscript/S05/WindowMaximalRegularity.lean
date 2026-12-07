import DropFormation.Manuscript.AppC.Lemma05Homogeneous
import DropFormation.Manuscript.S05.WindowTerminalDerivative
import DropFormation.Manuscript.S06.Prop01HolderCalculus

/-!
# The terminal chart estimate from Lemma C.5

The homogeneous term and the forced term in the actual cylinder
representation each have a `C^(1+σ)` bound. Their first derivatives
agree with the corresponding parts of the tenth chart derivative.
-/

namespace DropFormation.Manuscript.S05.WindowMaximalRegularity

open Set
open scoped ContDiff
open AppC.Lemma05Dilation AppC.Lemma05Duhamel AppC.Lemma05Homogeneous AppC.Lemma05RealDuhamel
open S06.Prop01HolderCalculus Theorem02HolderNorm WindowTerminalDerivative

/-- The actual C.5 representation gives the tenth-derivative bound on
the closed terminal chart. The two inputs are the initial-state and
whole-line cutoff-forcing bounds. -/
theorem exists_holderNorm_tenth_of_window_Duhamel {K lo hi σ : ℝ}
    (hK : 0 ≤ K) (hlo : 0 < lo) (hhi : 0 < hi) (hσ : 0 < σ) (hσ₁ : σ < 1) :
    ∃ C > (0 : ℝ), ∀ {b F : ℝ → ℝ → ℝ} {R e ψ : ℝ → ℝ} {M s I H : ℝ},
      s ≤ 0 → -s ≤ 1 → 2 < M → ψ 0 = 1 →
      Measurable R → Measurable e → Measurable (dilation e) →
      (∀ r ∈ Icc s 0, R r ∈ Icc (1 / 2 : ℝ) 2 ∧ |e r| ≤ K ∧ dilation e r ∈ Icc lo hi) →
      ContDiff ℝ 1 (cutoffState ψ e M b s) → 0 ≤ I →
      (∀ x, |cutoffState ψ e M b s x| ≤ I) →
      (∀ x y, |deriv (cutoffState ψ e M b s) x - deriv (cutoffState ψ e M b s) y|
        ≤ I * |x - y| ^ σ) →
      (∀ x, Measurable (fun r => F r x)) → (∀ r, HolderBound univ σ H H (F r)) →
      (∀ x, (cutoffState ψ e M b 0 x : ℂ) =
        cylindricalWindowHomogeneous R e (dilation e) s 0 (cutoffState ψ e M b s) x +
          cylindricalWindowDuhamel R e (dilation e) s 0 F x) →
      holderNorm σ (iteratedDeriv 10 (b 0)) ≤ C * (I + H) := by
  obtain ⟨C₀, hC₀, hInit⟩ := cylindricalWindowHomogeneous_real_holder hK hlo hhi hσ hσ₁ 1
  obtain ⟨C₁, hC₁, hForce⟩ := cylindricalWindowDuhamel_real_holder hK hlo hhi hσ hσ₁
  refine ⟨2 * max C₀ C₁, by positivity, ?_⟩
  intro b F R e ψ M s I H hs hLength hM hψ hR he hScale hWin hDiffI hI hISup hIInc hTime hF hEnd
  have hH : 0 ≤ H := (hF s).bound_nonneg
  have hLength' : 0 - s ≤ 1 := by simpa only [zero_sub] using hLength
  obtain ⟨_, hIDiff, hIVal, hIHolder⟩ := hInit hs hLength' hR he hScale hWin hDiffI hI hISup
    (by simpa only [iteratedDeriv_one] using hIInc)
  obtain ⟨_, hFDiff, hFVal, hFHolder⟩ := hForce hs hLength' hR he hScale hWin hH hTime
    (fun r x => (hF r).abs_le x (mem_univ _))
    (fun r x y => (hF r).abs_sub_le y (mem_univ _) x (mem_univ _))
  have hEnd' : cutoffState ψ e M b 0 = fun x =>
      (cylindricalWindowHomogeneous R e (dilation e) s 0 (cutoffState ψ e M b s) x).re +
        (cylindricalWindowDuhamel R e (dilation e) s 0 F x).re := by
    funext x
    simpa only [Complex.ofReal_re, Complex.add_re] using congrArg Complex.re (hEnd x)
  have hNorm := holderNorm_tenth_of_endpoint_decomposition hM hψ
    (mul_nonneg hC₀.le hI) (mul_nonneg hC₁.le hH) hEnd'
    (hIDiff.differentiable_one) (hFDiff.differentiable_one)
    (by simpa only [iteratedDeriv_one, Real.norm_eq_abs] using hIVal 1 (by decide))
    (by simpa only [iteratedDeriv_one, Real.norm_eq_abs] using hFVal 1 (by decide))
    (by simpa only [iteratedDeriv_one, Real.norm_eq_abs] using hIHolder)
    (by simpa only [Real.norm_eq_abs] using hFHolder)
  refine hNorm.trans ?_
  calc
    _ ≤ 2 * (max C₀ C₁ * I + max C₀ C₁ * H) :=
      mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) hI)
        (mul_le_mul_of_nonneg_right (le_max_right _ _) hH)) (by norm_num)
    _ = _ := by ring

end DropFormation.Manuscript.S05.WindowMaximalRegularity
