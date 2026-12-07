import DropFormation.Manuscript.AppC.Lemma05ForcingInput
import DropFormation.Manuscript.AppC.Lemma05LowKernelJets
import DropFormation.Manuscript.S07.Lemma03RealLineSynthesis

/-!
# The homogeneous low-frequency term of Lemma C.5

The fixed low cutoff bounds the initial block in the essential supremum
norm. The enlarged propagator kernel then controls the spatial derivatives
and the Hölder increment of the resulting convolution.
-/

namespace DropFormation.Manuscript.AppC.Lemma05HomogeneousLow

open Filter MeasureTheory Set
open scoped BigOperators ContDiff ENNReal FourierTransform SchwartzMap
open AppD.Lemma01Convolution Lemma04DyadicMultiplier Lemma04LineBernstein
open Lemma05CylinderKernel Lemma05ForcingInput Lemma05LowKernelJets
open S07.Lemma03RealLineSynthesis

noncomputable section

/-- The actual low block of the homogeneous cylindrical propagation. -/
def cylindricalWindowLowHomogeneous (R e scale : ℝ → ℝ) (s t : ℝ)
    (f : ℝ → ℝ) : ℝ → ℂ :=
  convolve (cylindricalWindowLowKernel R e scale s t) (lineLowBlock f)

/-- The fixed low block has uniform derivative and Hölder bounds at each finite order. -/
theorem cylindricalWindowLowHomogeneous_holder {K lo hi σ : ℝ}
    (hK : 0 ≤ K) (hlo : 0 < lo) (hhi : 0 < hi) (hσ : 0 < σ) (hσ₁ : σ < 1)
    (k : ℕ) :
    ∃ C > 0, ∀ {R e scale : ℝ → ℝ} {s t : ℝ}, s ≤ t → t - s ≤ 1 →
      Measurable R → Measurable e → Measurable scale →
      (∀ r ∈ Icc s t, R r ∈ Icc (1 / 2 : ℝ) 2 ∧ |e r| ≤ K ∧ scale r ∈ Icc lo hi) →
      ∀ {f : ℝ → ℝ} {H : ℝ}, Continuous f → 0 ≤ H → (∀ x, |f x| ≤ H) →
      let u := cylindricalWindowLowHomogeneous R e scale s t f
      ContDiff ℝ (⊤ : ℕ∞) u ∧ (∀ j ≤ k + 1, ∀ x, ‖iteratedDeriv j u x‖ ≤ C * H) ∧
        ∀ x y, ‖iteratedDeriv k u x - iteratedDeriv k u y‖ ≤ (C * H) * |x - y| ^ σ := by
  let A (j : ℕ) := Classical.choose (cylindricalWindowLowKernel_jet_bound hK hlo hhi j)
  have hA (j : ℕ) : 0 < A j :=
    (Classical.choose_spec (cylindricalWindowLowKernel_jet_bound hK hlo hhi j)).1
  let B := ∑ j ∈ Finset.range (k + 2), A j
  let L := ∫ y : ℝ, ‖𝓕⁻ (lineLowCutoff : ℝ → ℂ) y‖
  let C := 1 + 2 * B * L
  have hB : 0 ≤ B := Finset.sum_nonneg fun j _ => (hA j).le
  have hL : 0 ≤ L := integral_nonneg fun _ => norm_nonneg _
  have hAB (j : ℕ) (hj : j ≤ k + 1) : A j ≤ B :=
    Finset.single_le_sum (f := A) (fun i _ => (hA i).le)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))
  refine ⟨C, by dsimp only [C]; positivity, ?_⟩
  intro R e scale s t hst hLength hR he hScale hParams f H hf hH hBound
  let K₀ := cylindricalWindowLowKernel R e scale s t
  let u := cylindricalWindowLowHomogeneous R e scale s t f
  let M := L * H
  have hM : 0 ≤ M := mul_nonneg hL hH
  have hParams' : ∀ᵐ r ∂volume.restrict (Ioc s t),
      R r ∈ Icc (1 / 2 : ℝ) 2 ∧ |e r| ≤ K ∧ scale r ∈ Icc lo hi :=
    (ae_restrict_mem measurableSet_Ioc).mono fun r hr => hParams r ⟨hr.1.le, hr.2⟩
  have hKernel (j : ℕ) :=
    (Classical.choose_spec (cylindricalWindowLowKernel_jet_bound hK hlo hhi j)).2
      hst hLength hR.aemeasurable he.aemeasurable hScale.aemeasurable hParams'
  obtain ⟨κ, hκ, _, _, _⟩ := hKernel 0
  obtain ⟨hMem, hNorm, _⟩ := lineLowBlock_bounds hf hH hBound
  let g := hMem.toLp (lineLowBlock f)
  have hConvolution (Q : ℝ → ℂ) : convolve Q g = convolve Q (lineLowBlock f) :=
    convolution_congr (ContinuousLinearMap.mul ℂ ℂ) EventuallyEq.rfl hMem.coeFn_toLp
  have hRep : u = convolve (κ : ℝ → ℂ) g := by
    change convolve K₀ (lineLowBlock f) = convolve (κ : ℝ → ℂ) g
    rw [hConvolution, hκ]
  have hCont : ContDiff ℝ (⊤ : ℕ∞) u := by
    rw [hRep]
    exact contDiff_convolve_schwartz κ g
  have hDiff (j : ℕ) :
      iteratedDeriv j u = convolve (iteratedDeriv j K₀) (lineLowBlock f) := by
    rw [hRep, iteratedDeriv_convolve_schwartz, kernelJet_coe, hκ, hConvolution]
  have hJet (j : ℕ) (hj : j ≤ k + 1) (x : ℝ) : ‖iteratedDeriv j u x‖ ≤ B * M := by
    obtain ⟨_, _, hInt, hKNorm, _⟩ := hKernel j
    rw [hDiff j]
    exact (convolution_exists_and_point_bound hInt hMem x).2.trans
      (mul_le_mul (hKNorm.trans (hAB j hj)) hNorm lpNorm_nonneg hB)
  have hLimit : 2 * (B * M) ≤ C * H := by
    dsimp only [M, C]
    nlinarith only [hH]
  have hDiffTop : Differentiable ℝ (iteratedDeriv k u) :=
    hCont.differentiable_iteratedDeriv k (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top k))
  have hSlope (x : ℝ) : ‖deriv (iteratedDeriv k u) x‖ ≤ (B * M) * 1 := by
    rw [← iteratedDeriv_succ, mul_one]
    exact hJet (k + 1) le_rfl x
  refine ⟨hCont, ?_, ?_⟩
  · intro j hj x
    exact (hJet j hj x).trans ((show B * M ≤ 2 * (B * M) by
      linarith only [mul_nonneg hB hM]).trans hLimit)
  · intro x y
    have hMin : min 1 |x - y| ≤ |x - y| ^ σ := by
      by_cases hxy : |x - y| ≤ 1
      · exact (min_le_right _ _).trans
          (Real.self_le_rpow_of_le_one (abs_nonneg _) hxy hσ₁.le)
      · exact (min_le_left _ _).trans (Real.one_le_rpow (le_of_not_ge hxy) hσ.le)
    calc
      _ ≤ (2 * (B * M)) * min 1 |x - y| := by
        simpa only [one_mul] using norm_sub_le_dyadic_of_jet_and_slope
          (mul_nonneg hB hM) zero_le_one hDiffTop (hJet k (Nat.le_succ k)) hSlope x y
      _ ≤ (2 * (B * M)) * |x - y| ^ σ := mul_le_mul_of_nonneg_left hMin (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_right hLimit (Real.rpow_nonneg (abs_nonneg _) _)

end

end DropFormation.Manuscript.AppC.Lemma05HomogeneousLow
