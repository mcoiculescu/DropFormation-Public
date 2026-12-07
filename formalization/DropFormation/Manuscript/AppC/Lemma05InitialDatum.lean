import DropFormation.Manuscript.AppC.Lemma04HolderInput
import DropFormation.Manuscript.AppC.Lemma04LineBernstein
import DropFormation.Manuscript.AppC.Lemma04LineReconstruction
import DropFormation.Manuscript.AppC.Lemma05ForcingInput

/-!
# Initial datum of the moving-window evolution

On the diagonal, the cylinder propagator has multiplier one. Its enlarged
kernels fix each of the physical dyadic blocks. The uniformly summable
blocks of a bounded Hölder profile then reconstruct its initial distribution
and its pointwise values.
-/

namespace DropFormation.Manuscript.AppC.Lemma05InitialDatum

open Filter MeasureTheory
open scoped ContDiff Convolution ENNReal FourierTransform SchwartzMap
open Lemma04DyadicMultiplier Lemma04HolderInput Lemma04LineBernstein
  Lemma04LineReconstruction Lemma05CylinderKernel Lemma05CylinderPropagator Lemma05ForcingInput
open AppD.Lemma01Convolution S07.Lemma03DyadicCutoff S07.Lemma03DyadicHolder
  S07.Lemma03LineDyadicHolder

noncomputable section

@[simp]
theorem cylindricalWindowPropagator_apply_diagonal (R e scale : ℝ → ℝ) (s k : ℝ) :
    cylindricalWindowPropagator R e scale s s k = 1 := by
  rw [cylindricalWindowPropagator, intervalIntegral.integral_same, Complex.exp_zero]

theorem cylindricalWindowPropagator_diagonal (R e scale : ℝ → ℝ) (s : ℝ) :
    cylindricalWindowPropagator R e scale s s = 1 := by
  funext k
  exact cylindricalWindowPropagator_apply_diagonal R e scale s k

theorem cylindricalWindowLowKernel_diagonal (R e scale : ℝ → ℝ) (s : ℝ) :
    cylindricalWindowLowKernel R e scale s s = 𝓕⁻ (lineEnlargedLowCutoff : ℝ → ℂ) := by
  unfold cylindricalWindowLowKernel
  apply congrArg (fun q : ℝ → ℂ => 𝓕⁻ q)
  funext ξ
  rw [cylindricalWindowPropagator_apply_diagonal, mul_one]

theorem cylindricalWindowHighKernel_diagonal (R e scale : ℝ → ℝ) (s : ℝ)
    {N : ℝ} (hN : 0 < N) :
    cylindricalWindowHighKernel R e scale s s N =
      𝓕⁻ (lineEnlargedHighCutoff N hN : ℝ → ℂ) := by
  unfold cylindricalWindowHighKernel
  apply congrArg (fun q : ℝ → ℂ => 𝓕⁻ q)
  funext ξ
  change (enlarged (ξ / N) : ℂ) *
    cylindricalWindowPropagator R e scale s s (2 * Real.pi * ξ) = (enlarged (ξ / N) : ℂ)
  rw [cylindricalWindowPropagator_apply_diagonal, mul_one]

private theorem inverseCutoff_integrable (q : 𝓢(ℝ, ℂ)) :
    Integrable (𝓕⁻ (q : ℝ → ℂ)) volume := by
  rw [← SchwartzMap.fourierInv_coe]
  exact (𝓕⁻ q).integrable

/-- The bounded-function block obtained by the specified line cutoff. -/
def initialCutoffBlock (b : 𝓢(ℝ, ℂ)) (g : LInf) : LInf :=
  convolveToLp (𝓕⁻ (b : ℝ → ℂ)) (inverseCutoff_integrable b) g

theorem lineMultiplier_eq_initialCutoffBlock (b : 𝓢(ℝ, ℂ)) (g : LInf) :
    lineMultiplier (b : ℝ → ℂ) (Lp.toTemperedDistribution g) =
      Lp.toTemperedDistribution (initialCutoffBlock b g) :=
  lineMultiplier_schwartz_eq_convolution b g

private theorem lowCutoff_mul_enlarged :
    (lineLowCutoff : ℝ → ℂ) * (lineEnlargedLowCutoff : ℝ → ℂ) = (lineLowCutoff : ℝ → ℂ) := by
  funext ξ
  change (low (ξ / 1) : ℂ) * (low (ξ / 2) : ℂ) = (low (ξ / 1) : ℂ)
  rw [div_one, mul_comm]
  simpa only [mul_one, one_mul] using low_block_enlargement_product (fun _ => 1) ξ

private theorem highCutoff_mul_enlarged {N : ℝ} (hN : 0 < N) :
    (lineHighCutoff N hN : ℝ → ℂ) * (lineEnlargedHighCutoff N hN : ℝ → ℂ) =
      (lineHighCutoff N hN : ℝ → ℂ) := by
  funext ξ
  change (high (ξ / N) : ℂ) * (enlarged (ξ / N) : ℂ) = (high (ξ / N) : ℂ)
  rw [mul_comm]
  simpa only [mul_one, one_mul] using high_block_enlargement_product (fun _ => 1) N ξ

private theorem lineMultiplier_eq_after_enlargement {b q : 𝓢(ℝ, ℂ)}
    (h : (b : ℝ → ℂ) * (q : ℝ → ℂ) = (b : ℝ → ℂ)) (g : LInf) :
    lineMultiplier (q : ℝ → ℂ) (Lp.toTemperedDistribution (initialCutoffBlock b g)) =
      lineMultiplier (b : ℝ → ℂ) (Lp.toTemperedDistribution g) := by
  rw [← lineMultiplier_eq_initialCutoffBlock, lineMultiplier_compose
    b.hasTemperateGrowth q.hasTemperateGrowth, h]

theorem lineMultiplier_enlargedLow_initialBlock (g : LInf) :
    lineMultiplier (lineEnlargedLowCutoff : ℝ → ℂ)
        (Lp.toTemperedDistribution (initialCutoffBlock lineLowCutoff g)) =
      lineMultiplier (lineLowCutoff : ℝ → ℂ) (Lp.toTemperedDistribution g) :=
  lineMultiplier_eq_after_enlargement lowCutoff_mul_enlarged g

theorem lineMultiplier_enlargedHigh_initialBlock (g : LInf) {N : ℝ} (hN : 0 < N) :
    lineMultiplier (lineEnlargedHighCutoff N hN : ℝ → ℂ)
        (Lp.toTemperedDistribution (initialCutoffBlock (lineHighCutoff N hN) g)) =
      lineMultiplier (lineHighCutoff N hN : ℝ → ℂ) (Lp.toTemperedDistribution g) :=
  lineMultiplier_eq_after_enlargement (highCutoff_mul_enlarged hN) g

private theorem initialCutoffBlock_low_ae {f : ℝ → ℝ} {H : ℝ} (hf : Continuous f)
    (hbound : ∀ x, |f x| ≤ H) :
    ⇑(initialCutoffBlock lineLowCutoff (realProfileLInf hf hbound)) =ᵐ[volume] lineLowBlock f := by
  let K := 𝓕⁻ (lineLowCutoff : ℝ → ℂ)
  have hconv : convolve K (realProfileLInf hf hbound) = lineLowBlock f :=
    convolution_congr (ContinuousLinearMap.mul ℂ ℂ) EventuallyEq.rfl (realProfileLInf_ae hf hbound)
  exact (coeFn_convolveToLp K (inverseCutoff_integrable lineLowCutoff)
    (realProfileLInf hf hbound)).trans (Eventually.of_forall (congrFun hconv))

private theorem convolve_enlarged_eq_of_cutoff_rep {b q : 𝓢(ℝ, ℂ)} {g : LInf} {v : ℝ → ℂ}
    (h : (b : ℝ → ℂ) * (q : ℝ → ℂ) = (b : ℝ → ℂ)) (hv : Continuous v)
    (hrep : ⇑(initialCutoffBlock b g) =ᵐ[volume] v) :
    convolve (𝓕⁻ (q : ℝ → ℂ)) v = v := by
  let w := initialCutoffBlock b g
  have hfixed : lineMultiplier (q : ℝ → ℂ) (Lp.toTemperedDistribution w) =
      Lp.toTemperedDistribution w :=
    (lineMultiplier_eq_after_enlargement h g).trans (lineMultiplier_eq_initialCutoffBlock b g)
  have hs := ae_eq_smoothKernelRep_of_lineMultiplier_fixed q w hfixed
  have hconv : smoothKernelRep q w = convolve (𝓕⁻ (q : ℝ → ℂ)) v := by
    rw [smoothKernelRep, SchwartzMap.fourierInv_coe]
    exact convolution_congr (ContinuousLinearMap.mul ℂ ℂ) EventuallyEq.rfl hrep
  have hcont : Continuous (smoothKernelRep q w) := (contDiff_convolve_schwartz _ _).continuous
  exact hconv.symm.trans (Measure.eq_of_ae_eq (hs.symm.trans hrep) hcont hv)

/-- At the initial time the enlarged low kernel fixes the actual low block. -/
theorem cylindricalWindowLowConvolution_diagonal (R e scale : ℝ → ℝ) (s : ℝ)
    {f : ℝ → ℝ} {H : ℝ} (hf : Continuous f) (hbound : ∀ x, |f x| ≤ H) :
    convolve (cylindricalWindowLowKernel R e scale s s) (lineLowBlock f) = lineLowBlock f := by
  rw [cylindricalWindowLowKernel_diagonal]
  exact convolve_enlarged_eq_of_cutoff_rep (b := lineLowCutoff) (q := lineEnlargedLowCutoff)
    lowCutoff_mul_enlarged
    (continuous_lineLowBlock hf hbound) (initialCutoffBlock_low_ae hf hbound)

/-- At the initial time the enlarged high kernel fixes the normalized line block. -/
theorem cylindricalWindowHighConvolution_diagonal (R e scale : ℝ → ℝ) (s : ℝ)
    {f : ℝ → ℝ} {N H : ℝ} (hN : 0 < N) (hf : Continuous f) (hbound : ∀ x, |f x| ≤ H) :
    convolve (cylindricalWindowHighKernel R e scale s s N) (lineHighBlock N f) =
      lineHighBlock N f := by
  rw [cylindricalWindowHighKernel_diagonal R e scale s hN]
  exact convolve_enlarged_eq_of_cutoff_rep
    (b := lineHighCutoff N hN) (q := lineEnlargedHighCutoff N hN) (highCutoff_mul_enlarged hN)
    (continuous_lineHighBlock hN hf hbound) (realProfileHighBlock_ae hN hf hbound)

/-- The actual window kernels applied on the diagonal to the actual C.4 blocks. -/
def windowInitialRep (R e scale : ℝ → ℝ) (s : ℝ) (f : ℝ → ℝ) : ℕ → ℝ → ℂ
  | 0 => convolve (cylindricalWindowLowKernel R e scale s s) (lineLowBlock f)
  | n + 1 => convolve (cylindricalWindowHighKernel R e scale s s ((2 : ℝ) ^ n))
      (lineHighBlock ((2 : ℝ) ^ n) f)

/-- The diagonal convolution series gives the original initial datum, both as
a tempered distribution and pointwise on the line. -/
theorem exists_windowInitialRep_reconstruction (R e scale : ℝ → ℝ) (s : ℝ)
    {f : ℝ → ℝ} {σ H : ℝ} (hσ : 0 < σ) (hH : 0 ≤ H) (hbound : ∀ x, |f x| ≤ H)
    (hHolder : ∀ x y, |f x - f y| ≤ H * |x - y| ^ σ) :
    let hf := continuous_of_spatialHolder hσ hH hHolder
    ∃ hmem : MemLp (fun x => ∑' n, windowInitialRep R e scale s f n x) ∞ volume,
      Lp.toTemperedDistribution (hmem.toLp (fun x => ∑' n, windowInitialRep R e scale s f n x)) =
        Lp.toTemperedDistribution (realProfileLInf hf hbound) ∧
      ∀ x, (∑' n, windowInitialRep R e scale s f n x) = (f x : ℂ) := by
  let hf := continuous_of_spatialHolder hσ hH hHolder
  let g := realProfileLInf hf hbound
  let u := windowInitialRep R e scale s f
  let q : ℝ := (2 : ℝ) ^ (-σ)
  let W : ℕ → ℝ
    | 0 => (∫ x : ℝ, ‖𝓕⁻ (lineLowCutoff : ℝ → ℂ) x‖) * H
    | n + 1 => (highKernelMoment σ * H) * q ^ n
  change ∃ hmem : MemLp (fun x => ∑' n, u n x) ∞ volume,
    Lp.toTemperedDistribution (hmem.toLp (fun x => ∑' n, u n x)) = Lp.toTemperedDistribution g ∧
    ∀ x, (∑' n, u n x) = (f x : ℂ)
  have hq₀ : 0 ≤ q := Real.rpow_nonneg (by norm_num) _
  have hq₁ : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_neg_of_pos hσ)
  have hW : Summable W :=
    (summable_nat_add_iff 1).mp
      ((summable_geometric_of_lt_one hq₀ hq₁).mul_left (highKernelMoment σ * H))
  have huLow : u 0 = lineLowBlock f := cylindricalWindowLowConvolution_diagonal R e scale s hf hbound
  have huHigh (n : ℕ) : u (n + 1) = lineHighBlock ((2 : ℝ) ^ n) f :=
    cylindricalWindowHighConvolution_diagonal R e scale s (N := (2 : ℝ) ^ n)
      (by positivity) hf hbound
  have hu (n : ℕ) : Continuous (u n) := by
    cases n with
    | zero => rw [huLow]; exact continuous_lineLowBlock hf hbound
    | succ n =>
      rw [huHigh]
      exact continuous_lineHighBlock (N := (2 : ℝ) ^ n) (by positivity) hf hbound
  have hRep (n : ℕ) : ⇑(initialCutoffBlock (lineDyadicCutoff n) g) =ᵐ[volume] u n := by
    cases n with
    | zero => rw [huLow]; exact initialCutoffBlock_low_ae hf hbound
    | succ n =>
      rw [huHigh]
      exact realProfileHighBlock_ae (N := (2 : ℝ) ^ n) (by positivity) hf hbound
  have hsup (n : ℕ) (x : ℝ) : ‖u n x‖ ≤ W n := by
    cases n with
    | zero =>
      rw [huLow]
      exact (lineLowBlock_bounds hf hH hbound).2.2 x
    | succ n =>
      rw [huHigh]
      have hP : ((2 : ℝ) ^ n) ^ (-σ) = q ^ n := by
        calc
          _ = (2 : ℝ) ^ ((n : ℝ) * (-σ)) := by
            rw [Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast]
          _ = _ := by
            rw [mul_comm (n : ℝ), Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast]
      have h0 : ∀ x y, |iteratedDeriv 0 f x - iteratedDeriv 0 f y| ≤ H * |x - y| ^ σ := by
        simpa only [iteratedDeriv_zero] using hHolder
      have hh := norm_lineHighBlock_le_holder (k := 0) (N := (2 : ℝ) ^ n)
        (by positivity) hσ.le hH (contDiff_zero.mpr hf) hbound h0 x
      calc
        _ ≤ ((2 : ℝ) ^ n) ^ (-σ) * highKernelMoment σ * H := by
          simpa only [Nat.cast_zero, zero_add] using hh
        _ = W (n + 1) := by
          change ((2 : ℝ) ^ n) ^ (-σ) * highKernelMoment σ * H =
            highKernelMoment σ * H * q ^ n
          rw [hP]
          ring
  obtain ⟨hmem, hdist⟩ := exists_memLp_tsum_eq_lineDyadic_reconstruction
    (Lp.toTemperedDistribution g) (fun n => initialCutoffBlock (lineDyadicCutoff n) g) u
    hu hW hsup hRep (fun n => lineMultiplier_eq_initialCutoffBlock (lineDyadicCutoff n) g)
  have hclass : hmem.toLp (fun x => ∑' n, u n x) = g :=
    LinearMap.ker_eq_bot.mp
      (Lp.ker_toTemperedDistributionCLM_eq_bot (F := ℂ)
        (μ := (volume : Measure ℝ)) (p := ∞)) hdist
  have hAE := hmem.coeFn_toLp
  rw [hclass] at hAE
  have hpoint := Measure.eq_of_ae_eq
    (hAE.symm.trans (realProfileLInf_ae hf hbound))
    (continuous_tsum hu hW hsup) (Complex.continuous_ofReal.comp hf)
  exact ⟨hmem, hdist, congrFun hpoint⟩

end

end DropFormation.Manuscript.AppC.Lemma05InitialDatum
