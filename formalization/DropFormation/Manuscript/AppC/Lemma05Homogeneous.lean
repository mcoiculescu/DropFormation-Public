import DropFormation.Manuscript.AppC.Lemma05HomogeneousHigh
import DropFormation.Manuscript.AppC.Lemma05HomogeneousLow
import DropFormation.Manuscript.AppC.Lemma05InitialDatum
import DropFormation.Manuscript.AppC.Lemma05RealDuhamel

/-!
# Homogeneous propagation of the initial Hölder data in Lemma C.5
-/

namespace DropFormation.Manuscript.AppC.Lemma05Homogeneous

open Filter MeasureTheory Set
open scoped ComplexConjugate ContDiff
open Lemma05HomogeneousHigh Lemma05HomogeneousLow Lemma05InitialDatum Lemma05RealDuhamel
open AppD.Lemma01Convolution Lemma05CylinderKernel Lemma05ForcingInput
open S07.Lemma03DyadicHolder S07.Lemma03LineDyadicHolder

/-- The actual line propagator reconstructed from its low and high blocks. -/
noncomputable def cylindricalWindowHomogeneous (R e scale : ℝ → ℝ) (s t : ℝ) (f : ℝ → ℝ) : ℝ → ℂ :=
  cylindricalWindowLowHomogeneous R e scale s t f +
    cylindricalWindowHighHomogeneous R e scale s t f

/-- The actual homogeneous propagator recovers the initial profile at the diagonal. -/
theorem cylindricalWindowHomogeneous_diagonal (R e scale : ℝ → ℝ) (s : ℝ)
    {f : ℝ → ℝ} {σ H : ℝ} (hσ : 0 < σ) (hH : 0 ≤ H) (hBound : ∀ x, |f x| ≤ H)
    (hHolder : ∀ x y, |f x - f y| ≤ H * |x - y| ^ σ) :
    cylindricalWindowHomogeneous R e scale s s f = fun x => (f x : ℂ) := by
  obtain ⟨_, _, hPoint⟩ := exists_windowInitialRep_reconstruction R e scale s hσ hH hBound hHolder
  let q : ℝ := (2 : ℝ) ^ (-σ)
  let C := highKernelMoment σ * H
  have hC : 0 ≤ C := mul_nonneg (highKernelMoment_nonneg _) hH
  have hq₀ : 0 ≤ q := Real.rpow_nonneg (by norm_num) _
  have hq₁ : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_neg_of_pos hσ)
  have hf := continuous_of_spatialHolder hσ hH hHolder
  funext x
  have hSeries : Summable (fun n => ‖windowInitialRep R e scale s f (n + 1) x‖) := by
    apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _) _
      ((summable_geometric_of_lt_one hq₀ hq₁).mul_left C)
    intro n
    let N : ℝ := (2 : ℝ) ^ n
    have hN : 0 < N := by dsimp only [N]; positivity
    change ‖convolve (cylindricalWindowHighKernel R e scale s s N) (lineHighBlock N f) x‖ ≤ C * q ^ n
    rw [cylindricalWindowHighConvolution_diagonal R e scale s hN hf hBound]
    have hp : N ^ (-σ) = q ^ n := by
      dsimp only [N, q]
      rw [← Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 2), mul_comm (n : ℝ),
        Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2)]
    have hh := norm_lineHighBlock_le_holder (k := 0) hN hσ.le hH (contDiff_zero.mpr hf) hBound
      (by simpa only [iteratedDeriv_zero] using hHolder) x
    simpa only [Nat.cast_zero, zero_add, hp, C, mul_assoc, mul_comm (q ^ n)] using hh
  have hSum : Summable (fun n => windowInitialRep R e scale s f n x) :=
    (summable_nat_add_iff 1).mp hSeries.of_norm
  calc
    _ = ∑' n, windowInitialRep R e scale s f n x := hSum.tsum_eq_zero_add.symm
    _ = _ := hPoint x

/-- The homogeneous propagator preserves the real values of the initial profile. -/
theorem conj_cylindricalWindowHomogeneous {R e scale : ℝ → ℝ} {s t : ℝ}
    (hst : s ≤ t) (hR : ∀ᵐ r ∂volume.restrict (Ioc s t), R r ≠ 0) (f : ℝ → ℝ) (x : ℝ) :
    conj (cylindricalWindowHomogeneous R e scale s t f x) =
      cylindricalWindowHomogeneous R e scale s t f x := by
  have hLow : conj (cylindricalWindowLowHomogeneous R e scale s t f x) =
      cylindricalWindowLowHomogeneous R e scale s t f x :=
    conj_convolve (conj_cylindricalWindowLowKernel hst hR) (conj_lineLowBlock f) x
  have hHigh : conj (cylindricalWindowHighHomogeneous R e scale s t f x) =
      cylindricalWindowHighHomogeneous R e scale s t f x := by
    unfold cylindricalWindowHighHomogeneous
    apply conj_tsum_of_fixed
    intro n
    have hN : 0 < (2 : ℝ) ^ n := by positivity
    exact conj_convolve (conj_cylindricalWindowHighKernel hst hR ((2 : ℝ) ^ n))
      (conj_lineHighBlock f hN) x
  unfold cylindricalWindowHomogeneous
  simp only [Pi.add_apply, map_add, hLow, hHigh]

/-- The homogeneous cylindrical propagator preserves spatial C^(k+σ). -/
theorem cylindricalWindowHomogeneous_real_holder {K lo hi σ : ℝ} (hK : 0 ≤ K)
    (hlo : 0 < lo) (hhi : 0 < hi) (hσ : 0 < σ) (hσ₁ : σ < 1) (k : ℕ) :
    ∃ C > 0, ∀ {R e scale : ℝ → ℝ} {s t : ℝ}, s ≤ t → t - s ≤ 1 →
      Measurable R → Measurable e → Measurable scale →
      (∀ r ∈ Icc s t, R r ∈ Icc (1 / 2 : ℝ) 2 ∧ |e r| ≤ K ∧ scale r ∈ Icc lo hi) →
      ∀ {f : ℝ → ℝ} {H : ℝ}, ContDiff ℝ k f → 0 ≤ H → (∀ x, |f x| ≤ H) →
      (∀ x y, |iteratedDeriv k f x - iteratedDeriv k f y| ≤ H * |x - y| ^ σ) →
      let u := cylindricalWindowHomogeneous R e scale s t f
      let v := fun x => (u x).re
      (∀ x, (v x : ℂ) = u x) ∧ ContDiff ℝ k v ∧
        (∀ j ≤ k, ∀ x, ‖iteratedDeriv j v x‖ ≤ C * H) ∧
        (∀ x y, ‖iteratedDeriv k v x - iteratedDeriv k v y‖ ≤ (C * H) * |x - y| ^ σ) := by
  obtain ⟨C₀, hC₀, hLow⟩ := cylindricalWindowLowHomogeneous_holder hK hlo hhi hσ hσ₁ k
  obtain ⟨C₁, hC₁, hHigh⟩ := cylindricalWindowHighHomogeneous_holder hK hlo hhi hσ hσ₁ k
  refine ⟨C₀ + C₁, add_pos hC₀ hC₁, ?_⟩
  intro R e scale s t hst hLength hR he hScale hParams f H hf hH hBound hHolder
  have hWin : ∀ᵐ r ∂volume.restrict (Ioc s t),
      R r ∈ Icc (1 / 2 : ℝ) 2 ∧ |e r| ≤ K ∧ scale r ∈ Icc lo hi :=
    (ae_restrict_mem measurableSet_Ioc).mono fun r hr => hParams r ⟨hr.1.le, hr.2⟩
  obtain ⟨hLc, hLBound, hLInc⟩ :=
    hLow hst hLength hR he hScale hParams hf.continuous hH hBound
  obtain ⟨hHc, hHBound, hHInc⟩ :=
    hHigh hst hLength hR.aemeasurable he.aemeasurable hScale.aemeasurable hWin hf hH hBound hHolder
  let L := cylindricalWindowLowHomogeneous R e scale s t f
  let G := cylindricalWindowHighHomogeneous R e scale s t f
  let u := cylindricalWindowHomogeneous R e scale s t f
  let v (x : ℝ) := (u x).re
  have hRnz : ∀ᵐ r ∂volume.restrict (Ioc s t), R r ≠ 0 :=
    hWin.mono fun _ h => ((by norm_num : (0 : ℝ) < 1 / 2).trans_le h.1.1).ne'
  have hReal (x : ℝ) : (v x : ℂ) = u x := by
    have hc : conj (u x) = u x := conj_cylindricalWindowHomogeneous hst hRnz f x
    have hI := congrArg Complex.im hc
    simp only [Complex.conj_im] at hI
    have hIm : (u x).im = 0 := by linarith only [hI]
    apply Complex.ext
    · simp only [v, Complex.ofReal_re]
    · rw [Complex.ofReal_im, hIm]
  have hL : ContDiff ℝ k L := hLc.of_le (by simp)
  have hU : ContDiff ℝ k u := hL.add hHc
  have hSum (j : ℕ) (hj : j ≤ k) (x : ℝ) :
      iteratedDeriv j u x = iteratedDeriv j L x + iteratedDeriv j G x :=
    iteratedDeriv_fun_add ((hL.of_le (by exact_mod_cast hj)).contDiffAt)
      ((hHc.of_le (by exact_mod_cast hj)).contDiffAt)
  have hProj (j : ℕ) (hj : j ≤ k) :
      iteratedDeriv j v = fun x => (iteratedDeriv j u x).re := by
    induction j with
    | zero =>
        simp only [iteratedDeriv_zero]
        rfl
    | succ j ih =>
        simp only [iteratedDeriv_succ]
        rw [ih (by omega)]
        funext x
        have hd := hU.differentiable_iteratedDeriv j (by exact_mod_cast Nat.lt_of_succ_le hj) x
        exact (Complex.reCLM.hasFDerivAt.comp_hasDerivAt x hd.hasDerivAt).deriv
  refine ⟨hReal, Complex.reCLM.contDiff.comp hU, ?_, ?_⟩
  · intro j hj x
    rw [hProj j hj, Real.norm_eq_abs]
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [hSum j hj x]
    exact ((norm_add_le _ _).trans
      (add_le_add (hLBound j (hj.trans (Nat.le_succ _)) x) (hHBound j hj x))).trans_eq (by ring)
  · intro x y
    rw [hProj k le_rfl, Real.norm_eq_abs, ← Complex.sub_re]
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [hSum k le_rfl x, hSum k le_rfl y]
    have hEq : (iteratedDeriv k L x + iteratedDeriv k G x) -
        (iteratedDeriv k L y + iteratedDeriv k G y) =
        (iteratedDeriv k L x - iteratedDeriv k L y) +
        (iteratedDeriv k G x - iteratedDeriv k G y) := by ring
    rw [hEq]
    exact ((norm_add_le _ _).trans (add_le_add (hLInc x y) (hHInc x y))).trans_eq (by ring)

end DropFormation.Manuscript.AppC.Lemma05Homogeneous
