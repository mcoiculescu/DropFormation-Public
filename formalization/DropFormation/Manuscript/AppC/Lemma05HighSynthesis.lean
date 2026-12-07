import DropFormation.Manuscript.AppC.Lemma05DuhamelJets
import DropFormation.Manuscript.AppC.Lemma05ForcingInput
import DropFormation.Manuscript.S07.Lemma03RealLineSynthesis
import Mathlib.Tactic.IntervalCases

/-!
# Hölder synthesis of the high Duhamel part in Lemma C.5

The high-frequency forcing blocks gain one inverse frequency under time
integration. Their first and second spatial derivative bounds give the
Hölder increments of the summed first derivative.
-/

namespace DropFormation.Manuscript.AppC.Lemma05HighSynthesis

open MeasureTheory Set
open scoped ContDiff ENNReal
open AppD.Lemma01Convolution Lemma05CylinderKernel Lemma05DuhamelJets Lemma05ForcingInput
open S07.Lemma03DyadicHolder S07.Lemma03LineDyadicHolder S07.Lemma03RealLineSynthesis

noncomputable section

/-- The actual high-frequency part of the window Duhamel integral. -/
def cylindricalWindowHighDuhamel (R e scale : ℝ → ℝ) (s t : ℝ) (F : ℝ → ℝ → ℝ) (x : ℝ) : ℂ :=
  ∑' n : ℕ, ∫ r in s..t,
    convolve (cylindricalWindowHighKernel R e scale r t ((2 : ℝ) ^ n)) (lineHighBlock ((2 : ℝ) ^ n) (F r)) x

private theorem synthesize_one_order_gain {σ B : ℝ} (hσ : 0 < σ) (hσ₁ : σ < 1) (hB : 0 ≤ B)
    (u : ℕ → ℝ → ℂ) (hu : ∀ n, ContDiff ℝ 2 (u n))
    (hjet : ∀ j ≤ (2 : ℕ), ∀ n x, ‖iteratedDeriv j (u n) x‖ ≤
      B * ((2 : ℝ) ^ (-σ)) ^ n * (((2 : ℝ) ^ n) ^ j / (2 : ℝ) ^ n)) :
    ContDiff ℝ 1 (fun x => ∑' n, u n x) ∧
      (∀ j ≤ (1 : ℕ), ∀ x : ℝ, ‖iteratedDeriv j (fun y => ∑' n, u n y) x‖ ≤
        (2 * B) * (1 - (2 : ℝ) ^ (-σ))⁻¹) ∧
      ∀ x y : ℝ, ‖iteratedDeriv 1 (fun z => ∑' n, u n z) x -
          iteratedDeriv 1 (fun z => ∑' n, u n z) y‖ ≤
        (2 * B) * (((2 : ℝ) ^ (1 - σ)) / ((2 : ℝ) ^ (1 - σ) - 1) +
          (1 - (2 : ℝ) ^ (-σ))⁻¹) * |x - y| ^ σ := by
  let N (n : ℕ) : ℝ := 2 ^ n
  let q : ℝ := (2 : ℝ) ^ (-σ)
  have hN (n : ℕ) : 0 < N n := by dsimp only [N]; positivity
  have hN₁ (n : ℕ) : 1 ≤ N n := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
  have hq : 0 ≤ q := Real.rpow_nonneg (by norm_num) _
  have hBq (n : ℕ) : 0 ≤ B * q ^ n := mul_nonneg hB (pow_nonneg hq _)
  have hFirst (n : ℕ) (x : ℝ) : ‖iteratedDeriv 1 (u n) x‖ ≤ B * q ^ n := by
    have h := hjet 1 (by decide) n x
    change _ ≤ B * q ^ n * ((N n) ^ (1 : ℕ) / N n) at h
    rwa [pow_one, div_self (hN n).ne', mul_one] at h
  apply holder_tsum_of_dyadic_jets hσ hσ₁ (by positivity : 0 ≤ 2 * B) u (fun n => (hu n).of_le (by norm_num))
  · intro j hj n x
    have hBd : ‖iteratedDeriv j (u n) x‖ ≤ B * q ^ n := by
      interval_cases j
      · have h := hjet 0 (by decide) n x
        change _ ≤ B * q ^ n * ((N n) ^ (0 : ℕ) / N n) at h
        rw [pow_zero] at h
        exact h.trans (mul_le_of_le_one_right (hBq n) ((div_le_iff₀ (hN n)).2 (by simpa using hN₁ n)))
      · exact hFirst n x
    exact hBd.trans (by
      change B * q ^ n ≤ (2 * B) * q ^ n
      nlinarith only [hBq n])
  · intro n x y
    have hg : Differentiable ℝ (iteratedDeriv 1 (u n)) :=
      (hu n).differentiable_iteratedDeriv 1 (by norm_num)
    have hG (x : ℝ) : ‖deriv (iteratedDeriv 1 (u n)) x‖ ≤ (B * q ^ n) * N n := by
      have h := hjet 2 (by decide) n x
      change _ ≤ B * q ^ n * ((N n) ^ (2 : ℕ) / N n) at h
      rw [show (2 : ℕ) = 1 + 1 by rfl, iteratedDeriv_succ, pow_two, mul_div_cancel_right₀ _ (hN n).ne'] at h
      exact h
    have h := norm_sub_le_dyadic_of_jet_and_slope (hBq n) (hN n).le hg (hFirst n) hG x y
    exact h.trans_eq (by dsimp only [N, q]; ring)

/-- The sum of the exact high Duhamel blocks belongs to C^(1+σ) with the stated forcing bound. -/
theorem cylindricalWindowHighDuhamel_holder {K lo hi σ : ℝ}
    (hK : 0 ≤ K) (hlo : 0 < lo) (hhi : 0 < hi) (hσ : 0 < σ) (hσ₁ : σ < 1) :
    ∃ C > 0, ∀ {R e scale : ℝ → ℝ} {s t : ℝ}, s ≤ t → t - s ≤ 1 →
      Measurable R → Measurable e → Measurable scale →
      (∀ r ∈ Icc s t, R r ∈ Icc (1 / 2 : ℝ) 2 ∧ |e r| ≤ K ∧ scale r ∈ Icc lo hi) →
      ∀ {F : ℝ → ℝ → ℝ} {H : ℝ}, 0 ≤ H →
      (∀ x, Measurable (fun r => F r x)) →
      (∀ r x, |F r x| ≤ H) → (∀ r x y, |F r x - F r y| ≤ H * |x - y| ^ σ) →
      let u := cylindricalWindowHighDuhamel R e scale s t F
      ContDiff ℝ 1 u ∧ (∀ j ≤ (1 : ℕ), ∀ x, ‖iteratedDeriv j u x‖ ≤ C * H) ∧
        (∀ x y, ‖deriv u x - deriv u y‖ ≤ (C * H) * |x - y| ^ σ) := by
  obtain ⟨C₀, hC₀, hBound₀⟩ := weighted_highDuhamelDerivative_le hK hlo hhi 0
  obtain ⟨C₁, _, hBound₁⟩ := weighted_highDuhamelDerivative_le hK hlo hhi 1
  obtain ⟨C₂, _, hBound₂⟩ := weighted_highDuhamelDerivative_le hK hlo hhi 2
  let Cmax := max C₀ (max C₁ C₂)
  have hCmax : 0 < Cmax := hC₀.trans_le (le_max_left _ _)
  let P := (1 - (2 : ℝ) ^ (-σ))⁻¹
  let Q := ((2 : ℝ) ^ (1 - σ)) / ((2 : ℝ) ^ (1 - σ) - 1) + P
  let C := 1 + (2 * Cmax * highKernelMoment σ) * (|P| + |Q|)
  have hMoment := highKernelMoment_nonneg σ
  have hC : 0 < C := by dsimp only [C]; positivity
  refine ⟨C, hC, ?_⟩
  intro R e scale s t hst hLength hR he hScale hParams F H hH hTime hFbound hFholder
  let N (n : ℕ) : ℝ := 2 ^ n
  let f (n : ℕ) (r : ℝ) := lineHighBlock (N n) (F r)
  let u (n : ℕ) (x : ℝ) := ∫ r in s..t, convolve (cylindricalWindowHighKernel R e scale r t (N n)) (f n r) x
  let A := highKernelMoment σ * H
  let B := Cmax * A
  have hA : 0 ≤ A := mul_nonneg hMoment hH
  have hB : 0 ≤ B := mul_nonneg hCmax.le hA
  have hN (n : ℕ) : 0 < N n := by dsimp only [N]; positivity
  have hSpace (r : ℝ) : Continuous (F r) := continuous_of_spatialHolder hσ hH (hFholder r)
  have hf (n : ℕ) : Measurable (fun p : ℝ × ℝ => f n p.1 p.2) :=
    measurable_lineHighBlock (N n) hSpace hTime
  have hWeighted (n : ℕ) (r : ℝ) :
      MemLp (f n r) ∞ volume ∧ (N n) ^ σ * lpNorm (f n r) ∞ volume ≤ A :=
    memLp_and_scaled_lpNorm_lineHighBlock (hN n) hσ hH (hFbound r) (hFholder r)
  have hUnweighted (n : ℕ) :
      ∀ r ∈ Ioc s t, MemLp (f n r) ∞ volume ∧ lpNorm (f n r) ∞ volume ≤ A / (N n) ^ σ := by
    intro r _
    obtain ⟨hm, hb⟩ := hWeighted n r
    exact ⟨hm, (le_div_iff₀ (Real.rpow_pos_of_pos (hN n) _)).2 (by simpa only [mul_comm] using hb)⟩
  have hJetRep (n j : ℕ) :
      iteratedDeriv j (u n) = highDuhamelDerivative R e scale s t (N n) (f n) j :=
    iteratedDeriv_highDuhamel hK hlo hhi hR he hScale hst hLength (hN n) hParams (hf n) (hUnweighted n) j
  have hu (n : ℕ) : ContDiff ℝ 2 (u n) := by
    apply contDiff_of_differentiable_iteratedDeriv
    intro j _
    rw [hJetRep n j]
    exact fun x => (hasDerivAt_highDuhamelDerivative hK hlo hhi hR he hScale hst hLength (hN n)
      hParams (hf n) (hUnweighted n) j x).differentiableAt
  have hJet (j : ℕ) (hj : j ≤ 2) (n : ℕ) (x : ℝ) : ‖iteratedDeriv j (u n) x‖ ≤
      B * ((2 : ℝ) ^ (-σ)) ^ n * ((N n) ^ j / N n) := by
    have hBound : (N n) ^ (σ + 1) * ‖iteratedDeriv j (u n) x‖ ≤ Cmax * (N n) ^ j * A := by
      rw [hJetRep n j]
      have hF : ∀ r ∈ Ioc s t, MemLp (f n r) ∞ volume ∧ (N n) ^ σ * lpNorm (f n r) ∞ volume ≤ A :=
        fun r _ => hWeighted n r
      have hCompare {D : ℝ} (hD : D ≤ Cmax) : D * (N n) ^ j * A ≤ Cmax * (N n) ^ j * A :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hD (pow_nonneg (hN n).le _)) hA
      interval_cases j
      · exact (hBound₀ hst hLength (hN n) hA hR he hScale hParams hF x).trans (hCompare (le_max_left _ _))
      · exact (hBound₁ hst hLength (hN n) hA hR he hScale hParams hF x).trans
          (hCompare ((le_max_left C₁ C₂).trans (le_max_right C₀ _)))
      · exact (hBound₂ hst hLength (hN n) hA hR he hScale hParams hF x).trans
          (hCompare ((le_max_right C₁ C₂).trans (le_max_right C₀ _)))
    have hQ : ((2 : ℝ) ^ (-σ)) ^ n = (N n) ^ (-σ) := by
      dsimp only [N]
      rw [← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2),
        ← Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 2), mul_comm]
    calc
      _ ≤ Cmax * (N n) ^ j * A / (N n) ^ (σ + 1) :=
        (le_div_iff₀ (Real.rpow_pos_of_pos (hN n) _)).2 (by simpa only [mul_comm] using hBound)
      _ = _ := by
        rw [hQ, Real.rpow_add (hN n), Real.rpow_one, Real.rpow_neg (hN n).le]
        dsimp only [B]
        field_simp [(hN n).ne', (Real.rpow_pos_of_pos (hN n) σ).ne']
  obtain ⟨hCont, hLow, hHolder⟩ := synthesize_one_order_gain hσ hσ₁ hB u hu hJet
  have hFinalP : (2 * B) * P ≤ C * H := by
    dsimp only [B, A, C]
    nlinarith only [hH, mul_nonneg (mul_nonneg (mul_nonneg hCmax.le hMoment) hH)
      (show 0 ≤ |P| + |Q| - P by linarith [le_abs_self P, abs_nonneg Q])]
  have hFinalQ : (2 * B) * Q ≤ C * H := by
    dsimp only [B, A, C]
    nlinarith only [hH, mul_nonneg (mul_nonneg (mul_nonneg hCmax.le hMoment) hH)
      (show 0 ≤ |P| + |Q| - Q by linarith [le_abs_self Q, abs_nonneg P])]
  refine ⟨hCont, fun j hj x => (hLow j hj x).trans hFinalP, fun x y => ?_⟩
  have h := (hHolder x y).trans (mul_le_mul_of_nonneg_right hFinalQ (Real.rpow_nonneg (abs_nonneg _) _))
  simpa only [iteratedDeriv_one, cylindricalWindowHighDuhamel, u, f, N] using! h

end

end DropFormation.Manuscript.AppC.Lemma05HighSynthesis
