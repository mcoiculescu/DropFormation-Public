import DropFormation.Manuscript.AppC.Lemma04HolderInput
import DropFormation.Manuscript.AppC.Lemma05KernelJets
import DropFormation.Manuscript.S07.Lemma03RealLineSynthesis

/-!
# Hölder preservation for the homogeneous high-frequency evolution

The initial profile supplies the exact weighted bound for its physical
line blocks. The propagator controls their derivatives uniformly on the
time window, and their summed jets recover the bounded Hölder norm.
-/

namespace DropFormation.Manuscript.AppC.Lemma05HomogeneousHigh

open Filter MeasureTheory Set
open scoped BigOperators ContDiff Convolution ENNReal FourierTransform SchwartzMap
open AppD.Lemma01Convolution
open Lemma04DyadicMultiplier Lemma04HolderInput Lemma04LineBernstein Lemma05CylinderKernel
  Lemma05KernelJets
open S07.Lemma03DyadicHolder S07.Lemma03LineDyadicHolder S07.Lemma03RealLineSynthesis

noncomputable section

/-- The high-frequency homogeneous evolution of a real initial profile. -/
def cylindricalWindowHighHomogeneous (R e scale : ℝ → ℝ) (s t : ℝ)
    (f : ℝ → ℝ) (x : ℝ) : ℂ :=
  ∑' n : ℕ, convolve (cylindricalWindowHighKernel R e scale s t ((2 : ℝ) ^ n))
    (lineHighBlock ((2 : ℝ) ^ n) f) x

set_option maxHeartbeats 1000000 in
/-- The homogeneous high part preserves the bounded Hölder estimate of the
initial profile, including orders σ and 1 + σ from the moving-window lemma. -/
theorem cylindricalWindowHighHomogeneous_holder {K lo hi σ : ℝ}
    (hK : 0 ≤ K) (hlo : 0 < lo) (hhi : 0 < hi) (hσ : 0 < σ) (hσ₁ : σ < 1) (k : ℕ) :
    ∃ C > 0, ∀ {R e scale : ℝ → ℝ} {s t : ℝ}, s ≤ t → t - s ≤ 1 →
      let μ := volume.restrict (Ioc s t)
      AEMeasurable R μ → AEMeasurable e μ → AEMeasurable scale μ →
      (∀ᵐ r ∂μ, R r ∈ Icc (1 / 2 : ℝ) 2 ∧ |e r| ≤ K ∧ scale r ∈ Icc lo hi) →
      ∀ {f : ℝ → ℝ} {H : ℝ}, ContDiff ℝ k f → 0 ≤ H → (∀ x, |f x| ≤ H) →
      (∀ x y, |iteratedDeriv k f x - iteratedDeriv k f y| ≤ H * |x - y| ^ σ) →
      let u := cylindricalWindowHighHomogeneous R e scale s t f
      ContDiff ℝ k u ∧
        (∀ j ≤ k, ∀ x, ‖iteratedDeriv j u x‖ ≤ C * H) ∧
        (∀ x y, ‖iteratedDeriv k u x - iteratedDeriv k u y‖ ≤ (C * H) * |x - y| ^ σ) := by
  let Cj (j : ℕ) := Classical.choose (cylindricalWindowHighConvolution_jet_le hK hlo hhi j)
  have hCj (j : ℕ) : 0 < Cj j :=
    (Classical.choose_spec (cylindricalWindowHighConvolution_jet_le hK hlo hhi j)).1
  let hJet (j : ℕ) {R e scale : ℝ → ℝ} {s t : ℝ} :=
    (Classical.choose_spec (cylindricalWindowHighConvolution_jet_le hK hlo hhi j)).2
      (R := R) (e := e) (scale := scale) (s := s) (t := t)
  obtain ⟨_, _, _, _, hKernel⟩ := cylindricalWindowHighKernel_jet_bound hK hlo hhi 0
  let M : ℝ := 1 + ∑ j ∈ Finset.range (k + 2), Cj j
  have hM : 0 < M := by
    dsimp only [M]
    exact add_pos_of_pos_of_nonneg one_pos (Finset.sum_nonneg fun j _ => (hCj j).le)
  have hMj (j : ℕ) (hj : j ≤ k + 1) : Cj j ≤ M := by
    have hs := Finset.single_le_sum (f := Cj) (fun i _ => (hCj i).le)
      (Finset.mem_range.mpr (show j < k + 2 by omega))
    exact hs.trans (le_add_of_nonneg_left zero_le_one)
  let q : ℝ := (2 : ℝ) ^ (-σ)
  let P : ℝ := (1 - q)⁻¹
  let Q : ℝ := ((2 : ℝ) ^ (1 - σ)) / ((2 : ℝ) ^ (1 - σ) - 1) + P
  let A : ℝ := highKernelMoment ((k : ℝ) + σ)
  let C : ℝ := 1 + (2 * M * A) * (P + Q)
  have hq₀ : 0 ≤ q := Real.rpow_nonneg (by norm_num) _
  have hq₁ : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_neg_of_pos hσ)
  have hP : 0 ≤ P := inv_nonneg.mpr (sub_nonneg.mpr hq₁.le)
  have hRpow : 1 < (2 : ℝ) ^ (1 - σ) := Real.one_lt_rpow (by norm_num) (sub_pos.mpr hσ₁)
  have hQ : 0 ≤ Q :=
    add_nonneg (div_nonneg (zero_le_one.trans hRpow.le) (sub_nonneg.mpr hRpow.le)) hP
  have hA : 0 ≤ A := highKernelMoment_nonneg _
  have hC : 0 < C :=
    add_pos_of_pos_of_nonneg one_pos
      (mul_nonneg (mul_nonneg (mul_nonneg zero_le_two hM.le) hA) (add_nonneg hP hQ))
  refine ⟨C, hC, ?_⟩
  intro R e scale s t hst hLag
  dsimp only
  intro hR he hScale hParams f H hf hH hbound hholder
  let N (n : ℕ) : ℝ := (2 : ℝ) ^ n
  have hN (n : ℕ) : 0 < N n := by dsimp only [N]; positivity
  let b (n : ℕ) : 𝓢(ℝ, ℂ) := lineHighCutoff (N n) (hN n)
  let g (n : ℕ) : LInf := convolveLInf (𝓕⁻ (b n : ℝ → ℂ))
    (by rw [← SchwartzMap.fourierInv_coe]; exact (𝓕⁻ (b n)).integrable)
    (realProfileLInf hf.continuous hbound)
  let v (n : ℕ) := lineHighBlock (N n) f
  let u (n : ℕ) := convolve (cylindricalWindowHighKernel R e scale s t (N n)) (v n)
  let B : ℝ := M * (A * H)
  have hB : 0 ≤ B := mul_nonneg hM.le (mul_nonneg hA hH)
  have hRep (n : ℕ) : ⇑(g n) =ᵐ[volume] v n :=
    realProfileHighBlock_ae (hN n) hf.continuous hbound
  have hMem (n : ℕ) : MemLp (v n) ∞ volume := (Lp.memLp (g n)).ae_eq (hRep n)
  have hNorm (n : ℕ) : lpNorm (v n) ∞ volume ≤ (N n) ^ (-((k : ℝ) + σ)) * A * H := by
    rw [← toReal_eLpNorm (hMem n).aestronglyMeasurable, ← eLpNorm_congr_ae (hRep n),
      ← Lp.norm_def (g n)]
    exact norm_realProfileHighBlock_le (hN n) hσ.le hH hf hbound hholder
  have hsmooth (n : ℕ) : ContDiff ℝ ∞ (u n) := by
    obtain ⟨κ, hκ, _, _, _⟩ := hKernel hst hLag hR he hScale hParams (N n) (hN n)
    have hEq : convolve (κ : ℝ → ℂ) (g n) = u n := by
      rw [hκ]
      exact convolution_congr (ContinuousLinearMap.mul ℂ ℂ) EventuallyEq.rfl (hRep n)
    rw [← hEq]
    exact contDiff_convolve_schwartz κ (g n)
  have hraw (j : ℕ) (hj : j ≤ k + 1) (n : ℕ) (x : ℝ) :
      ‖iteratedDeriv j (u n) x‖ ≤ B * (N n) ^ ((j : ℝ) - ((k : ℝ) + σ)) := by
    calc
      _ ≤ Cj j * (N n) ^ j * lpNorm (v n) ∞ volume :=
        hJet j hst hLag hR he hScale hParams (hMem n) (N n) (hN n) x
      _ ≤ M * (N n) ^ j * ((N n) ^ (-((k : ℝ) + σ)) * A * H) :=
        mul_le_mul (mul_le_mul_of_nonneg_right (hMj j hj) (pow_nonneg (hN n).le j))
          (hNorm n) lpNorm_nonneg (mul_nonneg hM.le (pow_nonneg (hN n).le j))
      _ = B * ((N n) ^ j * (N n) ^ (-((k : ℝ) + σ))) := by
        dsimp only [B]
        ring
      _ = _ := by rw [← Real.rpow_natCast (N n) j, ← Real.rpow_add (hN n), sub_eq_add_neg]
  have hq (n : ℕ) : (N n) ^ (-σ) = q ^ n := by
    dsimp only [N, q]
    rw [← Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 2), mul_comm (n : ℝ),
      Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2)]
  have hjet (j : ℕ) (hj : j ≤ k) (n : ℕ) (x : ℝ) :
      ‖iteratedDeriv j (u n) x‖ ≤ B * q ^ n := by
    rw [← hq n]
    have hN₁ : 1 ≤ N n := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
    have hjR : (j : ℝ) ≤ (k : ℝ) := by exact_mod_cast hj
    exact (hraw j (Nat.le_succ_of_le hj) n x).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hN₁ (by linarith only [hjR])) hB)
  have hslope (n : ℕ) (x : ℝ) :
      ‖deriv (iteratedDeriv k (u n)) x‖ ≤ (B * q ^ n) * N n := by
    rw [← iteratedDeriv_succ]
    refine (hraw (k + 1) le_rfl n x).trans ?_
    have hExp : ((k + 1 : ℕ) : ℝ) - ((k : ℝ) + σ) = -σ + 1 := by push_cast; ring
    rw [hExp, Real.rpow_add (hN n), hq n, Real.rpow_one, ← mul_assoc]
  have hinc (n : ℕ) (x y : ℝ) :
      ‖iteratedDeriv k (u n) x - iteratedDeriv k (u n) y‖ ≤
        (2 * B) * (q ^ n * min 1 (N n * |x - y|)) := by
    have hdiff : Differentiable ℝ (iteratedDeriv k (u n)) :=
      (hsmooth n).differentiable_iteratedDeriv k
        (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top k))
    simpa only [mul_assoc] using norm_sub_le_dyadic_of_jet_and_slope
      (mul_nonneg hB (pow_nonneg hq₀ n)) (hN n).le hdiff (hjet k le_rfl n) (hslope n) x y
  have hjets (j : ℕ) (hj : j ≤ k) (n : ℕ) (x : ℝ) :
      ‖iteratedDeriv j (u n) x‖ ≤ (2 * B) * q ^ n :=
    (hjet j hj n x).trans
      (mul_le_mul_of_nonneg_right (by linarith only [hB]) (pow_nonneg hq₀ n))
  obtain ⟨hcont, hsup, hHol⟩ := holder_tsum_of_dyadic_jets (k := k)
    hσ hσ₁ (mul_nonneg zero_le_two hB) u
    (fun n => (hsmooth n).of_le (WithTop.coe_le_coe.mpr (ENat.natCast_lt_top k).le)) hjets hinc
  have hFinal (T : ℝ) (hT : T ≤ P + Q) : (2 * B) * T ≤ C * H := by
    calc
      _ ≤ (2 * B) * (P + Q) := mul_le_mul_of_nonneg_left hT (mul_nonneg zero_le_two hB)
      _ = ((2 * M * A) * (P + Q)) * H := by dsimp only [B]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) hH
  refine ⟨hcont, fun j hj x => (hsup j hj x).trans (hFinal P (le_add_of_nonneg_right hQ)), ?_⟩
  intro x y
  exact (hHol x y).trans
    (mul_le_mul_of_nonneg_right (hFinal Q (le_add_of_nonneg_left hP)) (Real.rpow_nonneg (abs_nonneg _) _))

end

end DropFormation.Manuscript.AppC.Lemma05HomogeneousHigh
