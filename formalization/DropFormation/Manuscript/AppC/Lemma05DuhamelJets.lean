import DropFormation.Manuscript.AppC.Lemma05KernelJets
import DropFormation.Manuscript.AppC.Lemma05WindowMeasurable

/-!
# Spatial derivatives of the time-integrated high blocks in Lemma C.5

The Fourier derivative kernels retain the same time envelope, with the
spatial frequency factors made explicit. Their time integrals give the
ordinary spatial derivatives of the Duhamel high block.
-/

namespace DropFormation.Manuscript.AppC.Lemma05DuhamelJets

open Filter MeasureTheory Set
open scoped ENNReal FourierTransform SchwartzMap
open Lemma04LineBernstein Lemma05CylinderKernel Lemma05CylinderPropagator
open Lemma05KernelJets Lemma05TimeConvolution Lemma05TimeMultiplier Lemma05WindowMeasurable
open AppD.Lemma01Convolution S07.Lemma03DyadicCutoff

noncomputable section

/-- The inverse Fourier kernel for a spatial derivative of a high block. -/
def highDerivativeKernel (R e scale : ℝ → ℝ) (s t N : ℝ) (j : ℕ) : ℝ → ℂ :=
  𝓕⁻ (fun ξ : ℝ => (2 * (Real.pi : ℂ) * Complex.I * (ξ : ℂ)) ^ j *
    ((enlarged (ξ / N) : ℂ) * cylindricalWindowPropagator R e scale s t (2 * Real.pi * ξ)))

/-- The time integral represented by the spatial derivative kernel. -/
def highDuhamelDerivative (R e scale : ℝ → ℝ) (s t N : ℝ) (F : ℝ → ℝ → ℂ)
    (j : ℕ) (x : ℝ) : ℂ :=
  ∫ r in s..t, convolve (highDerivativeKernel R e scale r t N j) (F r) x

theorem highDerivativeKernel_zero (R e scale : ℝ → ℝ) (s t N : ℝ) :
    highDerivativeKernel R e scale s t N 0 = cylindricalWindowHighKernel R e scale s t N := by
  simp only [highDerivativeKernel, cylindricalWindowHighKernel, pow_zero, one_mul]

/-- The differentiated kernel is jointly measurable by its explicit Fourier symbol. -/
theorem measurable_highDerivativeKernel {R e scale : ℝ → ℝ}
    (hR : Measurable R) (he : Measurable e) (hScale : Measurable scale) (t N : ℝ) (j : ℕ) :
    Measurable (fun p : ℝ × ℝ => highDerivativeKernel R e scale p.1 t N j p.2) := by
  have hEnlarged : Continuous enlarged :=
    contDiff_positiveCutoff.continuous.add
      (contDiff_positiveCutoff.continuous.comp continuous_id.neg)
  let χ (ξ : ℝ) := (2 * (Real.pi : ℂ) * Complex.I * (ξ : ℂ)) ^ j * (enlarged (ξ / N) : ℂ)
  have hχ : Continuous χ := by
    unfold χ
    exact ((continuous_const.mul Complex.continuous_ofReal).pow j).mul
      (Complex.continuous_ofReal.comp (hEnlarged.comp (continuous_id.div_const N)))
  unfold highDerivativeKernel
  simpa only [χ, mul_assoc] using! measurable_cylindricalWindowCutoffKernel hR he hScale t hχ.measurable

/-- Differentiating the Duhamel integral in space gives the next explicit Fourier kernel. -/
theorem hasDerivAt_highDuhamelDerivative {K lo hi : ℝ} (hK : 0 ≤ K) (hlo : 0 < lo) (hhi : 0 < hi)
    {R e scale : ℝ → ℝ} (hR : Measurable R) (he : Measurable e) (hScale : Measurable scale)
    {s t N M : ℝ} (hst : s ≤ t) (hLength : t - s ≤ 1) (hN : 0 < N)
    (hParams : ∀ r ∈ Icc s t, R r ∈ Icc (1 / 2 : ℝ) 2 ∧ |e r| ≤ K ∧ scale r ∈ Icc lo hi)
    {F : ℝ → ℝ → ℂ} (hF : Measurable (fun p : ℝ × ℝ => F p.1 p.2))
    (hFbound : ∀ r ∈ Ioc s t, MemLp (F r) ∞ volume ∧ lpNorm (F r) ∞ volume ≤ M)
    (j : ℕ) (x : ℝ) :
    HasDerivAt (highDuhamelDerivative R e scale s t N F j)
      (highDuhamelDerivative R e scale s t N F (j + 1) x) x := by
  let μ := volume.restrict (Ioc s t)
  let J (i : ℕ) (r x : ℝ) := convolve (highDerivativeKernel R e scale r t N i) (F r) x
  have hMeas (i : ℕ) (x : ℝ) : AEStronglyMeasurable (fun r => J i r x) μ := by
    have hJoint : Measurable (fun p : ℝ × ℝ => J i p.1 p.2) :=
      measurable_windowConvolution (U := fun r => highDerivativeKernel R e scale r t N i)
        (F := F) (measurable_highDerivativeKernel hR he hScale t N i) hF
    have hFixed : Measurable (fun r : ℝ => (r, x)) := measurable_id.prodMk measurable_const
    exact (hJoint.comp hFixed).aestronglyMeasurable
  have hWindow {r : ℝ} (hr : r ∈ Ioc s t) :
      ∀ᵐ u ∂volume.restrict (Ioc r t), R u ∈ Icc (1 / 2 : ℝ) 2 ∧ |e u| ≤ K ∧ scale u ∈ Icc lo hi :=
    (ae_restrict_mem measurableSet_Ioc).mono fun u hu => hParams u ⟨hr.1.le.trans hu.1.le, hu.2⟩
  have hDt {r : ℝ} (hr : r ∈ Ioc s t) : t - r ≤ 1 := by linarith only [hr.1, hLength]
  have hEnvelope (i : ℕ) : ∃ D : ℝ, ∀ᵐ r ∂μ, ∀ x, ‖J i r x‖ ≤ D := by
    obtain ⟨C, hC, c, hc, hJet⟩ := cylindricalWindowHighKernel_jet_bound hK hlo hhi i
    refine ⟨(C * N ^ i * (1 + N)) * M, ?_⟩
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    intro y
    obtain ⟨_, _, hI, hNorm, hJetEq⟩ := hJet hr.2 (hDt hr)
      hR.aemeasurable he.aemeasurable hScale.aemeasurable (hWindow hr) N hN
    change _ = highDerivativeKernel R e scale r t N i at hJetEq
    rw [hJetEq] at hI hNorm
    obtain ⟨hMem, hBound⟩ := hFbound r hr
    exact (convolution_exists_and_point_bound hI hMem y).2.trans <|
      mul_le_mul
        (hNorm.trans (mul_le_mul_of_nonneg_left (annularTimeWeight_le_one_add_frequency hc.le hN.le
          (sub_nonneg.mpr hr.2) (hDt hr)) (by positivity))) hBound lpNorm_nonneg (by positivity)
  obtain ⟨D, hD⟩ := hEnvelope j
  obtain ⟨D', hD'⟩ := hEnvelope (j + 1)
  have hDeriv : ∀ᵐ r ∂μ, ∀ x, HasDerivAt (J j r) (J (j + 1) r x) x := by
    obtain ⟨_, _, _, _, hJet⟩ := cylindricalWindowHighKernel_jet_bound hK hlo hhi j
    obtain ⟨_, _, _, _, hJet'⟩ := cylindricalWindowHighKernel_jet_bound hK hlo hhi (j + 1)
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    intro y
    obtain ⟨κ, hκ, _, _, hEq⟩ := hJet hr.2 (hDt hr)
      hR.aemeasurable he.aemeasurable hScale.aemeasurable (hWindow hr) N hN
    obtain ⟨_, _, _, _, hEq'⟩ := hJet' hr.2 (hDt hr)
      hR.aemeasurable he.aemeasurable hScale.aemeasurable (hWindow hr) N hN
    change _ = highDerivativeKernel R e scale r t N j at hEq
    change _ = highDerivativeKernel R e scale r t N (j + 1) at hEq'
    have hκj : (kernelJet κ j : ℝ → ℂ) = highDerivativeKernel R e scale r t N j := by
      rw [kernelJet_coe, hκ, hEq]
    have hκj' : (kernelJet κ (j + 1) : ℝ → ℂ) = highDerivativeKernel R e scale r t N (j + 1) := by
      rw [kernelJet_coe, hκ, hEq']
    let f := (hFbound r hr).1.toLp (F r)
    have hf : (f : ℝ → ℂ) =ᵐ[volume] F r := (hFbound r hr).1.coeFn_toLp
    have hConv (Q : ℝ → ℂ) : convolve Q f = convolve Q (F r) :=
      convolution_congr (ContinuousLinearMap.mul ℂ ℂ) EventuallyEq.rfl hf
    have h := hasDerivAt_convolve_schwartz (kernelJet κ j) f y
    change HasDerivAt (convolve (kernelJet κ j : ℝ → ℂ) f)
      (convolve (kernelJet κ (j + 1) : ℝ → ℂ) f y) y at h
    simp only [hκj, hκj', hConv] at h
    exact h
  have h := (integratedSymbol_hasDerivAt (hMeas j)
    (fun y => ⟨D, hD.mono fun _ hr => hr y⟩) (hMeas (j + 1)) hDeriv hD' x).2
  unfold highDuhamelDerivative
  simp only [intervalIntegral.integral_of_le hst]
  exact h

/-- The explicit jet integrals are the ordinary derivatives of the Duhamel block. -/
theorem iteratedDeriv_highDuhamel {K lo hi : ℝ} (hK : 0 ≤ K) (hlo : 0 < lo) (hhi : 0 < hi)
    {R e scale : ℝ → ℝ} (hR : Measurable R) (he : Measurable e) (hScale : Measurable scale)
    {s t N M : ℝ} (hst : s ≤ t) (hLength : t - s ≤ 1) (hN : 0 < N)
    (hParams : ∀ r ∈ Icc s t, R r ∈ Icc (1 / 2 : ℝ) 2 ∧ |e r| ≤ K ∧ scale r ∈ Icc lo hi)
    {F : ℝ → ℝ → ℂ} (hF : Measurable (fun p : ℝ × ℝ => F p.1 p.2))
    (hFbound : ∀ r ∈ Ioc s t, MemLp (F r) ∞ volume ∧ lpNorm (F r) ∞ volume ≤ M) (j : ℕ) :
    iteratedDeriv j (fun x => ∫ r in s..t,
      convolve (cylindricalWindowHighKernel R e scale r t N) (F r) x) =
      highDuhamelDerivative R e scale s t N F j := by
  induction j with
  | zero =>
      rw [iteratedDeriv_zero]
      funext x
      unfold highDuhamelDerivative
      simp only [highDerivativeKernel_zero]
  | succ j ih =>
      rw [iteratedDeriv_succ, ih]
      funext x
      exact (hasDerivAt_highDuhamelDerivative hK hlo hhi hR he hScale hst hLength hN
        hParams hF hFbound j x).deriv

/-- Every spatial jet receives the same inverse gain from the time integral. -/
theorem weighted_highDuhamelDerivative_le {K lo hi : ℝ} (hK : 0 ≤ K) (hlo : 0 < lo) (hhi : 0 < hi) (j : ℕ) :
    ∃ C > 0, ∀ {R e scale : ℝ → ℝ} {s t N σ A : ℝ}, s ≤ t → t - s ≤ 1 →
      0 < N → 0 ≤ A → Measurable R → Measurable e → Measurable scale →
      (∀ r ∈ Icc s t, R r ∈ Icc (1 / 2 : ℝ) 2 ∧ |e r| ≤ K ∧ scale r ∈ Icc lo hi) →
      ∀ {F : ℝ → ℝ → ℂ},
      (∀ r ∈ Ioc s t, MemLp (F r) ∞ volume ∧ N ^ σ * lpNorm (F r) ∞ volume ≤ A) →
      ∀ x : ℝ, N ^ (σ + 1) * ‖highDuhamelDerivative R e scale s t N F j x‖ ≤ C * N ^ j * A := by
  obtain ⟨B, hB, c, hc, hJet⟩ := cylindricalWindowHighKernel_jet_bound hK hlo hhi j
  refine ⟨B * (1 / c + 1 / c ^ 2), by positivity, ?_⟩
  intro R e scale s t N σ A hst hLength hN hA hR he hScale hParams F hF x
  let J (r : ℝ) := convolve (highDerivativeKernel R e scale r t N j) (F r) x
  have hPoint : ∀ r ∈ Ioc s t, N ^ σ * ‖J r‖ ≤ (B * N ^ j * A) * annularTimeWeight c N (t - r) := by
    intro r hr
    have hWindow : ∀ᵐ u ∂volume.restrict (Ioc r t),
        R u ∈ Icc (1 / 2 : ℝ) 2 ∧ |e u| ≤ K ∧ scale u ∈ Icc lo hi :=
      (ae_restrict_mem measurableSet_Ioc).mono fun u hu => hParams u ⟨hr.1.le.trans hu.1.le, hu.2⟩
    obtain ⟨_, _, hI, hNorm, hEq⟩ := hJet hr.2 (by linarith only [hr.1, hLength])
      hR.aemeasurable he.aemeasurable hScale.aemeasurable hWindow N hN
    change _ = highDerivativeKernel R e scale r t N j at hEq
    rw [hEq] at hI hNorm
    obtain ⟨hMem, hFbound⟩ := hF r hr
    have hW : 0 ≤ annularTimeWeight c N (t - r) := by
      have hd := sub_nonneg.mpr hr.2
      unfold annularTimeWeight
      positivity
    calc
      _ ≤ N ^ σ * ((∫ y, ‖highDerivativeKernel R e scale r t N j y‖) * lpNorm (F r) ∞ volume) :=
        mul_le_mul_of_nonneg_left (convolution_exists_and_point_bound hI hMem x).2
          (Real.rpow_nonneg hN.le _)
      _ = (∫ y, ‖highDerivativeKernel R e scale r t N j y‖) * (N ^ σ * lpNorm (F r) ∞ volume) := by ring
      _ ≤ (B * N ^ j * annularTimeWeight c N (t - r)) * A :=
        mul_le_mul hNorm hFbound (mul_nonneg (Real.rpow_nonneg hN.le _) lpNorm_nonneg)
          (mul_nonneg (mul_nonneg hB.le (pow_nonneg hN.le _)) hW)
      _ = _ := by ring
  exact (weighted_annularTimeConvolution_le hc hN (by positivity) hst
    (Eventually.of_forall hPoint)).trans_eq (by ring)

end

end DropFormation.Manuscript.AppC.Lemma05DuhamelJets
