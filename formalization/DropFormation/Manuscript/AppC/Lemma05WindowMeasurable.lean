import DropFormation.Manuscript.AppC.Lemma05CylinderKernel
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Measurability of the moving-window kernel in Lemma C.5

The time phase is a difference of integrals over oriented intervals.
Measurability passes from its joint integrand to the inverse Fourier
transform and to the convolution with the forcing.
-/

namespace DropFormation.Manuscript.AppC.Lemma05WindowMeasurable

open MeasureTheory Set
open scoped ENNReal FourierTransform RealInnerProductSpace
open Lemma04Strip Lemma05CylinderSymbol Lemma05CylinderPropagator Lemma05CylinderKernel
open Lemma05TimeConvolution
open AppD.Lemma01Convolution S07.Lemma03DyadicCutoff

private theorem continuous_realTrace_of_analyticOnNhd {f : ℂ → ℂ} {ε : ℝ}
    (hε : 0 < ε) (hf : AnalyticOnNhd ℂ f {z : ℂ | |z.im| < ε}) :
    Continuous (fun x : ℝ => f (x : ℂ)) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  have hx : (x : ℂ) ∈ {z : ℂ | |z.im| < ε} := by simpa using hε
  exact (hf _ hx).continuousAt.comp Complex.continuous_ofReal.continuousAt

private theorem measurable_dilatedSymbol_prod {R e scale : ℝ → ℝ}
    (hR : Measurable R) (he : Measurable e) (hDilation : Measurable scale) :
    Measurable (fun p : ℝ × ℝ => dilatedSymbol (R p.2) (e p.2) (scale p.2) p.1) := by
  obtain ⟨ε, hε, hΩ, hBe⟩ := cylinder_symbols_analytic_on_strip
  have hΩreal := (continuous_realTrace_of_analyticOnNhd hε hΩ).measurable
  have hBereal := (continuous_realTrace_of_analyticOnNhd hε hBe).measurable
  have hRc : Measurable (fun p : ℝ × ℝ => (R p.2 : ℂ)) :=
    Complex.continuous_ofReal.measurable.comp (hR.comp measurable_snd)
  have hec : Measurable (fun p : ℝ × ℝ => (e p.2 : ℂ)) :=
    Complex.continuous_ofReal.measurable.comp (he.comp measurable_snd)
  have hx : Measurable (fun p : ℝ × ℝ => R p.2 * (p.1 / scale p.2)) :=
    (hR.comp measurable_snd).mul (measurable_fst.div (hDilation.comp measurable_snd))
  unfold dilatedSymbol cylinderMultiplier
  simp only [← Complex.ofReal_mul]
  exact (hRc.inv.mul (hΩreal.comp hx)).add
    (hec.mul ((hBereal.comp hx).sub_const (1 / 2 : ℂ)))

private theorem measurable_sectionIntegral {g : ℝ × ℝ → ℂ} (hg : Measurable g)
    {D : Set ((ℝ × ℝ) × ℝ)} (hD : MeasurableSet D) :
    Measurable (fun p : ℝ × ℝ => ∫ u in {v | (p, v) ∈ D}, g (p.2, u)) := by
  let G : (ℝ × ℝ) × ℝ → ℂ := fun q => g (q.1.2, q.2)
  have hG : Measurable G := hg.comp (measurable_fst.snd.prodMk measurable_snd)
  have hIntegral : Measurable (fun p : ℝ × ℝ => ∫ u, D.indicator G (p, u)) :=
    ((hG.indicator hD).stronglyMeasurable.integral_prod_right' (ν := volume)).measurable
  convert hIntegral using 1
  funext p
  have hSection : MeasurableSet {v : ℝ | (p, v) ∈ D} :=
    measurable_prodMk_left hD
  rw [← integral_indicator hSection]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun u => by
    by_cases hmem : (p, u) ∈ D <;> simp [G, hmem]

private theorem measurable_windowIntervalIntegral {g : ℝ × ℝ → ℂ}
    (hg : Measurable g) (t : ℝ) :
    Measurable (fun p : ℝ × ℝ => ∫ u in p.1..t, g (p.2, u)) := by
  let forward : Set ((ℝ × ℝ) × ℝ) := {q | q.1.1 < q.2 ∧ q.2 ≤ t}
  let backward : Set ((ℝ × ℝ) × ℝ) := {q | t < q.2 ∧ q.2 ≤ q.1.1}
  have hStart : Measurable (fun q : (ℝ × ℝ) × ℝ => q.1.1) := measurable_fst.fst
  have hTime : Measurable (fun q : (ℝ × ℝ) × ℝ => q.2) := measurable_snd
  have hEnd : Measurable (fun _ : (ℝ × ℝ) × ℝ => t) := measurable_const
  have hForward : MeasurableSet forward :=
    (measurableSet_lt hStart hTime).inter (measurableSet_le hTime hEnd)
  have hBackward : MeasurableSet backward :=
    (measurableSet_lt hEnd hTime).inter (measurableSet_le hTime hStart)
  exact (measurable_sectionIntegral hg hForward).sub (measurable_sectionIntegral hg hBackward)

/-- The exponentiated time phase is jointly measurable in the lower endpoint and frequency. -/
theorem measurable_cylindricalWindowPropagator {R e scale : ℝ → ℝ}
    (hR : Measurable R) (he : Measurable e) (hDilation : Measurable scale) (t : ℝ) :
    Measurable (fun p : ℝ × ℝ => cylindricalWindowPropagator R e scale p.1 t p.2) :=
  Complex.continuous_exp.measurable.comp
    (measurable_windowIntervalIntegral (measurable_dilatedSymbol_prod hR he hDilation) t)

private theorem measurable_uncurry_inverseFourier {m : ℝ × ℝ → ℂ} (hm : Measurable m) :
    Measurable (fun p : ℝ × ℝ => (𝓕⁻ (fun k : ℝ => m (p.1, k))) p.2) := by
  simp_rw [Real.fourierInv_eq', smul_eq_mul]
  have hPhase : Continuous (fun q : ℝ × ℝ =>
      Complex.exp ((↑(2 * Real.pi * ⟪q.1, q.2⟫) : ℂ) * Complex.I)) := by
    fun_prop
  have hPhaseJoint : Measurable (fun q : (ℝ × ℝ) × ℝ =>
      Complex.exp ((↑(2 * Real.pi * ⟪q.2, q.1.2⟫) : ℂ) * Complex.I)) :=
    hPhase.measurable.comp (measurable_snd.prodMk measurable_fst.snd)
  have hmJoint : Measurable (fun q : (ℝ × ℝ) × ℝ => m (q.1.1, q.2)) :=
    hm.comp (measurable_fst.fst.prodMk measurable_snd)
  exact ((hPhaseJoint.mul hmJoint).stronglyMeasurable.integral_prod_right'
    (ν := volume)).measurable

private theorem measurable_cutoffKernel_of_symbol {a : ℝ × ℝ → ℂ} (ha : Measurable a)
    {χ : ℝ → ℂ} (hχ : Measurable χ) :
    Measurable (fun p : ℝ × ℝ => (𝓕⁻ (fun ξ : ℝ => χ ξ * a (p.1, 2 * Real.pi * ξ))) p.2) := by
  let m (p : ℝ × ℝ) := χ p.2 * a (p.1, 2 * Real.pi * p.2)
  have hFrequency : Continuous (fun p : ℝ × ℝ => (p.1, 2 * Real.pi * p.2)) := by fun_prop
  have hSymbol : Measurable (fun p : ℝ × ℝ => a (p.1, 2 * Real.pi * p.2)) :=
    ha.comp hFrequency.measurable
  have hCutoff : Measurable (fun p : ℝ × ℝ => χ p.2) := hχ.comp measurable_snd
  have hm : Measurable m := hCutoff.mul hSymbol
  exact measurable_uncurry_inverseFourier (m := m) hm

/-- The inverse Fourier kernel of a measurable cutoff is jointly measurable. -/
theorem measurable_cylindricalWindowCutoffKernel {R e scale : ℝ → ℝ}
    (hR : Measurable R) (he : Measurable e) (hDilation : Measurable scale) (t : ℝ)
    {χ : ℝ → ℂ} (hχ : Measurable χ) :
    Measurable (fun p : ℝ × ℝ => (𝓕⁻ (fun ξ : ℝ => χ ξ *
      cylindricalWindowPropagator R e scale p.1 t (2 * Real.pi * ξ))) p.2) :=
  measurable_cutoffKernel_of_symbol
    (a := fun p : ℝ × ℝ => cylindricalWindowPropagator R e scale p.1 t p.2)
    (measurable_cylindricalWindowPropagator hR he hDilation t) hχ

/-- The enlarged high-frequency kernel is jointly measurable in time and space. -/
theorem measurable_cylindricalWindowHighKernel {R e scale : ℝ → ℝ}
    (hR : Measurable R) (he : Measurable e) (hDilation : Measurable scale) (t N : ℝ) :
    Measurable (fun p : ℝ × ℝ => cylindricalWindowHighKernel R e scale p.1 t N p.2) := by
  have hEnlarged : Continuous enlarged :=
    contDiff_positiveCutoff.continuous.add
      (contDiff_positiveCutoff.continuous.comp continuous_id.neg)
  exact measurable_cylindricalWindowCutoffKernel hR he hDilation t
    (Complex.continuous_ofReal.measurable.comp (hEnlarged.measurable.comp (measurable_id.div_const N)))

/-- Jointly measurable kernels and inputs have jointly measurable convolutions. -/
theorem measurable_windowConvolution {U F : ℝ → ℝ → ℂ}
    (hU : Measurable (fun p : ℝ × ℝ => U p.1 p.2))
    (hF : Measurable (fun p : ℝ × ℝ => F p.1 p.2)) :
    Measurable (fun p : ℝ × ℝ => convolve (U p.1) (F p.1) p.2) := by
  have hLower : Measurable (fun q : (ℝ × ℝ) × ℝ => q.1.1) := measurable_fst.fst
  have hDifference : Measurable (fun q : (ℝ × ℝ) × ℝ => q.1.2 - q.2) :=
    measurable_fst.snd.sub measurable_snd
  have hKernel : Measurable (fun q : (ℝ × ℝ) × ℝ => U q.1.1 q.2) :=
    hU.comp (hLower.prodMk measurable_snd)
  have hForcing : Measurable (fun q : (ℝ × ℝ) × ℝ => F q.1.1 (q.1.2 - q.2)) :=
    hF.comp (hLower.prodMk hDifference)
  change Measurable (fun p : ℝ × ℝ => ∫ y : ℝ, U p.1 y * F p.1 (p.2 - y))
  exact ((hKernel.mul hForcing).stronglyMeasurable.integral_prod_right'
    (ν := volume)).measurable

/-- The pointwise forcing convolution is jointly measurable in the lower endpoint and space. -/
theorem measurable_cylindricalWindowHighConvolution {R e scale : ℝ → ℝ}
    (hR : Measurable R) (he : Measurable e) (hDilation : Measurable scale) (t N : ℝ)
    {F : ℝ → ℝ → ℂ} (hF : Measurable (fun p : ℝ × ℝ => F p.1 p.2)) :
    Measurable (fun p : ℝ × ℝ =>
      convolve (cylindricalWindowHighKernel R e scale p.1 t N) (F p.1) p.2) := by
  exact measurable_windowConvolution (U := fun r => cylindricalWindowHighKernel R e scale r t N)
    (F := F) (measurable_cylindricalWindowHighKernel hR he hDilation t N) hF

private theorem measurable_windowConvolution_time {U F : ℝ → ℝ → ℂ}
    (hU : Measurable (fun p : ℝ × ℝ => U p.1 p.2)) (hSpace : ∀ r, Continuous (F r))
    (hTime : ∀ x, Measurable (fun r => F r x)) (x : ℝ) :
    Measurable (fun r : ℝ => convolve (U r) (F r) x) := by
  have hF : Measurable (fun p : ℝ × ℝ => F p.1 p.2) :=
    (measurable_uncurry_of_continuous_of_measurable
      (u := fun x r : ℝ => F r x) hSpace hTime).comp measurable_swap
  have hFixed : Measurable (fun r : ℝ => (r, x)) := measurable_id.prodMk measurable_const
  exact (measurable_windowConvolution (U := U) (F := F) hU hF).comp hFixed

set_option maxHeartbeats 600000 in
/-- Spatial continuity and measurability at fixed spatial arguments give a measurable
time integrand for the window Duhamel formula. -/
theorem measurable_cylindricalWindowHighConvolution_time {R e scale : ℝ → ℝ}
    (hR : Measurable R) (he : Measurable e) (hDilation : Measurable scale) (t N : ℝ)
    {F : ℝ → ℝ → ℂ} (hSpace : ∀ r, Continuous (F r))
    (hTime : ∀ x, Measurable (fun r => F r x)) (x : ℝ) :
    Measurable (fun r : ℝ =>
      convolve (cylindricalWindowHighKernel R e scale r t N) (F r) x) :=
  measurable_windowConvolution_time (U := fun r => cylindricalWindowHighKernel R e scale r t N)
    (F := F) (measurable_cylindricalWindowHighKernel hR he hDilation t N) hSpace hTime x

/-- At fixed frequency, the kernel envelope is bounded on the unit time window. -/
theorem annularTimeWeight_le_one_add_frequency {c N u : ℝ}
    (hc : 0 ≤ c) (hN : 0 ≤ N) (hu₀ : 0 ≤ u) (hu₁ : u ≤ 1) :
    annularTimeWeight c N u ≤ 1 + N := by
  have hExp : Real.exp (-(c * N * u)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
  unfold annularTimeWeight
  calc
    _ ≤ (1 + N * u) * 1 := mul_le_mul_of_nonneg_left hExp (by positivity)
    _ = 1 + N * u := mul_one _
    _ ≤ _ := add_le_add_right (mul_le_of_le_one_right hN hu₁) _

/-- A pointwise time-measurable, spatially continuous high block has an
integrable Duhamel integrand with the stated inverse frequency gain. -/
theorem intervalIntegrable_and_weighted_cylindricalWindowHighDuhamel {K lo hi : ℝ}
    (hK : 0 ≤ K) (hlo : 0 < lo) (hhi : 0 < hi) :
    ∃ C > 0, ∀ {R e scale : ℝ → ℝ} {s t : ℝ}, s ≤ t → t - s ≤ 1 →
      Measurable R → Measurable e → Measurable scale →
      (∀ r ∈ Icc s t, R r ∈ Icc (1 / 2 : ℝ) 2 ∧ |e r| ≤ K ∧ scale r ∈ Icc lo hi) →
      ∀ {F : ℝ → ℝ → ℂ} {N σ A : ℝ}, 0 < N → 0 ≤ A →
      (∀ r, Continuous (F r)) → (∀ x, Measurable (fun r => F r x)) →
      (∀ r ∈ Ioc s t, MemLp (F r) ∞ volume ∧ N ^ σ * lpNorm (F r) ∞ volume ≤ A) →
      ∀ x : ℝ, let G := fun r => convolve (cylindricalWindowHighKernel R e scale r t N) (F r) x
      IntervalIntegrable G volume s t ∧ N ^ (σ + 1) * ‖∫ r in s..t, G r‖ ≤ C * A := by
  obtain ⟨C, hC, hWeighted⟩ := weighted_cylindricalWindowHighDuhamel_le hK hlo hhi
  obtain ⟨B, hB, c, hc, hKernel⟩ := cylindricalWindowHighKernel_bound hK hlo hhi
  refine ⟨C, hC, ?_⟩
  intro R e scale s t hst hLength hR he hDilation hParams F N σ A hN hA hSpace hTime hF x
  refine ⟨?_, hWeighted hst hLength hR he hDilation hParams hN hA hF x⟩
  let G (r : ℝ) := convolve (cylindricalWindowHighKernel R e scale r t N) (F r) x
  have hG : Measurable G := measurable_cylindricalWindowHighConvolution_time hR he hDilation t N hSpace hTime x
  have hScale : 0 < N ^ σ := Real.rpow_pos_of_pos hN _
  let D := (B * (1 + N)) * (A / N ^ σ)
  apply (intervalIntegrable_iff_integrableOn_Ioc_of_le hst).2
  refine (integrable_const D : Integrable (fun _ : ℝ => D) (volume.restrict (Ioc s t))).mono'
    hG.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
  have hWindow : ∀ᵐ q ∂volume.restrict (Ioc r t),
      R q ∈ Icc (1 / 2 : ℝ) 2 ∧ |e q| ≤ K ∧ scale q ∈ Icc lo hi :=
    (ae_restrict_mem measurableSet_Ioc).mono fun q hq => hParams q ⟨hr.1.le.trans hq.1.le, hq.2⟩
  have hDt₀ := sub_nonneg.mpr hr.2
  have hDt₁ : t - r ≤ 1 := by linarith only [hr.1, hLength]
  obtain ⟨hI, hNorm⟩ := hKernel hr.2 hDt₁ hR.aemeasurable he.aemeasurable hDilation.aemeasurable hWindow N hN
  have hEnvelope := annularTimeWeight_le_one_add_frequency hc.le hN.le hDt₀ hDt₁
  obtain ⟨hFmem, hFbound⟩ := hF r hr
  have hFnorm : lpNorm (F r) ∞ volume ≤ A / N ^ σ :=
    (le_div_iff₀ hScale).2 (by simpa only [mul_comm] using hFbound)
  exact (convolution_exists_and_point_bound hI hFmem x).2.trans
    (mul_le_mul (hNorm.trans (mul_le_mul_of_nonneg_left hEnvelope hB.le)) hFnorm
      lpNorm_nonneg (mul_nonneg hB.le (add_nonneg zero_le_one hN.le)))

end DropFormation.Manuscript.AppC.Lemma05WindowMeasurable
