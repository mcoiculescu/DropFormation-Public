import DropFormation.Manuscript.AppC.Lemma05WindowMeasurable
import DropFormation.Manuscript.S05.WindowBackwardTime
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Order.Interval.Set.ProjIcc

/-!
# Compact-frequency tests for the backward cylinder equation

The compact frequency support bounds the cylinder symbol uniformly.
Fubini transfers the integrated backward equation from each frequency
to the spatial test. This gives a uniform time increment bound and an
almost-everywhere time derivative at each spatial point.
-/

namespace DropFormation.Manuscript.S05.WindowBackwardTest

open Filter MeasureTheory Set
open scoped FourierTransform NNReal RealInnerProductSpace SchwartzMap Topology
open AppC.Lemma04Strip AppC.Lemma05CylinderPropagator AppC.Lemma05CylinderSymbol
open AppC.Lemma05WindowMeasurable WindowBackwardTime

/-- The backward Fourier multiplier on a test specified by its frequency profile. -/
noncomputable def backwardTest (R e scale : ℝ → ℝ) (t : ℝ) (φ : 𝓢(ℝ, ℂ)) (r : ℝ) : ℝ → ℂ :=
  𝓕⁻ (fun ξ : ℝ => cylindricalWindowPropagator R e scale r t (2 * Real.pi * ξ) * φ ξ)

/-- The inverse transform of the differentiated backward multiplier. -/
noncomputable def backwardTestVelocity (R e scale : ℝ → ℝ) (t : ℝ)
    (φ : 𝓢(ℝ, ℂ)) (r : ℝ) : ℝ → ℂ :=
  𝓕⁻ (fun ξ : ℝ => -dilatedSymbol (R r) (e r) (scale r) (2 * Real.pi * ξ) *
    cylindricalWindowPropagator R e scale r t (2 * Real.pi * ξ) * φ ξ)

@[simp] theorem backwardTest_terminal (R e scale : ℝ → ℝ) (t : ℝ) (φ : 𝓢(ℝ, ℂ)) :
    backwardTest R e scale t φ t = 𝓕⁻ (φ : ℝ → ℂ) := by
  simp [backwardTest, cylindricalWindowPropagator]

theorem backwardTest_apply_neg (R e scale : ℝ → ℝ) (t r x : ℝ) (φ : 𝓢(ℝ, ℂ)) :
    backwardTest R e scale t φ r (-x) =
      𝓕 (fun ξ : ℝ => cylindricalWindowPropagator R e scale r t (2 * Real.pi * ξ) * φ ξ) x := by
  rw [backwardTest, Real.fourierInv_eq_fourier_neg, neg_neg]

private noncomputable def inversePhase (x ξ : ℝ) : ℂ :=
  Complex.exp ((↑(2 * Real.pi * ⟪ξ, x⟫) : ℂ) * Complex.I)

private theorem continuous_inversePhase (x : ℝ) : Continuous (inversePhase x) := by
  unfold inversePhase
  fun_prop

private theorem continuous_inversePhase_uncurry : Continuous (Function.uncurry inversePhase) := by
  unfold Function.uncurry inversePhase
  fun_prop

private theorem norm_inversePhase (x ξ : ℝ) : ‖inversePhase x ξ‖ = 1 := by
  simp [inversePhase, Complex.norm_exp, Complex.mul_re]

private theorem measurable_symbol_time_frequency {R e scale : ℝ → ℝ}
    (hR : Measurable R) (he : Measurable e) (hScale : Measurable scale) :
    Measurable (fun p : ℝ × ℝ => dilatedSymbol (R p.1) (e p.1) (scale p.1) p.2) := by
  obtain ⟨ε, hε, hΩ, hBe⟩ := cylinder_symbols_analytic_on_strip
  have hTrace {f : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f {z : ℂ | |z.im| < ε}) :
      Continuous (fun x : ℝ => f (x : ℂ)) := by
    apply continuous_iff_continuousAt.mpr
    intro x
    have hx : (x : ℂ) ∈ {z : ℂ | |z.im| < ε} := by simpa using hε
    exact (hf _ hx).continuousAt.comp Complex.continuous_ofReal.continuousAt
  have hRc : Measurable (fun p : ℝ × ℝ => (R p.1 : ℂ)) :=
    Complex.continuous_ofReal.measurable.comp (hR.comp measurable_fst)
  have hec : Measurable (fun p : ℝ × ℝ => (e p.1 : ℂ)) :=
    Complex.continuous_ofReal.measurable.comp (he.comp measurable_fst)
  have hx : Measurable (fun p : ℝ × ℝ => R p.1 * (p.2 / scale p.1)) :=
    (hR.comp measurable_fst).mul (measurable_snd.div (hScale.comp measurable_fst))
  unfold dilatedSymbol cylinderMultiplier
  simp only [← Complex.ofReal_mul]
  exact (hRc.inv.mul ((hTrace hΩ).measurable.comp hx)).add
    (hec.mul (((hTrace hBe).measurable.comp hx).sub_const (1 / 2 : ℂ)))

/-- The backward test is jointly measurable in the starting time and spatial point. -/
theorem measurable_backwardTest {R e scale : ℝ → ℝ}
    (hR : Measurable R) (he : Measurable e) (hScale : Measurable scale) (t : ℝ) (φ : 𝓢(ℝ, ℂ)) :
    Measurable (fun p : ℝ × ℝ => backwardTest R e scale t φ p.1 p.2) := by
  simpa only [backwardTest, mul_comm] using
    measurable_cylindricalWindowCutoffKernel hR he hScale t φ.continuous.measurable

/-- The backward test velocity is jointly measurable in the starting time and spatial point. -/
theorem measurable_backwardTestVelocity {R e scale : ℝ → ℝ}
    (hR : Measurable R) (he : Measurable e) (hScale : Measurable scale) (t : ℝ) (φ : 𝓢(ℝ, ℂ)) :
    Measurable (fun p : ℝ × ℝ => backwardTestVelocity R e scale t φ p.1 p.2) := by
  simp_rw [backwardTestVelocity, Real.fourierInv_eq', smul_eq_mul]
  have hPhase : Measurable (fun p : (ℝ × ℝ) × ℝ => inversePhase p.1.2 p.2) :=
    continuous_inversePhase_uncurry.measurable.comp (measurable_fst.snd.prodMk measurable_snd)
  have hArg : Measurable (fun p : (ℝ × ℝ) × ℝ => (p.1.1, 2 * Real.pi * p.2)) :=
    measurable_fst.fst.prodMk (measurable_const.mul measurable_snd)
  have ha := (measurable_symbol_time_frequency hR he hScale).comp hArg
  have hm := (measurable_cylindricalWindowPropagator hR he hScale t).comp hArg
  have hφ := φ.continuous.measurable.comp (measurable_snd : Measurable (Prod.snd : (ℝ × ℝ) × ℝ → ℝ))
  exact ((hPhase.mul ((ha.neg.mul hm).mul hφ)).stronglyMeasurable.integral_prod_right'
    (ν := volume)).measurable

private theorem ae_hasDerivAt_time_space {U V : ℝ → ℝ → ℂ} {s t B : ℝ} (hst : s ≤ t)
    (hB : 0 ≤ B) (hSpace : ∀ r ∈ Icc s t, Continuous (U r))
    (hLip : ∀ r₁ ∈ Icc s t, ∀ r₂ ∈ Icc s t, ∀ x, ‖U r₂ x - U r₁ x‖ ≤ B * |r₂ - r₁|)
    (hV : Measurable (fun p : ℝ × ℝ => V p.2 p.1))
    (hPoint : ∀ x, ∀ᵐ r ∂volume.restrict (Icc s t), HasDerivAt (fun q => U q x) (V r x) r) :
    ∀ᵐ r ∂volume.restrict (Icc s t), ∀ᵐ x ∂volume, HasDerivAt (fun q => U q x) (V r x) r := by
  let clamp (r : ℝ) : ℝ := projIcc s t hst r
  have hClamp (r : ℝ) : clamp r ∈ Icc s t := (projIcc s t hst r).property
  let Uc (x r : ℝ) := U (clamp r) x
  let B' : ℝ≥0 := ⟨B, hB⟩
  have hJoint : Continuous (Function.uncurry Uc) := by
    apply continuous_prod_of_continuous_lipschitzWith' _ B' _ (fun r => hSpace (clamp r) (hClamp r))
    intro x
    apply LipschitzWith.of_dist_le_mul
    intro r₁ r₂
    have hDist : |clamp r₁ - clamp r₂| ≤ |r₁ - r₂| := by
      simpa only [clamp, Subtype.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul] using
        (LipschitzWith.projIcc hst).dist_le_mul r₁ r₂
    change dist (U (clamp r₁) x) (U (clamp r₂) x) ≤ B * dist r₁ r₂
    rw [dist_eq_norm, Real.dist_eq]
    exact (hLip _ (hClamp r₂) _ (hClamp r₁) x).trans (mul_le_mul_of_nonneg_left hDist hB)
  have hEvent : MeasurableSet {p : ℝ × ℝ | HasDerivAt (Uc p.1) (V p.2 p.1) p.2} := by
    have hSet : {p : ℝ × ℝ | HasDerivAt (Uc p.1) (V p.2 p.1) p.2} =
        {p | DifferentiableAt ℝ (Uc p.1) p.2} ∩ {p | deriv (Uc p.1) p.2 = V p.2 p.1} := by
      ext p
      change HasDerivAt (Uc p.1) (V p.2 p.1) p.2 ↔
        DifferentiableAt ℝ (Uc p.1) p.2 ∧ deriv (Uc p.1) p.2 = V p.2 p.1
      exact ⟨fun h => ⟨h.differentiableAt, h.deriv⟩, fun ⟨hd, hv⟩ => hd.hasDerivAt.congr_deriv hv⟩
    rw [hSet]
    exact (measurableSet_of_differentiableAt_with_param ℝ hJoint).inter
      (measurableSet_eq_fun (measurable_deriv_with_param hJoint) hV)
  have hLocal (x r : ℝ) (hr : r ∈ Ioo s t) : Uc x =ᶠ[𝓝 r] fun q => U q x := by
    filter_upwards [Ioo_mem_nhds hr.1 hr.2] with q hq
    have hProj : clamp q = q := congrArg Subtype.val (projIcc_of_mem hst (Ioo_subset_Icc_self hq))
    simp only [Uc, hProj]
  have hPoint' (x : ℝ) : ∀ᵐ r ∂volume.restrict (Ioo s t), HasDerivAt (Uc x) (V r x) r := by
    have hTime := hPoint x
    rw [← restrict_Ioo_eq_restrict_Icc] at hTime
    filter_upwards [hTime, ae_restrict_mem measurableSet_Ioo] with r hr hrMem
    exact hr.congr_of_eventuallyEq (hLocal x r hrMem)
  have hBoth : ∀ᵐ r ∂volume.restrict (Ioo s t), ∀ᵐ x ∂volume, HasDerivAt (Uc x) (V r x) r :=
    (Measure.ae_ae_comm (μ := volume) (ν := volume.restrict (Ioo s t)) hEvent).1
      (Eventually.of_forall hPoint')
  rw [← restrict_Ioo_eq_restrict_Icc]
  filter_upwards [hBoth, ae_restrict_mem measurableSet_Ioo] with r hAt hr
  exact hAt.mono fun x hx => hx.congr_of_eventuallyEq (hLocal x r hr).symm

private noncomputable def testSymbol (R e scale : ℝ → ℝ) (r ξ : ℝ) : ℂ :=
  dilatedSymbol (R r) (e r) (scale r) (2 * Real.pi * ξ)

private noncomputable def testMultiplier (R e scale : ℝ → ℝ) (t r ξ : ℝ) : ℂ :=
  cylindricalWindowPropagator R e scale r t (2 * Real.pi * ξ)

private noncomputable def testIntegrand (R e scale : ℝ → ℝ) (t : ℝ)
    (φ : 𝓢(ℝ, ℂ)) (x r ξ : ℝ) : ℂ :=
  inversePhase x ξ * (testMultiplier R e scale t r ξ * φ ξ)

private noncomputable def testVelocityIntegrand (R e scale : ℝ → ℝ) (t : ℝ)
    (φ : 𝓢(ℝ, ℂ)) (x r ξ : ℝ) : ℂ :=
  inversePhase x ξ * (-testSymbol R e scale r ξ * testMultiplier R e scale t r ξ * φ ξ)

private theorem backwardTest_eq_integral (R e scale : ℝ → ℝ) (t : ℝ)
    (φ : 𝓢(ℝ, ℂ)) (r x : ℝ) :
    backwardTest R e scale t φ r x = ∫ ξ, testIntegrand R e scale t φ x r ξ := by
  simp only [backwardTest, Real.fourierInv_eq', smul_eq_mul, testIntegrand, testMultiplier, inversePhase]

private theorem backwardTestVelocity_eq_integral (R e scale : ℝ → ℝ) (t : ℝ)
    (φ : 𝓢(ℝ, ℂ)) (r x : ℝ) :
    backwardTestVelocity R e scale t φ r x = ∫ ξ, testVelocityIntegrand R e scale t φ x r ξ := by
  simp only [backwardTestVelocity, Real.fourierInv_eq', smul_eq_mul, testVelocityIntegrand,
    testSymbol, testMultiplier, inversePhase]

private theorem measurable_testIntegrands {R e scale : ℝ → ℝ}
    (hR : Measurable R) (he : Measurable e) (hScale : Measurable scale)
    (t : ℝ) (φ : 𝓢(ℝ, ℂ)) (x : ℝ) :
    Measurable (Function.uncurry (testIntegrand R e scale t φ x)) ∧
      Measurable (Function.uncurry (testVelocityIntegrand R e scale t φ x)) := by
  have hFreq : Measurable (fun p : ℝ × ℝ => (p.1, 2 * Real.pi * p.2)) :=
    measurable_fst.prodMk (measurable_const.mul measurable_snd)
  have ha0 := (measurable_symbol_time_frequency hR he hScale).comp hFreq
  have hm0 := (measurable_cylindricalWindowPropagator hR he hScale t).comp hFreq
  have ha : Measurable (fun p : ℝ × ℝ => testSymbol R e scale p.1 p.2) := ha0
  have hm : Measurable (fun p : ℝ × ℝ => testMultiplier R e scale t p.1 p.2) := hm0
  have hφ0 := φ.continuous.measurable.comp (measurable_snd : Measurable (Prod.snd : ℝ × ℝ → ℝ))
  have hφ : Measurable (fun p : ℝ × ℝ => φ p.2) := hφ0
  have hPhase0 := (continuous_inversePhase x).measurable.comp
    (measurable_snd : Measurable (Prod.snd : ℝ × ℝ → ℝ))
  have hPhase : Measurable (fun p : ℝ × ℝ => inversePhase x p.2) := hPhase0
  have h1 := hPhase.mul (hm.mul hφ)
  have h2 := hPhase.mul ((ha.neg.mul hm).mul hφ)
  exact ⟨h1, h2⟩

set_option maxHeartbeats 1200000 in
private theorem exists_testIntegrand_bounds {K lo hi Q : ℝ}
    (hK : 0 ≤ K) (hlo : 0 < lo) (hhi : 0 < hi) (hQ : 0 ≤ Q) :
    ∃ C > (0 : ℝ), ∀ {R e scale : ℝ → ℝ} {s t : ℝ}, t - s ≤ 1 →
      (∀ r ∈ Icc s t, R r ∈ Icc (1 / 2 : ℝ) 2 ∧ |e r| ≤ K ∧ scale r ∈ Icc lo hi) →
      ∀ (φ : 𝓢(ℝ, ℂ)), (∀ ξ, Q < |ξ| → φ ξ = 0) →
        (∀ r ∈ Icc s t, ∀ x ξ, ‖testIntegrand R e scale t φ x r ξ‖ ≤ C * ‖φ ξ‖) ∧
        (∀ r ∈ Icc s t, ∀ x ξ, ‖testVelocityIntegrand R e scale t φ x r ξ‖ ≤ C * ‖φ ξ‖) := by
  obtain ⟨A, hA, _, _, _, _, hBound⟩ := uniform_dilatedSymbol_bounds hK hlo hhi
  let M := A * (1 + 2 * Real.pi * Q)
  let E := Real.exp M
  let C := (1 + M) * E
  have hM : 0 < M := by dsimp only [M]; positivity
  have hE : 0 < E := Real.exp_pos _
  have hC : 0 < C := by dsimp only [C]; positivity
  refine ⟨C, hC, ?_⟩
  intro R e scale s t hLen hParams φ hφ
  have hSymbolBound (r : ℝ) (hr : r ∈ Icc s t) (ξ : ℝ) (hξ : |ξ| ≤ Q) :
      ‖testSymbol R e scale r ξ‖ ≤ M := by
    obtain ⟨hRadius, hStrain, hDilation⟩ := hParams r hr
    have hFreq : |2 * Real.pi * ξ| ≤ 2 * Real.pi * Q := by
      rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * Real.pi)]
      exact mul_le_mul_of_nonneg_left hξ (by positivity)
    have hFreq' : 1 + |2 * Real.pi * ξ| ≤ 1 + 2 * Real.pi * Q := by
      linarith only [hFreq]
    exact (hBound (R r) hRadius (e r) hStrain (scale r) hDilation (2 * Real.pi * ξ)).1.trans
      (mul_le_mul_of_nonneg_left hFreq' hA.le)
  have hMultiplierBound (r : ℝ) (hr : r ∈ Icc s t) (ξ : ℝ) (hξ : |ξ| ≤ Q) :
      ‖testMultiplier R e scale t r ξ‖ ≤ E := by
    change ‖Complex.exp (∫ q in r..t, testSymbol R e scale q ξ)‖ ≤ Real.exp M
    apply (Complex.norm_exp_le_exp_norm _).trans
    apply Real.exp_le_exp.mpr
    have hInt := intervalIntegral.norm_integral_le_of_norm_le_const (a := r) (b := t)
      (f := fun q => testSymbol R e scale q ξ) (C := M) (fun q hq => by
        rw [uIoc_of_le hr.2] at hq
        exact hSymbolBound q ⟨hr.1.trans hq.1.le, hq.2⟩ ξ hξ)
    rw [abs_of_nonneg (sub_nonneg.mpr hr.2)] at hInt
    exact hInt.trans (mul_le_of_le_one_right hM.le (by linarith only [hLen, hr.1]))
  have hE_le : E ≤ C := le_mul_of_one_le_left hE.le (le_add_of_nonneg_right hM.le)
  have hME_le : M * E ≤ C :=
    mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) hE.le
  constructor
  · intro r hr x ξ
    by_cases hξ : |ξ| ≤ Q
    · simp only [testIntegrand, norm_mul, norm_inversePhase, one_mul]
      exact mul_le_mul_of_nonneg_right ((hMultiplierBound r hr ξ hξ).trans hE_le) (norm_nonneg _)
    · simp only [testIntegrand, hφ ξ (lt_of_not_ge hξ), mul_zero, norm_zero, le_refl]
  · intro r hr x ξ
    by_cases hξ : |ξ| ≤ Q
    · simp only [testVelocityIntegrand, norm_mul, norm_inversePhase, one_mul, norm_neg]
      exact mul_le_mul_of_nonneg_right ((mul_le_mul (hSymbolBound r hr ξ hξ)
        (hMultiplierBound r hr ξ hξ) (norm_nonneg _) hM.le).trans hME_le) (norm_nonneg _)
    · simp only [testVelocityIntegrand, hφ ξ (lt_of_not_ge hξ), mul_zero, norm_zero, le_refl]

private theorem integrable_time_frequency_of_bound {g : ℝ → ℝ → ℂ} {w : ℝ → ℝ}
    {s t r₁ r₂ : ℝ} (h₁ : r₁ ∈ Icc s t) (h₂ : r₂ ∈ Icc s t)
    (hg : Measurable (Function.uncurry g)) (hw : Integrable w)
    (hBound : ∀ r ∈ Icc s t, ∀ ξ, ‖g r ξ‖ ≤ w ξ) :
    Integrable (Function.uncurry g) ((volume.restrict (uIoc r₁ r₂)).prod volume) := by
  let μ := volume.restrict (uIoc r₁ r₂)
  have : IsFiniteMeasure μ := by
    change IsFiniteMeasure (volume.restrict (Ioc (min r₁ r₂) (max r₁ r₂)))
    infer_instance
  have hRMem : ∀ᵐ r ∂μ, r ∈ Icc s t :=
    (ae_restrict_mem measurableSet_uIoc).mono fun _ hr =>
      ordConnected_Icc.uIcc_subset h₁ h₂ (uIoc_subset_uIcc hr)
  have hPMem : ∀ᵐ p : ℝ × ℝ ∂μ.prod volume, p.1 ∈ Icc s t :=
    Measure.quasiMeasurePreserving_fst.tendsto_ae.eventually hRMem
  exact (hw.comp_snd μ).mono' hg.aestronglyMeasurable (hPMem.mono fun p hp => hBound p.1 hp p.2)

set_option maxHeartbeats 1200000 in
private theorem backwardTest_sub_eq_integral {R e scale : ℝ → ℝ} {s t r₁ r₂ : ℝ}
    (φ : 𝓢(ℝ, ℂ)) (x : ℝ) (h₁ : r₁ ∈ uIcc s t) (h₂ : r₂ ∈ uIcc s t)
    (hA : ∀ ξ, IntervalIntegrable (fun q => testSymbol R e scale q ξ) volume s t)
    (hf₁ : Integrable (testIntegrand R e scale t φ x r₁))
    (hf₂ : Integrable (testIntegrand R e scale t φ x r₂))
    (hg : Integrable (Function.uncurry (testVelocityIntegrand R e scale t φ x))
      ((volume.restrict (uIoc r₁ r₂)).prod volume)) :
    backwardTest R e scale t φ r₂ x - backwardTest R e scale t φ r₁ x =
      ∫ r in r₁..r₂, backwardTestVelocity R e scale t φ r x := by
  rw [backwardTest_eq_integral R e scale t φ r₂ x, backwardTest_eq_integral R e scale t φ r₁ x,
    ← integral_sub hf₂ hf₁]
  simp only [backwardTestVelocity_eq_integral]
  rw [intervalIntegral_integral_swap hg]
  apply integral_congr_ae
  refine Eventually.of_forall fun ξ => ?_
  have hMdiff : testMultiplier R e scale t r₂ ξ - testMultiplier R e scale t r₁ ξ =
      ∫ r in r₁..r₂, -testSymbol R e scale r ξ * testMultiplier R e scale t r ξ :=
    cylindricalWindowPropagator_start_sub_eq_integral (hA ξ) h₁ h₂
  simp only [testIntegrand, testVelocityIntegrand]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_mul_const, ← hMdiff]
  ring

private theorem ae_hasDerivAt_of_integrated_eq {u v : ℝ → ℂ} {s t : ℝ} (hst : s ≤ t)
    (hv : IntervalIntegrable v volume s t)
    (hEq : ∀ q ∈ Icc s t, u q - u s = ∫ r in s..q, v r) :
    ∀ᵐ r ∂volume.restrict (Icc s t), HasDerivAt u (v r) r := by
  rw [← restrict_Ioo_eq_restrict_Icc]
  filter_upwards [ae_restrict_of_ae hv.ae_hasDerivAt_integral, ae_restrict_mem measurableSet_Ioo] with r hInt hr
  have hr' : r ∈ uIcc s t := by rw [uIcc_of_le hst]; exact Ioo_subset_Icc_self hr
  have hInt' := hInt hr' s left_mem_uIcc
  refine (hInt'.const_add (u s)).congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds hr.1 hr.2] with q hq
  exact (eq_add_of_sub_eq (hEq q (Ioo_subset_Icc_self hq))).trans (add_comm _ _)

set_option maxHeartbeats 1200000 in
/-- The backward test satisfies the integrated equation on the closed time window.
The bound in space is uniform in time, and the test is Lipschitz in time
uniformly in space. The same identity gives its time derivative almost
everywhere at each fixed spatial point. -/
theorem exists_backwardTest_time_estimates {K lo hi Q : ℝ}
    (hK : 0 ≤ K) (hlo : 0 < lo) (hhi : 0 < hi) (hQ : 0 ≤ Q) :
    ∃ C > (0 : ℝ), ∀ {R e scale : ℝ → ℝ} {s t : ℝ}, s ≤ t → t - s ≤ 1 →
      Measurable R → Measurable e → Measurable scale →
      (∀ r ∈ Icc s t, R r ∈ Icc (1 / 2 : ℝ) 2 ∧ |e r| ≤ K ∧ scale r ∈ Icc lo hi) →
      ∀ (φ : 𝓢(ℝ, ℂ)), (∀ ξ, Q < |ξ| → φ ξ = 0) →
      let B := ∫ ξ : ℝ, ‖φ ξ‖
      (∀ r ∈ Icc s t, ∀ x, ‖backwardTest R e scale t φ r x‖ ≤ C * B) ∧
      (∀ r ∈ Icc s t, ∀ x, ‖backwardTestVelocity R e scale t φ r x‖ ≤ C * B) ∧
      (∀ r₁ ∈ Icc s t, ∀ r₂ ∈ Icc s t, ∀ x,
        backwardTest R e scale t φ r₂ x - backwardTest R e scale t φ r₁ x =
          ∫ r in r₁..r₂, backwardTestVelocity R e scale t φ r x) ∧
      (∀ r₁ ∈ Icc s t, ∀ r₂ ∈ Icc s t, ∀ x,
        ‖backwardTest R e scale t φ r₂ x - backwardTest R e scale t φ r₁ x‖ ≤ C * B * |r₂ - r₁|) ∧
      (∀ x, ∀ᵐ r ∂volume.restrict (Icc s t),
        HasDerivAt (fun q => backwardTest R e scale t φ q x)
          (backwardTestVelocity R e scale t φ r x) r) ∧
      (∀ᵐ r ∂volume.restrict (Icc s t), ∀ᵐ x ∂volume,
        HasDerivAt (fun q => backwardTest R e scale t φ q x)
          (backwardTestVelocity R e scale t φ r x) r) := by
  obtain ⟨C, hC, hBounds⟩ := exists_testIntegrand_bounds hK hlo hhi hQ
  refine ⟨C, hC, ?_⟩
  intro R e scale s t hst hLen hR he hScale hParams φ hφ
  obtain ⟨hfBound, hgBound⟩ := hBounds hLen hParams φ hφ
  let B := ∫ ξ : ℝ, ‖φ ξ‖
  let f := testIntegrand R e scale t φ
  let g := testVelocityIntegrand R e scale t φ
  have hMajor : Integrable (fun ξ : ℝ => C * ‖φ ξ‖) := φ.integrable.norm.const_mul C
  have hfInt (r : ℝ) (hr : r ∈ Icc s t) (x : ℝ) : Integrable (f x r) := by
    have hfMeas := (measurable_testIntegrands hR he hScale t φ x).1
    refine hMajor.mono' (hfMeas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable ?_
    exact Eventually.of_forall (hfBound r hr x)
  have hgInt (r₁ : ℝ) (h₁ : r₁ ∈ Icc s t) (r₂ : ℝ) (h₂ : r₂ ∈ Icc s t) (x : ℝ) :
      Integrable (Function.uncurry (g x)) ((volume.restrict (uIoc r₁ r₂)).prod volume) :=
    integrable_time_frequency_of_bound h₁ h₂ (measurable_testIntegrands hR he hScale t φ x).2 hMajor
      (fun r hr ξ => hgBound r hr x ξ)
  have hAInt (ξ : ℝ) : IntervalIntegrable (fun q => testSymbol R e scale q ξ) volume s t :=
    intervalIntegrable_dilatedSymbol hst hK hlo hhi hR.aemeasurable he.aemeasurable hScale.aemeasurable
      ((ae_restrict_mem measurableSet_Ioc).mono fun r hr => hParams r (Ioc_subset_Icc_self hr)) (2 * Real.pi * ξ)
  have hDiff (r₁ : ℝ) (h₁ : r₁ ∈ Icc s t) (r₂ : ℝ) (h₂ : r₂ ∈ Icc s t) (x : ℝ) :
      backwardTest R e scale t φ r₂ x - backwardTest R e scale t φ r₁ x =
        ∫ r in r₁..r₂, backwardTestVelocity R e scale t φ r x :=
    backwardTest_sub_eq_integral φ x (by rwa [uIcc_of_le hst]) (by rwa [uIcc_of_le hst])
      hAInt (hfInt r₁ h₁ x) (hfInt r₂ h₂ x) (hgInt r₁ h₁ r₂ h₂ x)
  have hs : s ∈ Icc s t := left_mem_Icc.mpr hst
  have ht : t ∈ Icc s t := right_mem_Icc.mpr hst
  have hGtime (x : ℝ) : IntervalIntegrable (fun r => backwardTestVelocity R e scale t φ r x) volume s t := by
    simp only [backwardTestVelocity_eq_integral, intervalIntegrable_iff]
    exact (hgInt s hs t ht x).integral_prod_left
  have hNormInt {q : ℝ → ℂ} (hq : ∀ ξ, ‖q ξ‖ ≤ C * ‖φ ξ‖) : ‖∫ ξ, q ξ‖ ≤ C * B :=
    (norm_integral_le_of_norm_le hMajor (Eventually.of_forall hq)).trans_eq (integral_const_mul C _)
  have hTestBound (r : ℝ) (hr : r ∈ Icc s t) (x : ℝ) :
      ‖backwardTest R e scale t φ r x‖ ≤ C * B := by
    rw [backwardTest_eq_integral]
    exact hNormInt (hfBound r hr x)
  have hTestVelocityBound (r : ℝ) (hr : r ∈ Icc s t) (x : ℝ) :
      ‖backwardTestVelocity R e scale t φ r x‖ ≤ C * B := by
    rw [backwardTestVelocity_eq_integral]
    exact hNormInt (hgBound r hr x)
  have hTestLip (r₁ : ℝ) (h₁ : r₁ ∈ Icc s t) (r₂ : ℝ) (h₂ : r₂ ∈ Icc s t) (x : ℝ) :
      ‖backwardTest R e scale t φ r₂ x - backwardTest R e scale t φ r₁ x‖ ≤ C * B * |r₂ - r₁| := by
    rw [hDiff r₁ h₁ r₂ h₂ x]
    exact intervalIntegral.norm_integral_le_of_norm_le_const fun r hr =>
      hTestVelocityBound r (ordConnected_Icc.uIcc_subset h₁ h₂ (uIoc_subset_uIcc hr)) x
  have hPoint (x : ℝ) : ∀ᵐ r ∂volume.restrict (Icc s t),
      HasDerivAt (fun q => backwardTest R e scale t φ q x) (backwardTestVelocity R e scale t φ r x) r :=
    ae_hasDerivAt_of_integrated_eq hst (hGtime x) (fun q hq => hDiff s hs q hq x)
  refine ⟨hTestBound, hTestVelocityBound, hDiff, hTestLip, hPoint, ?_⟩
  have hSpace (r : ℝ) (hr : r ∈ Icc s t) : Continuous (backwardTest R e scale t φ r) := by
    rw [show backwardTest R e scale t φ r = (fun x => ∫ ξ, f x r ξ) from
      funext (backwardTest_eq_integral R e scale t φ r)]
    exact continuous_of_dominated (fun x => (hfInt r hr x).aestronglyMeasurable)
      (fun x => Eventually.of_forall (hfBound r hr x)) hMajor
      (Eventually.of_forall fun ξ => by
        have hPhase : Continuous (fun x => inversePhase x ξ) :=
          continuous_inversePhase_uncurry.comp (continuous_id.prodMk continuous_const)
        exact hPhase.mul (continuous_const : Continuous (fun _ : ℝ => testMultiplier R e scale t r ξ * φ ξ)))
  have hV0 := (measurable_backwardTestVelocity hR he hScale t φ).comp measurable_swap
  have hV : Measurable (fun p : ℝ × ℝ => backwardTestVelocity R e scale t φ p.2 p.1) := hV0
  exact ae_hasDerivAt_time_space hst (mul_nonneg hC.le (integral_nonneg fun _ => norm_nonneg _))
    hSpace hTestLip hV hPoint

end DropFormation.Manuscript.S05.WindowBackwardTest
