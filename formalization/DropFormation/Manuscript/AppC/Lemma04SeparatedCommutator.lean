import DropFormation.Manuscript.AppC.Lemma04AngularTails
import DropFormation.Manuscript.AppC.Lemma04CommutatorHolder
import DropFormation.Manuscript.AppC.Lemma04SeparatedConvolution

/-!
# The separated-support estimate for the physical cylinder commutator

The inverse distribution can be tested by a separated translated profile.
Bounded approximation preserves a smaller gap, and the integrable kernel
tails give a pointwise representative and its Hölder estimate.
-/

set_option autoImplicit false

namespace DropFormation.Manuscript.AppC.Lemma04SeparatedConvolution

open MeasureTheory Set Filter
open scoped ContDiff FourierTransform SchwartzMap Topology
open DropFormation.Manuscript.AppC.Lemma04AngularKernelBounds
open DropFormation.Manuscript.AppC.Lemma04AngularOffOrigin
open DropFormation.Manuscript.AppC.Lemma04AngularTails
open DropFormation.Manuscript.AppC.Lemma04CommutatorExtension
open DropFormation.Manuscript.AppC.Lemma04DyadicMultiplier
open DropFormation.Manuscript.AppC.Lemma04HolderInput
open DropFormation.Manuscript.AppC.Lemma04OffZeroKernel
open DropFormation.Manuscript.AppC.Lemma04RemainderLimits
open DropFormation.Manuscript.AppC.Lemma04SchwartzApproximation

noncomputable section

private def kernelTail (R e D : ℝ) : ℝ → ℂ :=
  {z : ℝ | D < |z|}.indicator (cylinderAngularOffZero R e)

private theorem measurable_tailSet (D : ℝ) : MeasurableSet {z : ℝ | D < |z|} :=
  measurableSet_lt continuous_const.measurable continuous_abs.measurable

/-- A pointwise representative using an ordinary kernel integral. Its
fixed truncation is immaterial under the stated support gap. -/
def angularSeparatedProfile (R e d : ℝ) (χ : 𝓢(ℝ, ℝ)) (f : ℝ → ℝ) : ℝ → ℂ :=
  quadraticRemainder (kernelTail R e (d / 4)) (fun x _ : ℝ => (χ x : ℂ)) f

private theorem integral_tail_eq {R e D x : ℝ} {f : ℝ → ℝ}
    (hgap : ∀ z, |z| ≤ D → f (x - z) = 0) :
    (∫ z : ℝ, kernelTail R e D z * (f (x - z) : ℂ)) =
      ∫ z : ℝ, cylinderAngularOffZero R e z * (f (x - z) : ℂ) := by
  apply integral_congr_ae
  refine Eventually.of_forall fun z => ?_
  by_cases hz : D < |z|
  · have hmem : z ∈ {w : ℝ | D < |w|} := hz
    change kernelTail R e D z * (f (x - z) : ℂ) =
      cylinderAngularOffZero R e z * (f (x - z) : ℂ)
    exact congrArg (· * (f (x - z) : ℂ)) (indicator_of_mem hmem (cylinderAngularOffZero R e))
  · simp only [hgap z (le_of_not_gt hz), Complex.ofReal_zero, mul_zero]

/-- A support gap permits removal of the fixed cutoff from the pointwise kernel integral. -/
theorem angularSeparatedProfile_apply {R e d : ℝ} (χ : 𝓢(ℝ, ℝ)) (f : ℝ → ℝ)
    (hgap : ∀ x ∈ tsupport (χ : ℝ → ℝ), ∀ z, |z| ≤ d / 4 → f (x - z) = 0)
    (x : ℝ) :
    angularSeparatedProfile R e d χ f x =
      (χ x : ℂ) * separatedKernelIntegral (cylinderAngularOffZero R e) f x := by
  by_cases hx : χ x = 0
  · simp only [angularSeparatedProfile, quadraticRemainder, hx, Complex.ofReal_zero, zero_mul,
      mul_zero, integral_zero]
  · have hxS : x ∈ tsupport (χ : ℝ → ℝ) := subset_tsupport _ hx
    unfold angularSeparatedProfile quadraticRemainder separatedKernelIntegral
    rw [← (volume.measurePreserving_sub_left x).integral_comp (measurableEmbedding_subLeft x)
      (fun y : ℝ => cylinderAngularOffZero R e (x - y) * (f y : ℂ))]
    simp only [sub_sub_cancel]
    calc
      _ = (χ x : ℂ) * (∫ z : ℝ, kernelTail R e (d / 4) z * (f (x - z) : ℂ)) := by
        rw [← integral_const_mul]
        exact integral_congr_ae (Eventually.of_forall fun z => by ring)
      _ = _ := congrArg ((χ x : ℂ) * ·) (integral_tail_eq (R := R) (e := e) (hgap x hxS))

private theorem angularSchwartzMultiplier_eq_separated {K R e d : ℝ} (hK : 0 ≤ K)
    (hR : R ∈ Icc (1 / 2 : ℝ) 2) (he : |e| ≤ K) (hd : 0 < d)
    (g : 𝓢(ℝ, ℝ)) (hg : HasCompactSupport (g : ℝ → ℝ)) (x : ℝ)
    (hgap : ∀ y, |x - y| < d → g y = 0) :
    schwartzLineMultiplier (cylinderAngularSymbol R e) (complexSchwartz g) x =
      separatedKernelIntegral (cylinderAngularOffZero R e) g x := by
  let ψ := kernelTestAt x (complexSchwartz g)
  have hgC : HasCompactSupport (complexSchwartz g : ℝ → ℂ) :=
    hg.comp_left Complex.ofReal_zero
  have hψc : HasCompactSupport (ψ : ℝ → ℂ) := hgC.comp_homeomorph (Homeomorph.subLeft x)
  have hψaway : 0 ∉ tsupport (ψ : ℝ → ℂ) := by
    apply notMem_tsupport_iff_eventuallyEq.mpr
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hd] with z hz
    change (g (x - z) : ℂ) = 0
    rw [hgap (x - z) (by simpa only [Metric.mem_ball, Real.dist_eq, sub_zero, sub_sub_cancel] using hz),
      Complex.ofReal_zero]
  rw [schwartzLineMultiplier_eq_kernelPairing (cylinderAngularSymbol_temperate hK hR he)]
  rw [cylinderAngularOffZero_representation_compact hK hR he ψ hψc hψaway]
  unfold separatedKernelIntegral
  rw [← (volume.measurePreserving_sub_left x).integral_comp (measurableEmbedding_subLeft x)
    (fun y : ℝ => cylinderAngularOffZero R e (x - y) * (g y : ℂ))]
  simp only [ψ, kernelTestAt_apply, complexSchwartz_apply, sub_sub_cancel]

/-- With separated supports the full commutator is tested by the ordinary
pointwise kernel integral. -/
theorem angularSeparatedCommutator_pairing {K R e d B J : ℝ} (hK : 0 ≤ K)
    (hR : R ∈ Icc (1 / 2 : ℝ) 2) (he : |e| ≤ K) (hd : 0 < d)
    (χ : 𝓢(ℝ, ℝ)) (hJ : 0 ≤ J) (hχ : ∀ x, |χ x| ≤ J)
    {f : ℝ → ℝ} (hf : Continuous f) (hB : ∀ y, |f y| ≤ B)
    (hgap : ∀ x ∈ tsupport (χ : ℝ → ℝ), ∀ y, |x - y| < d → f y = 0)
    (φ : 𝓢(ℝ, ℂ)) :
    cylinderAngularCommutator R e χ (Lp.toTemperedDistribution (realProfileLInf hf hB)) φ =
      ∫ x : ℝ, φ x * angularSeparatedProfile R e d χ f x := by
  let m := cylinderAngularSymbol R e
  let χC := fun x : ℝ => (χ x : ℂ)
  let U := Lp.toTemperedDistribution (realProfileLInf hf hB)
  let S := tsupport (χ : ℝ → ℝ)
  let D := d / 4
  let p := kernelTail R e D
  have hm := cylinderAngularSymbol_temperate hK hR he
  have hχC : χC.HasTemperateGrowth := Complex.ofRealCLM.hasTemperateGrowth.comp χ.hasTemperateGrowth
  have hχU : TemperedDistribution.smulLeftCLM ℂ χC U = 0 := by
    ext1 η
    simp only [U, TemperedDistribution.smulLeftCLM_apply_apply, Lp.toTemperedDistribution_apply,
      SchwartzMap.smulLeftCLM_apply_apply hχC, smul_eq_mul, zero_apply]
    apply integral_eq_zero_of_ae
    filter_upwards [realProfileLInf_ae hf hB] with x hx
    rw [hx]
    by_cases hχx : χ x = 0
    · simp [χC, hχx]
    · have hfx := hgap x (subset_tsupport _ hχx) x (by simpa using hd)
      simp [hfx]
  have hLeft :
      cylinderAngularCommutator R e χ U φ =
        lineMultiplier m U (SchwartzMap.smulLeftCLM ℂ χC φ) := by
    change (TemperedDistribution.smulLeftCLM ℂ χC (lineMultiplier m U) -
      lineMultiplier m (TemperedDistribution.smulLeftCLM ℂ χC U)) φ = _
    have hz : lineMultiplier m (0 : 𝓢'(ℝ, ℂ)) = 0 := by simp [lineMultiplier]
    rw [hχU, hz, sub_zero, TemperedDistribution.smulLeftCLM_apply_apply]
  rw [hLeft]
  obtain ⟨g, hgB, hgConv, hgc, hgZero⟩ := exists_schwartz_approximation_with_support hf hB
  let Uₙ := fun n : ℕ => (complexSchwartz (g n) : 𝓢'(ℝ, ℂ))
  have hU (η : 𝓢(ℝ, ℂ)) : Tendsto (fun n => Uₙ n η) atTop (nhds (U η)) :=
    tendsto_schwartzProfilePairing hf hB g hgB hgConv η
  have hLin := tendsto_lineMultiplier_pairing hU m (SchwartzMap.smulLeftCLM ℂ χC φ)
  have hRadius : ∀ᶠ n : ℕ in atTop, (1 / ((n : ℝ) + 1)) < d / 2 :=
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually (Iio_mem_nhds (half_pos hd))
  have hfZero (y : ℝ) (hy : ∃ x ∈ S, |y - x| < d) : f y = 0 := by
    obtain ⟨x, hx, hxy⟩ := hy
    exact hgap x hx y (by simpa only [abs_sub_comm] using hxy)
  have hSeq : ∀ᶠ n in atTop,
      lineMultiplier m (Uₙ n) (SchwartzMap.smulLeftCLM ℂ χC φ) =
        ∫ x : ℝ, φ x * angularSeparatedProfile R e d χ (g n) x := by
    filter_upwards [hRadius] with n hn
    have hgnGap (x : ℝ) (hx : x ∈ S) (y : ℝ) (hxy : |x - y| < d / 2) :
        g n y = 0 := by
      apply hgZero S d hfZero n y
      refine ⟨x, hx, ?_⟩
      rw [abs_sub_comm]
      linarith
    have hₙProfile (x : ℝ) :
        angularSeparatedProfile R e d χ (g n) x =
          (χ x : ℂ) * separatedKernelIntegral (cylinderAngularOffZero R e) (g n) x := by
      apply angularSeparatedProfile_apply
      intro x hx z hz
      have hz' : |z| < d / 2 := hz.trans_lt (by linarith)
      exact hgnGap x hx (x - z) (by simpa only [sub_sub_cancel] using hz')
    rw [show Uₙ n = (complexSchwartz (g n) : 𝓢'(ℝ, ℂ)) from rfl,
      lineMultiplier_embeddedSchwartz hm, SchwartzMap.coe_apply]
    apply integral_congr_ae
    refine Eventually.of_forall fun x => ?_
    simp only [SchwartzMap.smulLeftCLM_apply_apply hχC, hₙProfile, smul_eq_mul]
    by_cases hχx : χ x = 0
    · simp [χC, hχx]
    · have hx : x ∈ S := subset_tsupport _ hχx
      rw [angularSchwartzMultiplier_eq_separated hK hR he (half_pos hd) (g n) (hgc n) x (hgnGap x hx)]
      dsimp only [χC]
      ring
  obtain ⟨_, _, ht⟩ := cylinderAngularKernel_uniform_tailIntegral hK
  obtain ⟨_, _, h₀⟩ := ht 0
  have hp : Integrable p := (integrable_indicator_iff (measurable_tailSet D)).2 (by
    simpa only [iteratedDeriv_zero] using (h₀ R hR e he D (by positivity : 0 < D)).1)
  have hχcont : Continuous χC := Complex.continuous_ofReal.comp χ.continuous
  have hRlim := tendsto_quadraticRemainder_pairing (r := fun x _ : ℝ => χC x) hp hJ
    (fun x _ => by simpa only [χC, Complex.norm_real, Real.norm_eq_abs] using hχ x)
    (fun _ => hχcont) (fun _ => continuous_const) (fun n => (g n).continuous) hgB hgConv φ.integrable
  exact tendsto_nhds_unique hLin (hRlim.congr' (hSeq.mono fun _ h => h.symm))

/-- The exact integral representative and its separated-support bounds. -/
def SeparatedCommutatorBounds (K α c C : ℝ) : Prop :=
    ∀ R ∈ Icc (1 / 2 : ℝ) 2, ∀ e : ℝ, |e| ≤ K →
      ∀ {d J B : ℝ}, 0 < d → 0 ≤ J → 0 ≤ B →
      ∀ (χ : 𝓢(ℝ, ℝ)) {f : ℝ → ℝ} (hf : Continuous f)
        (hB : ∀ y, |f y| ≤ B),
        (∀ x, |χ x| ≤ J) → (∀ x, |deriv χ x| ≤ J) →
        (∀ x ∈ tsupport (χ : ℝ → ℝ), ∀ y, |x - y| < d → f y = 0) →
      let v := angularSeparatedProfile R e d χ f
      let M := C * J * (1 + d⁻¹ ^ 2) * Real.exp (-c * d) * B
      Continuous v ∧ (∀ x, ‖v x‖ ≤ M) ∧ (∀ x y, ‖v x - v y‖ ≤ M * |x - y| ^ α) ∧
        ∀ φ : 𝓢(ℝ, ℂ), cylinderAngularCommutator R e χ
          (Lp.toTemperedDistribution (realProfileLInf hf hB)) φ =
            ∫ x : ℝ, φ x * v x

/-- The separated-support constants work simultaneously for all Hölder exponents. -/
theorem cylinderAngularCommutator_separated_uniform {K : ℝ} (hK : 0 ≤ K) :
    ∃ c > 0, ∃ C > 0,
      ∀ α : ℝ, 0 < α → α < 1 → SeparatedCommutatorBounds K α c C := by
  obtain ⟨c, hc, C, hC, hTail⟩ := cylinderAngularKernel_uniform_firstTail hK
  obtain ⟨_, _, hiTail⟩ := cylinderAngularKernel_uniform_tailIntegral hK
  obtain ⟨c', hc', hDecay⟩ := iteratedDeriv_cylinderAngularOffZero_decay hK
  obtain ⟨C', hC', hD₁⟩ := hDecay 1
  refine ⟨c / 2, half_pos hc, 8 * C + 1, by positivity, ?_⟩
  intro α hα hα₁ R hR e he d J B hd hJ hB₀ χ f hf hB hχ hχ' hgap
  let k := cylinderAngularOffZero R e
  let k' := deriv k
  let S := tsupport (χ : ℝ → ℝ)
  let V := {z : ℝ | d / 2 < |z|}
  let M₀ : ℝ := ∫ z : ℝ in V, ‖k z‖
  let M₁ : ℝ := ∫ z : ℝ in V, ‖k' z‖
  let P := fun x : ℝ => (χ x : ℂ) * separatedKernelIntegral k f x
  let D := 4 * C * (1 + d⁻¹ ^ 2) * Real.exp (-(c / 2) * d)
  let L := J * B * D
  let M := (8 * C + 1) * J * (1 + d⁻¹ ^ 2) * Real.exp (-(c / 2) * d) * B
  have hM₁ : 0 ≤ M₁ := integral_nonneg fun z => norm_nonneg (k' z)
  have hL : 0 ≤ L := by dsimp [L, D]; positivity
  have hTailBound : M₀ + M₁ ≤ D := by
    have h := hTail R hR e he (d / 2) (half_pos hd)
    have hInv : (d / 2)⁻¹ = 2 * d⁻¹ := by rw [inv_div, div_eq_mul_inv]
    rw [hInv, show -c * (d / 2) = -(c / 2) * d by ring] at h
    refine h.trans ?_
    dsimp only [D]
    apply mul_le_mul_of_nonneg_right _ (Real.exp_nonneg _)
    calc
      _ = C * (1 + 4 * d⁻¹ ^ 2) := by ring
      _ ≤ C * (4 * (1 + d⁻¹ ^ 2)) :=
        mul_le_mul_of_nonneg_left (by linarith) hC
      _ = _ := by ring
  have hLM : 2 * L ≤ M := by
    have hpos : 0 ≤ J * (1 + d⁻¹ ^ 2) * Real.exp (-(c / 2) * d) * B := by positivity
    apply sub_nonneg.mp
    convert hpos using 1
    dsimp only [L, D, M]
    ring
  have hk : Measurable k := by
    simpa only [k, iteratedDeriv_zero] using measurable_iteratedDeriv_cylinderAngularOffZero hK hR he 0
  have hk' : Measurable k' := by
    simpa only [k, k', iteratedDeriv_one] using measurable_iteratedDeriv_cylinderAngularOffZero hK hR he 1
  have hDer (z : ℝ) (hz : z ≠ 0) : HasDerivAt k (k' z) z := by
    simpa only [k, k', iteratedDeriv_zero, zero_add, iteratedDeriv_one] using
      hasDerivAt_iteratedDeriv_cylinderAngularOffZero hK hR he 0 hz
  have hDecay' (z : ℝ) (hz : z ≠ 0) : ‖k' z‖ ≤ C' * Real.exp (-c' * |z|) / |z| ^ 3 := by
    simpa only [k, k', iteratedDeriv_one] using hD₁ R hR e he z hz
  obtain ⟨_, _, hIT₀⟩ := hiTail 0
  obtain ⟨_, _, hIT₁⟩ := hiTail 1
  have hi₀ : IntegrableOn k V := by
    simpa only [k, V, iteratedDeriv_zero] using (hIT₀ R hR e he (d / 2) (half_pos hd)).1
  have hi₁ : IntegrableOn k' V := by
    simpa only [k, k', V, iteratedDeriv_one] using (hIT₁ R hR e he (d / 2) (half_pos hd)).1
  have hV₀ {x : ℝ} (hx : x ∈ S) : ‖separatedKernelIntegral k f x‖ ≤ M₀ * B :=
    (separatedIntegrand_integrable_and_bound (half_lt_self hd) hk hf hi₀ hB (hgap x hx)).2
  have hV₁ {x : ℝ} (hx : x ∈ S) : ‖separatedKernelIntegral k' f x‖ ≤ M₁ * B :=
    (separatedIntegrand_integrable_and_bound (half_lt_self hd) hk' hf hi₁ hB (hgap x hx)).2
  have hP_eq : angularSeparatedProfile R e d χ f = P := by
    funext x
    apply angularSeparatedProfile_apply
    intro y hy z hz
    exact hgap y hy _ (by simpa only [sub_sub_cancel] using hz.trans_lt (by linarith : d / 4 < d))
  have hP₀ (x : ℝ) : ‖P x‖ ≤ L := by
    by_cases hx : χ x = 0
    · simp only [P, hx, Complex.ofReal_zero, zero_mul, norm_zero]
      exact hL
    · have hxS : x ∈ S := subset_tsupport _ hx
      simp only [P, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      refine (mul_le_mul (hχ x) (hV₀ hxS) (norm_nonneg _) hJ).trans ?_
      have hM : M₀ ≤ D := (le_add_of_nonneg_right hM₁).trans hTailBound
      unfold L
      rw [mul_assoc, mul_comm B D]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hM hB₀) hJ
  have hP₁ (x : ℝ) : DifferentiableAt ℝ P x ∧ ‖deriv P x‖ ≤ L := by
    by_cases hx : x ∈ S
    · have hV := hasDerivAt_separatedKernelIntegral hd hc' hC'.le hk hk' hf hi₀ hB
        (hgap x hx) hDer hDecay'
      have hχd : HasDerivAt (fun z : ℝ => (χ z : ℂ)) (Complex.ofReal (deriv χ x)) x :=
        ((χ.differentiableAt : DifferentiableAt ℝ χ x).hasDerivAt).ofReal_comp
      have h := hχd.mul hV
      refine ⟨h.differentiableAt, ?_⟩
      change ‖deriv ((fun z : ℝ => (χ z : ℂ)) * separatedKernelIntegral k f) x‖ ≤ L
      rw [h.deriv]
      refine (norm_add_le _ _).trans ?_
      simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have ha := mul_le_mul (hχ' x) (hV₀ hx) (norm_nonneg _) hJ
      have hb := mul_le_mul (hχ x) (hV₁ hx) (norm_nonneg _) hJ
      refine ((add_le_add ha hb).trans_eq (show J * (M₀ * B) + J * (M₁ * B) =
        J * B * (M₀ + M₁) by ring)).trans ?_
      exact mul_le_mul_of_nonneg_left hTailBound (mul_nonneg hJ hB₀)
    · have hnear : P =ᶠ[𝓝 x] (fun _ : ℝ => (0 : ℂ)) := by
        filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hx] with y hy
        simp only [P, show χ y = 0 from hy, Complex.ofReal_zero, zero_mul]
      have h := (hasDerivAt_const x (0 : ℂ)).congr_of_eventuallyEq hnear
      exact ⟨h.differentiableAt, by rw [h.deriv, norm_zero]; exact hL⟩
  have hPD : Differentiable ℝ P := fun x => (hP₁ x).1
  have hPLip (x y : ℝ) : ‖P x - P y‖ ≤ L * |x - y| := by
    simpa only [Real.norm_eq_abs] using Convex.norm_image_sub_le_of_norm_deriv_le
      (s := Set.univ) (f := P) (fun z _ => hPD z) (fun z _ => (hP₁ z).2)
      convex_univ (mem_univ y) (mem_univ x)
  have hPHolder (x y : ℝ) : ‖P x - P y‖ ≤ M * |x - y| ^ α := by
    refine (norm_sub_le_holder_of_bound_and_lipschitz hα.le hα₁.le hL hP₀ hPLip x y).trans ?_
    rw [max_eq_right (by linarith : L ≤ 2 * L)]
    exact mul_le_mul_of_nonneg_right hLM (Real.rpow_nonneg (abs_nonneg _) _)
  refine ⟨by rw [hP_eq]; exact hPD.continuous, ?_, ?_, ?_⟩
  · intro x
    rw [hP_eq]
    exact (hP₀ x).trans (by linarith)
  · intro x y
    rw [hP_eq]
    exact hPHolder x y
  · exact angularSeparatedCommutator_pairing hK hR he hd χ hJ hχ hf hB hgap

/-- The separated-support estimate at a fixed Hölder exponent. -/
theorem cylinderAngularCommutator_separated_holder {K α : ℝ} (hK : 0 ≤ K)
    (hα : 0 < α) (hα₁ : α < 1) :
    ∃ c > 0, ∃ C > 0, SeparatedCommutatorBounds K α c C := by
  obtain ⟨c, hc, C, hC, h⟩ := cylinderAngularCommutator_separated_uniform hK
  exact ⟨c, hc, C, hC, h α hα hα₁⟩

end

end DropFormation.Manuscript.AppC.Lemma04SeparatedConvolution
