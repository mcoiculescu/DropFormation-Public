import DropFormation.Manuscript.AppC.Lemma04OffZeroKernel

/-!
# The real cylinder multiplier and its off-zero kernel

The holomorphic strip and linear growth of the cylindrical symbol make its
real restriction temperate. Its differentiated inverse Fourier integrals
therefore represent the kernel off the origin and inherit the contour bound.
-/

set_option autoImplicit false

namespace DropFormation.Manuscript.AppC.Lemma04OffZeroKernel

open Complex Set MeasureTheory LineDeriv
open DropFormation.Manuscript.AppC.Lemma04Strip
open scoped ContDiff FourierTransform RealInnerProductSpace SchwartzMap

noncomputable section

private theorem hasDerivAt_realRestriction {f : ℂ → ℂ} {x : ℝ} {v : ℂ}
    (hf : HasDerivAt f v (x : ℂ)) :
    HasDerivAt (fun t : ℝ => f (t : ℂ)) v x := by
  simpa [Function.comp_def] using
    ((hf.complexToReal_fderiv).comp x Complex.ofRealCLM.hasFDerivAt).hasDerivAt

/-- Differentiating the restriction to real frequencies agrees with
restricting the complex derivative at every order. -/
theorem iteratedDeriv_realRestriction {f : ℂ → ℂ} {U : Set ℂ}
    (hf : AnalyticOnNhd ℂ f U) (hU : ∀ x : ℝ, (x : ℂ) ∈ U) (n : ℕ) :
    iteratedDeriv n (fun t : ℝ => f (t : ℂ)) =
      fun t : ℝ => iteratedDeriv n f (t : ℂ) := by
  have hder (j : ℕ) : AnalyticOnNhd ℂ (iteratedDeriv j f) U := by
    induction j with
    | zero => simpa only [iteratedDeriv_zero] using hf
    | succ j hj => rw [iteratedDeriv_succ]; exact hj.deriv
  induction n with
  | zero => simp only [iteratedDeriv_zero]
  | succ n ih =>
      simp only [iteratedDeriv_succ]
      rw [ih]
      funext x
      apply HasDerivAt.deriv
      exact hasDerivAt_realRestriction ((hder n _ (hU x)).differentiableAt.hasDerivAt)

/-- A polynomial bound in a strip and Cauchy's inequality give temperate
growth of the real restriction. -/
theorem realRestriction_temperate_of_strip {f : ℂ → ℂ} {ε d C : ℝ} (k : ℕ)
    (hd : 0 < d) (hdε : d < ε) (hC : 0 ≤ C)
    (hf : AnalyticOnNhd ℂ f {z : ℂ | |z.im| < ε})
    (hbound : ∀ z : ℂ, |z.im| ≤ d → ‖f z‖ ≤ C * (1 + ‖z‖) ^ k) :
    (fun t : ℝ => f (t : ℂ)).HasTemperateGrowth := by
  have hReal (x : ℝ) : (x : ℂ) ∈ {z : ℂ | |z.im| < ε} := by
    simpa using hd.trans hdε
  refine ⟨contDiff_iff_contDiffAt.2 (fun x => ?_), fun n => ?_⟩
  · exact (((hf _ (hReal x)).contDiffAt.restrict_scalars ℝ) :
      ContDiffAt ℝ ∞ f (x : ℂ)).comp x Complex.ofRealCLM.contDiff.contDiffAt
  · refine ⟨k, (n.factorial : ℝ) * (C * (1 + d) ^ k) / d ^ n, fun x => ?_⟩
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv,
      iteratedDeriv_realRestriction hf hReal n]
    have hIm (z : ℂ) (hz : z ∈ Metric.closedBall (x : ℂ) d) : |z.im| ≤ d := by
      have h := (Complex.abs_im_le_norm (z - (x : ℂ))).trans
        (by simpa only [Metric.mem_closedBall, dist_eq_norm] using hz)
      simpa only [Complex.sub_im, Complex.ofReal_im, sub_zero] using h
    have hsub : Metric.closedBall (x : ℂ) d ⊆ {z : ℂ | |z.im| < ε} :=
      fun z hz => (hIm z hz).trans_lt hdε
    have hb (z : ℂ) (hz : z ∈ Metric.sphere (x : ℂ) d) :
        ‖f z‖ ≤ C * ((1 + d) * (1 + ‖x‖)) ^ k := by
      have hznear := Metric.sphere_subset_closedBall hz
      have hN : ‖z‖ ≤ d + ‖x‖ := by
        calc
          ‖z‖ = ‖z - (x : ℂ) + (x : ℂ)‖ := by rw [sub_add_cancel]
          _ ≤ ‖z - (x : ℂ)‖ + ‖(x : ℂ)‖ := norm_add_le _ _
          _ ≤ d + ‖x‖ := by
            rw [Complex.norm_real]
            exact add_le_add (by simpa only [Metric.mem_closedBall, dist_eq_norm] using hznear)
              le_rfl
      have h1 : 1 + ‖z‖ ≤ (1 + d) * (1 + ‖x‖) := by
        nlinarith only [hN, mul_nonneg hd.le (norm_nonneg x)]
      exact (hbound z (hIm z hznear)).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h1 _) hC)
    have hc := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le
      n hd (hf.differentiableOn.mono (Metric.closure_ball_subset_closedBall.trans hsub)).diffContOnCl hb
    refine hc.trans_eq ?_
    rw [mul_pow]
    ring

/-- The fixed-force cylindrical symbol has linear growth on a strip. -/
theorem cylinderMultiplier_strip_linear_growth {K : ℝ} (hK : 0 ≤ K)
    {R e : ℝ} (hR : R ∈ Icc (1 / 2 : ℝ) 2) (he : |e| ≤ K) :
    ∃ ε d C : ℝ, 0 < d ∧ d < ε ∧ 0 ≤ C ∧
      AnalyticOnNhd ℂ (cylinderMultiplier R e) {z : ℂ | |z.im| < ε} ∧
      ∀ z : ℂ, |z.im| ≤ d → ‖cylinderMultiplier R e z‖ ≤ C * (1 + ‖z‖) := by
  obtain ⟨ε, hε, hStrip⟩ := cylinderMultiplier_analytic_on_strip
  obtain ⟨ρ, hρ, B, hB, hSector⟩ := cylinderMultiplier_sector_bounds hK
  let d : ℝ := min 1 (ε / 2)
  have hd : 0 < d := lt_min one_pos (by positivity)
  have hdε : d < ε := (min_le_right _ _).trans_lt (half_lt_self hε)
  have hStrip' := hStrip R hR e
  let A := Metric.closedBall (0 : ℂ) (ρ + 1) ∩ {z : ℂ | |z.im| ≤ d}
  have hA : IsCompact A := (isCompact_closedBall _ _).inter_right
    (isClosed_le (continuous_abs.comp Complex.continuous_im) continuous_const)
  have hA0 : (0 : ℂ) ∈ A := ⟨Metric.mem_closedBall_self (by linarith), by simpa using hd.le⟩
  have hAsub : A ⊆ {z : ℂ | |z.im| < ε} := fun _ hz => hz.2.trans_lt hdε
  obtain ⟨a, _, ha⟩ := hA.exists_isMaxOn ⟨0, hA0⟩
    (hStrip'.continuousOn.mono hAsub).norm
  let C := B + ‖cylinderMultiplier R e a‖ + 1
  have hC : 0 ≤ C := by dsimp [C]; positivity
  refine ⟨ε, d, C, hd, hdε, hC, hStrip', fun z hz => ?_⟩
  have ht (z : ℂ) (hz : |z.im| ≤ d) (hr : ρ ≤ z.re) :
      ‖cylinderMultiplier R e z‖ ≤ B + ‖z‖ / 2 := by
    have harg := abs_arg_le_quarter_pi (by linarith)
      (hz.trans ((min_le_left _ _).trans (hρ.trans hr)))
    have hM := (hSector R hR e he).2 z (hr.trans (Complex.re_le_norm z)) harg
    calc
      ‖cylinderMultiplier R e z‖ =
          ‖(cylinderMultiplier R e z + (1 / 2 : ℂ) * z) - (1 / 2 : ℂ) * z‖ := by
        rw [add_sub_cancel_right]
      _ ≤ B + ‖z‖ / 2 := by
        have hh := (norm_sub_le (cylinderMultiplier R e z + (1 / 2 : ℂ) * z) ((1 / 2 : ℂ) * z)).trans
          (add_le_add hM le_rfl)
        simpa [norm_mul, norm_div, div_eq_mul_inv, mul_comm] using hh
  have hO : ‖cylinderMultiplier R e z‖ ≤ B + ‖cylinderMultiplier R e a‖ + ‖z‖ / 2 := by
    have hMid : B + ‖z‖ / 2 ≤ B + ‖cylinderMultiplier R e a‖ + ‖z‖ / 2 :=
      add_le_add (le_add_of_nonneg_right (norm_nonneg _)) le_rfl
    by_cases hr : ρ ≤ z.re
    · exact (ht z hz hr).trans hMid
    by_cases hl : ρ ≤ -z.re
    · have hh := ht (-z) (by simpa using hz) (by simpa using hl)
      rw [cylinderMultiplier_neg, norm_neg] at hh
      exact hh.trans hMid
    have hn : ‖z‖ ≤ ρ + 1 := (Complex.norm_le_abs_re_add_abs_im _).trans
      (add_le_add (abs_le.mpr (by constructor <;> linarith)) (hz.trans (min_le_left _ _)))
    have hlocal : z ∈ A := ⟨by simpa [A, Metric.mem_closedBall, dist_zero_right] using hn, hz⟩
    calc
      _ ≤ ‖cylinderMultiplier R e a‖ := ha hlocal
      _ ≤ B + ‖cylinderMultiplier R e a‖ := le_add_of_nonneg_left hB.le
      _ ≤ _ := le_add_of_nonneg_right (by positivity)
  exact hO.trans (by dsimp [C]; nlinarith [norm_nonneg z, norm_nonneg (cylinderMultiplier R e a)])

/-- The real restriction of the symbol for the j-th derivative of the kernel. -/
def cylinderWeighted (R e : ℝ) (j : ℕ) (x : ℝ) : ℂ :=
  (x : ℂ) ^ j * cylinderMultiplier R e (x : ℂ)

theorem cylinderWeighted_temperate {R e K : ℝ} (hK : 0 ≤ K)
    (hR : R ∈ Icc (1 / 2 : ℝ) 2) (he : |e| ≤ K) (j : ℕ) :
    (cylinderWeighted R e j).HasTemperateGrowth := by
  obtain ⟨ε, d, C, hd, hde, hC, hf, hb⟩ := cylinderMultiplier_strip_linear_growth hK hR he
  refine realRestriction_temperate_of_strip (j + 1) hd hde hC
    ((analyticOnNhd_id.pow j).mul hf) (fun z hz => ?_)
  change ‖z ^ j * cylinderMultiplier R e z‖ ≤ C * (1 + ‖z‖) ^ (j + 1)
  rw [norm_mul, norm_pow, pow_succ]
  have hpow := pow_le_pow_left₀ (norm_nonneg z) (show ‖z‖ ≤ 1 + ‖z‖ by linarith) j
  exact (mul_le_mul hpow (hb z hz) (norm_nonneg _) (by positivity)).trans_eq (by ring)

theorem iteratedDeriv_cylinderWeighted {R e K : ℝ} (hK : 0 ≤ K)
    (hR : R ∈ Icc (1 / 2 : ℝ) 2) (he : |e| ≤ K) (j n : ℕ) :
    iteratedDeriv n (cylinderWeighted R e j) = fun x : ℝ =>
      iteratedDeriv n (fun z : ℂ => z ^ j * cylinderMultiplier R e z) (x : ℂ) := by
  obtain ⟨ε, d, C, hd, hde, hC, hf, hb⟩ := cylinderMultiplier_strip_linear_growth hK hR he
  exact iteratedDeriv_realRestriction ((analyticOnNhd_id.pow j).mul hf)
    (fun _ => by simpa using hd.trans hde) n

/-- Ordinary Fourier kernel of the differentiated weighted symbol. -/
def cylinderWeightedInverse (R e : ℝ) (j : ℕ) (x : ℝ) : ℂ :=
  𝓕⁻ (iteratedDeriv (j + 2) (cylinderWeighted R e j)) x

/-- The off-zero kernel of the weighted symbol. The usual spatial derivative
kernel also carries the frequency normalization factor (2πi)^j. -/
def cylinderOffZero (R e : ℝ) (j : ℕ) (x : ℝ) : ℂ :=
  cylinderWeightedInverse R e j x / inverseWeight x ^ (j + 2)

/-- The contour estimate gives exponential decay with the spatial weight
prescribed by j+2 frequency derivatives. -/
theorem cylinderOffZero_decay {K : ℝ} (hK : 0 ≤ K) :
    ∃ d > 0, ∀ j : ℕ, ∃ C : ℝ,
      ∀ R ∈ Icc (1 / 2 : ℝ) 2, ∀ e : ℝ, |e| ≤ K → ∀ x : ℝ, x ≠ 0 →
        ‖cylinderOffZero R e j x‖ ≤ C * Real.exp (-d * |x|) / |x| ^ (j + 2) := by
  obtain ⟨d, hd, hDecay⟩ := cylinderMultiplier_weighted_fourier_tail hK
  refine ⟨d * (2 * Real.pi), by positivity, fun j => ?_⟩
  obtain ⟨C, hC⟩ := hDecay j
  refine ⟨C / (2 * Real.pi) ^ (j + 2), fun R hR e he x hx => ?_⟩
  have hExp (k : ℝ) :
      (↑(2 * Real.pi * inner ℝ k x) : ℂ) * Complex.I =
        Complex.I * (↑(2 * Real.pi * x) : ℂ) * (k : ℂ) := by
    rw [Real.inner_apply]
    push_cast
    ring
  have hFourier :
      ‖cylinderWeightedInverse R e j x‖ ≤ Real.exp (-(d * (2 * Real.pi)) * |x|) * C := by
    unfold cylinderWeightedInverse
    rw [Real.fourierInv_eq', iteratedDeriv_cylinderWeighted hK hR he j (j + 2)]
    simp only [hExp, smul_eq_mul]
    have h := hC R hR e he (2 * Real.pi * x)
    rwa [abs_mul, abs_of_nonneg (show 0 ≤ 2 * Real.pi by positivity),
      show -d * (2 * Real.pi * |x|) = -(d * (2 * Real.pi)) * |x| by ring] at h
  have hNorm : ‖inverseWeight x‖ = (2 * Real.pi) * |x| := by
    simp [inverseWeight, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (show 0 ≤ Real.pi by positivity)]
  rw [cylinderOffZero, norm_div, norm_pow, hNorm, mul_pow]
  have hle := div_le_div_of_nonneg_right hFourier (by positivity :
    0 ≤ (2 * Real.pi) ^ (j + 2) * |x| ^ (j + 2))
  refine hle.trans_eq ?_
  have hπ : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  have hx' : |x| ≠ 0 := abs_ne_zero.mpr hx
  field_simp [hπ, hx']


theorem integrable_iteratedDeriv_cylinderWeighted {R e K : ℝ} (hK : 0 ≤ K)
    (hR : R ∈ Icc (1 / 2 : ℝ) 2) (he : |e| ≤ K) (j : ℕ) :
    Integrable (iteratedDeriv (j + 2) (cylinderWeighted R e j)) := by
  obtain ⟨d, hd, hIntegrable⟩ := cylinderMultiplier_uniform_integrable_horizontal_lines hK
  obtain ⟨C, hC⟩ := hIntegrable j
  have h := (hC R hR e he 0 (by simpa using hd.le)).1
  rw [iteratedDeriv_cylinderWeighted hK hR he j (j + 2)]
  simpa only [Complex.ofReal_zero, zero_mul, add_zero] using h

/-- The off-zero formula represents the actual cylindrical multiplier on
every compactly supported Schwartz test away from the origin. -/
theorem cylinderOffZero_representation {R e K : ℝ} (hK : 0 ≤ K)
    (hR : R ∈ Icc (1 / 2 : ℝ) 2) (he : |e| ≤ K) (j : ℕ)
    (φ : 𝓢(ℝ, ℂ)) (hcompact : HasCompactSupport (φ : ℝ → ℂ))
    (haway : 0 ∉ tsupport (φ : ℝ → ℂ)) :
    (𝓕⁻ (regularDistribution (cylinderWeighted R e j)
      (cylinderWeighted_temperate hK hR he j))) φ =
      ∫ x : ℝ, cylinderOffZero R e j x * φ x :=
  inverseDistribution_apply_off_zero (cylinderWeighted_temperate hK hR he j)
    (j + 2) (integrable_iteratedDeriv_cylinderWeighted hK hR he j) φ hcompact haway


private theorem smul_frequency_regularDistribution {g : ℝ → ℂ} (hg : g.HasTemperateGrowth) :
    TemperedDistribution.smulLeftCLM ℂ (fun x : ℝ => (x : ℂ)) (regularDistribution g hg) =
      regularDistribution (fun x : ℝ => (x : ℂ) * g x)
        ((show (fun x : ℝ => (x : ℂ)).HasTemperateGrowth by fun_prop).mul hg) := by
  ext1 φ
  have hfreq : (fun x : ℝ => (x : ℂ)).HasTemperateGrowth := by fun_prop
  simp only [TemperedDistribution.smulLeftCLM_apply_apply, regularDistribution_apply,
    SchwartzMap.smulLeftCLM_apply_apply hfreq, smul_eq_mul]
  apply integral_congr_ae
  filter_upwards with x
  ring

/-- In the standard Fourier convention each spatial derivative contributes
the frequency factor \(2\pi i\,\xi\). -/
theorem spatialDeriv_fourierInv_regularDistribution {g : ℝ → ℂ}
    (hg : g.HasTemperateGrowth) :
    ∂_{(1 : ℝ)} (𝓕⁻ (regularDistribution g hg)) =
      ((2 : ℂ) * (Real.pi : ℂ) * Complex.I) •
        𝓕⁻ (regularDistribution (fun x : ℝ => (x : ℂ) * g x)
          ((show (fun x : ℝ => (x : ℂ)).HasTemperateGrowth by fun_prop).mul hg)) := by
  have hf : (fun x : ℝ => (↑(inner ℝ x (1 : ℝ)) : ℂ)) = fun x : ℝ => (x : ℂ) := by
    funext x
    simp
  rw [TemperedDistribution.lineDerivOp_fourierInv_eq, hf, smul_frequency_regularDistribution,
    FourierTransform.fourierInv_smul]

theorem spatialDeriv_cylinderWeighted {R e K : ℝ} (hK : 0 ≤ K)
    (hR : R ∈ Icc (1 / 2 : ℝ) 2) (he : |e| ≤ K) (j : ℕ) :
    ∂_{(1 : ℝ)} (𝓕⁻ (regularDistribution (cylinderWeighted R e j)
        (cylinderWeighted_temperate hK hR he j))) =
      ((2 : ℂ) * (Real.pi : ℂ) * Complex.I) •
        𝓕⁻ (regularDistribution (cylinderWeighted R e (j + 1))
          (cylinderWeighted_temperate hK hR he (j + 1))) := by
  have h := spatialDeriv_fourierInv_regularDistribution (cylinderWeighted_temperate hK hR he j)
  have hfun : (fun x : ℝ => (x : ℂ) * cylinderWeighted R e j x) =
      cylinderWeighted R e (j + 1) := by
    funext x
    simp only [cylinderWeighted, pow_succ]
    ring
  have hEq {f₁ f₂ : ℝ → ℂ} (h₁ : f₁.HasTemperateGrowth) (h₂ : f₂.HasTemperateGrowth)
      (hf : f₁ = f₂) : regularDistribution f₁ h₁ = regularDistribution f₂ h₂ := by
    subst f₂
    rfl
  rwa [hEq _ (cylinderWeighted_temperate hK hR he (j + 1)) hfun] at h

/-- The j-th distributional derivative of the cylindrical kernel, in the
standard Fourier convention. -/
theorem iteratedSpatialDeriv_cylinderKernel {R e K : ℝ} (hK : 0 ≤ K)
    (hR : R ∈ Icc (1 / 2 : ℝ) 2) (he : |e| ≤ K) (j : ℕ) :
    ((fun U : 𝓢'(ℝ, ℂ) => ∂_{(1 : ℝ)} U)^[j])
        (𝓕⁻ (regularDistribution (cylinderWeighted R e 0)
          (cylinderWeighted_temperate hK hR he 0))) =
      ((2 : ℂ) * (Real.pi : ℂ) * Complex.I) ^ j •
        𝓕⁻ (regularDistribution (cylinderWeighted R e j)
          (cylinderWeighted_temperate hK hR he j)) := by
  induction j with
  | zero => simp
  | succ j ih =>
      rw [Function.iterate_succ_apply', ih, lineDerivOp_smul,
        spatialDeriv_cylinderWeighted hK hR he j, smul_smul, pow_succ]

/-- Representation of the j-th distributional derivative of the cylindrical
kernel on tests whose compact support misses the origin. -/
theorem cylinderKernel_derivative_off_zero {R e K : ℝ} (hK : 0 ≤ K)
    (hR : R ∈ Icc (1 / 2 : ℝ) 2) (he : |e| ≤ K) (j : ℕ)
    (φ : 𝓢(ℝ, ℂ)) (hcompact : HasCompactSupport (φ : ℝ → ℂ))
    (haway : 0 ∉ tsupport (φ : ℝ → ℂ)) :
    ((fun U : 𝓢'(ℝ, ℂ) => ∂_{(1 : ℝ)} U)^[j])
        (𝓕⁻ (regularDistribution (cylinderWeighted R e 0)
          (cylinderWeighted_temperate hK hR he 0))) φ =
      ∫ x : ℝ, (((2 : ℂ) * (Real.pi : ℂ) * Complex.I) ^ j * cylinderOffZero R e j x) * φ x := by
  rw [iteratedSpatialDeriv_cylinderKernel hK hR he j]
  change ((2 : ℂ) * (Real.pi : ℂ) * Complex.I) ^ j *
      (𝓕⁻ (regularDistribution (cylinderWeighted R e j)
        (cylinderWeighted_temperate hK hR he j))) φ = _
  rw [cylinderOffZero_representation hK hR he j φ hcompact haway]
  simp only [mul_assoc, integral_const_mul]

end

end DropFormation.Manuscript.AppC.Lemma04OffZeroKernel
