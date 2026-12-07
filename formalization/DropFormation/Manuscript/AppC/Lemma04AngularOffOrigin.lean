import DropFormation.Manuscript.AppC.Lemma04AngularKernelBounds
import DropFormation.Manuscript.AppC.Lemma04ClassicalKernel
import DropFormation.Manuscript.AppD.Lemma01FourierScaling

/-!
# The angular-frequency cylinder kernel away from the origin

The local representative of the angular multiplier is the inverse
dilation of the kernel expressed in Mathlib's Fourier coordinates.
The same dilation gives every classical derivative and preserves the
power of the spatial singularity in the exponential bounds.
-/

set_option autoImplicit false

namespace DropFormation.Manuscript.AppC.Lemma04AngularOffOrigin

open Filter MeasureTheory Set
open scoped ContDiff FourierTransform SchwartzMap Topology
open DropFormation.Manuscript.AppC.Lemma04AngularKernelBounds
open DropFormation.Manuscript.AppC.Lemma04OffZeroKernel
open DropFormation.Manuscript.AppD.Lemma01FourierScaling

noncomputable section

private abbrev angularScale : ℝ := 2 * Real.pi

private theorem angularScale_pos : 0 < angularScale :=
  mul_pos (by norm_num) Real.pi_pos

/-- The physical off-zero kernel of the angular cylinder symbol. -/
def cylinderAngularOffZero (R e x : ℝ) : ℂ :=
  (2 * Real.pi : ℝ)⁻¹ • cylinderOffZero R e 0 (x / (2 * Real.pi))

private def dilateTest (φ : 𝓢(ℝ, ℂ)) : 𝓢(ℝ, ℂ) :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
    (ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 angularScale angularScale_pos.ne')) φ

private theorem dilateTest_apply (φ : 𝓢(ℝ, ℂ)) (x : ℝ) :
    dilateTest φ x = φ (angularScale * x) := by
  simp [dilateTest, mul_comm]

private theorem hasCompactSupport_dilateTest (φ : 𝓢(ℝ, ℂ))
    (hφ : HasCompactSupport (φ : ℝ → ℂ)) :
    HasCompactSupport (dilateTest φ : ℝ → ℂ) :=
  hφ.comp_homeomorph (ContinuousLinearEquiv.unitsEquivAut ℝ
    (Units.mk0 angularScale angularScale_pos.ne')).toHomeomorph

private theorem notMem_tsupport_dilateTest (φ : 𝓢(ℝ, ℂ))
    (hφ : 0 ∉ tsupport (φ : ℝ → ℂ)) :
    0 ∉ tsupport (dilateTest φ : ℝ → ℂ) := by
  apply notMem_tsupport_iff_eventuallyEq.mpr
  have hcont : Continuous (fun x : ℝ => angularScale * x) := continuous_const.mul continuous_id
  have hscale : Tendsto (fun x : ℝ => angularScale * x) (𝓝 0) (𝓝 0) := by
    have h := hcont.continuousAt (x := (0 : ℝ))
    change Tendsto (fun x : ℝ => angularScale * x) (𝓝 0) (𝓝 (angularScale * 0)) at h
    rwa [mul_zero] at h
  have hz : (φ : ℝ → ℂ) =ᶠ[𝓝 (0 : ℝ)] 0 := notMem_tsupport_iff_eventuallyEq.mp hφ
  filter_upwards [hscale.eventually hz] with x hx
  change dilateTest φ x = 0
  rw [dilateTest_apply]
  exact hx

private theorem fourierInv_dilateTest (φ : 𝓢(ℝ, ℂ)) (ξ : ℝ) :
    (𝓕⁻ (dilateTest φ)) ξ = angularScale⁻¹ • (𝓕⁻ φ) (ξ / angularScale) := by
  have hφ : (dilateTest φ : ℝ → ℂ) = fun x : ℝ => φ (angularScale * x) :=
    funext (dilateTest_apply φ)
  rw [SchwartzMap.fourierInv_coe, hφ,
    inverseFourier_dilate (φ : ℝ → ℂ) angularScale_pos, ← SchwartzMap.fourierInv_coe]

private theorem integral_inverseDilation (g : ℝ → ℂ) :
    (∫ x : ℝ, angularScale⁻¹ • g (x / angularScale)) = ∫ x : ℝ, g x := by
  simp_rw [div_eq_mul_inv, mul_comm _ angularScale⁻¹]
  rw [integral_smul, Measure.integral_comp_inv_mul_left, abs_of_pos angularScale_pos,
    smul_smul, inv_mul_cancel₀ angularScale_pos.ne', one_smul]

private theorem angular_mul_div (x : ℝ) : angularScale * (x / angularScale) = x := by
  rw [← mul_div_assoc, mul_div_cancel_left₀ x angularScale_pos.ne']

private theorem inverse_angularDistribution_pair {R e K : ℝ} (hK : 0 ≤ K)
    (hR : R ∈ Icc (1 / 2 : ℝ) 2) (he : |e| ≤ K) (φ : 𝓢(ℝ, ℂ)) :
    (𝓕⁻ (regularDistribution (cylinderAngularSymbol R e)
      (cylinderAngularSymbol_temperate hK hR he))) φ =
    (𝓕⁻ (regularDistribution (cylinderWeighted R e 0)
      (cylinderWeighted_temperate hK hR he 0))) (dilateTest φ) := by
  simp only [TemperedDistribution.fourierInv_apply, regularDistribution_apply]
  let g (ξ : ℝ) := (𝓕⁻ φ) ξ * cylinderWeighted R e 0 (angularScale * ξ)
  change (∫ ξ : ℝ, g ξ) = ∫ ξ : ℝ, (𝓕⁻ (dilateTest φ)) ξ * cylinderWeighted R e 0 ξ
  calc
    _ = ∫ ξ : ℝ, angularScale⁻¹ • g (ξ / angularScale) := (integral_inverseDilation g).symm
    _ = _ := by
      apply integral_congr_ae
      exact Eventually.of_forall fun ξ => by
        change angularScale⁻¹ • g (ξ / angularScale) =
          (𝓕⁻ (dilateTest φ)) ξ * cylinderWeighted R e 0 ξ
        rw [fourierInv_dilateTest]
        dsimp only [g]
        rw [angular_mul_div, smul_mul_assoc]

/-- The angular inverse distribution agrees locally off zero with its
physical kernel on compactly supported Schwartz tests. -/
theorem cylinderAngularOffZero_representation_compact {R e K : ℝ} (hK : 0 ≤ K)
    (hR : R ∈ Icc (1 / 2 : ℝ) 2) (he : |e| ≤ K) (φ : 𝓢(ℝ, ℂ))
    (hcompact : HasCompactSupport (φ : ℝ → ℂ))
    (haway : 0 ∉ tsupport (φ : ℝ → ℂ)) :
    (𝓕⁻ (regularDistribution (cylinderAngularSymbol R e)
      (cylinderAngularSymbol_temperate hK hR he))) φ =
      ∫ x : ℝ, cylinderAngularOffZero R e x * φ x := by
  rw [inverse_angularDistribution_pair hK hR he,
    cylinderOffZero_representation hK hR he 0 (dilateTest φ)
      (hasCompactSupport_dilateTest φ hcompact) (notMem_tsupport_dilateTest φ haway)]
  let g (x : ℝ) := cylinderOffZero R e 0 x * φ (angularScale * x)
  have hpoint (x : ℝ) :
      angularScale⁻¹ • g (x / angularScale) = cylinderAngularOffZero R e x * φ x := by
    dsimp only [g, cylinderAngularOffZero]
    rw [angular_mul_div, smul_mul_assoc]
  calc
    _ = ∫ x : ℝ, g x := by simp only [g, dilateTest_apply]
    _ = ∫ x : ℝ, angularScale⁻¹ • g (x / angularScale) := (integral_inverseDilation g).symm
    _ = _ := integral_congr_ae (Eventually.of_forall hpoint)

private theorem hasDerivAt_classicalCylinderAngularKernelDeriv {R e K : ℝ} (hK : 0 ≤ K)
    (hR : R ∈ Icc (1 / 2 : ℝ) 2) (he : |e| ≤ K) (j : ℕ) {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt
      (fun y : ℝ => angularScale⁻¹ ^ (j + 1) •
        classicalCylinderKernelDeriv R e j (y / angularScale))
      (angularScale⁻¹ ^ (j + 1 + 1) •
        classicalCylinderKernelDeriv R e (j + 1) (x / angularScale)) x := by
  have hx' : x / angularScale ≠ 0 := div_ne_zero hx angularScale_pos.ne'
  have hraw : HasDerivAt (classicalCylinderKernelDeriv R e j)
      (classicalCylinderKernelDeriv R e (j + 1) (x / angularScale)) (x / angularScale) := by
    unfold classicalCylinderKernelDeriv
    simpa only [pow_succ, mul_assoc] using
      (hasDerivAt_cylinderOffZero hK hR he j hx').const_mul
        ((2 * (Real.pi : ℂ) * Complex.I) ^ j)
  have h := (hraw.scomp x ((hasDerivAt_id' x).div_const angularScale)).const_smul
    (angularScale⁻¹ ^ (j + 1))
  change HasDerivAt
    (fun y : ℝ => angularScale⁻¹ ^ (j + 1) •
      classicalCylinderKernelDeriv R e j (y / angularScale))
    (angularScale⁻¹ ^ (j + 1) •
      ((1 / angularScale) • classicalCylinderKernelDeriv R e (j + 1) (x / angularScale))) x at h
  rw [one_div, smul_smul, ← pow_succ] at h
  exact h

/-- The exact scaling of the ordinary derivatives of the physical kernel. -/
theorem iteratedDeriv_cylinderAngularOffZero {R e K : ℝ} (hK : 0 ≤ K)
    (hR : R ∈ Icc (1 / 2 : ℝ) 2) (he : |e| ≤ K) (j : ℕ) {x : ℝ} (hx : x ≠ 0) :
    iteratedDeriv j (cylinderAngularOffZero R e) x =
      ((2 * Real.pi : ℝ)⁻¹) ^ (j + 1) •
        classicalCylinderKernelDeriv R e j (x / (2 * Real.pi)) := by
  induction j generalizing x with
  | zero => simp [cylinderAngularOffZero, classicalCylinderKernelDeriv]
  | succ j ih =>
      rw [iteratedDeriv_succ]
      have hEq : iteratedDeriv j (cylinderAngularOffZero R e) =ᶠ[𝓝 x]
          fun y : ℝ => angularScale⁻¹ ^ (j + 1) •
            classicalCylinderKernelDeriv R e j (y / angularScale) := by
        filter_upwards [isOpen_compl_singleton.mem_nhds (show x ∈ ({0} : Set ℝ)ᶜ from hx)]
          with y hy
        exact ih hy
      exact ((hasDerivAt_classicalCylinderAngularKernelDeriv hK hR he j hx).congr_of_eventuallyEq hEq).deriv

/-- Every derivative of the physical angular-frequency cylinder kernel
has the uniform off-zero exponential estimate in Lemma C.4. -/
theorem iteratedDeriv_cylinderAngularOffZero_decay {K : ℝ} (hK : 0 ≤ K) :
    ∃ d > 0, ∀ j : ℕ, ∃ C > 0,
      ∀ R ∈ Icc (1 / 2 : ℝ) 2, ∀ e : ℝ, |e| ≤ K → ∀ x : ℝ, x ≠ 0 →
        ‖iteratedDeriv j (cylinderAngularOffZero R e) x‖ ≤
          C * Real.exp (-d * |x|) / |x| ^ (j + 2) := by
  obtain ⟨d, hd, hraw⟩ := iteratedDeriv_cylinderOffZero_decay hK
  refine ⟨d / angularScale, div_pos hd angularScale_pos, fun j => ?_⟩
  obtain ⟨C, hC⟩ := hraw j
  let B : ℝ := |C| + 1
  have hCB : C ≤ B := (le_abs_self C).trans (le_add_of_nonneg_right zero_le_one)
  have hB : 0 < B := add_pos_of_nonneg_of_pos (abs_nonneg _) zero_lt_one
  refine ⟨angularScale * B, mul_pos angularScale_pos hB, fun R hR e he x hx => ?_⟩
  have hx' : x / angularScale ≠ 0 := div_ne_zero hx angularScale_pos.ne'
  change ‖iteratedDeriv j (cylinderAngularOffZero R e) x‖ ≤
    (angularScale * B) * Real.exp (-(d / angularScale) * |x|) / |x| ^ (j + 2)
  rw [iteratedDeriv_cylinderAngularOffZero hK hR he j hx,
    ← iteratedDeriv_cylinderOffZero hK hR he j hx', norm_smul,
    Real.norm_of_nonneg (pow_nonneg (inv_nonneg.mpr angularScale_pos.le) _)]
  have h := (hC R hR e he (x / angularScale) hx').trans
    (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hCB (Real.exp_nonneg _)) (by positivity))
  have hpow : 0 ≤ angularScale⁻¹ ^ (j + 1) :=
    pow_nonneg (inv_nonneg.mpr angularScale_pos.le) _
  refine (mul_le_mul_of_nonneg_left h hpow).trans_eq ?_
  rw [abs_div, abs_of_pos angularScale_pos,
    show -d * (|x| / angularScale) = -(d / angularScale) * |x| by ring,
    div_pow, inv_pow, pow_succ angularScale (j + 1)]
  field_simp [angularScale_pos.ne', abs_ne_zero.mpr hx]

/-- The derivatives of the physical kernel are classical off the origin. -/
theorem hasDerivAt_iteratedDeriv_cylinderAngularOffZero {R e K : ℝ} (hK : 0 ≤ K)
    (hR : R ∈ Icc (1 / 2 : ℝ) 2) (he : |e| ≤ K) (j : ℕ) {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (iteratedDeriv j (cylinderAngularOffZero R e))
      (iteratedDeriv (j + 1) (cylinderAngularOffZero R e) x) x := by
  rw [iteratedDeriv_cylinderAngularOffZero hK hR he (j + 1) hx]
  have heq : iteratedDeriv j (cylinderAngularOffZero R e) =ᶠ[𝓝 x]
      fun y : ℝ => angularScale⁻¹ ^ (j + 1) •
        classicalCylinderKernelDeriv R e j (y / angularScale) := by
    filter_upwards [isOpen_compl_singleton.mem_nhds (show x ∈ ({0} : Set ℝ)ᶜ from hx)]
      with y hy
    exact iteratedDeriv_cylinderAngularOffZero hK hR he j hy
  exact (hasDerivAt_classicalCylinderAngularKernelDeriv hK hR he j hx).congr_of_eventuallyEq heq

theorem measurable_iteratedDeriv_cylinderAngularOffZero {R e K : ℝ} (hK : 0 ≤ K)
    (hR : R ∈ Icc (1 / 2 : ℝ) 2) (he : |e| ≤ K) (j : ℕ) :
    Measurable (iteratedDeriv j (cylinderAngularOffZero R e)) := by
  apply measurable_of_continuousOn_compl_singleton 0
  intro x hx
  exact (hasDerivAt_iteratedDeriv_cylinderAngularOffZero hK hR he j hx).continuousAt.continuousWithinAt

end

end DropFormation.Manuscript.AppC.Lemma04AngularOffOrigin
