import DropFormation.Manuscript.AppC.Lemma04AngularKernelBounds
import DropFormation.Manuscript.AppC.Lemma04CylinderHolderMapping

/-!
# Hölder bounds for the cylinder multiplier in angular frequency

The physical symbol is sampled at `2πξ` for Mathlib's Fourier transform.
The symbol of the linear weighted kernel is `i m′(2πξ)`.
-/

open MeasureTheory Set
open scoped ContDiff ENNReal FourierTransform SchwartzMap

namespace DropFormation.Manuscript.AppC.Lemma04AngularHolderMapping

open Lemma04AngularKernelBounds Lemma04DyadicMultiplier Lemma04HolderInput
open Lemma04CylinderHolderMapping Lemma04LineReconstruction Lemma04LineHolderReconstruction
open Lemma04LineMultiplierHolder Lemma04OffZeroKernel
open DropFormation.Manuscript.AppD.Lemma01Convolution

noncomputable section

/-- The angular symbol of the first weighted kernel `z K(z)`. -/
def cylinderAngularLinearSymbol (R e : ℝ) : ℝ → ℂ :=
  Complex.I • cylinderAngularDerivativeSymbol R e

theorem cylinderAngularLinearSymbol_temperate {K R e : ℝ} (hK : 0 ≤ K)
    (hR : R ∈ Icc (1 / 2 : ℝ) 2) (he : |e| ≤ K) :
    (cylinderAngularLinearSymbol R e).HasTemperateGrowth := by
  change ((fun _ : ℝ => Complex.I) • cylinderAngularDerivativeSymbol R e).HasTemperateGrowth
  exact (Function.HasTemperateGrowth.const Complex.I).smul
    (cylinderAngularDerivativeSymbol_temperate hK hR he)

/-- Multiplication of the physical kernel by the spatial variable
corresponds to the symbol `i m′(2πξ)`. -/
theorem cylinderAngularLinearKernel_eq {K R e : ℝ} (hK : 0 ≤ K)
    (hR : R ∈ Icc (1 / 2 : ℝ) 2) (he : |e| ≤ K) :
    TemperedDistribution.smulLeftCLM ℂ (fun x : ℝ => (x : ℂ))
      (𝓕⁻ (regularDistribution (cylinderAngularSymbol R e)
        (cylinderAngularSymbol_temperate hK hR he))) =
      𝓕⁻ (regularDistribution (cylinderAngularLinearSymbol R e)
        (cylinderAngularLinearSymbol_temperate hK hR he)) := by
  let m := cylinderAngularSymbol R e
  let m₁ := cylinderAngularLinearSymbol R e
  let a : ℝ := 2 * Real.pi
  let c : ℂ := -(2 * (Real.pi : ℂ) * Complex.I)
  have hc : c ≠ 0 := by
    have hπ : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    exact neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero (by norm_num) hπ) Complex.I_ne_zero)
  have hm := cylinderAngularSymbol_temperate hK hR he
  have hm₁ := cylinderAngularLinearSymbol_temperate hK hR he
  have hraw := cylinderWeighted_temperate hK hR he 0
  have hderiv : deriv m = c • m₁ := by
    funext ξ
    have hi : HasDerivAt (fun x : ℝ => a * x) a ξ := by
      simpa only [id_eq, mul_one] using (hasDerivAt_id ξ).const_mul a
    have ho : HasDerivAt (cylinderWeighted R e 0)
        (deriv (cylinderWeighted R e 0) (a * ξ)) (a * ξ) :=
      ((hraw.1.differentiable (by simp)) (a * ξ)).hasDerivAt
    change deriv (cylinderWeighted R e 0 ∘ fun x : ℝ => a * x) ξ = _
    rw [(ho.scomp ξ hi).deriv]
    simp only [m₁, cylinderAngularLinearSymbol, cylinderAngularDerivativeSymbol, a, c,
      Pi.smul_apply, Complex.real_smul, smul_eq_mul, Complex.ofReal_mul, Complex.ofReal_ofNat]
    linear_combination (2 * (Real.pi : ℂ) * deriv (cylinderWeighted R e 0) (2 * Real.pi * ξ)) *
      Complex.I_mul_I
  have hreg : regularDistribution (deriv m)
      (by simpa only [iteratedDeriv_one] using iteratedDeriv_temperate hm 1) =
      c • regularDistribution m₁ hm₁ := by
    ext1 φ
    simp only [regularDistribution_apply, hderiv, Pi.smul_apply, smul_apply,
      smul_eq_mul, ← integral_const_mul]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun _ => by ring
  have hid : (fun x : ℝ => (x : ℂ)).HasTemperateGrowth := by fun_prop
  have hweight : inverseWeight = c • (fun x : ℝ => (x : ℂ)) := rfl
  have h := fourierInv_regularDistribution_iteratedDeriv hm 1
  simp only [iteratedDeriv_one, pow_one,
    hweight, TemperedDistribution.smulLeftCLM_smul hid, smul_apply] at h
  change 𝓕⁻ (regularDistribution (deriv m) _) = _ at h
  rw [hreg, FourierTransform.fourierInv_smul] at h
  simpa only [smul_smul, inv_mul_cancel₀ hc, one_smul] using
    congrArg (fun V : 𝓢'(ℝ, ℂ) => c⁻¹ • V) h.symm

private theorem inverseKernelL1_linearSymbol {K R e : ℝ} (hK : 0 ≤ K)
    (hR : R ∈ Icc (1 / 2 : ℝ) 2) (he : |e| ≤ K) (χ : 𝓢(ℝ, ℂ)) :
    inverseKernelL1 (SchwartzMap.smulLeftCLM ℂ (cylinderAngularLinearSymbol R e) χ) =
      inverseKernelL1 (SchwartzMap.smulLeftCLM ℂ (cylinderAngularDerivativeSymbol R e) χ) := by
  rw [cylinderAngularLinearSymbol,
    SchwartzMap.smulLeftCLM_smul (cylinderAngularDerivativeSymbol_temperate hK hR he)]
  simp [inverseKernelL1, FourierTransform.fourierInv_smul]

private theorem exists_angular_kernel_bound {K : ℝ} (hK : 0 ≤ K) :
    ∃ A > 0, ∀ R ∈ Icc (1 / 2 : ℝ) 2, ∀ e : ℝ, |e| ≤ K →
      ∀ n : ℕ,
        let χ := lineDyadicEnlargedCutoff n
        inverseKernelL1 (SchwartzMap.smulLeftCLM ℂ (cylinderAngularSymbol R e) χ) ≤ A * (2 : ℝ) ^ n ∧
          inverseKernelL1 (SchwartzMap.smulLeftCLM ℂ (cylinderAngularLinearSymbol R e) χ) ≤ A := by
  obtain ⟨A₁, hA₁, hHigh⟩ := cylinderAngularEnlargedHighKernel_L1 hK
  obtain ⟨A₀, hA₀, hLow⟩ := cylinderAngularEnlargedLowKernel_L1 hK
  refine ⟨A₁ + A₀, add_pos hA₁ hA₀, fun R hR e he n => ?_⟩
  dsimp only
  rw [inverseKernelL1_linearSymbol hK hR he]
  have h₀ : A₀ ≤ A₁ + A₀ := le_add_of_nonneg_left hA₁.le
  have h₁ : A₁ ≤ A₁ + A₀ := le_add_of_nonneg_right hA₀.le
  cases n with
  | zero =>
      rw [pow_zero, mul_one]
      exact ⟨(hLow R hR e he).1.trans h₀, (hLow R hR e he).2.trans h₀⟩
  | succ n =>
      have hN : 0 < (2 : ℝ) ^ n := by positivity
      have hN₁ : 1 ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
      have hN₂ : (2 : ℝ) ^ n ≤ 2 ^ (n + 1) := by
        rw [pow_succ]
        exact le_mul_of_one_le_right hN.le (by norm_num)
      have hk := hHigh R hR e he ((2 : ℝ) ^ n) hN₁ hN
      exact ⟨hk.1.trans (mul_le_mul h₁ hN₂ hN.le (add_nonneg hA₁.le hA₀.le)), hk.2.trans h₁⟩

/-- The fixed-force cylinder operator maps `C_b^{1+α}` into `C_b^α`,
with the physical angular frequency and uniform cylinder parameters. -/
theorem cylinderAngular_orderOne_holder {K α : ℝ} (hK : 0 ≤ K) (hα : 0 < α) (hα₁ : α < 1) :
    ∃ C > 0, ∀ R ∈ Icc (1 / 2 : ℝ) 2, ∀ e : ℝ, |e| ≤ K →
      ∀ {H : ℝ} {f : ℝ → ℝ}, 0 ≤ H → ∀ hf : ContDiff ℝ 1 f,
      ∀ hbound : ∀ x, |f x| ≤ H,
      (∀ x y : ℝ, |deriv f x - deriv f y| ≤ H * |x - y| ^ α) →
      ∃ u : ℝ → ℂ, ∃ hmem : MemLp u ∞ volume,
        Lp.toTemperedDistribution (hmem.toLp u) =
          lineMultiplier (cylinderAngularSymbol R e)
            (Lp.toTemperedDistribution (realProfileLInf hf.continuous hbound)) ∧
        Continuous u ∧ (∀ x, ‖u x‖ ≤ C * H) ∧
          ∀ x y : ℝ, ‖u x - u y‖ ≤ C * H * |x - y| ^ α := by
  obtain ⟨A, hA, hkernel⟩ := exists_angular_kernel_bound hK
  obtain ⟨B, hB, hinput⟩ := exists_realProfile_dyadic_bound 1 hα.le
  obtain ⟨D, hD, hmap⟩ := exists_holder_rep_lineMultiplier_of_scaled_kernel (k := 0) (r := 1) hα hα₁
  refine ⟨D * (A * B), mul_pos hD (mul_pos hA hB), ?_⟩
  intro R hR e he H f hH hf hbound hholder
  let fLp := realProfileLInf hf.continuous hbound
  have hK' (n : ℕ) : (∫ x : ℝ, ‖(𝓕⁻ (SchwartzMap.smulLeftCLM ℂ
        (cylinderAngularSymbol R e) (lineDyadicEnlargedCutoff n))) x‖) ≤
      A * ((2 : ℝ) ^ n) ^ (1 : ℝ) := by
    rw [Real.rpow_one]
    exact (hkernel R hR e he n).1
  have hF (n : ℕ) : ‖convolveSchwartzInverse (lineDyadicCutoff n) fLp‖ ≤
      (B * H) * ((2 : ℝ) ^ n) ^ (-(((0 : ℕ) : ℝ) + (1 : ℝ) + α)) := by
    simpa only [Nat.cast_zero, zero_add, Nat.cast_one] using hinput hH hf hbound
      (by simpa only [iteratedDeriv_one] using hholder) n
  obtain ⟨u, hmem, hU, hcont, hsup, hHolder⟩ :=
    hmap (cylinderAngularSymbol_temperate hK hR he) hA.le (mul_nonneg hB.le hH) fLp hK' hF
  refine ⟨u, hmem, hU, hcont.continuous, ?_, ?_⟩
  · intro x
    simpa only [iteratedDeriv_zero, mul_assoc] using hsup 0 le_rfl x
  · intro x y
    simpa only [iteratedDeriv_zero, mul_assoc] using hHolder x y

/-- The weighted kernel operator `(i m′)(D)` preserves `C_b^α`, with the
physical angular frequency and uniform cylinder parameters. -/
theorem cylinderAngular_orderZero_holder {K α : ℝ} (hK : 0 ≤ K) (hα : 0 < α) (hα₁ : α < 1) :
    ∃ C > 0, ∀ R ∈ Icc (1 / 2 : ℝ) 2, ∀ e : ℝ, |e| ≤ K →
      ∀ {H : ℝ} {f : ℝ → ℝ}, 0 ≤ H → ∀ hf : Continuous f,
      ∀ hbound : ∀ x, |f x| ≤ H,
      (∀ x y : ℝ, |f x - f y| ≤ H * |x - y| ^ α) →
      ∃ u : ℝ → ℂ, ∃ hmem : MemLp u ∞ volume,
        Lp.toTemperedDistribution (hmem.toLp u) =
          lineMultiplier (cylinderAngularLinearSymbol R e)
            (Lp.toTemperedDistribution (realProfileLInf hf hbound)) ∧
        Continuous u ∧ (∀ x, ‖u x‖ ≤ C * H) ∧
          ∀ x y : ℝ, ‖u x - u y‖ ≤ C * H * |x - y| ^ α := by
  obtain ⟨A, hA, hkernel⟩ := exists_angular_kernel_bound hK
  obtain ⟨B, hB, hinput⟩ := exists_realProfile_dyadic_bound 0 hα.le
  obtain ⟨D, hD, hmap⟩ := exists_holder_rep_lineMultiplier_of_scaled_kernel (k := 0) (r := 0) hα hα₁
  refine ⟨D * (A * B), mul_pos hD (mul_pos hA hB), ?_⟩
  intro R hR e he H f hH hf hbound hholder
  let fLp := realProfileLInf hf hbound
  have hK' (n : ℕ) : (∫ x : ℝ, ‖(𝓕⁻ (SchwartzMap.smulLeftCLM ℂ
        (cylinderAngularLinearSymbol R e) (lineDyadicEnlargedCutoff n))) x‖) ≤
      A * ((2 : ℝ) ^ n) ^ (0 : ℝ) := by
    rw [Real.rpow_zero, mul_one]
    exact (hkernel R hR e he n).2
  have hF (n : ℕ) : ‖convolveSchwartzInverse (lineDyadicCutoff n) fLp‖ ≤
      (B * H) * ((2 : ℝ) ^ n) ^ (-(((0 : ℕ) : ℝ) + (0 : ℝ) + α)) := by
    have hf₀ : ContDiff ℝ (0 : ℕ) f := contDiff_zero.mpr hf
    simpa only [zero_add, Nat.cast_zero] using hinput hH hf₀ hbound
      (by simpa only [iteratedDeriv_zero] using hholder) n
  obtain ⟨u, hmem, hU, hcont, hsup, hHolder⟩ :=
    hmap (cylinderAngularLinearSymbol_temperate hK hR he) hA.le (mul_nonneg hB.le hH) fLp hK' hF
  refine ⟨u, hmem, hU, hcont.continuous, ?_, ?_⟩
  · intro x
    simpa only [iteratedDeriv_zero, mul_assoc] using hsup 0 le_rfl x
  · intro x y
    simpa only [iteratedDeriv_zero, mul_assoc] using hHolder x y

end

end DropFormation.Manuscript.AppC.Lemma04AngularHolderMapping
