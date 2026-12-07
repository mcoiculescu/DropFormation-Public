import DropFormation.Manuscript.AppC.Lemma04DyadicKernelBounds
import DropFormation.Manuscript.AppC.Lemma04HolderInput
import DropFormation.Manuscript.AppC.Lemma04LineMultiplierHolder

/-!
# Hölder mapping for the fixed-force cylinder symbol

The order-one symbol and its order-zero frequency derivative satisfy the
line dyadic kernel estimates. The bounded Hölder mapping follows by
reconstruction at every frequency.
-/

open MeasureTheory Set
open scoped ContDiff ENNReal FourierTransform SchwartzMap Topology

namespace DropFormation.Manuscript.AppC.Lemma04CylinderHolderMapping

open Lemma04DyadicMultiplier Lemma04HolderInput
open Lemma04LineReconstruction Lemma04LineHolderReconstruction Lemma04LineMultiplierHolder
open Lemma04OffZeroKernel
open DropFormation.Manuscript.AppD.Lemma01Convolution
open DropFormation.Manuscript.S07.Lemma03DyadicHolder

noncomputable section

private theorem scale_positive (n : ℕ) : 0 < (2 : ℝ) ^ n := by positivity

/-- A bounded real profile with an α-Hölder derivative of order r has
dyadic blocks bounded by the scale to power −(r+α). -/
theorem exists_realProfile_dyadic_bound (r : ℕ) {α : ℝ} (hα : 0 ≤ α) :
    ∃ C > 0, ∀ {H : ℝ} {f : ℝ → ℝ}, 0 ≤ H → ∀ hf : ContDiff ℝ r f,
      ∀ hbound : ∀ x, |f x| ≤ H,
      (∀ x y : ℝ, |iteratedDeriv r f x - iteratedDeriv r f y| ≤ H * |x - y| ^ α) →
      ∀ n, ‖convolveSchwartzInverse (lineDyadicCutoff n) (realProfileLInf hf.continuous hbound)‖ ≤
        (C * H) * ((2 : ℝ) ^ n) ^ (-((r : ℝ) + α)) := by
  let s : ℝ := (r : ℝ) + α
  let A : ℝ := ∫ x : ℝ, ‖(𝓕⁻ lineLowCutoff) x‖
  let D : ℝ := (2 : ℝ) ^ s * highKernelMoment s
  let C : ℝ := 1 + A + D
  have hA : 0 ≤ A := integral_nonneg fun _ => norm_nonneg _
  have hD : 0 ≤ D := mul_nonneg (Real.rpow_nonneg (by norm_num) _) (highKernelMoment_nonneg _)
  have hC : 0 < C := by dsimp only [C]; positivity
  have hAC : A ≤ C := by dsimp only [C]; linarith
  have hDC : D ≤ C := by dsimp only [C]; linarith
  refine ⟨C, hC, fun {H f} hH hf hbound hholder n => ?_⟩
  cases n with
  | zero =>
      rw [pow_zero, Real.one_rpow, mul_one]
      calc
        _ ≤ A * ‖realProfileLInf hf.continuous hbound‖ :=
          norm_convolveSchwartzInverse_apply_le lineLowCutoff _
        _ ≤ A * H :=
          mul_le_mul_of_nonneg_left (norm_realProfileLInf_le hf.continuous hH hbound) hA
        _ ≤ _ := mul_le_mul_of_nonneg_right hAC hH
  | succ n =>
      let N : ℝ := (2 : ℝ) ^ n
      let N' : ℝ := (2 : ℝ) ^ (n + 1)
      have hN := scale_positive n
      have hN' := scale_positive (n + 1)
      have hscale : N ^ (-s) = (2 : ℝ) ^ s * N' ^ (-s) := by
        have ht : (0 : ℝ) < 2 := by norm_num
        have hcancel : (2 : ℝ) ^ s * 2 ^ (-s) = 1 := by rw [← Real.rpow_add ht]; simp
        dsimp only [N']
        rw [pow_succ]
        change N ^ (-s) = (2 : ℝ) ^ s * (N * 2) ^ (-s)
        rw [Real.mul_rpow hN.le ht.le, mul_left_comm ((2 : ℝ) ^ s), hcancel, mul_one]
      have h := norm_realProfileHighBlock_le hN hα hH hf hbound hholder
      change ‖convolveSchwartzInverse (lineHighCutoff N hN)
        (realProfileLInf hf.continuous hbound)‖ ≤ N ^ (-s) * highKernelMoment s * H at h
      calc
        _ ≤ N ^ (-s) * highKernelMoment s * H := h
        _ = (D * H) * N' ^ (-s) := by rw [hscale]; dsimp only [D]; ac_rfl
        _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hDC hH)
          (Real.rpow_nonneg hN'.le _)

private theorem exists_cylinder_kernel_bound {K : ℝ} (hK : 0 ≤ K) :
    ∃ A > 0, ∀ R ∈ Icc (1 / 2 : ℝ) 2, ∀ e : ℝ, |e| ≤ K →
      ∀ n : ℕ,
        let m := cylinderWeighted R e 0
        let χ := lineDyadicEnlargedCutoff n
        inverseKernelL1 (SchwartzMap.smulLeftCLM ℂ m χ) ≤ A * (2 : ℝ) ^ n ∧
          inverseKernelL1 (SchwartzMap.smulLeftCLM ℂ (deriv m) χ) ≤ A := by
  obtain ⟨A₁, hA₁, hHigh⟩ := cylinderEnlargedHighKernel_L1 hK
  obtain ⟨A₀, hA₀, hLow⟩ := cylinderEnlargedLowKernel_L1 hK
  refine ⟨A₁ + A₀, add_pos hA₁ hA₀, fun R hR e he n => ?_⟩
  have h₀ : A₀ ≤ A₁ + A₀ := le_add_of_nonneg_left hA₁.le
  have h₁ : A₁ ≤ A₁ + A₀ := le_add_of_nonneg_right hA₀.le
  cases n with
  | zero =>
      rw [pow_zero, mul_one]
      exact ⟨(hLow R hR e he).1.trans h₀, (hLow R hR e he).2.trans h₀⟩
  | succ n =>
      have hN := scale_positive n
      have hN₁ : 1 ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
      have hN₂ : (2 : ℝ) ^ n ≤ 2 ^ (n + 1) := by
        rw [pow_succ]
        exact le_mul_of_one_le_right hN.le (by norm_num)
      have hk := hHigh R hR e he ((2 : ℝ) ^ n) hN₁ hN
      exact ⟨hk.1.trans (mul_le_mul h₁ hN₂ hN.le (add_nonneg hA₁.le hA₀.le)), hk.2.trans h₁⟩

/-- The fixed-force cylinder symbol maps bounded C¹ plus Hölder profiles
into bounded Hölder profiles, with uniform constants in the stated range. -/
theorem cylinderWeighted_orderOne_holder {K α : ℝ} (hK : 0 ≤ K) (hα : 0 < α) (hα₁ : α < 1) :
    ∃ C > 0, ∀ R ∈ Icc (1 / 2 : ℝ) 2, ∀ e : ℝ, |e| ≤ K →
      ∀ {H : ℝ} {f : ℝ → ℝ}, 0 ≤ H → ∀ hf : ContDiff ℝ 1 f,
      ∀ hbound : ∀ x, |f x| ≤ H,
      (∀ x y : ℝ, |deriv f x - deriv f y| ≤ H * |x - y| ^ α) →
      ∃ u : ℝ → ℂ, ∃ hmem : MemLp u ∞ volume,
        Lp.toTemperedDistribution (hmem.toLp u) =
          lineMultiplier (cylinderWeighted R e 0)
            (Lp.toTemperedDistribution (realProfileLInf hf.continuous hbound)) ∧
        Continuous u ∧ (∀ x, ‖u x‖ ≤ C * H) ∧
          ∀ x y : ℝ, ‖u x - u y‖ ≤ C * H * |x - y| ^ α := by
  obtain ⟨A, hA, hkernel⟩ := exists_cylinder_kernel_bound hK
  obtain ⟨B, hB, hinput⟩ := exists_realProfile_dyadic_bound 1 hα.le
  obtain ⟨D, hD, hmap⟩ := exists_holder_rep_lineMultiplier_of_scaled_kernel (k := 0) (r := 1) hα hα₁
  refine ⟨D * (A * B), mul_pos hD (mul_pos hA hB), ?_⟩
  intro R hR e he H f hH hf hbound hholder
  have hm := cylinderWeighted_temperate hK hR he 0
  let fLp := realProfileLInf hf.continuous hbound
  have hK' (n : ℕ) : (∫ x : ℝ, ‖(𝓕⁻ (SchwartzMap.smulLeftCLM ℂ
        (cylinderWeighted R e 0) (lineDyadicEnlargedCutoff n))) x‖) ≤
      A * ((2 : ℝ) ^ n) ^ (1 : ℝ) := by
    rw [Real.rpow_one]
    exact (hkernel R hR e he n).1
  have hF (n : ℕ) : ‖convolveSchwartzInverse (lineDyadicCutoff n) fLp‖ ≤
      (B * H) * ((2 : ℝ) ^ n) ^ (-(((0 : ℕ) : ℝ) + (1 : ℝ) + α)) := by
    simpa only [Nat.cast_zero, zero_add, Nat.cast_one] using hinput hH hf hbound
      (by simpa only [iteratedDeriv_one] using hholder) n
  obtain ⟨u, hmem, hU, hcont, hsup, hHolder⟩ :=
    hmap hm hA.le (mul_nonneg hB.le hH) fLp hK' hF
  refine ⟨u, hmem, hU, hcont.continuous, ?_, ?_⟩
  · intro x
    simpa only [iteratedDeriv_zero, mul_assoc] using hsup 0 le_rfl x
  · intro x y
    simpa only [iteratedDeriv_zero, mul_assoc] using hHolder x y

/-- The real-frequency derivative of the fixed-force symbol preserves
bounded Hölder profiles, uniformly in the cylinder parameters. -/
theorem cylinderWeighted_orderZero_holder {K α : ℝ} (hK : 0 ≤ K) (hα : 0 < α) (hα₁ : α < 1) :
    ∃ C > 0, ∀ R ∈ Icc (1 / 2 : ℝ) 2, ∀ e : ℝ, |e| ≤ K →
      ∀ {H : ℝ} {f : ℝ → ℝ}, 0 ≤ H → ∀ hf : Continuous f,
      ∀ hbound : ∀ x, |f x| ≤ H,
      (∀ x y : ℝ, |f x - f y| ≤ H * |x - y| ^ α) →
      ∃ u : ℝ → ℂ, ∃ hmem : MemLp u ∞ volume,
        Lp.toTemperedDistribution (hmem.toLp u) =
          lineMultiplier (deriv (cylinderWeighted R e 0))
            (Lp.toTemperedDistribution (realProfileLInf hf hbound)) ∧
        Continuous u ∧ (∀ x, ‖u x‖ ≤ C * H) ∧
          ∀ x y : ℝ, ‖u x - u y‖ ≤ C * H * |x - y| ^ α := by
  obtain ⟨A, hA, hkernel⟩ := exists_cylinder_kernel_bound hK
  obtain ⟨B, hB, hinput⟩ := exists_realProfile_dyadic_bound 0 hα.le
  obtain ⟨D, hD, hmap⟩ := exists_holder_rep_lineMultiplier_of_scaled_kernel (k := 0) (r := 0) hα hα₁
  refine ⟨D * (A * B), mul_pos hD (mul_pos hA hB), ?_⟩
  intro R hR e he H f hH hf hbound hholder
  have hm : (deriv (cylinderWeighted R e 0)).HasTemperateGrowth := by
    simpa only [iteratedDeriv_one] using iteratedDeriv_temperate (cylinderWeighted_temperate hK hR he 0) 1
  let fLp := realProfileLInf hf hbound
  have hK' (n : ℕ) : (∫ x : ℝ, ‖(𝓕⁻ (SchwartzMap.smulLeftCLM ℂ
        (deriv (cylinderWeighted R e 0)) (lineDyadicEnlargedCutoff n))) x‖) ≤
      A * ((2 : ℝ) ^ n) ^ (0 : ℝ) := by
    rw [Real.rpow_zero, mul_one]
    exact (hkernel R hR e he n).2
  have hF (n : ℕ) : ‖convolveSchwartzInverse (lineDyadicCutoff n) fLp‖ ≤
      (B * H) * ((2 : ℝ) ^ n) ^ (-(((0 : ℕ) : ℝ) + (0 : ℝ) + α)) := by
    have hf₀ : ContDiff ℝ (0 : ℕ) f := contDiff_zero.mpr hf
    simpa only [zero_add, Nat.cast_zero] using hinput hH hf₀ hbound
      (by simpa only [iteratedDeriv_zero] using hholder) n
  obtain ⟨u, hmem, hU, hcont, hsup, hHolder⟩ :=
    hmap hm hA.le (mul_nonneg hB.le hH) fLp hK' hF
  refine ⟨u, hmem, hU, hcont.continuous, ?_, ?_⟩
  · intro x
    simpa only [iteratedDeriv_zero, mul_assoc] using hsup 0 le_rfl x
  · intro x y
    simpa only [iteratedDeriv_zero, mul_assoc] using hHolder x y

end

end DropFormation.Manuscript.AppC.Lemma04CylinderHolderMapping
