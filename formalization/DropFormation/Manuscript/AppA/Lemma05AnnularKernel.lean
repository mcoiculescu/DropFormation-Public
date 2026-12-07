import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Annular integration by parts in Lemma A.5

The tangential variables belong to the Euclidean plane. We use the mathlib
Fourier convention, with phase `2π x ⋅ ξ`. A directional derivative of the
symbol turns into multiplication by the corresponding spatial coordinate.
-/

open MeasureTheory
open scoped FourierTransform InnerProductSpace LineDeriv

namespace DropFormation.Manuscript.AppA.Lemma05AnnularKernel

noncomputable section

abbrev Plane := EuclideanSpace ℝ (Fin 2)

abbrev Symbol := SchwartzMap Plane ℂ

/-- The inverse Fourier transform pointwise estimate by frequency mass. -/
theorem norm_inverse_le_integral (m : Symbol) (x : Plane) :
    ‖(𝓕⁻ m) x‖ ≤ ∫ ξ : Plane, ‖m ξ‖ := by
  rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq]
  refine (norm_integral_le_integral_norm _).trans ?_
  simp_rw [Circle.norm_smul]
  exact le_rfl

/-- Integration by parts along a fixed direction, iterated any finite number of times. -/
theorem inverse_iterated_direction (m : Symbol) (v x : Plane) (N : ℕ) :
    (𝓕⁻ (∂^{fun _ : Fin N => v} m)) x =
      (-(2 * (Real.pi : ℂ) * Complex.I) * (inner ℝ x v) : ℂ) ^ N * (𝓕⁻ m) x := by
  have htemp : (inner ℝ · v).HasTemperateGrowth := by fun_prop
  induction N with
  | zero => simp
  | succ N ih =>
    rw [LineDeriv.iteratedLineDerivOp_succ_left]
    change (𝓕⁻ (∂_{v} (∂^{fun _ : Fin N => v} m))) x = _
    rw [SchwartzMap.fourierInv_lineDerivOp_eq]
    simp only [smul_apply, SchwartzMap.smulLeftCLM_apply_apply htemp,
      smul_eq_mul, Complex.real_smul]
    rw [ih, pow_succ]
    ring

/-- The pointwise bound with one polynomial spatial weight. -/
theorem norm_inverse_mul_radius_pow {m : Symbol} {B : ℝ} (hB : 0 ≤ B) {N : ℕ}
    (hN : 0 < N)
    (hMass : ∀ v : Plane, ‖v‖ = 1 → (∫ ξ : Plane, ‖(∂^{fun _ : Fin N => v} m) ξ‖) ≤ B)
    (x : Plane) :
    ‖x‖ ^ N * ‖(𝓕⁻ m) x‖ ≤ B := by
  by_cases hx : x = 0
  · subst x
    simpa only [norm_zero, zero_pow hN.ne', zero_mul] using hB
  have hr : 0 < ‖x‖ := norm_pos_iff.mpr hx
  let v : Plane := ‖x‖⁻¹ • x
  have hv : ‖v‖ = 1 := by
    change ‖‖x‖⁻¹ • x‖ = 1
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hr.le), inv_mul_cancel₀ hr.ne']
  have hInner : inner ℝ x v = ‖x‖ := by
    change inner ℝ x (‖x‖⁻¹ • x) = ‖x‖
    rw [real_inner_smul_right, real_inner_self_eq_norm_sq, pow_two, ← mul_assoc,
      inv_mul_cancel₀ hr.ne', one_mul]
  have hNorm := congrArg (fun z : ℂ => ‖z‖) (inverse_iterated_direction m v x N)
  simp only [hInner, norm_mul, norm_pow, norm_neg, Complex.norm_two, Complex.norm_I,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos, abs_of_pos hr, mul_one] at hNorm
  have hπ : 1 ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
  have hBase : ‖x‖ ≤ 2 * Real.pi * ‖x‖ := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hπ hr.le
  calc
    _ ≤ (2 * Real.pi * ‖x‖) ^ N * ‖(𝓕⁻ m) x‖ :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hr.le hBase _) (norm_nonneg _)
    _ = ‖(𝓕⁻ (∂^{fun _ : Fin N => v} m)) x‖ := hNorm.symm
    _ ≤ _ := (norm_inverse_le_integral _ _).trans (hMass v hv)

/-- A bound for the symbol and its directional derivatives gives spatial decay. -/
theorem norm_inverse_le_polynomial_decay {m : Symbol} {B : ℝ} (hB : 0 ≤ B) {N : ℕ}
    (hN : 0 < N) (hMass₀ : (∫ ξ : Plane, ‖m ξ‖) ≤ B)
    (hMassN : ∀ v : Plane, ‖v‖ = 1 → (∫ ξ : Plane, ‖(∂^{fun _ : Fin N => v} m) ξ‖) ≤ B)
    (x : Plane) :
    ‖(𝓕⁻ m) x‖ ≤ (2 : ℝ) ^ N * B / (1 + ‖x‖) ^ N := by
  have hX : 0 ≤ ‖x‖ := norm_nonneg _
  have hK : 0 ≤ ‖(𝓕⁻ m) x‖ := norm_nonneg _
  apply (le_div_iff₀ (pow_pos (by positivity) _)).mpr
  by_cases hx : ‖x‖ ≤ 1
  · calc
      _ ≤ B * (1 + ‖x‖) ^ N := mul_le_mul_of_nonneg_right
        ((norm_inverse_le_integral m x).trans hMass₀) (by positivity)
      _ ≤ B * (2 : ℝ) ^ N := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) (by linarith) _) hB
      _ = _ := mul_comm _ _
  · have hLe : 1 + ‖x‖ ≤ 2 * ‖x‖ := by linarith [lt_of_not_ge hx]
    calc
      _ ≤ ‖(𝓕⁻ m) x‖ * (2 * ‖x‖) ^ N :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hLe _) hK
      _ = (2 : ℝ) ^ N * (‖x‖ ^ N * ‖(𝓕⁻ m) x‖) := by rw [mul_pow]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (norm_inverse_mul_radius_pow hB hN hMassN x)
        (by positivity)

/-- The fixed integrable spatial majorant for three frequency integrations by parts. -/
def spatialWeightIntegral : ℝ := ∫ x : Plane, (1 + ‖x‖)⁻¹ ^ (3 : ℕ)

private theorem integrable_spatial_weight :
    Integrable (fun x : Plane => (1 + ‖x‖)⁻¹ ^ (3 : ℕ)) volume := by
  have hdim : (Module.finrank ℝ Plane : ℝ) < (3 : ℝ) := by norm_num [Plane]
  have h := integrable_one_add_norm (μ := (volume : Measure Plane)) hdim
  refine h.congr (Filter.Eventually.of_forall fun x => ?_)
  change (1 + ‖x‖) ^ (-(3 : ℝ)) = (1 + ‖x‖)⁻¹ ^ (3 : ℕ)
  rw [Real.rpow_neg (by positivity), Real.rpow_ofNat, inv_pow]

/-- Three tangential integrations by parts control the kernel's planar `L¹` norm. -/
theorem integral_norm_inverse_le {m : Symbol} {B : ℝ} (hB : 0 ≤ B)
    (hMass₀ : (∫ ξ : Plane, ‖m ξ‖) ≤ B)
    (hMass₃ : ∀ v : Plane, ‖v‖ = 1 →
      (∫ ξ : Plane, ‖(∂^{fun _ : Fin 3 => v} m) ξ‖) ≤ B) :
    (∫ x : Plane, ‖(𝓕⁻ m) x‖) ≤ 8 * B * spatialWeightIntegral := by
  unfold spatialWeightIntegral
  rw [← integral_const_mul]
  refine integral_mono (𝓕⁻ m).integrable.norm (integrable_spatial_weight.const_mul _) fun x => ?_
  simpa only [inv_pow, ← div_eq_mul_inv, show (2 : ℝ) ^ 3 = 8 by norm_num] using
    norm_inverse_le_polynomial_decay hB (by decide : 0 < (3 : ℕ)) hMass₀ hMass₃ x

/-- The exact planar Fourier dilation, including its Jacobian. -/
theorem inverse_dilate (m : Plane → ℂ) {a : ℝ} (ha : 0 < a) (x : Plane) :
    (𝓕⁻ (fun ξ : Plane => m (a⁻¹ • ξ))) x = a ^ (2 : ℕ) • (𝓕⁻ m) (a • x) := by
  rw [Real.fourierInv_eq, Real.fourierInv_eq]
  let f : Plane → ℂ := fun ξ => Real.fourierChar (inner ℝ ξ (a • x)) • m ξ
  calc
    _ = ∫ ξ : Plane, f (a⁻¹ • ξ) := by
      apply integral_congr_ae
      filter_upwards [] with ξ
      have hξ : inner ℝ (a⁻¹ • ξ) (a • x) = inner ℝ ξ x := by
        rw [real_inner_smul_left, real_inner_smul_right, ← mul_assoc, inv_mul_cancel₀ ha.ne', one_mul]
      simp [f, hξ]
    _ = _ := by
      rw [Measure.integral_comp_inv_smul_of_nonneg volume f ha.le, finrank_euclideanSpace_fin]

/-- Inverse Fourier dilation preserves the integral of the kernel norm. -/
theorem integral_norm_inverse_dilate (m : Plane → ℂ) {a : ℝ} (ha : 0 < a) :
    (∫ x : Plane, ‖(𝓕⁻ (fun ξ : Plane => m (a⁻¹ • ξ))) x‖) =
      ∫ x : Plane, ‖(𝓕⁻ m) x‖ := by
  have hSafe : a ^ (2 : ℕ) ≠ 0 := pow_ne_zero _ ha.ne'
  have hDilation := Measure.integral_comp_smul_of_nonneg (volume : Measure Plane)
    (fun x : Plane => ‖(𝓕⁻ m) x‖) a (hR := ha.le)
  simp only [finrank_euclideanSpace_fin, smul_eq_mul] at hDilation
  simp_rw [inverse_dilate m ha, norm_smul, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg ha.le _)]
  rw [integral_const_mul, hDilation, ← mul_assoc, mul_inv_cancel₀ hSafe, one_mul]

/-- A real factor in the multiplier scales the inverse transform by the same factor. -/
theorem inverse_real_smul (m : Plane → ℂ) (k : ℝ) (x : Plane) :
    (𝓕⁻ (fun ξ : Plane => k • m ξ)) x = k • (𝓕⁻ m) x := by
  rw [Real.fourierInv_eq, Real.fourierInv_eq, ← integral_smul]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun ξ => smul_comm (Real.fourierChar (inner ℝ ξ x)) k (m ξ)

/-- The normalized annular mass bound transfers to any physical frequency scale. -/
theorem integral_norm_scaled_inverse_le {m : Symbol} {B a : ℝ} (hB : 0 ≤ B) (ha : 0 < a)
    (degree : ℤ)
    (hMass₀ : (∫ ξ : Plane, ‖m ξ‖) ≤ B)
    (hMass₃ : ∀ v : Plane, ‖v‖ = 1 →
      (∫ ξ : Plane, ‖(∂^{fun _ : Fin 3 => v} m) ξ‖) ≤ B) :
    (∫ x : Plane, ‖(𝓕⁻ (fun ξ : Plane => a ^ degree • m (a⁻¹ • ξ))) x‖) ≤
      a ^ degree * (8 * B * spatialWeightIntegral) := by
  have hCoeff : 0 ≤ a ^ degree := (zpow_pos ha _).le
  simp_rw [inverse_real_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg hCoeff]
  rw [integral_const_mul, integral_norm_inverse_dilate _ ha, ← SchwartzMap.fourierInv_coe]
  exact mul_le_mul_of_nonneg_left (integral_norm_inverse_le hB hMass₀ hMass₃) hCoeff

end

end DropFormation.Manuscript.AppA.Lemma05AnnularKernel
