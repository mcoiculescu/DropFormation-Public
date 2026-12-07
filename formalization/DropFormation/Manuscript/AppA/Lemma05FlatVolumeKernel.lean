import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Whole-space annular kernels in Lemma A.5

The factor of three in the rescaled kernel comes from the Cartesian Haar
Jacobian. Polynomial decay of a normalized Schwartz profile follows from
the Fourier–Schwartz theorem, whose derivative identities encode integration
by parts.
-/

open MeasureTheory
open scoped FourierTransform InnerProductSpace

namespace DropFormation.Manuscript.AppA.Lemma05FlatVolumeKernel

noncomputable section

abbrev Space := EuclideanSpace ℝ (Fin 3)

abbrev Symbol := SchwartzMap Space ℂ

/-- The exact Cartesian Fourier dilation, including its Jacobian. -/
theorem inverse_dilate (m : Space → ℂ) {a : ℝ} (ha : 0 < a) (x : Space) :
    (𝓕⁻ (fun ξ : Space => m (a⁻¹ • ξ))) x = a ^ (3 : ℕ) • (𝓕⁻ m) (a • x) := by
  rw [Real.fourierInv_eq, Real.fourierInv_eq]
  let f : Space → ℂ := fun ξ => Real.fourierChar (inner ℝ ξ (a • x)) • m ξ
  calc
    _ = ∫ ξ : Space, f (a⁻¹ • ξ) := by
      apply integral_congr_ae
      filter_upwards [] with ξ
      have hξ : inner ℝ (a⁻¹ • ξ) (a • x) = inner ℝ ξ x := by
        rw [real_inner_smul_left, real_inner_smul_right, ← mul_assoc, inv_mul_cancel₀ ha.ne', one_mul]
      simp [f, hξ]
    _ = _ := by
      rw [Measure.integral_comp_inv_smul_of_nonneg volume f ha.le, finrank_euclideanSpace_fin]

/-- A real factor in the multiplier scales the inverse transform by the same factor. -/
theorem inverse_real_smul (m : Space → ℂ) (k : ℝ) (x : Space) :
    (𝓕⁻ (fun ξ : Space => k • m ξ)) x = k • (𝓕⁻ m) x := by
  rw [Real.fourierInv_eq, Real.fourierInv_eq, ← integral_smul]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun ξ => smul_comm (Real.fourierChar (inner ℝ ξ x)) k (m ξ)

/-- The positive-phase inverse Fourier transform in angular frequency on Cartesian space. -/
def angularInverse (m : Space → ℂ) (x : Space) : ℂ :=
  ((2 * Real.pi) ^ (3 : ℕ))⁻¹ •
    ∫ ξ : Space, Complex.exp (((inner ℝ ξ x : ℝ) : ℂ) * Complex.I) * m ξ

/-- Angular-frequency inversion is the mathlib inverse at the spatial scale `(2π)⁻¹`. -/
theorem angularInverse_eq_scaled_inverse (m : Space → ℂ) (x : Space) :
    angularInverse m x = ((2 * Real.pi) ^ (3 : ℕ))⁻¹ •
      (𝓕⁻ m) ((2 * Real.pi)⁻¹ • x) := by
  unfold angularInverse
  rw [Real.fourierInv_eq']
  congr 1
  apply integral_congr_ae
  filter_upwards [] with ξ
  have hπ : 2 * Real.pi ≠ 0 := (mul_pos (by norm_num) Real.pi_pos).ne'
  have hphase : 2 * Real.pi * inner ℝ ξ ((2 * Real.pi)⁻¹ • x) = inner ℝ ξ x := by
    rw [real_inner_smul_right, ← mul_assoc, mul_inv_cancel₀ hπ, one_mul]
  simp only [hphase, smul_eq_mul]

/-- The same change of convention, expressed as frequency dilation. -/
theorem angularInverse_eq_inverse_frequency_dilate (m : Space → ℂ) (x : Space) :
    angularInverse m x = (𝓕⁻ (fun ξ : Space => m ((2 * Real.pi) • ξ))) x := by
  rw [angularInverse_eq_scaled_inverse]
  have hπ : 0 < (2 * Real.pi)⁻¹ := inv_pos.mpr (mul_pos (by norm_num) Real.pi_pos)
  simpa only [inv_inv, inv_pow] using (inverse_dilate m hπ x).symm

/-- Exact angular inverse scaling for a block of homogeneous order. -/
theorem angularInverse_scaled (m : Space → ℂ) {a : ℝ} (ha : 0 < a)
    (order : ℤ) (x : Space) :
    angularInverse (fun ξ => a ^ order • m (a⁻¹ • ξ)) x =
      a ^ (3 + order) • angularInverse m (a • x) := by
  simp only [angularInverse_eq_scaled_inverse, inverse_real_smul, inverse_dilate _ ha]
  rw [smul_comm a ((2 * Real.pi)⁻¹) x]
  simp only [smul_smul]
  have hCoeff : a ^ (3 + order) = (a ^ (3 : ℕ)) * a ^ order :=
    (zpow_add₀ ha.ne' 3 order).trans (congrArg (· * a ^ order) (zpow_ofNat a 3))
  rw [hCoeff]
  congr 1
  ring

private theorem norm_inverse_le (m : Symbol) (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : Space, ‖(𝓕⁻ m : Symbol) x‖ ≤ C / (1 + ‖x‖) ^ N := by
  refine ⟨(2 : ℝ) ^ N *
    (Finset.Iic (N, 0)).sup (fun p => SchwartzMap.seminorm ℝ p.1 p.2) (𝓕⁻ m),
    mul_nonneg (by positivity) (apply_nonneg _ _), fun x => ?_⟩
  apply (le_div_iff₀' (by positivity)).2
  simpa only [norm_iteratedFDeriv_zero] using
    SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (N, 0)) (k := N) (n := 0)
      le_rfl le_rfl (𝓕⁻ m) x

/-- The unscaled angular kernel decays faster than any fixed power. -/
theorem angularInverse_decay (m : Symbol) (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : Space, ‖angularInverse m x‖ ≤ C / (1 + ‖x‖) ^ N := by
  obtain ⟨C, hC, hBound⟩ := norm_inverse_le m N
  let a : ℝ := (2 * Real.pi)⁻¹
  have ha : 0 < a := by dsimp [a]; positivity
  have hπ : 1 ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
  refine ⟨a ^ (3 : ℕ) * C * (2 * Real.pi) ^ N, by positivity, fun x => ?_⟩
  have hComparison : 1 + ‖x‖ ≤ (2 * Real.pi) * (1 + ‖a • x‖) := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos ha]
    have hCancel : (2 * Real.pi) * a = 1 := by
      dsimp [a]
      exact mul_inv_cancel₀ (by positivity)
    nlinarith only [hπ, congrArg (fun c : ℝ => c * ‖x‖) hCancel]
  rw [angularInverse_eq_scaled_inverse, ← SchwartzMap.fourierInv_coe, norm_smul,
    Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ ((2 * Real.pi) ^ (3 : ℕ))⁻¹)]
  rw [← inv_pow]
  change (a ^ (3 : ℕ)) * ‖(𝓕⁻ m) (a • x)‖ ≤ _
  apply (le_div_iff₀ (by positivity)).2
  calc
    _ ≤ (a ^ (3 : ℕ) * ‖(𝓕⁻ m) (a • x)‖) *
        ((2 * Real.pi) * (1 + ‖a • x‖)) ^ N :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hComparison _) (by positivity)
    _ = a ^ (3 : ℕ) * (‖(𝓕⁻ m) (a • x)‖ * (1 + ‖a • x‖) ^ N) *
        (2 * Real.pi) ^ N := by rw [mul_pow]; ring
    _ ≤ _ := by gcongr; exact (le_div_iff₀ (by positivity)).1 (hBound _)

/-- Uniform pointwise bound for all annular block scales. -/
theorem angularInverse_scaled_decay (m : Symbol) (order : ℤ) (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ a : ℝ, 0 < a → ∀ x : Space,
        ‖angularInverse (fun ξ => a ^ order • m (a⁻¹ • ξ)) x‖ ≤
          C * a ^ (3 + order) / (1 + a * ‖x‖) ^ N := by
  obtain ⟨C, hC, hBound⟩ := angularInverse_decay m N
  refine ⟨C, hC, fun a ha x => ?_⟩
  rw [angularInverse_scaled _ ha, norm_smul, Real.norm_eq_abs,
    abs_of_pos (zpow_pos ha _)]
  have hScaled := mul_le_mul_of_nonneg_left (hBound (a • x)) (zpow_pos ha (3 + order)).le
  rwa [norm_smul, Real.norm_eq_abs, abs_of_pos ha, ← mul_div_assoc, mul_comm (a ^ (3 + order)) C]
    at hScaled

/-- The kernel bound at the dyadic frequencies, including negative scales. -/
theorem dyadic_kernel_decay (m : Symbol) (order : ℤ) (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℤ, ∀ x : Space,
      ‖angularInverse (fun ξ => ((2 : ℝ) ^ n) ^ order • m (((2 : ℝ) ^ n)⁻¹ • ξ)) x‖ ≤
        C * (2 : ℝ) ^ ((3 + order) * n) / (1 + (2 : ℝ) ^ n * ‖x‖) ^ N := by
  obtain ⟨C, hC, hBound⟩ := angularInverse_scaled_decay m order N
  refine ⟨C, hC, fun n x => ?_⟩
  rw [mul_comm (3 + order), zpow_mul]
  exact hBound _ (zpow_pos (by norm_num) _) x

end

end DropFormation.Manuscript.AppA.Lemma05FlatVolumeKernel
