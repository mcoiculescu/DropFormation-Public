import Mathlib.Analysis.Fourier.LpSpace
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# The multiplier kernel estimate used in Lemma 7.3

The rescaled real-line symbol in the annular argument has a kernel whose
L¹ norm is bounded by the symbol's H¹ norm. The proof uses weighted
Cauchy–Schwarz and Plancherel with the Fourier convention of Mathlib.
-/

open MeasureTheory Set LineDeriv
open scoped FourierTransform

namespace DropFormation.Manuscript.S07.Lemma03Kernel

/-- Weighted Cauchy–Schwarz on the real line with weight `1 + x²`. -/
theorem integral_norm_le_weighted_L2 {f : ℝ → ℂ} (hf : MemLp f 2)
    (hxf : MemLp (fun x : ℝ => x • f x) 2) :
    (∫ x : ℝ, ‖f x‖) ≤ Real.sqrt Real.pi *
      Real.sqrt ((∫ x : ℝ, ‖f x‖ ^ 2) + ∫ x : ℝ, ‖x • f x‖ ^ 2) := by
  let w : ℝ → ℝ := fun x => (Real.sqrt (1 + x ^ 2))⁻¹
  let g : ℝ → ℝ := fun x => Real.sqrt (‖f x‖ ^ 2 + ‖x • f x‖ ^ 2)
  have hw_nonneg (x : ℝ) : 0 ≤ w x := inv_nonneg.mpr (Real.sqrt_nonneg _)
  have hg_nonneg (x : ℝ) : 0 ≤ g x := Real.sqrt_nonneg _
  have hw_sq (x : ℝ) : w x ^ 2 = (1 + x ^ 2)⁻¹ := by
    simp [w, inv_pow, Real.sq_sqrt (by positivity : 0 ≤ 1 + x ^ 2)]
  have hg_sq (x : ℝ) : g x ^ 2 = ‖f x‖ ^ 2 + ‖x • f x‖ ^ 2 :=
    Real.sq_sqrt (by positivity)
  have hw : MemLp w 2 := by
    apply (memLp_two_iff_integrable_sq (f := w) ?_).2
    · simpa only [hw_sq] using integrable_inv_one_add_sq
    · have hs : Continuous (fun x : ℝ => Real.sqrt (1 + x ^ 2)) := by fun_prop
      exact (hs.inv₀ fun x => (Real.sqrt_pos.2 (by positivity)).ne').aestronglyMeasurable
  have hf_sq := (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hf
  have hxf_sq := (memLp_two_iff_integrable_sq_norm hxf.aestronglyMeasurable).mp hxf
  have hg : MemLp g 2 := by
    apply (memLp_two_iff_integrable_sq (f := g) ?_).2
    · simpa only [hg_sq] using hf_sq.fun_add hxf_sq
    · exact Real.continuous_sqrt.comp_aestronglyMeasurable
        ((hf.aestronglyMeasurable.norm.pow 2).add (hxf.aestronglyMeasurable.norm.pow 2))
  have h_eq (x : ℝ) : ‖f x‖ = w x * g x := by
    apply (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (hw_nonneg _) (hg_nonneg _))).1
    rw [mul_pow, hw_sq, hg_sq, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    field_simp [show (1 + x ^ 2 : ℝ) ≠ 0 by positivity]
  have h_cauchy := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (ae_of_all _ hw_nonneg) (ae_of_all _ hg_nonneg)
    (by simpa using hw) (by simpa using hg)
  calc
    _ = ∫ x : ℝ, w x * g x := integral_congr_ae (ae_of_all _ h_eq)
    _ ≤ (∫ x : ℝ, w x ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) *
          (∫ x : ℝ, g x ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) := by simpa only [one_div] using h_cauchy
    _ = _ := by
      rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow]
      simp_rw [Real.rpow_ofNat, hw_sq, hg_sq,
        integral_univ_inv_one_add_sq]
      rw [integral_add hf_sq hxf_sq]

private theorem integral_sq_norm_schwartz (m : SchwartzMap ℝ ℂ) :
    (∫ x, ‖m x‖ ^ 2) = ‖m.toLp 2‖ ^ 2 := by
  have h : ‖m.toLp 2‖ = Real.sqrt (∫ x, ‖m x‖ ^ 2) := by
    rw [Real.sqrt_eq_rpow]
    simpa [Real.rpow_natCast, one_div] using
      (SchwartzMap.norm_toLp' (f := m) (p := 2) (μ := volume) (by norm_num) (by simp))
  rw [h, Real.sq_sqrt]
  exact integral_nonneg fun x => sq_nonneg _

private theorem norm_inverse_fourier_schwartz (m : SchwartzMap ℝ ℂ) :
    ‖(𝓕⁻ m).toLp 2‖ = ‖m.toLp 2‖ := by
  rw [← SchwartzMap.norm_fourier_toL2_eq (𝓕⁻ m), FourierTransform.fourier_fourierInv_eq]

/-- The L¹ norm of the real-line kernel is bounded by the rescaled H¹ symbol norm. -/
theorem inverse_fourier_L1_le_H1 (m : SchwartzMap ℝ ℂ) :
    ‖(𝓕⁻ m).toLp 1‖ ≤ Real.sqrt Real.pi *
      Real.sqrt (‖m.toLp 2‖ ^ 2 +
        (‖(SchwartzMap.derivCLM ℂ ℂ m).toLp 2‖ / (2 * Real.pi)) ^ 2) := by
  let K := 𝓕⁻ m
  let J := 𝓕⁻ (SchwartzMap.derivCLM ℂ ℂ m)
  let c : ℂ := -(2 * Real.pi * Complex.I)
  have hc_norm : ‖c‖ = 2 * Real.pi := by
    simp [c, abs_of_nonneg Real.pi_pos.le]
  have hc : c ≠ 0 := by
    rw [← norm_ne_zero_iff, hc_norm]
    positivity
  have hJ (x : ℝ) : J x = c • (x • K x) := by
    have hD : SchwartzMap.derivCLM ℂ ℂ m = ∂_{(1 : ℝ)} m := by
      ext1 y
      rw [SchwartzMap.derivCLM_apply, SchwartzMap.lineDerivOp_apply_eq_fderiv,
        fderiv_apply_one_eq_deriv]
    rw [show J = 𝓕⁻ (SchwartzMap.derivCLM ℂ ℂ m) from rfl, hD,
      SchwartzMap.fourierInv_lineDerivOp_eq]
    have hh : (fun x : ℝ => x).HasTemperateGrowth := by fun_prop
    simp [SchwartzMap.smulLeftCLM_apply_apply hh, c, K]
  have hxK : MemLp (fun x : ℝ => x • K x) 2 := by
    have hEq : (fun x : ℝ => c⁻¹ • J x) =ᵐ[volume] fun x : ℝ => x • K x :=
      ae_of_all _ fun x => by
        change c⁻¹ • J x = x • K x
        rw [hJ, smul_smul, inv_mul_cancel₀ hc, one_smul]
    exact (memLp_congr_ae hEq).mp ((J.memLp 2).const_smul c⁻¹)
  have h_weighted : (∫ x : ℝ, ‖x • K x‖ ^ 2) = (‖J.toLp 2‖ / (2 * Real.pi)) ^ 2 := by
    have hn (x : ℝ) : ‖J x‖ ^ 2 = (2 * Real.pi) ^ 2 * ‖x • K x‖ ^ 2 := by
      rw [hJ, norm_smul, hc_norm, mul_pow]
    have hi : (∫ x : ℝ, ‖J x‖ ^ 2) = (2 * Real.pi) ^ 2 * (∫ x : ℝ, ‖x • K x‖ ^ 2) := by
      simp_rw [hn, integral_const_mul]
    rw [integral_sq_norm_schwartz] at hi
    rw [div_pow]
    exact (eq_div_iff (by positivity : (2 * Real.pi) ^ 2 ≠ 0)).2 (by simpa [mul_comm] using hi.symm)
  rw [show 𝓕⁻ m = K from rfl, SchwartzMap.norm_toLp_one]
  have h := integral_norm_le_weighted_L2 (K.memLp 2) hxK
  rw [integral_sq_norm_schwartz, h_weighted] at h
  dsimp only [K, J] at h
  rw [norm_inverse_fourier_schwartz, norm_inverse_fourier_schwartz] at h
  exact h

end DropFormation.Manuscript.S07.Lemma03Kernel
